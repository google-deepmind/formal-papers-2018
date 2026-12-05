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

public import Papers.arxiv_1802_03906.OffloadingConvexity

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Partial Derivatives and Convexity of the Problem $\mathrm{P}_2$ Lagrangian (Appendix A)

Formalization of the separable decomposition of the Problem $\mathrm{P}_2$ Lagrangian, the partial
derivatives with respect to $l_k[n]$, $f_k[n]$, and $f_u[n]$ (Appendix A, `ICC4.tex:292-311`,
Equations (14a)–(14b) and (15a)–(15b)), and convexity of `lagrangianP2` on nonnegative CPU
frequencies from Fuhui Zhou, Yongpeng Wu, Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge
Computing: Offloading Optimization and Trajectory Design* (`arXiv:1802.03906v1`), under standard
Lean axioms.

## Main declarations

* `SystemParams.hasDerivAt_lagrangianP2_offloadBits`: partial derivative of `lagrangianP2` with
  respect to $l_k[n]$ for $n < N - 1$ (Equation (14a)).
* `SystemParams.hasDerivAt_lagrangianP2_userFreq`: partial derivative of `lagrangianP2` with
  respect to $f_k[n]$ (repaired Equation (14b) with factor $K$ in $C1$).
* `SystemParams.hasDerivAt_lagrangianP2_uavFreq_mid`: partial derivative of `lagrangianP2` with
  respect to $f_u[n]$ for $0 < n < N - 1$ (Equation (15a)).
* `SystemParams.hasDerivAt_lagrangianP2_uavFreq_last`: partial derivative of `lagrangianP2` with
  respect to $f_u[n]$ at $n = N - 1$ (Equation (15b)).
* `SystemParams.convexOn_lagrangianP2`: convexity of `lagrangianP2` in `AllocVec` on nonnegative
  CPU frequencies when $0 \le \nu_{k,n}$.

## Source correspondence

* Appendix A (`ICC4.tex:292-311`): Equations (14a)–(14b) and (15a)–(15b).

## Formalization notes

In Equation (13) (`ICC4.tex:196-197`), the $C1$ penalty term omits the factor $K$ from
$\lambda K f_k[n] / M$ (Equation (6b)), which propagates into Equation (14b). Here
`hasDerivAt_lagrangianP2_userFreq` establishes the exact derivative of the repaired Lagrangian.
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

private lemma hasDerivAt_sum_update {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (g : ι → ℝ → ℝ) {d : ℝ} (n : ι) (x : ℝ)
    (hg : n ∈ s → HasDerivAt (g n) d x) :
    HasDerivAt (fun t : ℝ => ∑ i ∈ s, g i (Function.update f n t i))
      (if n ∈ s then d else 0) x := by
  classical
  by_cases hn : n ∈ s
  · rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
    have heq : (fun t : ℝ => ∑ i ∈ s, g i (Function.update f n t i)) =
        fun t => g n t + ∑ i ∈ s.erase n, g i (f i) := by
      ext t; rw [← Finset.add_sum_erase s (fun i => g i (Function.update f n t i)) hn,
        Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
    rw [heq]; exact (hg hn).add_const _
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    have heq : (fun t : ℝ => ∑ i ∈ s, g i (Function.update f n t i)) =
        fun _ => ∑ i ∈ s, g i (f i) := by
      ext t; exact Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (by rintro rfl; exact hn hi)]
    rw [heq]; exact hasDerivAt_const x _

private lemma sum_update_fn {κ : Type*} [Fintype κ] [DecidableEq κ] {α : Type*}
    (f : κ → α) (k : κ) (y : α) (F : κ → α → ℝ) :
    (∑ k', F k' (Function.update f k y k')) = F k y + ((∑ k', F k' (f k')) - F k (f k)) := by
  rw [← Finset.add_sum_erase univ (fun k' => F k' (Function.update f k y k')) (Finset.mem_univ k),
    ← Finset.add_sum_erase univ (fun k' => F k' (f k')) (Finset.mem_univ k), Function.update_self]
  have her : (∑ k' ∈ univ.erase k, F k' (Function.update f k y k')) =
      ∑ k' ∈ univ.erase k, F k' (f k') :=
    Finset.sum_congr rfl fun k' hk' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk')]
  rw [her]; ring

namespace SystemParams

variable (sys : SystemParams)

/-- Partial derivative of `lagrangianP2` with respect to `offloadBits k n` for $n < N - 1$
(`ICC4.tex:299-300`, Equation (14a)). -/
theorem hasDerivAt_lagrangianP2_offloadBits (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) (k : Fin sys.numUsers) (n : Fin sys.numSlots)
    (hn : n.val < sys.numSlots - 1) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with
          offloadBits := (Function.update alloc.offloadBits k
            (Function.update (alloc.offloadBits k) n t)) })
      ((sys.capacityGap * sys.noisePower *
          (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) * Real.log 2 /
          (sys.bandwidth * sys.channelGain k (q_u n.castSucc))) *
        (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) -
        ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
            n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) +
          dual.mu k -
          dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩))
      x := by
  let g : Fin sys.numSlots → ℝ → ℝ := fun i t =>
    nuTail sys dual k i * (sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) t) -
      (thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys)) * t
  let d : ℝ := (sys.capacityGap * sys.noisePower *
      (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) * Real.log 2 /
      (sys.bandwidth * sys.channelGain k (q_u n.castSucc))) * nuTail sys dual k n -
    (thetaGt sys dual n + dual.mu k - dual.theta (lastSlot sys))
  have hgn : HasDerivAt (g n) d x :=
    (((hasDerivAt_transmitPower sys k (q_u n.castSucc) x).const_mul
      (nuTail sys dual k n)).fun_sub ((hasDerivAt_id' x).const_mul
      (thetaGt sys dual n + dual.mu k - dual.theta (lastSlot sys)))).congr_deriv
      (by dsimp [d]; ring)
  have hmem : n ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  have hsum := hasDerivAt_sum_update
    (univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1))
    (alloc.offloadBits k) g n x (fun _ => hgn)
  simp only [hmem, ↓reduceIte] at hsum
  have hne_last : lastSlot sys ≠ n := fun h => by
    have hlt := hn; have hv := congrArg Fin.val h; dsimp [lastSlot] at hv; omega
  have heq : (fun t : ℝ => sys.lagrangianP2 q_u dual
      { alloc with offloadBits := (Function.update alloc.offloadBits k
          (Function.update (alloc.offloadBits k) n t)) }) =
      fun t => (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
        g i (Function.update (alloc.offloadBits k) n t i)) +
        (sys.lagrangianP2 q_u dual alloc -
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
            g i (alloc.offloadBits k i)) := by
    ext t; rw [lagrangianP2_eq_separated, lagrangianP2_eq_separated]; dsimp only [lagrangianP2Sep]
    have hs1 := sum_update_fn alloc.offloadBits k (Function.update (alloc.offloadBits k) n t)
      (fun k' f => ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
        (nuTail sys dual k' i * (sys.tdmaSlotDuration *
          sys.transmitPower k' (q_u i.castSucc) (f i)) -
          (thetaGt sys dual i + dual.mu k' - dual.theta (lastSlot sys)) * f i))
    have hlast : ∀ k', Function.update alloc.offloadBits k
        (Function.update (alloc.offloadBits k) n t) k' (lastSlot sys) =
        alloc.offloadBits k' (lastSlot sys) :=
      fun k' => by by_cases hk : k' = k <;> simp [hk, hne_last]
    simp_rw [hlast]; dsimp only [g] at hs1 ⊢; linarith
  rw [heq]; exact (hsum.add_const _).congr_deriv (by dsimp [d, nuTail, thetaGt, lastSlot])

/-- Partial derivative of `lagrangianP2` with respect to `userFreq k n` (`ICC4.tex:301`, repaired
Equation (14b) with factor $K$ in $C1$). -/
theorem hasDerivAt_lagrangianP2_userFreq (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) (k : Fin sys.numUsers) (n : Fin sys.numSlots) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with
          userFreq := (Function.update alloc.userFreq k
            (Function.update (alloc.userFreq k) n t)) })
      (-dual.mu k * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit +
        3 * sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration *
          (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
          x ^ 2)
      x := by
  let g : Fin sys.numSlots → ℝ → ℝ := fun i t =>
    nuTail sys dual k i * sys.userLocalEnergy t -
      (dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit) * t
  have hcube : HasDerivAt sys.userLocalEnergy
      (3 * (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) * x ^ 2) x := by
    convert hasDerivAt_cube_scaled
      (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) x using 1
    ext t; rw [SystemParams.userLocalEnergy_def]
  let d : ℝ := -dual.mu k * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit +
    3 * sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * nuTail sys dual k n * x ^ 2
  have hgn : HasDerivAt (g n) d x :=
    ((hcube.const_mul (nuTail sys dual k n)).fun_sub ((hasDerivAt_id' x).const_mul
      (dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit))).congr_deriv
      (by dsimp [d]; ring)
  have hsum := hasDerivAt_sum_update univ (alloc.userFreq k) g n x (fun _ => hgn)
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  have heq : (fun t : ℝ => sys.lagrangianP2 q_u dual
      { alloc with userFreq := (Function.update alloc.userFreq k
          (Function.update (alloc.userFreq k) n t)) }) =
      fun t => (∑ i : Fin sys.numSlots, g i (Function.update (alloc.userFreq k) n t i)) +
        (sys.lagrangianP2 q_u dual alloc - ∑ i : Fin sys.numSlots, g i (alloc.userFreq k i)) := by
    ext t; rw [lagrangianP2_eq_separated, lagrangianP2_eq_separated]; dsimp only [lagrangianP2Sep]
    have hs1 := sum_update_fn alloc.userFreq k (Function.update (alloc.userFreq k) n t)
      (fun k' f => ∑ i : Fin sys.numSlots, (nuTail sys dual k' i * sys.userLocalEnergy (f i) -
        (dual.mu k' * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit) * f i))
    dsimp only [g] at hs1 ⊢; linarith
  rw [heq]; exact (hsum.add_const _).congr_deriv (by dsimp [d, nuTail])

private lemma hasDerivAt_lagrangianP2_uavFreq_pos (sys : SystemParams) (q_u : sys.Trajectory)
    (dual : DualVarsP2 sys) (alloc : sys.Allocation) (n : Fin sys.numSlots) (hn0 : 0 < n.val)
    (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with uavFreq := Function.update alloc.uavFreq n t })
      ((sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 +
        (thetaGe sys dual n - dual.theta (lastSlot sys)) / sys.cyclesPerBit)) x := by
  let g : Fin sys.numSlots → ℝ → ℝ := fun j t =>
    sys.uavOffloadEnergy t + (thetaGe sys dual j - dual.theta (lastSlot sys)) *
      ((sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) * t
  have hcube : HasDerivAt sys.uavOffloadEnergy
      (3 * (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) * x ^ 2) x := by
    convert hasDerivAt_cube_scaled
      (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) x using 1
    ext t; rw [SystemParams.uavOffloadEnergy_def]
  let d : ℝ := (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 +
    (thetaGe sys dual n - dual.theta (lastSlot sys)) / sys.cyclesPerBit)
  have hgn : HasDerivAt (g n) d x :=
    (hcube.fun_add ((hasDerivAt_id' x).const_mul ((thetaGe sys dual n -
      dual.theta (lastSlot sys)) * ((sys.numUsers : ℝ) * sys.tdmaSlotDuration /
      sys.cyclesPerBit)))).congr_deriv (by dsimp [d]; ring)
  have hmem : n ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩
  have hsum := hasDerivAt_sum_update (univ.filter (fun j : Fin sys.numSlots => 0 < j.val))
    alloc.uavFreq g n x (fun _ => hgn)
  simp only [hmem, ↓reduceIte] at hsum
  have heq : (fun t : ℝ => sys.lagrangianP2 q_u dual
      { alloc with uavFreq := Function.update alloc.uavFreq n t }) =
      fun t => (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
        g j (Function.update alloc.uavFreq n t j)) +
        (sys.lagrangianP2 q_u dual alloc -
          ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val), g j (alloc.uavFreq j)) := by
    ext t; rw [lagrangianP2_eq_separated, lagrangianP2_eq_separated]; dsimp only [lagrangianP2Sep]
    have hne0 : (⟨0, sys.numSlots_pos⟩ : Fin sys.numSlots) ≠ n := fun h => by
      have : (0 : ℕ) = n.val := congrArg Fin.val h; omega
    rw [Function.update_of_ne hne0]; dsimp only [g]; ring
  rw [heq]; exact hsum.add_const _

/-- Partial derivative of `lagrangianP2` with respect to `uavFreq n` for $0 < n < N - 1$
(`ICC4.tex:307`, Equation (15a)). -/
theorem hasDerivAt_lagrangianP2_uavFreq_mid (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) (n : Fin sys.numSlots) (hn0 : 0 < n.val)
    (_ : n.val < sys.numSlots - 1) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with uavFreq := Function.update alloc.uavFreq n t })
      ((sys.numUsers : ℝ) * sys.tdmaSlotDuration *
        (3 * sys.capacitance * x ^ 2 +
          ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
              n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j) -
            dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
          sys.cyclesPerBit)) x := by
  simpa only [thetaGe, lastSlot] using
    hasDerivAt_lagrangianP2_uavFreq_pos sys q_u dual alloc n hn0 x

/-- Partial derivative of `lagrangianP2` with respect to `uavFreq n` at $n = N - 1$
(`ICC4.tex:308`, Equation (15b)). -/
theorem hasDerivAt_lagrangianP2_uavFreq_last (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) (n : Fin sys.numSlots) (hn : n.val = sys.numSlots - 1) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with uavFreq := Function.update alloc.uavFreq n t })
      ((sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ /
        sys.cyclesPerBit)) x := by
  have hn0 : 0 < n.val := by have := sys.two_le_numSlots; omega
  have hempty : thetaGe sys dual n = 0 := by
    dsimp [thetaGe]
    exact Finset.sum_eq_zero fun j hj => by have := (Finset.mem_filter.mp hj).2; omega
  exact (hasDerivAt_lagrangianP2_uavFreq_pos sys q_u dual alloc n hn0 x).congr_deriv
    (by rw [hempty, zero_sub, neg_div, ← sub_eq_add_neg]; dsimp [lastSlot])

/-- Convexity of `lagrangianP2` on nonnegative CPU frequencies when `0 ≤ dual.nu k n`. -/
theorem convexOn_lagrangianP2 (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (hnu : ∀ k n, 0 ≤ dual.nu k n) :
    ConvexOn ℝ {v : AllocVec sys | (∀ n, 0 ≤ v.1 n) ∧ (∀ k n, 0 ≤ v.2.2 k n)}
      (fun v => sys.lagrangianP2 q_u dual (ofAllocVec sys v)) := by
  let D : Set (AllocVec sys) := {v | (∀ n, 0 ≤ v.1 n) ∧ (∀ k n, 0 ≤ v.2.2 k n)}
  have hs : Convex ℝ D := fun x hx y hy a b ha hb hab =>
    ⟨fun n => add_nonneg (mul_nonneg ha (hx.1 n)) (mul_nonneg hb (hy.1 n)),
      fun k n => add_nonneg (mul_nonneg ha (hx.2 k n)) (mul_nonneg hb (hy.2 k n))⟩
  have hsum_conv : ∀ {ι : Type} (t : Finset ι) (f : ι → AllocVec sys → ℝ),
      (∀ i ∈ t, ConvexOn ℝ D (f i)) → ConvexOn ℝ D (fun v => ∑ i ∈ t, f i v) := by
    classical
    intro ι t
    induction t using Finset.induction_on with
    | empty => intro _ _; simpa using convexOn_const (0 : ℝ) hs
    | @insert a s ha ih =>
      intro f hf
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih _ fun i hi => hf i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).congr fun v _ => ?_
      simp [Finset.sum_insert ha]
  have hlin_conv : ∀ (c : ℝ) (L : AllocVec sys →ₗ[ℝ] ℝ), ConvexOn ℝ D (fun v => c * L v) :=
    fun c L => (c • L).convexOn hs
  have hcube_conv : ∀ (c : ℝ) (L : AllocVec sys →ₗ[ℝ] ℝ),
      (∀ v ∈ D, 0 ≤ L v) → 0 ≤ c → ConvexOn ℝ D (fun v => c * (L v) ^ 3) := by
    intro c L hL hc
    exact (((convexOn_pow 3).comp_linearMap L).subset (fun v hv => hL v hv) hs).smul hc
  have htx_conv : ∀ (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2))
      (i : Fin sys.numSlots) {c : ℝ}, 0 ≤ c →
      ConvexOn ℝ D (fun v : AllocVec sys =>
        c * (sys.tdmaSlotDuration * sys.transmitPower k q (v.2.1 k i))) := by
    intro k q i c hc
    let L1 : ℝ →ₗ[ℝ] ℝ := (sys.bandwidth * sys.tdmaSlotDuration)⁻¹ • LinearMap.id
    let L2 : AllocVec sys →ₗ[ℝ] ℝ :=
      { toFun := fun v => v.2.1 k i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hcomp : ConvexOn ℝ Set.univ (fun v : AllocVec sys => (2 : ℝ) ^ (L1 (L2 v))) :=
      ((convexOn_rpow_left (by norm_num)).comp_linearMap L1).comp_linearMap L2
    have hh := sys.channelGain_pos k q
    have hcoeff : 0 ≤ c * (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower /
        sys.channelGain k q) :=
      mul_nonneg hc (by positivity [sys.tdmaSlotDuration_pos, sys.capacityGap_pos,
        sys.noisePower_pos])
    refine (((hcomp.add_const (-1 : ℝ)).smul hcoeff).subset (Set.subset_univ _) hs).congr
      fun v _ => ?_
    rw [SystemParams.transmitPower_def]
    have hexp : L1 (L2 v) = v.2.1 k i / (sys.bandwidth * sys.tdmaSlotDuration) := by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
        LinearMap.coe_mk, AddHom.coe_mk, L1, L2, div_eq_inv_mul]
    simp only [smul_eq_mul, Pi.add_apply, hexp]
    ring
  have hc_el : 0 ≤ sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration :=
    mul_nonneg (mul_nonneg sys.capacitance_pos.le (Nat.cast_nonneg _)) sys.tdmaSlotDuration_pos.le
  let uavLin : Fin sys.numSlots → AllocVec sys →ₗ[ℝ] ℝ := fun j =>
    { toFun := fun v => v.1 j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let usrLin : Fin sys.numUsers → Fin sys.numSlots → AllocVec sys →ₗ[ℝ] ℝ := fun k i =>
    { toFun := fun v => v.2.2 k i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let offLin : Fin sys.numUsers → Fin sys.numSlots → AllocVec sys →ₗ[ℝ] ℝ := fun k i =>
    { toFun := fun v => v.2.1 k i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 : ConvexOn ℝ D (fun v => ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
      (sys.uavOffloadEnergy (v.1 j) +
        (thetaGe sys dual j - dual.theta (lastSlot sys)) *
          ((sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) * v.1 j)) := by
    refine hsum_conv _ _ fun j _ => ?_
    have ha : ConvexOn ℝ D (fun v => sys.uavOffloadEnergy (v.1 j)) := by
      refine (hcube_conv _ (uavLin j) (fun _ hv => hv.1 j) hc_el).congr fun v _ => ?_
      rw [SystemParams.uavOffloadEnergy_def]
      rfl
    exact ha.add (hlin_conv ((thetaGe sys dual j - dual.theta (lastSlot sys)) *
      ((sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) (uavLin j))
  have h2 : ConvexOn ℝ D (fun v => dual.vartheta * v.1 ⟨0, sys.numSlots_pos⟩) :=
    hlin_conv dual.vartheta (uavLin ⟨0, sys.numSlots_pos⟩)
  have h3 : ConvexOn ℝ D (fun v => ∑ k : Fin sys.numUsers, ∑ i : Fin sys.numSlots,
      (nuTail sys dual k i * sys.userLocalEnergy (v.2.2 k i) -
        (dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit) *
          v.2.2 k i)) := by
    refine hsum_conv _ _ fun k _ => hsum_conv _ _ fun i _ => ?_
    have hcoeff : 0 ≤ nuTail sys dual k i *
        (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) :=
      mul_nonneg (Finset.sum_nonneg fun j _ => hnu k j) hc_el
    have ha : ConvexOn ℝ D (fun v => nuTail sys dual k i * sys.userLocalEnergy (v.2.2 k i)) := by
      refine (hcube_conv _ (usrLin k i) (fun _ hv => hv.2 k i) hcoeff).congr fun v _ => ?_
      rw [SystemParams.userLocalEnergy_def]
      simp only [usrLin, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    refine (ha.add (hlin_conv
      (-(dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit))
      (usrLin k i))).congr fun v _ => ?_
    simp only [Pi.add_apply, usrLin, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have h4 : ConvexOn ℝ D (fun v => ∑ k : Fin sys.numUsers,
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
        (nuTail sys dual k i * (sys.tdmaSlotDuration *
          sys.transmitPower k (q_u i.castSucc) (v.2.1 k i)) -
          (thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys)) * v.2.1 k i)) := by
    refine hsum_conv _ _ fun k _ => hsum_conv _ _ fun i _ => ?_
    have hnu_nn : 0 ≤ nuTail sys dual k i := Finset.sum_nonneg fun j _ => hnu k j
    refine ((htx_conv k (q_u i.castSucc) i hnu_nn).add (hlin_conv
      (-(thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys))) (offLin k i))).congr
      fun v _ => ?_
    simp only [Pi.add_apply, offLin, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have h5 : ConvexOn ℝ D (fun v => ∑ k : Fin sys.numUsers,
      (nuTail sys dual k (lastSlot sys) * (sys.tdmaSlotDuration *
        sys.transmitPower k (q_u (lastSlot sys).castSucc) (v.2.1 k (lastSlot sys))) +
        dual.rho k * v.2.1 k (lastSlot sys))) := by
    refine hsum_conv _ _ fun k _ => ?_
    have hnu_nn : 0 ≤ nuTail sys dual k (lastSlot sys) := Finset.sum_nonneg fun j _ => hnu k j
    exact (htx_conv k (q_u (lastSlot sys).castSucc) (lastSlot sys) hnu_nn).add
      (hlin_conv (dual.rho k) (offLin k (lastSlot sys)))
  refine (((((h1.add h2).add h3).add h4).add h5).add (convexOn_const
    ((∑ k : Fin sys.numUsers, dual.mu k * sys.reqBits k) -
      ∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots,
        dual.nu k n * sys.harvestedEnergy q_u k n) hs)).congr fun v _ => ?_
  rw [lagrangianP2_eq_separated]
  dsimp only [lagrangianP2Sep]
  simp only [Pi.add_apply, ofAllocVec_uavFreq, ofAllocVec_offloadBits, ofAllocVec_userFreq]

end SystemParams

end Papers.arxiv_1802_03906

end
