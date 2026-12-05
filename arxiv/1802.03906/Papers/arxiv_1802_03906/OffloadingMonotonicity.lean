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

public import Papers.arxiv_1802_03906.OffloadingTheorem1

/-!
# Remark 1 Monotonicity Properties and Non-Vacuity KKT Witness

Formalization of Remark 1 (`ICC4.tex:153-155`) and a concrete non-degenerate ($K = 2, N = 2$)
KKT witness for Theorem 1 from Fuhui Zhou, Yongpeng Wu, Haijian Sun, and Zheng Chu,
*UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design*
(`arXiv:1802.03906v1`), under standard Lean axioms.

## Main declarations

* `kktWitnessParams`, `kktWitnessTraj`, `kktWitnessDual`, `kktWitness_isOptimalP2`,
  `kktWitness_optUserFreqPrinted_ne`: concrete $K = 2, N = 2$ KKT instantiation proving joint
  non-vacuity of `theorem1_isOptimalP2` and distinguishing `optUserFreq` from
  `optUserFreqPrinted`.
* `SystemParams.optUavFreq_monotone`, `SystemParams.cumulativeOffloadBits`,
  `SystemParams.cumulativeOffloadBits_monotone`,
  `SystemParams.optOffloadBits_strictMono_channelGain`,
  `SystemParams.optOffloadBits_strictAnti_dist`: monotonicity of UAV CPU frequency, cumulative
  offloaded bits, and optimal offloading bits with channel gain and UAV-user distance (Remark 1).

## Source correspondence

* Section III.B (`ICC4.tex:153-155`): Remark 1 monotonicity properties.

## Formalization notes

`kktWitness_optUserFreqPrinted_ne` verifies on the concrete $K = 2$ witness that the literal
printed Equation (8c) (`optUserFreqPrinted`) differs from the true optimal `optUserFreq`.
-/

public section

namespace Papers.arxiv_1802_03906

open Finset
open scoped BigOperators

/-! ### 1. Non-Vacuity KKT Witness (K = 2, N = 2) and Formula Comparison -/

/-- Explicit non-degenerate ($K = 2, N = 2$) system parameters verifying joint satisfiability of
all hypotheses of `theorem1_isOptimalP2`. -/
noncomputable def kktWitnessParams : SystemParams where
  numUsers := 2
  numSlots := 2
  altitude := 1
  horizon := 4
  refGain := 2
  harvestEff := 1
  uavPower := (3 / 10 : ℝ) * (32 / 3 + 1 / Real.log 2)
  bandwidth := 1
  noisePower := 1 / Real.log 2
  capacityGap := 1
  capacitance := 1 / 3
  uavMass := 1
  cyclesPerBit := 1
  maxSpeed := 1
  userPos := ![point2D 0 0, point2D 2 0]
  initPos := point2D 1 0
  finalPos := point2D 1 1
  reqBits := ![9, 9]
  numUsers_pos := by decide
  two_le_numSlots := by decide
  altitude_pos := by norm_num
  horizon_pos := by norm_num
  refGain_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le_one := by norm_num
  uavPower_pos := by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  bandwidth_pos := by norm_num
  noisePower_pos := by have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  capacityGap_pos := by norm_num
  capacitance_pos := by norm_num
  uavMass_pos := by norm_num
  cyclesPerBit_pos := by norm_num
  maxSpeed_pos := by norm_num
  reqBits_nonneg := by intro k; fin_cases k <;> norm_num

/-- Trajectory for the $K = 2, N = 2$ KKT witness: slot $1$ at $[1, 0]$ and slot $2$ at
$[1, 1]$. -/
noncomputable def kktWitnessTraj : kktWitnessParams.Trajectory :=
  ![point2D 1 0, point2D 1 1, point2D 1 1]

/-- Dual multipliers for the $K = 2, N = 2$ KKT witness. -/
noncomputable def kktWitnessDual : DualVarsP2 kktWitnessParams where
  mu := fun _ => 2
  nu := fun _ n => if n.val = 0 then 0 else 1 / 2
  theta := fun n => if n.val = 0 then 0 else 1
  rho := fun _ => 0
  vartheta := 0

private def kktS0 : Fin kktWitnessParams.numSlots := ⟨0, kktWitnessParams.numSlots_pos⟩
private def kktS1 : Fin kktWitnessParams.numSlots := ⟨1, kktWitnessParams.two_le_numSlots⟩

private lemma kktW_slot_cases (n : Fin kktWitnessParams.numSlots) : n = kktS0 ∨ n = kktS1 := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp n.isLt with h0 | h1
  · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
  · right; exact Fin.ext h1

private lemma kktW_sum_slots (f : Fin kktWitnessParams.numSlots → ℝ) :
    (∑ n, f n) = f kktS0 + f kktS1 := by
  have hu : (univ : Finset (Fin kktWitnessParams.numSlots)) = {kktS0, kktS1} := by
    ext n; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact kktW_slot_cases n
  rw [hu, Finset.sum_pair (by decide)]

private lemma kktW_lam : kktWitnessParams.tdmaSlotDuration = 1 := by
  rw [SystemParams.tdmaSlotDuration_def]; norm_num [kktWitnessParams]

private lemma kktW_filter_lt1 :
    univ.filter (fun n : Fin kktWitnessParams.numSlots => n.val < kktWitnessParams.numSlots - 1) =
      {kktS0} := by
  ext n; rcases kktW_slot_cases n with rfl | rfl <;> decide

private lemma kktW_filter_gt0 :
    univ.filter (fun j : Fin kktWitnessParams.numSlots => 0 < j.val) = {kktS1} := by
  ext j; rcases kktW_slot_cases j with rfl | rfl <;>
    simp [Finset.mem_filter, Finset.mem_singleton, kktS0, kktS1]

private lemma kktW_channelGain (k : Fin kktWitnessParams.numUsers)
    (n : Fin kktWitnessParams.numSlots) :
    kktWitnessParams.channelGain k (kktWitnessTraj n.castSucc) =
      if n.val = 0 then 1 else 2 / 3 := by
  rw [SystemParams.channelGain_def]
  rcases kktW_slot_cases n with rfl | rfl <;> fin_cases k <;>
    simp [kktWitnessParams, kktWitnessTraj, kktS0, kktS1, point2D_norm_sq_sub] <;> norm_num

private lemma kktW_nu_sum (k : Fin kktWitnessParams.numUsers)
    (n : Fin kktWitnessParams.numSlots) :
    (∑ j ∈ univ.filter (fun j : Fin kktWitnessParams.numSlots => n.val ≤ j.val),
      kktWitnessDual.nu k j) = 1 / 2 := by
  rw [Finset.sum_filter, kktW_sum_slots]
  rcases kktW_slot_cases n with rfl | rfl <;> simp [kktWitnessDual, kktS0, kktS1]

private lemma kktW_optUavFreq (n : Fin kktWitnessParams.numSlots) :
    kktWitnessParams.optUavFreq kktWitnessDual n = if n.val = 0 then 0 else 1 := by
  rw [SystemParams.optUavFreq_def]
  rcases kktW_slot_cases n with rfl | rfl <;>
    simp [kktWitnessParams, kktWitnessDual, kktS0, kktS1]

private lemma kktW_optOffloadBits (k : Fin kktWitnessParams.numUsers)
    (n : Fin kktWitnessParams.numSlots) :
    kktWitnessParams.optOffloadBits kktWitnessTraj kktWitnessDual k n =
      if n.val = 0 then 1 else 0 := by
  rw [SystemParams.optOffloadBits_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rcases kktW_slot_cases n with rfl | rfl
  · have hlt : kktS0.val < kktWitnessParams.numSlots - 1 := by decide
    have hsum_th : (∑ j ∈ univ.filter (fun j : Fin kktWitnessParams.numSlots =>
        kktS0.val < j.val ∧ j.val < kktWitnessParams.numSlots - 1),
        kktWitnessDual.theta j) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hmj := (Finset.mem_filter.mp hj).2
        rcases kktW_slot_cases j with rfl | rfl <;> simp [kktWitnessParams, kktS0, kktS1] at hmj
    have hch0 := kktW_channelGain k kktS0
    have hnu0 := kktW_nu_sum k kktS0
    have hth1 : kktWitnessDual.theta ⟨kktWitnessParams.numSlots - 1,
        Nat.sub_lt kktWitnessParams.numSlots_pos (by decide)⟩ = 1 := by
      simp [kktWitnessParams, kktWitnessDual]
    have hB : kktWitnessParams.bandwidth = 1 := rfl
    have hG : kktWitnessParams.capacityGap = 1 := rfl
    have hsig : kktWitnessParams.noisePower = 1 / Real.log 2 := rfl
    have hmu : kktWitnessDual.mu k = 2 := rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    have hch1 : kktWitnessParams.channelGain k (kktWitnessTraj kktS0.castSucc) = 1 := by
      simpa [kktS0] using hch0
    rw [hB, kktW_lam, hch1, hsum_th, hmu, hth1, hnu0, hG, hsig]
    have harg : 1 * 1 * (0 + 2 - 1) / (1 / 2 * 1 * (1 / Real.log 2) * Real.log 2) = 2 := by
      field_simp [hlog2]; norm_num
    rw [harg, one_mul, one_mul, div_self hlog2]; simp [kktS0]
  · have hnlt : ¬ kktS1.val < kktWitnessParams.numSlots - 1 := by decide
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnlt)]; simp [kktS1]

private lemma kktW_optUserFreq (k : Fin kktWitnessParams.numUsers)
    (n : Fin kktWitnessParams.numSlots) :
    kktWitnessParams.optUserFreq kktWitnessDual k n = 2 := by
  rw [SystemParams.optUserFreq_def, kktW_nu_sum k n]
  simp only [kktWitnessParams, kktWitnessDual]
  rw [show (2 : ℝ) / (3 * (1 / 3) * 1 * (1 / 2)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma kktW_c2 (k : Fin kktWitnessParams.numUsers) :
    kktWitnessParams.c2Lhs kktWitnessTraj
        (kktWitnessParams.optAllocation kktWitnessTraj kktWitnessDual) k kktS0 ≤
      kktWitnessParams.harvestedEnergy kktWitnessTraj k kktS0 ∧
    kktWitnessParams.c2Lhs kktWitnessTraj
        (kktWitnessParams.optAllocation kktWitnessTraj kktWitnessDual) k kktS1 =
      kktWitnessParams.harvestedEnergy kktWitnessTraj k kktS1 := by
  have hel : kktWitnessParams.userLocalEnergy 2 = 16 / 3 := by
    rw [SystemParams.userLocalEnergy_def, kktW_lam]; norm_num [kktWitnessParams]
  have htx0 : kktWitnessParams.tdmaSlotDuration * kktWitnessParams.transmitPower k
      (kktWitnessTraj kktS0.castSucc) 1 = 1 / Real.log 2 := by
    rw [SystemParams.transmitPower_def, kktW_lam, kktW_channelGain k kktS0]
    simp [kktWitnessParams, kktS0]; norm_num
  have htx1 : kktWitnessParams.tdmaSlotDuration * kktWitnessParams.transmitPower k
      (kktWitnessTraj kktS1.castSucc) 0 = 0 := by rw [SystemParams.transmitPower_zero, mul_zero]
  have hs0 : kktWitnessParams.slotHarvestedEnergy k (kktWitnessTraj kktS0.castSucc) =
      (3 / 5 : ℝ) * (32 / 3 + 1 / Real.log 2) := by
    rw [SystemParams.slotHarvestedEnergy_def, kktW_channelGain k kktS0]
    simp [kktWitnessParams, kktS0]; ring
  have hs1 : kktWitnessParams.slotHarvestedEnergy k (kktWitnessTraj kktS1.castSucc) =
      (2 / 5 : ℝ) * (32 / 3 + 1 / Real.log 2) := by
    rw [SystemParams.slotHarvestedEnergy_def, kktW_channelGain k kktS1]
    simp [kktWitnessParams, kktS1]; ring
  have hfilt0 : univ.filter (fun i : Fin kktWitnessParams.numSlots => i.val ≤ kktS0.val) =
      {kktS0} := by
    ext i; rcases kktW_slot_cases i with rfl | rfl <;>
      simp [Finset.mem_filter, Finset.mem_singleton, kktS0, kktS1]
  have hfilt1 : univ.filter (fun i : Fin kktWitnessParams.numSlots => i.val ≤ kktS1.val) =
      univ := by
    ext i; rcases kktW_slot_cases i with rfl | rfl <;> decide
  rw [SystemParams.c2Lhs_def, SystemParams.harvestedEnergy_def,
    SystemParams.c2Lhs_def, SystemParams.harvestedEnergy_def]
  simp only [SystemParams.optAllocation_userFreq, SystemParams.optAllocation_offloadBits,
    kktW_optUserFreq, kktW_optOffloadBits]
  constructor
  · rw [hfilt0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    simp only [hel, htx0, hs0, show kktS0.val = 0 from rfl, ↓reduceIte]
    have hlog_half : (1 : ℝ) / 2 < Real.log 2 := by
      have h := Real.add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)
      rw [Real.exp_neg] at h
      have he := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_lt_mul_of_pos_right h he
      rw [inv_mul_cancel₀ he.ne'] at hm
      simpa [Real.log_exp] using Real.log_lt_log he (by linarith : Real.exp (1 / 2 : ℝ) < 2)
    have hlog_pos : 0 < Real.log 2 := by linarith
    rw [← sub_nonneg, show (3 / 5 : ℝ) * (32 / 3 + 1 / Real.log 2) - (16 / 3 + 1 / Real.log 2) =
      (16 * Real.log 2 - 6) / (15 * Real.log 2) by field_simp [hlog_pos.ne']; ring]
    exact div_nonneg (by linarith) (by positivity)
  · rw [hfilt1, kktW_sum_slots, kktW_sum_slots, kktW_sum_slots]
    simp only [show kktS0.val = 0 from rfl, show kktS1.val = 1 from rfl, ↓reduceIte,
      Nat.one_ne_zero, hel, htx0, htx1, hs0, hs1]; ring

/-- Non-vacuity theorem: the concrete $K = 2, N = 2$ KKT witness satisfies every hypothesis of
`theorem1_isOptimalP2` and attains global optimality for Problem $\mathrm{P}_2$. -/
theorem kktWitness_isOptimalP2 :
    kktWitnessParams.IsOptimalP2 kktWitnessTraj
      (kktWitnessParams.optAllocation kktWitnessTraj kktWitnessDual) := by
  have hfeas : kktWitnessParams.IsFeasibleP2 kktWitnessTraj
      (kktWitnessParams.optAllocation kktWitnessTraj kktWitnessDual) := by
    rw [SystemParams.isFeasibleP2_iff, SystemParams.constraintC1_def,
      SystemParams.constraintC2_iff_c2Lhs, SystemParams.constraintC3_def,
      SystemParams.constraintC4_def, SystemParams.constraintC5_def,
      SystemParams.constraintC8_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      simp only [SystemParams.optAllocation_userFreq, SystemParams.optAllocation_offloadBits,
        kktW_optUserFreq, kktW_optOffloadBits, kktW_lam]
      rw [kktW_filter_lt1, Finset.sum_singleton, kktW_sum_slots]
      fin_cases k <;> simp [kktWitnessParams, kktS0] <;> norm_num
    · intro k n; rcases kktW_slot_cases n with rfl | rfl
      · exact (kktW_c2 k).1
      · exact le_of_eq (kktW_c2 k).2
    · intro n hn
      have hn0 : n.val = 0 := by rcases kktW_slot_cases n with rfl | rfl <;>
        simp [kktWitnessParams, kktS0, kktS1] at hn ⊢
      have he : univ.filter (fun j : Fin kktWitnessParams.numSlots =>
          0 < j.val ∧ j.val ≤ n.val) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ => by omega
      rw [he, Finset.sum_empty]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => by
        simp [SystemParams.optAllocation_offloadBits, kktW_optOffloadBits]; split_ifs <;> norm_num
    · have hcardK : (univ : Finset (Fin kktWitnessParams.numUsers)).card = 2 := by
        rw [Finset.card_univ, Fintype.card_fin]; rfl
      simp only [SystemParams.optAllocation_uavFreq, SystemParams.optAllocation_offloadBits,
        kktW_optUavFreq, kktW_optOffloadBits, kktW_lam, kktW_filter_gt0, kktW_filter_lt1,
        Finset.sum_singleton, Finset.sum_const, hcardK, nsmul_eq_mul]
      simp [kktWitnessParams, kktS0, kktS1]
    · refine ⟨fun k => ?_, ?_⟩
      · simp only [SystemParams.optAllocation_offloadBits, kktW_optOffloadBits]
        simp [kktWitnessParams]
      · simp [SystemParams.optAllocation_uavFreq, kktW_optUavFreq]
    · refine ⟨fun n => ?_, fun k n => ?_⟩
      · simp [SystemParams.optAllocation_uavFreq, kktW_optUavFreq]; split_ifs <;> norm_num
      · simp [SystemParams.optAllocation_userFreq, kktW_optUserFreq]
  have hcs2 : ∀ k n, kktWitnessDual.nu k n * (kktWitnessParams.c2Lhs kktWitnessTraj
      (kktWitnessParams.optAllocation kktWitnessTraj kktWitnessDual) k n -
      kktWitnessParams.harvestedEnergy kktWitnessTraj k n) = 0 := fun k n => by
    rcases kktW_slot_cases n with rfl | rfl
    · simp [kktWitnessDual, kktS0]
    · exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (kktW_c2 k).2)
  refine kktWitnessParams.theorem1_isOptimalP2 kktWitnessTraj kktWitnessDual
    (fun _ => by norm_num [kktWitnessDual])
    (fun k n => by rcases kktW_slot_cases n with rfl | rfl <;>
      simp [kktWitnessDual, kktS0, kktS1])
    (fun k n => by rw [kktW_nu_sum k n]; norm_num)
    (fun j hj => by
      have hj0 : j.val = 0 := by rcases kktW_slot_cases j with rfl | rfl <;>
        simp [kktWitnessParams, kktS0, kktS1] at hj ⊢
      simp [kktWitnessDual, hj0])
    (by simp [kktWitnessParams, kktWitnessDual])
    (fun n hn0 hnN => by have hN : kktWitnessParams.numSlots = 2 := rfl; omega)
    (fun k n hn => by
      have hn0 : n.val = 0 := by rcases kktW_slot_cases n with rfl | rfl <;>
        simp [kktWitnessParams, kktS0, kktS1] at hn ⊢
      have hzero : (∑ j ∈ univ.filter (fun j : Fin kktWitnessParams.numSlots =>
          n.val < j.val ∧ j.val < kktWitnessParams.numSlots - 1), kktWitnessDual.theta j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hmj := (Finset.mem_filter.mp hj).2
          rcases kktW_slot_cases j with rfl | rfl <;>
            simp [kktWitnessParams, kktS0, kktS1, hn0] at hmj
      rw [hzero]; simp [kktWitnessParams, kktWitnessDual])
    hfeas hcs2
    (fun n hn => by
      have hn0 : n.val = 0 := by rcases kktW_slot_cases n with rfl | rfl <;>
        simp [kktWitnessParams, kktS0, kktS1] at hn ⊢
      simp [kktWitnessDual, hn0])

/-- Formula comparison witness: on `kktWitnessParams` ($K = 2$), the literal printed formula
`optUserFreqPrinted` differs from the true optimal `optUserFreq`. -/
theorem kktWitness_optUserFreqPrinted_ne :
    kktWitnessParams.optUserFreqPrinted kktWitnessDual
        ⟨0, kktWitnessParams.numUsers_pos⟩ ⟨0, kktWitnessParams.numSlots_pos⟩ ≠
      kktWitnessParams.optUserFreq kktWitnessDual
        ⟨0, kktWitnessParams.numUsers_pos⟩ ⟨0, kktWitnessParams.numSlots_pos⟩ := by
  change kktWitnessParams.optUserFreqPrinted kktWitnessDual
      ⟨0, kktWitnessParams.numUsers_pos⟩ kktS0 ≠
    kktWitnessParams.optUserFreq kktWitnessDual ⟨0, kktWitnessParams.numUsers_pos⟩ kktS0
  rw [SystemParams.optUserFreqPrinted_def, kktW_optUserFreq, kktW_nu_sum]
  simp only [kktWitnessParams, kktWitnessDual]
  intro h; have hsq := congrArg (· ^ 2) h; norm_num at hsq

/-! ### 2. Remark 1: Monotonicity Properties -/

namespace SystemParams

variable (sys : SystemParams)

/-- Remark 1 (`ICC4.tex:153-155`): `optUavFreq` is monotone nondecreasing in the time slot when
$\theta_j \ge 0$ for $0 < j < N - 1$, $\sum_{j=1}^{N-2} \theta_j \le \theta_{N-1}$, and
$0 \le \theta_{N-1}$. -/
theorem optUavFreq_monotone (dual : DualVarsP2 sys)
    (htheta : ∀ j : Fin sys.numSlots, 0 < j.val → j.val < sys.numSlots - 1 → 0 ≤ dual.theta j)
    (htheta_sum : (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
        0 < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) ≤
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    (htheta_last : 0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) :
    Monotone (sys.optUavFreq dual) := by
  intro m n hmn; rw [optUavFreq_def, optUavFreq_def]
  have hsum_bound : ∀ k : Fin sys.numSlots, 0 < k.val →
      (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => k.val ≤ j.val ∧ j.val < sys.numSlots - 1),
        dual.theta j) ≤
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ := fun k hk =>
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hk (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2⟩)
      fun j hj _ => htheta j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2).trans
      htheta_sum
  have hden : 0 < 3 * sys.capacitance * sys.cyclesPerBit := by
    positivity [sys.capacitance_pos, sys.cyclesPerBit_pos]
  by_cases hm0 : m.val = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hm0 h)]
    split_ifs <;> first | exact le_rfl | exact Real.sqrt_nonneg _
  · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
    have hn_pos : 0 < n.val := lt_of_lt_of_le hm_pos hmn
    have _ := hsum_bound m hm_pos; have _ := htheta_last
    rw [ite_eq_right_iff.mpr (fun h => absurd h hm0),
      ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt hn_pos))]
    by_cases hmN : m.val < sys.numSlots - 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hmN h)]
      by_cases hnN : n.val < sys.numSlots - 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hnN h)]
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sub_le_sub_left ?_ _) hden.le)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ => ?_
        · intro j hj; have hmj := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmn.trans hmj.1, hmj.2⟩
        · have hmj := (Finset.mem_filter.mp hj).2
          exact htheta j (lt_of_lt_of_le hm_pos hmj.1) hmj.2
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hnN)]
        refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hden.le)
        have hsum_nn : 0 ≤ ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
            m.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j :=
          Finset.sum_nonneg fun j hj => by
            have hmj := (Finset.mem_filter.mp hj).2
            exact htheta j (lt_of_lt_of_le hm_pos hmj.1) hmj.2
        linarith
    · have hnN : ¬ n.val < sys.numSlots - 1 := fun h => hmN (lt_of_le_of_lt hmn h)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hmN),
        ite_eq_right_iff.mpr (fun h => absurd h hnN)]

/-- Total cumulative offloaded bits across all users up to slot `n`. -/
def cumulativeOffloadBits (alloc : sys.Allocation) (n : Fin sys.numSlots) : ℝ :=
  ∑ k : Fin sys.numUsers,
    ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val), alloc.offloadBits k i

theorem cumulativeOffloadBits_def (alloc : sys.Allocation) (n : Fin sys.numSlots) :
    sys.cumulativeOffloadBits alloc n = ∑ k : Fin sys.numUsers,
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val), alloc.offloadBits k i := by
  rw [cumulativeOffloadBits]

/-- Remark 1 (`ICC4.tex:154`): cumulative offloaded bits increase monotonically with time slot
whenever per-slot offloaded bits are nonnegative. -/
theorem cumulativeOffloadBits_monotone {alloc : sys.Allocation}
    (hoff : ∀ k n, 0 ≤ alloc.offloadBits k n) :
    Monotone (sys.cumulativeOffloadBits alloc) := by
  intro m n hmn; rw [cumulativeOffloadBits_def, cumulativeOffloadBits_def]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hmn⟩)
    fun i _ _ => hoff k i

/-- Remark 1 (`ICC4.tex:154`): for fixed multipliers with positive numerator and denominator and
$n < N - 1$, `optOffloadBits` strictly increases with the channel power gain $h_k[n]$. -/
theorem optOffloadBits_strictMono_channelGain (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) (hn : n.val < sys.numSlots - 1)
    (hnu_pos : 0 < ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)
    (hoff_pos : 0 < (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
        n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    {q₁ q₂ : sys.Trajectory}
    (hgain : sys.channelGain k (q₁ n.castSucc) < sys.channelGain k (q₂ n.castSucc)) :
    sys.optOffloadBits q₁ dual k n < sys.optOffloadBits q₂ dual k n := by
  simp only [optOffloadBits_def, hn, ↓reduceIte]
  have hBlam := mul_pos sys.bandwidth_pos sys.tdmaSlotDuration_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
      sys.capacityGap * sys.noisePower * Real.log 2 := by
    positivity [sys.capacityGap_pos, sys.noisePower_pos]
  have hch1 : 0 < sys.channelGain k (q₁ n.castSucc) := sys.channelGain_pos k _
  have harg1 : 0 < sys.bandwidth * sys.channelGain k (q₁ n.castSucc) *
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
        sys.capacityGap * sys.noisePower * Real.log 2) := by positivity [sys.bandwidth_pos]
  refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.log_lt_log harg1 ?_) hlog2) hBlam
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hgain sys.bandwidth_pos) hoff_pos) hden

/-- Remark 1 (`ICC4.tex:154`): for fixed multipliers with positive numerator and denominator and
$n < N - 1$, `optOffloadBits` strictly decreases with $\|\mathbf{q}_u[n] - \mathbf{q}_k\|$. -/
theorem optOffloadBits_strictAnti_dist (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) (hn : n.val < sys.numSlots - 1)
    (hnu_pos : 0 < ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)
    (hoff_pos : 0 < (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
        n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    {q₁ q₂ : sys.Trajectory}
    (hdist : ‖q₁ n.castSucc - sys.userPos k‖ < ‖q₂ n.castSucc - sys.userPos k‖) :
    sys.optOffloadBits q₂ dual k n < sys.optOffloadBits q₁ dual k n := by
  have hgain : sys.channelGain k (q₂ n.castSucc) < sys.channelGain k (q₁ n.castSucc) := by
    rw [channelGain_def, channelGain_def]
    have hsq : ‖q₁ n.castSucc - sys.userPos k‖ ^ 2 < ‖q₂ n.castSucc - sys.userPos k‖ ^ 2 :=
      pow_lt_pow_left₀ hdist (norm_nonneg _) (by decide)
    exact div_lt_div_of_pos_left sys.refGain_pos
      (sys.altitude_sq_add_dist_sq_pos k _) (by linarith)
  exact sys.optOffloadBits_strictMono_channelGain dual k n hn hnu_pos hoff_pos hgain

end SystemParams

end Papers.arxiv_1802_03906

end
