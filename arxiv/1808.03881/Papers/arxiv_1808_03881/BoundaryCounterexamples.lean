module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soubhik Deb, Prasanna Chaporkar, Abhay
   Karandikar, "Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks",
   arXiv:1808.03881 (v1), https://arxiv.org/abs/1808.03881. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1808_03881.OnlineIID

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stability-Region Boundary Counterexamples for Lemmas 1 and 2

Formalizes the boundary arrival-rate counterexample `\lambda \in \Lambda_{IID} \setminus
\Lambda_{IID}^\circ` demonstrating the sharpness of the strict-interior assumption in Lemma 1
and Lemma 2 of `arXiv:1808.03881v1`, under
standard Lean axioms.

## Main declarations

* `ceBoundaryDNet`, `ceBoundaryArr`, `isBoundedArrivalPMF_ceBoundaryArr`,
  `arrivalMean_ceBoundaryArr`: single-MS cellular network with symmetric `{0, 2}` arrivals of mean
  rate `1`.
* `ceBoundary_mem_lambdaIID`, `ceBoundary_not_isInteriorStabilizable`: `arrivalMean ceBoundaryArr`
  belongs to `lambdaIID` yet lies outside `lambdaIID^\circ` (`¬ IsInteriorStabilizable`).
* `ceBoundary_not_isQueueChainStable_oneStep`, `ceBoundary_not_isQueueChainStable_tStep`:
  `\Delta_{IID}^o` and `\Delta_{IID}^T` (`0 < T`) fail `IsQueueChainStable` at the boundary point
  `λ = 1`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-- Single-MS discrete network (`N = 1`, `S_card = 1`, `M = 2`) with cellular rate `1`,
zero transmit power, and `aMaxNat = 2`, used to exhibit instability on the stability-region
boundary `\Lambda_{IID} \setminus \Lambda_{IID}^\circ`. -/
def ceBoundaryDNet : DiscreteD2DNetwork 1 1 2 where
  zeroIdx := 0
  powerBSNat _ _ := 0
  powerD2DNat _ _ _ := 0
  rateBSNat _ k _ := if k = 1 then 1 else 0
  rateD2DNat _ _ _ _ := 0
  avgPowerLimitNat _ := 0
  aMaxNat := 2
  muMaxNat := 1
  pMaxNat := 0
  powerBSNat_zeroIdx _ := rfl
  powerD2DNat_zeroIdx _ _ := rfl
  rateBSNat_zeroIdx _ _ := by simp
  rateD2DNat_zeroIdx _ _ _ := rfl
  powerD2DNat_diag _ _ := rfl
  rateD2DNat_diag _ _ _ := rfl
  single_receiver_rateNat _ k _ := by fin_cases k <;> decide
  totalPowerNat_le_pMaxNat _ _ := by simp

/-- Symmetric Bernoulli arrivals taking values `0` and `2` with probability `1 / 2` each
(`mean = 1`). -/
noncomputable def ceBoundaryArr : Fin 1 → PMF ℕ :=
  fun _ ↦ PMF.ofFinset (fun n : ℕ ↦ if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0) {0, 2}
    (by
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 2)]
      simp [one_div, ENNReal.inv_two_add_inv_two])
    (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      simp [hn])

@[simp]
lemma ceBoundaryArr_apply (i : Fin 1) (n : ℕ) :
    ceBoundaryArr i n = if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0 := by
  rw [ceBoundaryArr, PMF.ofFinset_apply]

lemma isBoundedArrivalPMF_ceBoundaryArr : ceBoundaryDNet.IsBoundedArrivalPMF ceBoundaryArr := by
  rw [DiscreteD2DNetwork.isBoundedArrivalPMF_iff]
  intro i a ha
  have ha' : 2 < a := ha
  rw [ceBoundaryArr_apply]
  have h0 : a ≠ 0 := by omega
  have h2 : a ≠ 2 := by omega
  simp [h0, h2]

lemma arrivalMean_ceBoundaryArr (i : Fin 1) : ceBoundaryDNet.arrivalMean ceBoundaryArr i = 1 := by
  rw [DiscreteD2DNetwork.arrivalMean_apply,
    show ceBoundaryDNet.aMaxNat = 2 from rfl,
    show Finset.Iic (2 : ℕ) = {0, 1, 2} by decide]
  simp [Finset.sum_insert, Finset.sum_singleton]

/-- Mean arrival rate `![1]` belongs to `lambdaIID` for `ceBoundaryDNet`. -/
theorem ceBoundary_mem_lambdaIID :
    ceBoundaryDNet.arrivalMean ceBoundaryArr ∈
      ceBoundaryDNet.toD2DNetwork.lambdaIID (fun s ↦ (PMF.pure (0 : Fin 1) s).toReal) := by
  rw [D2DNetwork.mem_lambdaIID_iff]
  let rp : StationaryRandomizedPolicy 1 1 2 :=
    { w := fun _ k ↦ if k = 1 then 1 else 0
      q := fun _ _ _ ↦ 1
      w_nonneg := fun _ k ↦ by split_ifs <;> norm_num
      sum_w_le_one := fun _ ↦ by simp
      q_nonneg := fun _ _ _ ↦ zero_le_one
      q_le_one := fun _ _ _ ↦ le_rfl }
  refine ⟨fun i ↦ ceBoundaryDNet.arrivalMean_nonneg _ i, rp, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    rw [arrivalMean_ceBoundaryArr]
    simp [ceBoundaryDNet, rp, D2DNetwork.stationaryOwnService_apply]
  · fin_cases i
    simp [ceBoundaryDNet, rp, D2DNetwork.stationaryRelayArrival_apply,
      D2DNetwork.stationaryRelayService_apply]
  · fin_cases i
    simp [ceBoundaryDNet, rp, D2DNetwork.stationaryPower_apply]

/-- Yet `![1]` fails strict interior stabilizability `IsInteriorStabilizable` on
`ceBoundaryDNet`. -/
theorem ceBoundary_not_isInteriorStabilizable :
    ¬ ceBoundaryDNet.toD2DNetwork.IsInteriorStabilizable
      (fun s ↦ (PMF.pure (0 : Fin 1) s).toReal) (ceBoundaryDNet.arrivalMean ceBoundaryArr) := by
  rw [D2DNetwork.isInteriorStabilizable_iff]
  rintro ⟨-, δ, rp, hδ, hown, -, -⟩
  have h0 := hown 0
  rw [arrivalMean_ceBoundaryArr 0, D2DNetwork.stationaryOwnService_apply] at h0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
    Finset.erase_singleton, Finset.sum_empty, add_zero, PMF.pure_apply, ↓reduceIte,
    ENNReal.toReal_one, one_mul, DiscreteD2DNetwork.toD2DNetwork_rateBS, Fin.isValue] at h0
  have hr0 : ceBoundaryDNet.rateBSNat 0 0 0 = 0 := rfl
  have hr1 : ceBoundaryDNet.rateBSNat 0 1 0 = 1 := rfl
  rw [hr0, hr1] at h0
  have hw1 : rp.w 0 1 ≤ 1 := by
    have hwsum := rp.sum_w_le_one 0
    rw [Fin.sum_univ_two] at hwsum
    linarith [rp.w_nonneg 0 0]
  have hq1 := rp.q_le_one 0 0 1
  have hserv : rp.w 0 1 * rp.q 0 0 1 ≤ 1 := by
    nlinarith [rp.w_nonneg 0 1, rp.q_nonneg 0 0 1]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_one, one_mul] at h0
  linarith

private lemma ceBoundary_optScheduleIdx_of_own_lt_relay {d : DiscreteQueueBacklog 1}
    (hlt : d.1 0 < d.2.1 0) :
    ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0 = 1 := by
  have hopt := ceBoundaryDNet.toD2DNetwork.backpressureWeight_le_optScheduleIdx d.toQueueBacklog 0 1
  by_contra hne
  have h0 : ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0 = 0 := by omega
  rw [h0] at hopt
  simp only [D2DNetwork.backpressureWeight_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.erase_singleton, Finset.sum_empty, Finset.sum_singleton, zero_add,
    DiscreteD2DNetwork.toD2DNetwork_rateBS, DiscreteD2DNetwork.toD2DNetwork_powerBS,
    DiscreteD2DNetwork.toD2DNetwork_powerD2D, D2DNetwork.totalPower_apply] at hopt
  have hr0 : ceBoundaryDNet.rateBSNat 0 0 0 = 0 := rfl
  have hr1 : ceBoundaryDNet.rateBSNat 0 1 0 = 1 := rfl
  have hp0 : ceBoundaryDNet.powerBSNat 0 0 = 0 := rfl
  have hp1 : ceBoundaryDNet.powerBSNat 1 0 = 0 := rfl
  have hpd : ∀ k, ceBoundaryDNet.powerD2DNat k 0 0 = 0 := fun _ ↦ rfl
  simp only [hr0, hr1, hp0, hp1, hpd, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at hopt
  have hmax2 : max (d.1 0 : ℝ) (d.2.1 0 : ℝ) = (d.2.1 0 : ℝ) :=
    max_eq_right (by exact_mod_cast hlt.le)
  simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_relayQ,
    hmax2] at hopt
  have : (0 : ℝ) < (d.2.1 0 : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlt)
  linarith

private lemma ceBoundary_optScheduleIdx_of_own_gt {d : DiscreteQueueBacklog 1}
    (hpos : 0 < d.1 0) (hrel : d.2.1 0 ≤ d.1 0) :
    ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0 = 1 := by
  have hopt := ceBoundaryDNet.toD2DNetwork.backpressureWeight_le_optScheduleIdx d.toQueueBacklog 0 1
  by_contra hne
  have h0 : ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0 = 0 := by omega
  rw [h0] at hopt
  simp only [D2DNetwork.backpressureWeight_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.erase_singleton, Finset.sum_empty, Finset.sum_singleton, zero_add,
    DiscreteD2DNetwork.toD2DNetwork_rateBS, DiscreteD2DNetwork.toD2DNetwork_powerBS,
    DiscreteD2DNetwork.toD2DNetwork_powerD2D, D2DNetwork.totalPower_apply] at hopt
  have hr0 : ceBoundaryDNet.rateBSNat 0 0 0 = 0 := rfl
  have hr1 : ceBoundaryDNet.rateBSNat 0 1 0 = 1 := rfl
  have hp0 : ceBoundaryDNet.powerBSNat 0 0 = 0 := rfl
  have hp1 : ceBoundaryDNet.powerBSNat 1 0 = 0 := rfl
  have hpd : ∀ k, ceBoundaryDNet.powerD2DNat k 0 0 = 0 := fun _ ↦ rfl
  simp only [hr0, hr1, hp0, hp1, hpd, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one] at hopt
  have hmax2 : max (d.1 0 : ℝ) (d.2.1 0 : ℝ) = (d.1 0 : ℝ) :=
    max_eq_left (by exact_mod_cast hrel)
  simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_relayQ,
    hmax2] at hopt
  have : (0 : ℝ) < (d.1 0 : ℝ) := Nat.cast_pos.mpr hpos
  linarith

private lemma ceBoundary_stepSplit_relay_le (d : DiscreteQueueBacklog 1) (k : Fin 2)
    (sel : Fin 1 → Bool) (a : Fin 1 → ℕ) :
    (ceBoundaryDNet.stepSplit d 0 k sel a).2.1 0 ≤ d.2.1 0 := by
  simp only [DiscreteD2DNetwork.stepSplit_relay, ceBoundaryDNet, Finset.sum_const_zero, add_zero]
  omega

private lemma ceBoundary_stepSplit_own_ge (d : DiscreteQueueBacklog 1) (k : Fin 2)
    (sel : Fin 1 → Bool) (a : Fin 1 → ℕ) :
    ((d.1 0 : ℝ) - 1 + (a 0 : ℝ)) ≤ ((ceBoundaryDNet.stepSplit d 0 k sel a).1 0 : ℝ) := by
  simp only [DiscreteD2DNetwork.stepSplit_own]
  have hrate : ceBoundaryDNet.rateBSNat 0 k 0 ≤ 1 := by fin_cases k <;> decide
  have hd2d : ∑ j : Fin 1, ceBoundaryDNet.rateD2DNat 0 k 0 j = 0 := by simp [ceBoundaryDNet]
  rw [hd2d, zero_add]
  have hsub : d.1 0 - (if sel 0 = true then ceBoundaryDNet.rateBSNat 0 k 0 else 0) ≥
      d.1 0 - 1 := by
    split_ifs <;> omega
  have hcast : ((d.1 0 - 1 : ℕ) : ℝ) ≤
      ((d.1 0 - (if sel 0 = true then ceBoundaryDNet.rateBSNat 0 k 0 else 0) : ℕ) : ℝ) := by
    exact_mod_cast hsub
  have hsubR : (d.1 0 : ℝ) - 1 ≤ ((d.1 0 - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (d.1 0) with h0 | hp
    · simp [h0]
    · rw [Nat.cast_sub hp, Nat.cast_one]
  push_cast
  linarith

private lemma ceBoundary_integrable_of_summable {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hs : Summable fun x ↦ μ.real {x} * g x) : Integrable g μ := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hterm (x : α) : ‖g x‖ₑ * μ {x} = ENNReal.ofReal (μ.real {x} * g x) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg0 x), mul_comm, Measure.real_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ {x})]
  simp_rw [hterm]
  have hsum := (ENNReal.ofReal_tsum_of_nonneg (f := fun x ↦ μ.real {x} * g x)
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x)) hs).symm
  rw [hsum]
  exact ENNReal.ofReal_lt_top

/-- On the stability-region boundary `λ = 1 ∈ Λ_IID \ Λ_IID^∘`, the one-step online IID kernel
`onlineIIDOneStepKernel` fails `IsQueueChainStable` (Lemma 1 sharpness). -/
theorem ceBoundary_not_isQueueChainStable_oneStep :
    ¬ IsQueueChainStable
      (ceBoundaryDNet.onlineIIDOneStepKernel (PMF.pure (0 : Fin 1)) ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr) id := by
  intro hstab
  let π := PMF.pure (0 : Fin 1)
  let κ := ceBoundaryDNet.onlineIIDOneStepKernel π ceBoundaryArr isBoundedArrivalPMF_ceBoundaryArr
  rcases (isQueueChainStable_iff κ id).mp hstab with ⟨-, ⟨ν, hν_prob, hν_inv⟩, hinv_props⟩
  have : IsProbabilityMeasure ν := hν_prob
  have hprop := hinv_props ν hν_prob hν_inv
  have hso : Summable fun d : DiscreteQueueBacklog 1 ↦ ν.real {d} * (d.1 0 : ℝ) :=
    (hprop.2 0).1
  have hsr : Summable fun d : DiscreteQueueBacklog 1 ↦ ν.real {d} * (d.2.1 0 : ℝ) :=
    (hprop.2 0).2.1
  let gr : DiscreteQueueBacklog 1 → ℝ := fun d ↦ (d.2.1 0 : ℝ)
  let go : DiscreteQueueBacklog 1 → ℝ := fun d ↦ (d.1 0 : ℝ)
  have hgr_int : Integrable gr ν :=
    ceBoundary_integrable_of_summable ν (fun _ ↦ Nat.cast_nonneg _) hsr
  have hgo_int : Integrable go ν :=
    ceBoundary_integrable_of_summable ν (fun _ ↦ Nat.cast_nonneg _) hso
  have hsum1 := ceBoundaryDNet.sum_jointArrivalBox_toReal_eq_one isBoundedArrivalPMF_ceBoundaryArr
  have hker_gr (d : DiscreteQueueBacklog 1) :
      ∫ y, gr y ∂(κ d) ≤ gr d ∧ (d.1 0 < d.2.1 0 → ∫ y, gr y ∂(κ d) ≤ gr d - 1) := by
    have hg_d : Integrable gr (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDOneStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr d gr)
    rw [MeasureTheory.integral_countable hg_d]
    simp_rw [smul_eq_mul]
    rw [ceBoundaryDNet.tsum_onlineIIDOneStepKernel_mul_eq π ceBoundaryArr
      isBoundedArrivalPMF_ceBoundaryArr d gr]
    dsimp only [π]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, one_mul]
    refine ⟨?_, fun hlt ↦ ?_⟩
    · calc ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
            (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr a).toReal *
              gr (ceBoundaryDNet.stepSplit d 0 _ (optOwnBSIndicator d.toQueueBacklog) a)
          ≤ ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
              (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr a).toReal * gr d := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [gr]
            exact_mod_cast ceBoundary_stepSplit_relay_le d _ _ a
        _ = gr d := by rw [← Finset.sum_mul, hsum1, one_mul]
    · have hk1 := ceBoundary_optScheduleIdx_of_own_lt_relay hlt
      have hsel : optOwnBSIndicator d.toQueueBacklog 0 = false := by
        simp only [optOwnBSIndicator_apply, decide_eq_false_iff_not, not_le,
          DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_relayQ]
        exact_mod_cast hlt
      have hterm (a : Fin 1 → ℕ) :
          gr (ceBoundaryDNet.stepSplit d 0
            (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0)
            (optOwnBSIndicator d.toQueueBacklog) a) = gr d - 1 := by
        dsimp only [gr]
        rw [DiscreteD2DNetwork.stepSplit_relay, hk1, hsel]
        have hpos : 1 ≤ d.2.1 0 := by omega
        dsimp only [ceBoundaryDNet]
        simp only [Fin.isValue, Bool.false_eq_true, ↓reduceIte, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, add_zero]
        rw [Nat.cast_sub hpos, Nat.cast_one]
      simp_rw [hterm, ← Finset.sum_mul, hsum1, one_mul]
      exact le_rfl
  have hdiff_r_int : Integrable (fun d ↦ gr d - ∫ y, gr y ∂(κ d)) ν := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all ν fun d ↦ ?_)
    have hg_d : Integrable gr (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDOneStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr d gr)
    have hlow : gr d - 1 ≤ ∫ y, gr y ∂(κ d) := by
      rw [MeasureTheory.integral_countable hg_d]
      simp_rw [smul_eq_mul]
      rw [ceBoundaryDNet.tsum_onlineIIDOneStepKernel_mul_eq π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr d gr]
      dsimp only [π]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PMF.pure_apply,
        ↓reduceIte, ENNReal.toReal_one, one_mul]
      calc gr d - 1 = ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
              (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr a).toReal * (gr d - 1) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
              (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr a).toReal *
                gr (ceBoundaryDNet.stepSplit d 0 _ (optOwnBSIndicator d.toQueueBacklog) a) := by
            refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [gr]
            rw [DiscreteD2DNetwork.stepSplit_relay]
            have hrate : ceBoundaryDNet.rateBSNat 0
                (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0) 0 ≤ 1 := by
              generalize ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0 = k
              fin_cases k <;> decide
            have hsub : d.2.1 0 - 1 ≤
                d.2.1 0 - (if optOwnBSIndicator d.toQueueBacklog 0 = true then 0 else
                  ceBoundaryDNet.rateBSNat 0
                    (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0) 0) := by
              split_ifs <;> omega
            have hcast : ((d.2.1 0 - 1 : ℕ) : ℝ) ≤
                (((d.2.1 0 - (if optOwnBSIndicator d.toQueueBacklog 0 = true then 0 else
                  ceBoundaryDNet.rateBSNat 0
                    (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0) 0) +
                  ∑ j : Fin 1, ceBoundaryDNet.rateD2DNat 0
                    (ceBoundaryDNet.toD2DNetwork.optScheduleIdx
                      d.toQueueBacklog 0) j 0 : ℕ) : ℝ)) := by
              exact_mod_cast le_trans hsub (Nat.le_add_right _ _)
            have hsubR : (d.2.1 0 : ℝ) - 1 ≤ ((d.2.1 0 - 1 : ℕ) : ℝ) := by
              rcases Nat.eq_zero_or_pos (d.2.1 0) with h0 | hp
              · simp [h0]
              · rw [Nat.cast_sub hp, Nat.cast_one]
            exact hsubR.trans hcast
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hker_gr d).1, hlow]
  have hS_lt_meas : MeasurableSet {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0} :=
    MeasurableSet.of_discrete
  have hS_lt_null : ν {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0} = 0 := by
    have h0 := Kernel.integral_sub_eq_zero_of_invariant κ hν_inv hgr_int
    have hneg0 : ∫ d, (gr d - ∫ y, gr y ∂(κ d)) ∂ν = 0 := by
      have h1 := congrArg Neg.neg h0
      rw [neg_zero, ← integral_neg] at h1
      exact (integral_congr_ae (ae_of_all ν fun d ↦ by ring)).symm.trans h1
    have hind_le :
        (∫ d, {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0}.indicator (fun _ ↦ (1 : ℝ)) d ∂ν) ≤
          ∫ d, (gr d - ∫ y, gr y ∂(κ d)) ∂ν := by
      refine integral_mono ((integrable_const 1).indicator hS_lt_meas) hdiff_r_int fun d ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hd
      · dsimp at hd; linarith [(hker_gr d).2 hd]
      · dsimp at hd; linarith [(hker_gr d).1]
    rw [hneg0, integral_indicator_const _ hS_lt_meas, smul_eq_mul, mul_one] at hind_le
    have hreal0 : ν.real {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0} = 0 :=
      le_antisymm hind_le ENNReal.toReal_nonneg
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top ν _)
  have hker_go (d : DiscreteQueueBacklog 1) :
      0 ≤ (∫ y, go y ∂(κ d)) - go d ∧ (d.1 0 = 0 → 1 ≤ (∫ y, go y ∂(κ d)) - go d) := by
    have hg_d : Integrable go (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDOneStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr d go)
    rw [MeasureTheory.integral_countable hg_d]
    simp_rw [smul_eq_mul]
    rw [ceBoundaryDNet.tsum_onlineIIDOneStepKernel_mul_eq π ceBoundaryArr
      isBoundedArrivalPMF_ceBoundaryArr d go]
    dsimp only [π]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, one_mul]
    have hmean := ceBoundaryDNet.sum_jointArrivalBox_mul_coord_eq_arrivalMean
      isBoundedArrivalPMF_ceBoundaryArr 0
    rw [arrivalMean_ceBoundaryArr 0] at hmean
    refine ⟨?_, fun hd0 ↦ ?_⟩
    · have hpt : ∀ a ∈ ceBoundaryDNet.jointArrivalBox,
          (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr a).toReal * (go d - 1 + (a 0 : ℝ)) ≤
          (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr a).toReal *
            go (ceBoundaryDNet.stepSplit d 0
              (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0)
              (optOwnBSIndicator d.toQueueBacklog) a) :=
        fun a _ ↦ mul_le_mul_of_nonneg_left (ceBoundary_stepSplit_own_ge d _ _ a)
          ENNReal.toReal_nonneg
      have hlow : ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
            (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr a).toReal * (go d - 1 + (a 0 : ℝ)) = go d := by
        have hsp : ∀ a : Fin 1 → ℕ,
            (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr a).toReal * (go d - 1 + (a 0 : ℝ)) =
            (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr a).toReal * (go d - 1) +
            (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr a).toReal * (a 0 : ℝ) := fun a ↦ by ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, hmean]
        ring
      have hsum_le := Finset.sum_le_sum hpt
      linarith
    · have hpt : ∀ a ∈ ceBoundaryDNet.jointArrivalBox,
          (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr a).toReal * (a 0 : ℝ) =
          (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr a).toReal *
            go (ceBoundaryDNet.stepSplit d 0
              (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0)
              (optOwnBSIndicator d.toQueueBacklog) a) := by
        intro a _
        congr 1
        dsimp only [go]
        rw [DiscreteD2DNetwork.stepSplit_own, hd0]
        simp [ceBoundaryDNet]
      rw [← Finset.sum_congr rfl hpt, hmean]
      have hgo_d : go d = 0 := by simp [go, hd0]
      linarith
  have hdiff_o_int : Integrable (fun d ↦ (∫ y, go y ∂(κ d)) - go d) ν := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2
      (ae_of_all ν fun d ↦ ?_)
    have hg_d : Integrable go (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDOneStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr d go)
    have hupp : ∫ y, go y ∂(κ d) ≤ go d + 2 := by
      rw [MeasureTheory.integral_countable hg_d]
      simp_rw [smul_eq_mul]
      rw [ceBoundaryDNet.tsum_onlineIIDOneStepKernel_mul_eq π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr d go]
      dsimp only [π]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PMF.pure_apply,
        ↓reduceIte, ENNReal.toReal_one, one_mul]
      calc ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
            (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr a).toReal *
              go (ceBoundaryDNet.stepSplit d 0 _ (optOwnBSIndicator d.toQueueBacklog) a)
          ≤ ∑ a ∈ ceBoundaryDNet.jointArrivalBox,
              (ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr a).toReal * (go d + 2) := by
            refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have ha2 : a 0 ≤ 2 := (ceBoundaryDNet.mem_jointArrivalBox_iff a).mp ha 0
            dsimp only [go]
            rw [DiscreteD2DNetwork.stepSplit_own]
            have hle : d.1 0 - (∑ j : Fin 1, ceBoundaryDNet.rateD2DNat 0
                (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0) 0 j +
                if optOwnBSIndicator d.toQueueBacklog 0 = true then
                  ceBoundaryDNet.rateBSNat 0
                    (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0) 0 else 0) ≤
                d.1 0 := Nat.sub_le _ _
            exact_mod_cast Nat.add_le_add hle ha2
        _ = go d + 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hker_go d).1, hupp]
  have hS0_meas : MeasurableSet {d : DiscreteQueueBacklog 1 | d.1 0 = 0} :=
    MeasurableSet.of_discrete
  have hS0_null : ν {d : DiscreteQueueBacklog 1 | d.1 0 = 0} = 0 := by
    have h0 := Kernel.integral_sub_eq_zero_of_invariant κ hν_inv hgo_int
    have hind_le :
        (∫ d, {d : DiscreteQueueBacklog 1 | d.1 0 = 0}.indicator (fun _ ↦ (1 : ℝ)) d ∂ν) ≤
          ∫ d, ((∫ y, go y ∂(κ d)) - go d) ∂ν := by
      refine integral_mono ((integrable_const 1).indicator hS0_meas) hdiff_o_int fun d ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hd
      · dsimp at hd; exact (hker_go d).2 hd
      · dsimp at hd; exact (hker_go d).1
    rw [h0, integral_indicator_const _ hS0_meas, smul_eq_mul, mul_one] at hind_le
    have hreal0 : ν.real {d : DiscreteQueueBacklog 1 | d.1 0 = 0} = 0 :=
      le_antisymm hind_le ENNReal.toReal_nonneg
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top ν _)
  have h_lt_k_null : ∀ k : ℕ, ν {d : DiscreteQueueBacklog 1 | d.1 0 < k} = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hall : ∀ d : DiscreteQueueBacklog 1, d.1 0 < m + 1 → ν {d} = 0 := by
        intro d hdm
        by_cases hltm : d.1 0 < m
        · exact measure_mono_null (Set.singleton_subset_iff.mpr hltm) ih
        · have heq : d.1 0 = m := by omega
          rcases eq_or_ne m 0 with rfl | hmpos
          · exact measure_mono_null (Set.singleton_subset_iff.mpr heq) hS0_null
          · by_cases hrel : d.1 0 < d.2.1 0
            · exact measure_mono_null (Set.singleton_subset_iff.mpr hrel) hS_lt_null
            · have hrel' : d.2.1 0 ≤ d.1 0 := not_lt.mp hrel
              have hk1 := ceBoundary_optScheduleIdx_of_own_gt (heq ▸ Nat.pos_of_ne_zero hmpos) hrel'
              have hsel : optOwnBSIndicator d.toQueueBacklog 0 = true := by
                simp only [optOwnBSIndicator_apply, decide_eq_true_eq,
                  DiscreteQueueBacklog.toQueueBacklog_ownQ,
                  DiscreteQueueBacklog.toQueueBacklog_relayQ]
                exact_mod_cast hrel'
              let a0 : Fin 1 → ℕ := fun _ ↦ 0
              let y0 := ceBoundaryDNet.stepSplit d 0 1 (fun _ ↦ true) a0
              have hy0_lt : y0.1 0 < m := by
                dsimp only [y0]
                rw [DiscreteD2DNetwork.stepSplit_own]
                dsimp only [ceBoundaryDNet, a0]
                simp only [Fin.isValue, Finset.univ_unique, Fin.default_eq_zero,
                  Finset.sum_singleton, ↓reduceIte, zero_add, add_zero]
                omega
              have hκ_pos : 0 < κ d {y : DiscreteQueueBacklog 1 | y.1 0 < m} := by
                have hy0_mem : y0 ∈ {y : DiscreteQueueBacklog 1 | y.1 0 < m} := hy0_lt
                refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hy0_mem))
                rw [DiscreteD2DNetwork.onlineIIDOneStepKernel_apply,
                  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
                  DiscreteD2DNetwork.onlineIIDOneStepPMF_def, PMF.map_apply]
                have hmatch : y0 = ceBoundaryDNet.stepSplit d (0 : Fin 1)
                    (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog 0)
                    (optOwnBSIndicator d.toQueueBacklog) a0 := by
                  dsimp only [y0]
                  rw [hk1]
                  congr 1
                  funext i
                  fin_cases i
                  exact hsel.symm
                have hsa_pos :
                    0 < ceBoundaryDNet.slotOutcomePMF π ceBoundaryArr
                      isBoundedArrivalPMF_ceBoundaryArr (0, a0) := by
                  rw [DiscreteD2DNetwork.slotOutcomePMF_apply,
                    DiscreteD2DNetwork.jointArrivalPMF_apply]
                  have ha0_mem : a0 ∈ ceBoundaryDNet.jointArrivalBox := by
                    rw [DiscreteD2DNetwork.mem_jointArrivalBox_iff]
                    intro _; simp [a0]
                  simp [π, ha0_mem, a0]
                have hle := Summable.le_tsum
                  (CompleteLattice.summable (f := fun sa : Fin 1 × (Fin 1 → ℕ) ↦
                    if y0 = ceBoundaryDNet.stepSplit d sa.1
                      (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d.toQueueBacklog sa.1)
                      (optOwnBSIndicator d.toQueueBacklog) sa.2
                    then ceBoundaryDNet.slotOutcomePMF π ceBoundaryArr
                      isBoundedArrivalPMF_ceBoundaryArr sa
                    else 0))
                  ((0 : Fin 1), a0) (fun _ _ ↦ zero_le)
                refine lt_of_lt_of_le hsa_pos ?_
                simpa [hmatch] using hle
              have hinv_m : ∑' x : DiscreteQueueBacklog 1,
                  ν {x} * κ x {y : DiscreteQueueBacklog 1 | y.1 0 < m} = 0 := by
                have hmeas_m : MeasurableSet {y : DiscreteQueueBacklog 1 | y.1 0 < m} :=
                  MeasurableSet.of_discrete
                have hbind := congrArg (fun μ : Measure (DiscreteQueueBacklog 1) ↦
                  μ {y : DiscreteQueueBacklog 1 | y.1 0 < m}) hν_inv.def
                rw [Measure.bind_apply hmeas_m κ.aemeasurable, lintegral_countable', ih] at hbind
                simpa [mul_comm] using hbind
              have hprod0 : ν {d} * κ d {y : DiscreteQueueBacklog 1 | y.1 0 < m} = 0 :=
                le_antisymm (le_trans (Summable.le_tsum
                  (CompleteLattice.summable (f := fun x : DiscreteQueueBacklog 1 ↦
                    ν {x} * κ x {y : DiscreteQueueBacklog 1 | y.1 0 < m}))
                  d (fun _ _ ↦ zero_le)) hinv_m.le) zero_le
              rcases mul_eq_zero.mp hprod0 with h0 | h0
              · exact h0
              · exact absurd h0 hκ_pos.ne'
      rw [← Set.biUnion_of_singleton {d : DiscreteQueueBacklog 1 | d.1 0 < m + 1},
        measure_biUnion_null_iff (Set.to_countable _)]
      intro d hd
      exact hall d hd
  have huniv : (Set.univ : Set (DiscreteQueueBacklog 1)) =
      ⋃ k : ℕ, {d : DiscreteQueueBacklog 1 | d.1 0 < k} := by
    ext d
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact ⟨d.1 0 + 1, Nat.lt_succ_self _⟩
  have h1 : ν Set.univ = 1 := measure_univ
  rw [huniv, measure_iUnion_null h_lt_k_null] at h1
  exact zero_ne_one h1

private lemma ceBoundary_staleBlockPrefix_relay_le (d0 : DiscreteQueueBacklog 1)
    {T : ℕ} (x : Fin T → Fin 1 × (Fin 1 → ℕ)) (t : ℕ) :
    (ceBoundaryDNet.staleBlockPrefix d0 x t).2.1 0 ≤ d0.2.1 0 := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    split_ifs with hm
    · rw [DiscreteD2DNetwork.staleBlockStep_apply]
      have hfin : (x ⟨m, hm⟩).1 = 0 := Subsingleton.elim _ _
      rw [hfin]
      exact (ceBoundary_stepSplit_relay_le _ _ _ _).trans ih
    · exact ih

private lemma ceBoundary_staleBlockPrefix_relay_le_sub_one {d0 : DiscreteQueueBacklog 1}
    (hlt : d0.1 0 < d0.2.1 0) {T : ℕ} (hT : 0 < T)
    (x : Fin T → Fin 1 × (Fin 1 → ℕ)) (k : ℕ) :
    (ceBoundaryDNet.staleBlockPrefix d0 x (k + 1)).2.1 0 ≤ d0.2.1 0 - 1 := by
  induction k with
  | zero =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    simp only [hT, ↓reduceDIte, DiscreteD2DNetwork.staleBlockPrefix_zero,
      DiscreteD2DNetwork.staleBlockStep_apply]
    have hk1 := ceBoundary_optScheduleIdx_of_own_lt_relay hlt
    have hsel : optOwnBSIndicator d0.toQueueBacklog 0 = false := by
      simp only [optOwnBSIndicator_apply, decide_eq_false_iff_not, not_le,
        DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_relayQ]
      exact_mod_cast hlt
    have hfin : (x ⟨0, hT⟩).1 = 0 := Subsingleton.elim _ _
    rw [hfin, DiscreteD2DNetwork.stepSplit_relay, hk1, hsel]
    simp [ceBoundaryDNet]
  | succ m ih =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    split_ifs with hm
    · rw [DiscreteD2DNetwork.staleBlockStep_apply]
      have hfin : (x ⟨m + 1, hm⟩).1 = 0 := Subsingleton.elim _ _
      rw [hfin]
      exact (ceBoundary_stepSplit_relay_le _ _ _ _).trans ih
    · exact ih

private lemma ceBoundary_stepSplit_relay_ge (d : DiscreteQueueBacklog 1) (k : Fin 2)
    (sel : Fin 1 → Bool) (a : Fin 1 → ℕ) :
    (d.2.1 0 : ℝ) - 1 ≤ ((ceBoundaryDNet.stepSplit d 0 k sel a).2.1 0 : ℝ) := by
  rw [DiscreteD2DNetwork.stepSplit_relay]
  have hrate : ceBoundaryDNet.rateBSNat 0 k 0 ≤ 1 := by fin_cases k <;> decide
  have hd2d : ∑ j : Fin 1, ceBoundaryDNet.rateD2DNat 0 k j 0 = 0 := by simp [ceBoundaryDNet]
  rw [hd2d, add_zero]
  have hsub : d.2.1 0 - 1 ≤
      d.2.1 0 - (if sel 0 = true then 0 else ceBoundaryDNet.rateBSNat 0 k 0) := by
    split_ifs <;> omega
  have hcast : ((d.2.1 0 - 1 : ℕ) : ℝ) ≤
      ((d.2.1 0 - (if sel 0 = true then 0 else ceBoundaryDNet.rateBSNat 0 k 0) : ℕ) : ℝ) := by
    exact_mod_cast hsub
  have hsubR : (d.2.1 0 : ℝ) - 1 ≤ ((d.2.1 0 - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (d.2.1 0) with h0 | hp
    · simp [h0]
    · rw [Nat.cast_sub hp, Nat.cast_one]
  exact hsubR.trans hcast

private lemma ceBoundary_staleBlockPrefix_relay_ge (d0 : DiscreteQueueBacklog 1)
    {T : ℕ} (x : Fin T → Fin 1 × (Fin 1 → ℕ)) (t : ℕ) :
    (d0.2.1 0 : ℝ) - (t : ℝ) ≤ ((ceBoundaryDNet.staleBlockPrefix d0 x t).2.1 0 : ℝ) := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ, Nat.cast_add, Nat.cast_one]
    split_ifs with hm
    · rw [DiscreteD2DNetwork.staleBlockStep_apply]
      have hfin : (x ⟨m, hm⟩).1 = 0 := Subsingleton.elim _ _
      rw [hfin]
      linarith [ceBoundary_stepSplit_relay_ge (ceBoundaryDNet.staleBlockPrefix d0 x m)
        (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0)
        (optOwnBSIndicator d0.toQueueBacklog) (x ⟨m, hm⟩).2]
    · linarith

private noncomputable def ceBoundaryPrefixArrSum {T : ℕ}
    (x : Fin T → Fin 1 × (Fin 1 → ℕ)) (t : ℕ) : ℝ :=
  ∑ τ : Fin T, if τ.1 < t then ((x τ).2 0 : ℝ) else 0

private lemma ceBoundaryPrefixArrSum_zero {T : ℕ} (x : Fin T → Fin 1 × (Fin 1 → ℕ)) :
    ceBoundaryPrefixArrSum x 0 = 0 := by
  simp [ceBoundaryPrefixArrSum]

private lemma ceBoundaryPrefixArrSum_succ {T : ℕ} (x : Fin T → Fin 1 × (Fin 1 → ℕ))
    {t : ℕ} (ht : t < T) :
    ceBoundaryPrefixArrSum x (t + 1) = ceBoundaryPrefixArrSum x t + ((x ⟨t, ht⟩).2 0 : ℝ) := by
  rw [ceBoundaryPrefixArrSum, ceBoundaryPrefixArrSum]
  have h1 : (∑ τ : Fin T, if τ.1 < t + 1 then ((x τ).2 0 : ℝ) else 0) =
      ∑ τ : Fin T, ((if τ.1 < t then ((x τ).2 0 : ℝ) else 0) +
        if τ = ⟨t, ht⟩ then ((x τ).2 0 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h1 : τ.1 < t
    · have h2 : τ.1 < t + 1 := Nat.lt_succ_of_lt h1
      have hne : τ ≠ ⟨t, ht⟩ := fun h ↦ by simp [h] at h1
      simp [h1, h2, hne]
    · by_cases heq : τ = ⟨t, ht⟩
      · subst heq; simp
      · have hne_val : τ.1 ≠ t := fun h ↦ heq (Fin.ext h)
        have h2 : ¬ τ.1 < t + 1 := by omega
        simp [h1, h2, heq]
  rw [h1, Finset.sum_add_distrib]
  simp

private lemma ceBoundaryPrefixArrSum_self {T : ℕ} (x : Fin T → Fin 1 × (Fin 1 → ℕ)) :
    ceBoundaryPrefixArrSum x T = ∑ τ : Fin T, ((x τ).2 0 : ℝ) := by
  simp [ceBoundaryPrefixArrSum]

private lemma ceBoundary_staleBlockPrefix_own_ge (d0 : DiscreteQueueBacklog 1)
    {T : ℕ} (x : Fin T → Fin 1 × (Fin 1 → ℕ)) {t : ℕ} (ht : t ≤ T) :
    (d0.1 0 : ℝ) - (t : ℝ) + ceBoundaryPrefixArrSum x t ≤
      ((ceBoundaryDNet.staleBlockPrefix d0 x t).1 0 : ℝ) := by
  induction t with
  | zero => simp [ceBoundaryPrefixArrSum_zero]
  | succ m ih =>
    have hm : m < T := Nat.lt_of_succ_le ht
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    simp only [hm, ↓reduceDIte, DiscreteD2DNetwork.staleBlockStep_apply,
      ceBoundaryPrefixArrSum_succ x hm, Nat.cast_add, Nat.cast_one]
    have hfin : (x ⟨m, hm⟩).1 = 0 := Subsingleton.elim _ _
    rw [hfin]
    have hstep := ceBoundary_stepSplit_own_ge (ceBoundaryDNet.staleBlockPrefix d0 x m)
      (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0)
      (optOwnBSIndicator d0.toQueueBacklog) (x ⟨m, hm⟩).2
    linarith [ih hm.le]

private lemma ceBoundary_staleBlockPrefix_own_ge_of_zero {d0 : DiscreteQueueBacklog 1}
    (hd0 : d0.1 0 = 0) {T : ℕ} (hT : 0 < T) (x : Fin T → Fin 1 × (Fin 1 → ℕ))
    (k : ℕ) (hk : k + 1 ≤ T) :
    ceBoundaryPrefixArrSum x (k + 1) - (k : ℝ) ≤
      ((ceBoundaryDNet.staleBlockPrefix d0 x (k + 1)).1 0 : ℝ) := by
  induction k with
  | zero =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    simp only [hT, ↓reduceDIte, DiscreteD2DNetwork.staleBlockPrefix_zero,
      DiscreteD2DNetwork.staleBlockStep_apply, ceBoundaryPrefixArrSum_succ x hT,
      ceBoundaryPrefixArrSum_zero, zero_add]
    have hfin : (x ⟨0, hT⟩).1 = 0 := Subsingleton.elim _ _
    rw [hfin, DiscreteD2DNetwork.stepSplit_own, hd0]
    simp [ceBoundaryDNet]
  | succ m ih =>
    have hm : m + 1 < T := Nat.lt_of_succ_le hk
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    simp only [hm, ↓reduceDIte, DiscreteD2DNetwork.staleBlockStep_apply,
      ceBoundaryPrefixArrSum_succ x hm, Nat.cast_add, Nat.cast_one]
    have hfin : (x ⟨m + 1, hm⟩).1 = 0 := Subsingleton.elim _ _
    rw [hfin]
    have hstep := ceBoundary_stepSplit_own_ge (ceBoundaryDNet.staleBlockPrefix d0 x (m + 1))
      (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0)
      (optOwnBSIndicator d0.toQueueBacklog) (x ⟨m + 1, hm⟩).2
    linarith [ih hm.le]

private lemma ceBoundary_staleBlockPrefix_own_le (d0 : DiscreteQueueBacklog 1)
    {T : ℕ} {x : Fin T → Fin 1 × (Fin 1 → ℕ)}
    (hx : x ∈ ceBoundaryDNet.blockOutcomeSupport T) {t : ℕ} (ht : t ≤ T) :
    ((ceBoundaryDNet.staleBlockPrefix d0 x t).1 0 : ℝ) ≤ (d0.1 0 : ℝ) + 2 * (t : ℝ) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hm : m < T := Nat.lt_of_succ_le ht
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    simp only [hm, ↓reduceDIte, DiscreteD2DNetwork.staleBlockStep_apply,
      Nat.cast_add, Nat.cast_one]
    have hfin : (x ⟨m, hm⟩).1 = 0 := Subsingleton.elim _ _
    rw [hfin, DiscreteD2DNetwork.stepSplit_own]
    have ha2 : (x ⟨m, hm⟩).2 0 ≤ 2 :=
      (ceBoundaryDNet.mem_jointArrivalBox_iff _).mp
        ((ceBoundaryDNet.mem_blockOutcomeSupport_iff x).mp hx ⟨m, hm⟩) 0
    have hadd_nat :
        (ceBoundaryDNet.staleBlockPrefix d0 x m).1 0 -
          (∑ j : Fin 1, ceBoundaryDNet.rateD2DNat 0
            (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0) 0 j +
            if optOwnBSIndicator d0.toQueueBacklog 0 = true then
              ceBoundaryDNet.rateBSNat 0
                (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0) 0 else 0) +
          (x ⟨m, hm⟩).2 0 ≤
          (ceBoundaryDNet.staleBlockPrefix d0 x m).1 0 + 2 :=
      Nat.add_le_add (Nat.sub_le _ _) ha2
    have hcast :
        (((ceBoundaryDNet.staleBlockPrefix d0 x m).1 0 -
          (∑ j : Fin 1, ceBoundaryDNet.rateD2DNat 0
            (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0) 0 j +
            if optOwnBSIndicator d0.toQueueBacklog 0 = true then
              ceBoundaryDNet.rateBSNat 0
                (ceBoundaryDNet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog 0) 0 else 0) +
          (x ⟨m, hm⟩).2 0 : ℕ) : ℝ) ≤
          ((ceBoundaryDNet.staleBlockPrefix d0 x m).1 0 : ℝ) + 2 := by
      exact_mod_cast hadd_nat
    push_cast at hcast ⊢
    linarith [ih hm.le]

private lemma ceBoundary_staleBlockPrefix_zeroArr_own_lt {d0 : DiscreteQueueBacklog 1}
    {m : ℕ} (hm : d0.1 0 = m) (hmpos : 0 < m) (hrel : d0.2.1 0 ≤ d0.1 0)
    {T : ℕ} (hT : 0 < T) (k : ℕ) :
    (ceBoundaryDNet.staleBlockPrefix d0 (fun _ : Fin T ↦ ((0 : Fin 1), fun _ ↦ 0))
      (k + 1)).1 0 < m := by
  induction k with
  | zero =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    simp only [hT, ↓reduceDIte, DiscreteD2DNetwork.staleBlockPrefix_zero,
      DiscreteD2DNetwork.staleBlockStep_apply, DiscreteD2DNetwork.stepSplit_own]
    have hk1 := ceBoundary_optScheduleIdx_of_own_gt (hm ▸ hmpos) hrel
    have hsel : optOwnBSIndicator d0.toQueueBacklog 0 = true := by
      simp only [optOwnBSIndicator_apply, decide_eq_true_eq,
        DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_relayQ]
      exact_mod_cast hrel
    rw [hk1, hsel]
    dsimp only [ceBoundaryDNet]
    simp only [Fin.isValue, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ↓reduceIte, zero_add, add_zero, hm]
    omega
  | succ r ih =>
    rw [DiscreteD2DNetwork.staleBlockPrefix_succ]
    split_ifs with hr
    · rw [DiscreteD2DNetwork.staleBlockStep_apply, DiscreteD2DNetwork.stepSplit_own]
      simp only [add_zero]
      exact lt_of_le_of_lt (Nat.sub_le _ _) ih
    · exact ih

/-- On the stability-region boundary `λ = 1 ∈ Λ_IID \ Λ_IID^∘`, the `T`-step online IID kernel
`onlineIIDTStepKernel` (`0 < T`) also fails `IsQueueChainStable` (Lemma 2 sharpness). -/
theorem ceBoundary_not_isQueueChainStable_tStep {T : ℕ} (hT : 0 < T) :
    ¬ IsQueueChainStable
      (ceBoundaryDNet.onlineIIDTStepKernel (PMF.pure (0 : Fin 1)) ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T) id := by
  intro hstab
  let π := PMF.pure (0 : Fin 1)
  let κ := ceBoundaryDNet.onlineIIDTStepKernel π ceBoundaryArr
    isBoundedArrivalPMF_ceBoundaryArr T
  rcases (isQueueChainStable_iff κ id).mp hstab with ⟨-, ⟨ν, hν_prob, hν_inv⟩, hinv_props⟩
  have : IsProbabilityMeasure ν := hν_prob
  have hprop := hinv_props ν hν_prob hν_inv
  have hso : Summable fun d : DiscreteQueueBacklog 1 ↦ ν.real {d} * (d.1 0 : ℝ) :=
    (hprop.2 0).1
  have hsr : Summable fun d : DiscreteQueueBacklog 1 ↦ ν.real {d} * (d.2.1 0 : ℝ) :=
    (hprop.2 0).2.1
  let gr : DiscreteQueueBacklog 1 → ℝ := fun d ↦ (d.2.1 0 : ℝ)
  let go : DiscreteQueueBacklog 1 → ℝ := fun d ↦ (d.1 0 : ℝ)
  have hgr_int : Integrable gr ν :=
    ceBoundary_integrable_of_summable ν (fun _ ↦ Nat.cast_nonneg _) hsr
  have hgo_int : Integrable go ν :=
    ceBoundary_integrable_of_summable ν (fun _ ↦ Nat.cast_nonneg _) hso
  have hsum1 := ceBoundaryDNet.sum_blockOutcomeSupport_toReal_eq_one T π ceBoundaryArr
    isBoundedArrivalPMF_ceBoundaryArr
  have hker_gr (d : DiscreteQueueBacklog 1) :
      ∫ y, gr y ∂(κ d) ≤ gr d ∧ (d.1 0 < d.2.1 0 → ∫ y, gr y ∂(κ d) ≤ gr d - 1) := by
    have hg_d : Integrable gr (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDTStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T d gr)
    rw [MeasureTheory.integral_countable hg_d]
    simp_rw [smul_eq_mul]
    rw [ceBoundaryDNet.tsum_onlineIIDTStepKernel_mul_eq π ceBoundaryArr
      isBoundedArrivalPMF_ceBoundaryArr T d gr]
    refine ⟨?_, fun hlt ↦ ?_⟩
    · calc ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              gr (ceBoundaryDNet.staleBlockPrefix d x T)
          ≤ ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
              (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr x).toReal * gr d := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [gr]
            exact_mod_cast ceBoundary_staleBlockPrefix_relay_le d x T
        _ = gr d := by rw [← Finset.sum_mul, hsum1, one_mul]
    · have hpt (x : Fin T → Fin 1 × (Fin 1 → ℕ)) :
          gr (ceBoundaryDNet.staleBlockPrefix d x T) ≤ gr d - 1 := by
        dsimp only [gr]
        have hT' : T = (T - 1) + 1 := by omega
        have hsub := ceBoundary_staleBlockPrefix_relay_le_sub_one hlt hT x (T - 1)
        rw [← hT'] at hsub
        have hpos : 1 ≤ d.2.1 0 := by omega
        have hcast : ((ceBoundaryDNet.staleBlockPrefix d x T).2.1 0 : ℝ) ≤
            ((d.2.1 0 - 1 : ℕ) : ℝ) := by
          exact_mod_cast hsub
        rwa [Nat.cast_sub hpos, Nat.cast_one] at hcast
      calc ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              gr (ceBoundaryDNet.staleBlockPrefix d x T)
          ≤ ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
              (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr x).toReal * (gr d - 1) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
        _ = gr d - 1 := by rw [← Finset.sum_mul, hsum1, one_mul]
  have hdiff_r_int : Integrable (fun d ↦ gr d - ∫ y, gr y ∂(κ d)) ν := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (T : ℝ)
      (ae_of_all ν fun d ↦ ?_)
    have hg_d : Integrable gr (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDTStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T d gr)
    have hlow : gr d - (T : ℝ) ≤ ∫ y, gr y ∂(κ d) := by
      rw [MeasureTheory.integral_countable hg_d]
      simp_rw [smul_eq_mul]
      rw [ceBoundaryDNet.tsum_onlineIIDTStepKernel_mul_eq π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T d gr]
      calc gr d - (T : ℝ) = ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
              (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr x).toReal * (gr d - (T : ℝ)) := by
            rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
              (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr x).toReal *
                gr (ceBoundaryDNet.staleBlockPrefix d x T) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
              (ceBoundary_staleBlockPrefix_relay_ge d x T) ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hker_gr d).1, hlow]
  have hS_lt_meas : MeasurableSet {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0} :=
    MeasurableSet.of_discrete
  have hS_lt_null : ν {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0} = 0 := by
    have h0 := Kernel.integral_sub_eq_zero_of_invariant κ hν_inv hgr_int
    have hneg0 : ∫ d, (gr d - ∫ y, gr y ∂(κ d)) ∂ν = 0 := by
      have h1 := congrArg Neg.neg h0
      rw [neg_zero, ← integral_neg] at h1
      exact (integral_congr_ae (ae_of_all ν fun d ↦ by ring)).symm.trans h1
    have hind_le :
        (∫ d, {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0}.indicator (fun _ ↦ (1 : ℝ)) d ∂ν) ≤
          ∫ d, (gr d - ∫ y, gr y ∂(κ d)) ∂ν := by
      refine integral_mono ((integrable_const 1).indicator hS_lt_meas) hdiff_r_int fun d ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hd
      · dsimp at hd; linarith [(hker_gr d).2 hd]
      · dsimp at hd; linarith [(hker_gr d).1]
    rw [hneg0, integral_indicator_const _ hS_lt_meas, smul_eq_mul, mul_one] at hind_le
    have hreal0 : ν.real {d : DiscreteQueueBacklog 1 | d.1 0 < d.2.1 0} = 0 :=
      le_antisymm hind_le ENNReal.toReal_nonneg
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top ν _)
  have hsum_arr :
      ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
          (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr x).toReal *
            ∑ τ : Fin T, ((x τ).2 0 : ℝ) = (T : ℝ) := by
    rw [ceBoundaryDNet.sum_blockOutcomePMF_mul_sum_eq T π ceBoundaryArr
      isBoundedArrivalPMF_ceBoundaryArr (fun _ sa ↦ (sa.2 0 : ℝ))]
    have hmean := ceBoundaryDNet.sum_jointArrivalBox_mul_coord_eq_arrivalMean
      isBoundedArrivalPMF_ceBoundaryArr 0
    rw [arrivalMean_ceBoundaryArr 0] at hmean
    dsimp only [π]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one, one_mul, hmean]
    simp
  have hker_go (d : DiscreteQueueBacklog 1) :
      0 ≤ (∫ y, go y ∂(κ d)) - go d ∧ (d.1 0 = 0 → 1 ≤ (∫ y, go y ∂(κ d)) - go d) := by
    have hg_d : Integrable go (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDTStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T d go)
    rw [MeasureTheory.integral_countable hg_d]
    simp_rw [smul_eq_mul]
    rw [ceBoundaryDNet.tsum_onlineIIDTStepKernel_mul_eq π ceBoundaryArr
      isBoundedArrivalPMF_ceBoundaryArr T d go]
    refine ⟨?_, fun hd0 ↦ ?_⟩
    · have hpt : ∀ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
          (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr x).toReal *
            (go d - (T : ℝ) + ∑ τ : Fin T, ((x τ).2 0 : ℝ)) ≤
          (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr x).toReal *
            go (ceBoundaryDNet.staleBlockPrefix d x T) := fun x _ ↦ by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hge := ceBoundary_staleBlockPrefix_own_ge d x le_rfl
        rwa [ceBoundaryPrefixArrSum_self] at hge
      have hlow : ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              (go d - (T : ℝ) + ∑ τ : Fin T, ((x τ).2 0 : ℝ)) = go d := by
        have hsp : ∀ x : Fin T → Fin 1 × (Fin 1 → ℕ),
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              (go d - (T : ℝ) + ∑ τ : Fin T, ((x τ).2 0 : ℝ)) =
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal * (go d - (T : ℝ)) +
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal * ∑ τ : Fin T, ((x τ).2 0 : ℝ) :=
          fun x ↦ by ring
        simp_rw [hsp, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul, hsum_arr]
        ring
      have hsum_le := Finset.sum_le_sum hpt
      linarith
    · have hpt : ∀ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
          (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr x).toReal *
            ((∑ τ : Fin T, ((x τ).2 0 : ℝ)) - ((T : ℝ) - 1)) ≤
          (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
            isBoundedArrivalPMF_ceBoundaryArr x).toReal *
            go (ceBoundaryDNet.staleBlockPrefix d x T) := fun x _ ↦ by
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hT' : T = (T - 1) + 1 := by omega
        have hge := ceBoundary_staleBlockPrefix_own_ge_of_zero hd0 hT x (T - 1) (by omega)
        rw [← hT', ceBoundaryPrefixArrSum_self, Nat.cast_sub hT, Nat.cast_one] at hge
        exact hge
      have hlow : ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              ((∑ τ : Fin T, ((x τ).2 0 : ℝ)) - ((T : ℝ) - 1)) = 1 := by
        have hsp : ∀ x : Fin T → Fin 1 × (Fin 1 → ℕ),
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              ((∑ τ : Fin T, ((x τ).2 0 : ℝ)) - ((T : ℝ) - 1)) =
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal * ∑ τ : Fin T, ((x τ).2 0 : ℝ) -
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal * ((T : ℝ) - 1) := fun x ↦ by ring
        simp_rw [hsp, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, hsum_arr]
        ring
      have hsum_le := Finset.sum_le_sum hpt
      have hgo_d : go d = 0 := by simp [go, hd0]
      linarith
  have hdiff_o_int : Integrable (fun d ↦ (∫ y, go y ∂(κ d)) - go d) ν := by
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (2 * (T : ℝ))
      (ae_of_all ν fun d ↦ ?_)
    have hg_d : Integrable go (κ d) := ceBoundary_integrable_of_summable (κ d)
      (fun _ ↦ Nat.cast_nonneg _)
      (ceBoundaryDNet.summable_onlineIIDTStepKernel_mul π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T d go)
    have hupp : ∫ y, go y ∂(κ d) ≤ go d + 2 * (T : ℝ) := by
      rw [MeasureTheory.integral_countable hg_d]
      simp_rw [smul_eq_mul]
      rw [ceBoundaryDNet.tsum_onlineIIDTStepKernel_mul_eq π ceBoundaryArr
        isBoundedArrivalPMF_ceBoundaryArr T d go]
      calc ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
            (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
              isBoundedArrivalPMF_ceBoundaryArr x).toReal *
              go (ceBoundaryDNet.staleBlockPrefix d x T)
          ≤ ∑ x ∈ ceBoundaryDNet.blockOutcomeSupport T,
              (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                isBoundedArrivalPMF_ceBoundaryArr x).toReal * (go d + 2 * (T : ℝ)) :=
            Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
              (ceBoundary_staleBlockPrefix_own_le d hx le_rfl) ENNReal.toReal_nonneg
        _ = go d + 2 * (T : ℝ) := by rw [← Finset.sum_mul, hsum1, one_mul]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hker_go d).1, hupp, (Nat.cast_nonneg (α := ℝ) T)]
  have hS0_meas : MeasurableSet {d : DiscreteQueueBacklog 1 | d.1 0 = 0} :=
    MeasurableSet.of_discrete
  have hS0_null : ν {d : DiscreteQueueBacklog 1 | d.1 0 = 0} = 0 := by
    have h0 := Kernel.integral_sub_eq_zero_of_invariant κ hν_inv hgo_int
    have hind_le :
        (∫ d, {d : DiscreteQueueBacklog 1 | d.1 0 = 0}.indicator (fun _ ↦ (1 : ℝ)) d ∂ν) ≤
          ∫ d, ((∫ y, go y ∂(κ d)) - go d) ∂ν := by
      refine integral_mono ((integrable_const 1).indicator hS0_meas) hdiff_o_int fun d ↦ ?_
      rw [Set.indicator_apply]
      split_ifs with hd
      · dsimp at hd; exact (hker_go d).2 hd
      · dsimp at hd; exact (hker_go d).1
    rw [h0, integral_indicator_const _ hS0_meas, smul_eq_mul, mul_one] at hind_le
    have hreal0 : ν.real {d : DiscreteQueueBacklog 1 | d.1 0 = 0} = 0 :=
      le_antisymm hind_le ENNReal.toReal_nonneg
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top ν _)
  have h_lt_k_null : ∀ k : ℕ, ν {d : DiscreteQueueBacklog 1 | d.1 0 < k} = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hall : ∀ d : DiscreteQueueBacklog 1, d.1 0 < m + 1 → ν {d} = 0 := by
        intro d hdm
        by_cases hltm : d.1 0 < m
        · exact measure_mono_null (Set.singleton_subset_iff.mpr hltm) ih
        · have heq : d.1 0 = m := by omega
          rcases eq_or_ne m 0 with rfl | hmpos
          · exact measure_mono_null (Set.singleton_subset_iff.mpr heq) hS0_null
          · by_cases hrel : d.1 0 < d.2.1 0
            · exact measure_mono_null (Set.singleton_subset_iff.mpr hrel) hS_lt_null
            · have hrel' : d.2.1 0 ≤ d.1 0 := not_lt.mp hrel
              let x0 : Fin T → Fin 1 × (Fin 1 → ℕ) := fun _ ↦ ((0 : Fin 1), fun _ ↦ 0)
              let y0 := ceBoundaryDNet.staleBlockPrefix d x0 T
              have hy0_lt : y0.1 0 < m := by
                have hT' : T = (T - 1) + 1 := by omega
                have hlt := ceBoundary_staleBlockPrefix_zeroArr_own_lt heq
                  (Nat.pos_of_ne_zero hmpos) hrel' hT (T - 1)
                have hy0_eq : y0 = ceBoundaryDNet.staleBlockPrefix d x0 ((T - 1) + 1) := by
                  dsimp only [y0]
                  exact congrArg (ceBoundaryDNet.staleBlockPrefix d x0) hT'
                rw [hy0_eq]
                exact hlt
              have hκ_pos : 0 < κ d {y : DiscreteQueueBacklog 1 | y.1 0 < m} := by
                have hy0_mem : y0 ∈ {y : DiscreteQueueBacklog 1 | y.1 0 < m} := hy0_lt
                refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hy0_mem))
                rw [DiscreteD2DNetwork.onlineIIDTStepKernel_apply,
                  PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
                  DiscreteD2DNetwork.onlineIIDTStepPMF_def, PMF.map_apply]
                have hx0_pos :
                    0 < ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                      isBoundedArrivalPMF_ceBoundaryArr x0 := by
                  rw [DiscreteD2DNetwork.blockOutcomePMF_apply]
                  have hx0_mem : x0 ∈ ceBoundaryDNet.blockOutcomeSupport T := by
                    rw [DiscreteD2DNetwork.mem_blockOutcomeSupport_iff]
                    intro _; rw [DiscreteD2DNetwork.mem_jointArrivalBox_iff]
                    intro _; simp [x0]
                  simp only [hx0_mem, ↓reduceIte]
                  have hfac : ∀ t : Fin T,
                      π (x0 t).1 * ceBoundaryDNet.jointArrivalPMF ceBoundaryArr
                        isBoundedArrivalPMF_ceBoundaryArr (x0 t).2 = (1 / 2 : ℝ≥0∞) := by
                    intro t
                    rw [DiscreteD2DNetwork.jointArrivalPMF_apply]
                    have ha0_mem : (x0 t).2 ∈ ceBoundaryDNet.jointArrivalBox := by
                      rw [DiscreteD2DNetwork.mem_jointArrivalBox_iff]
                      intro _; simp [x0]
                    simp [π, x0, ha0_mem]
                  simp_rw [hfac, Finset.prod_const, Finset.card_fin]
                  exact ENNReal.pow_pos (by simp) T
                refine lt_of_lt_of_le hx0_pos ?_
                let g0 : (Fin T → Fin 1 × (Fin 1 → ℕ)) → ℝ≥0∞ := fun x ↦
                  @ite ℝ≥0∞ (y0 = ceBoundaryDNet.staleBlockPrefix d x T)
                    (Classical.propDecidable _)
                    (ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                      isBoundedArrivalPMF_ceBoundaryArr x)
                    0
                have hle := Summable.le_tsum (CompleteLattice.summable (f := g0)) x0
                  (fun _ _ ↦ zero_le)
                have hx0_val : g0 x0 = ceBoundaryDNet.blockOutcomePMF T π ceBoundaryArr
                    isBoundedArrivalPMF_ceBoundaryArr x0 := by
                  dsimp only [g0, y0]
                  simp
                exact hx0_val.symm.trans_le hle
              have hinv_m : ∑' x : DiscreteQueueBacklog 1,
                  ν {x} * κ x {y : DiscreteQueueBacklog 1 | y.1 0 < m} = 0 := by
                have hmeas_m : MeasurableSet {y : DiscreteQueueBacklog 1 | y.1 0 < m} :=
                  MeasurableSet.of_discrete
                have hbind := congrArg (fun μ : Measure (DiscreteQueueBacklog 1) ↦
                  μ {y : DiscreteQueueBacklog 1 | y.1 0 < m}) hν_inv.def
                rw [Measure.bind_apply hmeas_m κ.aemeasurable, lintegral_countable', ih] at hbind
                simpa [mul_comm] using hbind
              have hprod0 : ν {d} * κ d {y : DiscreteQueueBacklog 1 | y.1 0 < m} = 0 :=
                le_antisymm (le_trans (Summable.le_tsum
                  (CompleteLattice.summable (f := fun x : DiscreteQueueBacklog 1 ↦
                    ν {x} * κ x {y : DiscreteQueueBacklog 1 | y.1 0 < m}))
                  d (fun _ _ ↦ zero_le)) hinv_m.le) zero_le
              rcases mul_eq_zero.mp hprod0 with h0 | h0
              · exact h0
              · exact absurd h0 hκ_pos.ne'
      rw [← Set.biUnion_of_singleton {d : DiscreteQueueBacklog 1 | d.1 0 < m + 1},
        measure_biUnion_null_iff (Set.to_countable _)]
      intro d hd
      exact hall d hd
  have huniv : (Set.univ : Set (DiscreteQueueBacklog 1)) =
      ⋃ k : ℕ, {d : DiscreteQueueBacklog 1 | d.1 0 < k} := by
    ext d
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    exact ⟨d.1 0 + 1, Nat.lt_succ_self _⟩
  have h1 : ν Set.univ = 1 := measure_univ
  rw [huniv, measure_iUnion_null h_lt_k_null] at h1
  exact zero_ne_one h1

end Papers.arxiv_1808_03881
