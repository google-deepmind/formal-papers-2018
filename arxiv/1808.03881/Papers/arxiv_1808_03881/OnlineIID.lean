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

public import Papers.arxiv_1808_03881.Lyapunov

import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Online IID Back-Pressure Policies: One-Step, $T$-Step Stale-Backlog, and Boundary Behavior

Formalizes Stages 1 and 2 of Section IV of Soubhik Deb, Prasanna Chaporkar, and Abhay
Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
(`arXiv:1808.03881v1`), under standard Lean axioms: the one-step online IID back-pressure
Markov kernel `\Delta_{IID}^o` (Eq. 14 and Lemma 1), the deterministic $T$-step stale-backlog
perturbation bound (unnumbered `M_2 / 2` display, lines 301--305) and quadratic Lyapunov
inequality, and the $T$-step online IID block Markov kernel `\Delta_{IID}^T` (Eq. 16 and Lemma 2).

## Main declarations

* `DiscreteD2DNetwork.slotOutcomePMF`, `DiscreteD2DNetwork.onlineIIDOneStepPMF`,
  `DiscreteD2DNetwork.onlineIIDOneStepKernel`: single-slot IID outcome distribution and Markov
  kernel induced by the greedy back-pressure policy `\Delta_{IID}^o`.
* `DiscreteD2DNetwork.isQueueChainStable_onlineIIDOneStep`,
  `DiscreteD2DNetwork.invariant_expected_totalPower_le`: Lemma 1 (`\Delta_{IID}^o` stabilizes any
  strict-interior arrival vector and satisfies average transmit power constraints in expectation
  under any invariant probability measure).
* `DiscreteD2DNetwork.staleBlockStep`, `DiscreteD2DNetwork.staleBlockTrajectory`,
  `D2DNetwork.backpressureWeight_stale_sub_le`, `DiscreteD2DNetwork.staleDriftStepConst`,
  `DiscreteD2DNetwork.lyapunovSumSq_staleBlockTrajectory_sub_le`: deterministic $T$-step
  stale-backlog trajectory, unnumbered `M_2 / 2` back-pressure perturbation bound, and master
  $T$-step stale-backlog quadratic Lyapunov inequality.
* `DiscreteD2DNetwork.blockOutcomePMF`, `DiscreteD2DNetwork.onlineIIDTStepPMF`,
  `DiscreteD2DNetwork.onlineIIDTStepKernel`,
  `DiscreteD2DNetwork.isQueueChainStable_onlineIIDTStep`: $T$-step IID block outcome distribution,
  `\Delta_{IID}^T` queue Markov kernel, and Lemma 2.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section IV:
  - Eq. (14): `DiscreteD2DNetwork.onlineIIDOneStepKernel`.
  - Lemma 1: `DiscreteD2DNetwork.isQueueChainStable_onlineIIDOneStep`,
    `DiscreteD2DNetwork.invariant_expected_totalPower_le`.
  - Eq. (16): `DiscreteD2DNetwork.onlineIIDTStepKernel`.
  - Unnumbered `M_2 / 2` display (lines 301--305): `D2DNetwork.backpressureWeight_stale_sub_le`,
    `DiscreteD2DNetwork.lyapunovSumSq_staleBlockTrajectory_sub_le`.
  - Lemma 2: `DiscreteD2DNetwork.isQueueChainStable_onlineIIDTStep`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-! ### 0. Finite-support PMF expectation and Slater linear-drift helpers -/

private lemma pmf_map_eq_zero_of_notMem {α β : Type*} [DecidableEq β] {p : PMF α}
    {S : Finset α} (hp : ∀ a ∉ S, p a = 0) (f : α → β) {y : β} (hy : y ∉ S.image f) :
    (p.map f) y = 0 := by
  rw [PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun a ↦ ?_
  split_ifs with h
  · exact hp a fun haS ↦ hy (h ▸ Finset.mem_image_of_mem f haS)
  · rfl

private lemma summable_pmf_map_mul {α β : Type*} {p : PMF α} {S : Finset α}
    (hp : ∀ a ∉ S, p a = 0) (f : α → β) (F : β → ℝ) :
    Summable fun y : β ↦ ((p.map f) y).toReal * F y := by
  classical
  refine summable_of_ne_finset_zero (s := S.image f) fun y hy ↦ ?_
  rw [pmf_map_eq_zero_of_notMem hp f hy, ENNReal.toReal_zero, zero_mul]

private lemma tsum_pmf_map_mul_eq {α β : Type*} {p : PMF α} {S : Finset α}
    (hp : ∀ a ∉ S, p a = 0) (f : α → β) (F : β → ℝ) :
    ∑' y : β, ((p.map f) y).toReal * F y = ∑ a ∈ S, (p a).toReal * F (f a) := by
  classical
  rw [tsum_eq_sum (s := S.image f) fun y hy ↦ by
    rw [pmf_map_eq_zero_of_notMem hp f hy, ENNReal.toReal_zero, zero_mul]]
  have hmap (y : β) : ((p.map f) y).toReal = ∑ a ∈ S, if y = f a then (p a).toReal else 0 := by
    rw [PMF.map_apply, tsum_eq_sum (s := S) fun a ha ↦ by split_ifs <;> simp [hp a ha],
      ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [p.apply_ne_top a]]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have hmem : f a ∈ S.image f := Finset.mem_image_of_mem f ha
  refine (Finset.sum_eq_single (f a) (fun y _ hy ↦ ?_) (fun h ↦ absurd hmem h)).trans (by simp)
  simp [hy]

private lemma sum_pmf_fintype_toReal_eq_one {α : Type*} [Fintype α] (π : PMF α) :
    ∑ s : α, (π s).toReal = 1 := by
  have h1 : ∑ s : α, π s = 1 := (tsum_fintype π).symm.trans π.tsum_coe
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum (fun s _ ↦ π.apply_ne_top s), ENNReal.toReal_one] at h2

private lemma integrable_of_summable_nonneg_mul {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) {g : α → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hs : Summable fun x ↦ μ.real {x} * g x) (hm : ∀ x, μ {x} ≠ ∞) : Integrable g μ := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  have hterm (x : α) : ‖g x‖ₑ * μ {x} = ENNReal.ofReal (μ.real {x} * g x) := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg0 x), mul_comm, Measure.real_def,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hm x)]
  simp_rw [hterm]
  have hsum := (ENNReal.ofReal_tsum_of_nonneg (f := fun x ↦ μ.real {x} * g x)
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x)) hs).symm
  rw [hsum]
  exact ENNReal.ofReal_lt_top

/-- Slater linear-drift bound: under strict-interior slack `δ`, the arrival, virtual-power, and
optimal back-pressure terms satisfy the `-δ * queueL1Norm q` upper bound. -/
lemma D2DNetwork.linear_lyapunov_bracket_le {N S_card M : ℕ} (net : D2DNetwork N S_card M)
    {π : Fin S_card → ℝ} (hπ : ∀ s, 0 ≤ π s) {lam : Fin N → ℝ}
    (δ : ℝ) (rp : StationaryRandomizedPolicy N S_card M)
    (hown : ∀ i, lam i + δ ≤ net.stationaryOwnService π rp i)
    (hrel : ∀ i, net.stationaryRelayArrival π rp i + δ ≤ net.stationaryRelayService π rp i)
    (hpow : ∀ i, net.stationaryPower π rp i + δ ≤ net.avgPowerLimit i)
    {q : QueueBacklog N} (hq : q.Nonneg) :
    ∑ i : Fin N, q.ownQ i * lam i - ∑ i : Fin N, q.virtQ i * net.avgPowerLimit i -
      ∑ s : Fin S_card, π s * net.backpressureWeight q s (net.optScheduleIdx q s) ≤
      -δ * queueL1Norm q := by
  rcases (QueueBacklog.nonneg_iff q).mp hq with ⟨hq1, hq2, hq3⟩
  have hbp := net.sum_stationary_backpressureWeight_ge hπ rp q
  have hcomb :
      ∑ i : Fin N, q.ownQ i * lam i - ∑ i : Fin N, q.virtQ i * net.avgPowerLimit i -
        ∑ i : Fin N, (q.ownQ i * net.stationaryOwnService π rp i +
          q.relayQ i * (net.stationaryRelayService π rp i - net.stationaryRelayArrival π rp i) -
          q.virtQ i * net.stationaryPower π rp i) ≤ -δ * queueL1Norm q := by
    rw [queueL1Norm_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : q.ownQ i * (lam i - net.stationaryOwnService π rp i) ≤ q.ownQ i * (-δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hown i]) (hq1 i)
    have h2 : q.relayQ i * δ ≤
        q.relayQ i * (net.stationaryRelayService π rp i - net.stationaryRelayArrival π rp i) :=
      mul_le_mul_of_nonneg_left (by linarith [hrel i]) (hq2 i)
    have h3 : q.virtQ i * δ ≤ q.virtQ i * (net.avgPowerLimit i - net.stationaryPower π rp i) :=
      mul_le_mul_of_nonneg_left (by linarith [hpow i]) (hq3 i)
    linarith
  linarith

/-! ### 1. One-step online IID policy kernel (`\Delta_{IID}^o`, Eq. 14) & Lemma 1 -/

section OneStepOnlineIID

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- Finite support box `Finset.univ ×ˢ dnet.jointArrivalBox` for single-slot `(s, a)` outcomes. -/
def DiscreteD2DNetwork.slotOutcomeSupport : Finset (Fin S_card × (Fin N → ℕ)) :=
  Finset.univ ×ˢ dnet.jointArrivalBox

lemma DiscreteD2DNetwork.mem_slotOutcomeSupport_iff (sa : Fin S_card × (Fin N → ℕ)) :
    sa ∈ dnet.slotOutcomeSupport ↔ sa.2 ∈ dnet.jointArrivalBox := by
  simp [slotOutcomeSupport]

/-- Joint single-slot distribution of IID topology `s ~ π` and independent exogenous arrivals
`a ~ jointArrivalPMF arr harr`. -/
noncomputable def DiscreteD2DNetwork.slotOutcomePMF (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    PMF (Fin S_card × (Fin N → ℕ)) :=
  PMF.bind π fun s ↦ (dnet.jointArrivalPMF arr harr).map (fun a ↦ (s, a))

@[simp]
lemma DiscreteD2DNetwork.slotOutcomePMF_apply (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (s : Fin S_card) (a : Fin N → ℕ) :
    dnet.slotOutcomePMF π arr harr (s, a) = π s * dnet.jointArrivalPMF arr harr a := by
  rw [slotOutcomePMF, PMF.bind_apply, tsum_fintype]
  have hterm (s' : Fin S_card) :
      ((dnet.jointArrivalPMF arr harr).map (fun a' ↦ (s', a'))) (s, a) =
        if s' = s then dnet.jointArrivalPMF arr harr a else 0 := by
    rw [PMF.map_apply]
    by_cases hs : s' = s
    · subst hs
      simp only [↓reduceIte]
      rw [tsum_eq_single a]
      · simp
      · intro a' ha'; simp [ha'.symm]
    · simp only [hs, ↓reduceIte]
      exact tsum_eq_zero_iff.mpr fun a' ↦ by simp [Ne.symm hs]
  simp_rw [hterm]
  simp

lemma DiscreteD2DNetwork.slotOutcomePMF_eq_zero_of_notMem (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∀ sa ∉ dnet.slotOutcomeSupport, dnet.slotOutcomePMF π arr harr sa = 0 := by
  rintro ⟨s, a⟩ hsa
  rw [dnet.slotOutcomePMF_apply]
  have ha : a ∉ dnet.jointArrivalBox := by simpa [slotOutcomeSupport] using hsa
  simp [dnet.jointArrivalPMF_apply, ha]

lemma DiscreteD2DNetwork.sum_slotOutcomeSupport_toReal_eq_one (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ sa ∈ dnet.slotOutcomeSupport, (dnet.slotOutcomePMF π arr harr sa).toReal = 1 := by
  rw [slotOutcomeSupport, Finset.sum_product]
  simp_rw [slotOutcomePMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
    dnet.sum_jointArrivalBox_toReal_eq_one harr, mul_one, sum_pmf_fintype_toReal_eq_one]

/-- Single-slot transition distribution on `DiscreteQueueBacklog N` induced by the greedy online
IID back-pressure policy `\Delta_{IID}^o`. -/
noncomputable def DiscreteD2DNetwork.onlineIIDOneStepPMF (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d : DiscreteQueueBacklog N) : PMF (DiscreteQueueBacklog N) :=
  (dnet.slotOutcomePMF π arr harr).map fun sa ↦
    dnet.stepSplit d sa.1 (dnet.toD2DNetwork.optScheduleIdx d.toQueueBacklog sa.1)
      (optOwnBSIndicator d.toQueueBacklog) sa.2

lemma DiscreteD2DNetwork.onlineIIDOneStepPMF_def (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    dnet.onlineIIDOneStepPMF π arr harr = fun d ↦
      (dnet.slotOutcomePMF π arr harr).map fun sa ↦
        dnet.stepSplit d sa.1 (dnet.toD2DNetwork.optScheduleIdx d.toQueueBacklog sa.1)
          (optOwnBSIndicator d.toQueueBacklog) sa.2 := by rfl

/-- Markov kernel `\Delta_{IID}^o` on `DiscreteQueueBacklog N` under IID topology `π` and
independent bounded arrivals `arr`. -/
noncomputable def DiscreteD2DNetwork.onlineIIDOneStepKernel (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    Kernel (DiscreteQueueBacklog N) (DiscreteQueueBacklog N) :=
  Kernel.ofPMF (dnet.onlineIIDOneStepPMF π arr harr)

instance instIsMarkovKernelOnlineIIDOneStepKernel (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    IsMarkovKernel (dnet.onlineIIDOneStepKernel π arr harr) := by
  rw [DiscreteD2DNetwork.onlineIIDOneStepKernel]
  infer_instance

lemma DiscreteD2DNetwork.onlineIIDOneStepKernel_apply (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d : DiscreteQueueBacklog N) :
    dnet.onlineIIDOneStepKernel π arr harr d =
      (dnet.onlineIIDOneStepPMF π arr harr d).toMeasure :=
  Kernel.ofPMF_apply _ d

lemma DiscreteD2DNetwork.onlineIIDOneStepKernel_real_singleton (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d y : DiscreteQueueBacklog N) :
    (dnet.onlineIIDOneStepKernel π arr harr d).real {y} =
      (dnet.onlineIIDOneStepPMF π arr harr d y).toReal := by
  rw [Measure.real_def, onlineIIDOneStepKernel, Kernel.ofPMF_apply_singleton]

lemma DiscreteD2DNetwork.summable_onlineIIDOneStepKernel_mul (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d : DiscreteQueueBacklog N) (F : DiscreteQueueBacklog N → ℝ) :
    Summable fun y : DiscreteQueueBacklog N ↦
      (dnet.onlineIIDOneStepKernel π arr harr d).real {y} * F y := by
  simp_rw [dnet.onlineIIDOneStepKernel_real_singleton]
  exact summable_pmf_map_mul (dnet.slotOutcomePMF_eq_zero_of_notMem π arr harr) _ F

lemma DiscreteD2DNetwork.tsum_onlineIIDOneStepKernel_mul_eq (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d : DiscreteQueueBacklog N) (F : DiscreteQueueBacklog N → ℝ) :
    ∑' y : DiscreteQueueBacklog N,
        (dnet.onlineIIDOneStepKernel π arr harr d).real {y} * F y =
      ∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
        (π s).toReal * (dnet.jointArrivalPMF arr harr a).toReal *
          F (dnet.stepSplit d s (dnet.toD2DNetwork.optScheduleIdx d.toQueueBacklog s)
            (optOwnBSIndicator d.toQueueBacklog) a) := by
  simp_rw [dnet.onlineIIDOneStepKernel_real_singleton]
  rw [onlineIIDOneStepPMF_def,
    tsum_pmf_map_mul_eq (dnet.slotOutcomePMF_eq_zero_of_notMem π arr harr),
    slotOutcomeSupport, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [dnet.slotOutcomePMF_apply, ENNReal.toReal_mul]

private lemma expected_slot_drift_eq {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)
    (π : PMF (Fin S_card)) (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d0 : DiscreteQueueBacklog N) :
    ∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
      (π s).toReal * (dnet.jointArrivalPMF arr harr a).toReal *
        (∑ i : Fin N, (d0.1 i : ℝ) * (a i : ℝ) -
          ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
          dnet.toD2DNetwork.backpressureWeight d0.toQueueBacklog s
            (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog s)) =
      ∑ i : Fin N, d0.toQueueBacklog.ownQ i * dnet.arrivalMean arr i -
        ∑ i : Fin N, d0.toQueueBacklog.virtQ i * dnet.toD2DNetwork.avgPowerLimit i -
        ∑ s : Fin S_card, (π s).toReal * dnet.toD2DNetwork.backpressureWeight d0.toQueueBacklog s
          (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog s) := by
  let net := dnet.toD2DNetwork
  let q0 := d0.toQueueBacklog
  have harr_in : ∑ a ∈ dnet.jointArrivalBox, (dnet.jointArrivalPMF arr harr a).toReal *
      (∑ i : Fin N, (d0.1 i : ℝ) * (a i : ℝ)) =
      ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [← mul_assoc, mul_comm (dnet.jointArrivalPMF arr harr _).toReal (d0.1 i : ℝ),
      mul_assoc, ← Finset.mul_sum, dnet.sum_jointArrivalBox_mul_coord_eq_arrivalMean harr i]
    simp [q0]
  have h1 : (∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
      (π s).toReal * (dnet.jointArrivalPMF arr harr a).toReal *
        ∑ i : Fin N, (d0.1 i : ℝ) * (a i : ℝ)) =
      ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i := by
    simp_rw [mul_assoc, ← Finset.mul_sum, harr_in, ← Finset.sum_mul,
      sum_pmf_fintype_toReal_eq_one π, one_mul]
  have h2 : (∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
      (π s).toReal * (dnet.jointArrivalPMF arr harr a).toReal *
        ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ)) =
      ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, dnet.sum_jointArrivalBox_toReal_eq_one harr,
      mul_one, sum_pmf_fintype_toReal_eq_one π, one_mul]
    simp [q0, net]
  have h3 : (∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
      (π s).toReal * (dnet.jointArrivalPMF arr harr a).toReal *
        net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) =
      ∑ s : Fin S_card, (π s).toReal * net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, dnet.sum_jointArrivalBox_toReal_eq_one harr, mul_one]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, h3]

/-- **Lemma 1 (`\Delta_{IID}^o` stability):** Under IID topology `π` and bounded exogenous
arrivals `arr`, if `dnet.arrivalMean arr` lies in the strict interior `\Lambda_{IID}^\circ`,
then the one-step online IID queue Markov kernel `onlineIIDOneStepKernel` is stable. -/
theorem DiscreteD2DNetwork.isQueueChainStable_onlineIIDOneStep (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (hstab : dnet.toD2DNetwork.IsInteriorStabilizable (fun s ↦ (π s).toReal)
      (dnet.arrivalMean arr)) :
    IsQueueChainStable (dnet.onlineIIDOneStepKernel π arr harr) id := by
  let net := dnet.toD2DNetwork
  let πReal : Fin S_card → ℝ := fun s ↦ (π s).toReal
  have hπ0 : ∀ s, 0 ≤ πReal s := fun _ ↦ ENNReal.toReal_nonneg
  rcases (D2DNetwork.isInteriorStabilizable_iff net πReal (dnet.arrivalMean arr)).mp hstab with
    ⟨-, δ, rp, hδ, hown, hrel, hpow⟩
  refine isQueueChainStable_of_linear_lyapunov_drift
    (dnet.onlineIIDOneStepKernel π arr harr) id (fun d ↦ Set.finite_singleton d)
    (mul_pos two_pos hδ) net.oneStepDriftConst_nonneg
    (fun d ↦ dnet.summable_onlineIIDOneStepKernel_mul π arr harr d _) fun d ↦ ?_
  dsimp only [id_eq]
  let q := d.toQueueBacklog
  rw [dnet.tsum_onlineIIDOneStepKernel_mul_eq π arr harr d fun y ↦ lyapunovSumSq y.toQueueBacklog]
  have hstep (s : Fin S_card) {a : Fin N → ℕ} (ha : a ∈ dnet.jointArrivalBox) :
      lyapunovSumSq (dnet.stepSplit d s (net.optScheduleIdx q s)
        (optOwnBSIndicator q) a).toQueueBacklog ≤
        lyapunovSumSq q + net.oneStepDriftConst + 2 * (∑ i : Fin N, (d.1 i : ℝ) * (a i : ℝ) -
          ∑ i : Fin N, (d.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
          net.backpressureWeight q s (net.optScheduleIdx q s)) := by
    rw [dnet.toQueueBacklog_stepSplit]
    have ha_le := (dnet.mem_jointArrivalBox_iff a).mp ha
    have ha_r : ∀ i, (a i : ℝ) ≤ net.aMax := fun i ↦ by
      dsimp only [net]; rw [dnet.toD2DNetwork_aMax]; exact_mod_cast ha_le i
    have h1 := net.lyapunovSumSq_queueStepSplit_sub_le (a := fun i ↦ (a i : ℝ))
      d.toQueueBacklog_nonneg s (net.optScheduleIdx q s) (optOwnBSIndicator q)
      (fun _ ↦ Nat.cast_nonneg _) ha_r
    rw [net.backpressureWeightSplit_optOwnBSIndicator] at h1
    dsimp only [q, net] at h1 ⊢
    simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_virtQ,
      DiscreteD2DNetwork.toD2DNetwork_avgPowerLimit] at h1
    linarith
  have hsum_le :
      (∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
        πReal s * (dnet.jointArrivalPMF arr harr a).toReal *
          lyapunovSumSq (dnet.stepSplit d s (net.optScheduleIdx q s)
            (optOwnBSIndicator q) a).toQueueBacklog) ≤
        ∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
          πReal s * (dnet.jointArrivalPMF arr harr a).toReal *
            (lyapunovSumSq q + net.oneStepDriftConst + 2 * (∑ i : Fin N, (d.1 i : ℝ) * (a i : ℝ) -
              ∑ i : Fin N, (d.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
              net.backpressureWeight q s (net.optScheduleIdx q s))) :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a ha ↦
      mul_le_mul_of_nonneg_left (hstep s ha) (mul_nonneg (hπ0 s) ENNReal.toReal_nonneg)
  have hconst : (∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
      πReal s * (dnet.jointArrivalPMF arr harr a).toReal *
        (lyapunovSumSq q + net.oneStepDriftConst)) = lyapunovSumSq q + net.oneStepDriftConst := by
    dsimp only [πReal]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, dnet.sum_jointArrivalBox_toReal_eq_one harr,
      mul_one]
    rw [sum_pmf_fintype_toReal_eq_one π, one_mul]
  have hrhs :
      (∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
        πReal s * (dnet.jointArrivalPMF arr harr a).toReal *
          (lyapunovSumSq q + net.oneStepDriftConst + 2 * (∑ i : Fin N, (d.1 i : ℝ) * (a i : ℝ) -
            ∑ i : Fin N, (d.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
            net.backpressureWeight q s (net.optScheduleIdx q s)))) =
        lyapunovSumSq q + net.oneStepDriftConst +
          2 * (∑ i : Fin N, q.ownQ i * dnet.arrivalMean arr i -
            ∑ i : Fin N, q.virtQ i * net.avgPowerLimit i -
            ∑ s : Fin S_card, πReal s * net.backpressureWeight q s (net.optScheduleIdx q s)) := by
    have hsplit : ∀ p r : ℝ,
        p * (lyapunovSumSq q + net.oneStepDriftConst + r) =
          p * (lyapunovSumSq q + net.oneStepDriftConst) + p * r :=
      fun p r ↦ mul_add p (lyapunovSumSq q + net.oneStepDriftConst) r
    simp_rw [hsplit, Finset.sum_add_distrib, hconst, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
    have hdrift := expected_slot_drift_eq dnet π arr harr d
    dsimp only [πReal, q, net] at hdrift ⊢
    rw [hdrift]
  have hbracket := net.linear_lyapunov_bracket_le hπ0 δ rp hown hrel hpow d.toQueueBacklog_nonneg
  linarith

/-- Under any invariant probability distribution `ν` of `onlineIIDOneStepKernel` in the strict
interior `\Lambda_{IID}^\circ`, the expected total transmit power of every MS `i` satisfies the
average power constraint `avgPowerLimit i`. -/
theorem DiscreteD2DNetwork.invariant_expected_totalPower_le (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (hstab : dnet.toD2DNetwork.IsInteriorStabilizable (fun s ↦ (π s).toReal)
      (dnet.arrivalMean arr))
    {ν : Measure (DiscreteQueueBacklog N)} [IsProbabilityMeasure ν]
    (hν : (dnet.onlineIIDOneStepKernel π arr harr).Invariant ν) (i : Fin N) :
    ∑' d : DiscreteQueueBacklog N, ν.real {d} *
      (∑ s : Fin S_card, (π s).toReal *
        dnet.toD2DNetwork.totalPower
          (dnet.toD2DNetwork.optScheduleIdx d.toQueueBacklog s) i) ≤
      dnet.toD2DNetwork.avgPowerLimit i := by
  let net := dnet.toD2DNetwork
  let κ := dnet.onlineIIDOneStepKernel π arr harr
  have hstable := (isQueueChainStable_iff _ _).mp
    (dnet.isQueueChainStable_onlineIIDOneStep π arr harr hstab)
  have hvsumm : Summable fun d : DiscreteQueueBacklog N ↦ ν.real {d} * (d.2.2 i : ℝ) :=
    ((hstable.2.2 ν ‹IsProbabilityMeasure ν› hν).2 i).2.2
  let g : DiscreteQueueBacklog N → ℝ := fun d ↦ (d.2.2 i : ℝ)
  have hg_int : Integrable g ν := integrable_of_summable_nonneg_mul ν
    (fun _ ↦ Nat.cast_nonneg _) hvsumm (fun d ↦ measure_ne_top ν {d})
  have hker_int (d : DiscreteQueueBacklog N) :
      ∫ y, g y ∂(κ d) = max ((d.2.2 i : ℝ) - net.avgPowerLimit i) 0 +
        ∑ s : Fin S_card, (π s).toReal *
          net.totalPower (net.optScheduleIdx d.toQueueBacklog s) i := by
    have hg_int_d : Integrable g (κ d) := integrable_of_summable_nonneg_mul (κ d)
      (fun _ ↦ Nat.cast_nonneg _) (dnet.summable_onlineIIDOneStepKernel_mul π arr harr d g)
      (fun y ↦ measure_ne_top (κ d) {y})
    rw [MeasureTheory.integral_countable hg_int_d]
    simp_rw [smul_eq_mul]
    rw [dnet.tsum_onlineIIDOneStepKernel_mul_eq π arr harr d g]
    have hterm (s : Fin S_card) (a : Fin N → ℕ) :
        g (dnet.stepSplit d s (dnet.toD2DNetwork.optScheduleIdx d.toQueueBacklog s)
          (optOwnBSIndicator d.toQueueBacklog) a) =
          max ((d.2.2 i : ℝ) - net.avgPowerLimit i) 0 +
            net.totalPower (net.optScheduleIdx d.toQueueBacklog s) i := by
      dsimp only [g]
      rw [← DiscreteQueueBacklog.toQueueBacklog_virtQ, dnet.toQueueBacklog_stepSplit,
        D2DNetwork.queueStepSplit_virtQ, D2DNetwork.nextVirtualQueue_apply,
        DiscreteQueueBacklog.toQueueBacklog_virtQ]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum,
      dnet.sum_jointArrivalBox_toReal_eq_one harr, mul_one, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_pmf_fintype_toReal_eq_one π, one_mul]
  let powExp : DiscreteQueueBacklog N → ℝ := fun d ↦
    ∑ s : Fin S_card, (π s).toReal * net.totalPower (net.optScheduleIdx d.toQueueBacklog s) i
  have hpowExp_bdd (d : DiscreteQueueBacklog N) : 0 ≤ powExp d ∧ powExp d ≤ net.pMax := by
    refine ⟨Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (net.totalPower_nonneg _ i), ?_⟩
    calc powExp d ≤ ∑ s : Fin S_card, (π s).toReal * net.pMax :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (net.totalPower_le _ i)
            ENNReal.toReal_nonneg
      _ = net.pMax := by rw [← Finset.sum_mul, sum_pmf_fintype_toReal_eq_one π, one_mul]
  let h : DiscreteQueueBacklog N → ℝ := fun d ↦ powExp d - net.avgPowerLimit i
  have hh_int : Integrable h ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (net.pMax + net.avgPowerLimit i) (Filter.Eventually.of_forall fun d ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h0 := (hpowExp_bdd d).1; have h1 := (hpowExp_bdd d).2
        have ha := net.avgPowerLimit_nonneg i
        constructor <;> dsimp [h] <;> linarith)
  have hdiff_int : Integrable (fun d ↦ (∫ y, g y ∂(κ d)) - g d) ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (net.avgPowerLimit i + net.pMax) (Filter.Eventually.of_forall fun d ↦ by
        rw [Real.norm_eq_abs, hker_int d, abs_le]
        have h1 : (d.2.2 i : ℝ) - net.avgPowerLimit i ≤
            max ((d.2.2 i : ℝ) - net.avgPowerLimit i) 0 := le_max_left _ _
        have h2 : max ((d.2.2 i : ℝ) - net.avgPowerLimit i) 0 ≤ (d.2.2 i : ℝ) :=
          max_le (sub_le_self _ (net.avgPowerLimit_nonneg i)) (Nat.cast_nonneg _)
        have h0 := (hpowExp_bdd d).1; have hp := (hpowExp_bdd d).2
        constructor <;> dsimp [g, powExp] at * <;> linarith)
  have hint_le : ∫ d, h d ∂ν ≤ 0 :=
    (integral_mono hh_int hdiff_int fun d ↦ by
      rw [hker_int d]
      have h1 : (d.2.2 i : ℝ) - net.avgPowerLimit i ≤
          max ((d.2.2 i : ℝ) - net.avgPowerLimit i) 0 := le_max_left _ _
      dsimp [h, g, powExp]; linarith).trans_eq
      (Kernel.integral_sub_eq_zero_of_invariant κ hν hg_int)
  have hpow_int : Integrable powExp ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      net.pMax (Filter.Eventually.of_forall fun d ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpowExp_bdd d).1]; exact (hpowExp_bdd d).2)
  have hint_eq : ∫ d, h d ∂ν = (∫ d, powExp d ∂ν) - net.avgPowerLimit i := by
    simpa [h] using integral_sub hpow_int (integrable_const (net.avgPowerLimit i))
  rw [hint_eq, MeasureTheory.integral_countable hpow_int] at hint_le
  simp_rw [smul_eq_mul] at hint_le
  linarith

end OneStepOnlineIID

/-! ### 2. Deterministic $T$-step stale-backlog trajectory & unnumbered `M_2 / 2` display -/

private lemma abs_max_sub_add_sub_le {x d a B : ℝ} (hx : 0 ≤ x) (hd0 : 0 ≤ d) (hdB : d ≤ B)
    (ha0 : 0 ≤ a) (haB : a ≤ B) :
    |(max (x - d) 0 + a) - x| ≤ B := by
  rw [abs_le]
  have h1 : x - d ≤ max (x - d) 0 := le_max_left _ _
  have h2 : max (x - d) 0 ≤ x := max_le (sub_le_self x hd0) hx
  constructor <;> linarith

private lemma abs_sub_zero_le_of_step_le (f : ℕ → ℝ) (B : ℝ) (t : ℕ)
    (hstep : ∀ m < t, |f (m + 1) - f m| ≤ B) : |f t - f 0| ≤ (t : ℝ) * B := by
  induction t with
  | zero => simp
  | succ m ih =>
    have htri := abs_add_le (f (m + 1) - f m) (f m - f 0)
    rw [sub_add_sub_cancel] at htri
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact htri.trans (add_le_add (hstep m (Nat.lt_succ_self m))
      (ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)) |>.trans_eq (add_comm _ _))

section StaleBacklog

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- One slot of queue evolution from `d` using the stale schedule and cellular split indicator
computed from anchor backlog `d0`. -/
noncomputable def DiscreteD2DNetwork.staleBlockStep (d0 d : DiscreteQueueBacklog N)
    (s : Fin S_card) (a : Fin N → ℕ) : DiscreteQueueBacklog N :=
  dnet.stepSplit d s (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog s)
    (optOwnBSIndicator d0.toQueueBacklog) a

@[simp]
lemma DiscreteD2DNetwork.staleBlockStep_apply (d0 d : DiscreteQueueBacklog N)
    (s : Fin S_card) (a : Fin N → ℕ) :
    dnet.staleBlockStep d0 d s a =
      dnet.stepSplit d s (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog s)
        (optOwnBSIndicator d0.toQueueBacklog) a := by rfl

lemma DiscreteD2DNetwork.staleBlockStep_toQueueBacklog (d0 d : DiscreteQueueBacklog N)
    (s : Fin S_card) (a : Fin N → ℕ) :
    (dnet.staleBlockStep d0 d s a).toQueueBacklog =
      dnet.toD2DNetwork.queueStepSplit d.toQueueBacklog s
        (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog s)
        (optOwnBSIndicator d0.toQueueBacklog) (fun i ↦ (a i : ℝ)) := by
  rw [staleBlockStep_apply, dnet.toQueueBacklog_stepSplit]

/-- Deterministic $T$-step queue trajectory generated by fixing the anchor backlog `d0` in the
back-pressure optimization across slots `t = 0, 1, ...`. -/
noncomputable def DiscreteD2DNetwork.staleBlockTrajectory (d0 : DiscreteQueueBacklog N)
    (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ) : ℕ → DiscreteQueueBacklog N
  | 0 => d0
  | t + 1 => dnet.staleBlockStep d0 (staleBlockTrajectory d0 s a t) (s t) (a t)

@[simp]
lemma DiscreteD2DNetwork.staleBlockTrajectory_zero (d0 : DiscreteQueueBacklog N)
    (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ) :
    dnet.staleBlockTrajectory d0 s a 0 = d0 := by rfl

@[simp]
lemma DiscreteD2DNetwork.staleBlockTrajectory_succ (d0 : DiscreteQueueBacklog N)
    (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ) (t : ℕ) :
    dnet.staleBlockTrajectory d0 s a (t + 1) =
      dnet.staleBlockStep d0 (dnet.staleBlockTrajectory d0 s a t) (s t) (a t) := by rfl

lemma DiscreteD2DNetwork.abs_staleBlockTrajectory_own_sub_le (d0 : DiscreteQueueBacklog N)
    (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ) (t : ℕ)
    (ha : ∀ τ < t, ∀ j, a τ j ≤ dnet.aMaxNat) (i : Fin N) :
    |((dnet.staleBlockTrajectory d0 s a t).1 i : ℝ) - (d0.1 i : ℝ)| ≤
      (t : ℝ) * max dnet.toD2DNetwork.aMax dnet.toD2DNetwork.muMax := by
  let net := dnet.toD2DNetwork
  refine abs_sub_zero_le_of_step_le (fun m ↦ ((dnet.staleBlockTrajectory d0 s a m).1 i : ℝ)) _ t
    fun m hm ↦ ?_
  let dt := dnet.staleBlockTrajectory d0 s a m
  have hcast := congrArg (fun q : QueueBacklog N ↦ q.ownQ i)
    (dnet.staleBlockStep_toQueueBacklog d0 dt (s m) (a m))
  simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ, D2DNetwork.queueStepSplit_ownQ,
    D2DNetwork.nextOwnQueueSplit_apply, sub_sub] at hcast
  rw [staleBlockTrajectory_succ, hcast]
  let dx : ℝ := ∑ j : Fin N, net.rateD2D (s m) (net.optScheduleIdx d0.toQueueBacklog (s m)) i j +
    if optOwnBSIndicator d0.toQueueBacklog i then
      net.rateBS (s m) (net.optScheduleIdx d0.toQueueBacklog (s m)) i
    else 0
  have hdx0 : 0 ≤ dx := add_nonneg (net.sum_rateD2D_out_nonneg _ _ i)
    (by split_ifs <;> [exact net.rateBS_nonneg _ _ i; exact le_rfl])
  have hdx_le : dx ≤ net.muMax := by
    have hsr := net.single_receiver_rate (s m) (net.optScheduleIdx d0.toQueueBacklog (s m)) i
    have hb0 := net.rateBS_nonneg (s m) (net.optScheduleIdx d0.toQueueBacklog (s m)) i
    dsimp [dx]; split_ifs <;> linarith
  have ha_le : (a m i : ℝ) ≤ net.aMax := by
    dsimp only [net]; rw [dnet.toD2DNetwork_aMax]; exact_mod_cast ha m hm i
  exact abs_max_sub_add_sub_le (Nat.cast_nonneg _) hdx0 (hdx_le.trans (le_max_right _ _))
    (Nat.cast_nonneg _) (ha_le.trans (le_max_left _ _))

lemma DiscreteD2DNetwork.abs_staleBlockTrajectory_relay_sub_le (d0 : DiscreteQueueBacklog N)
    (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ) (t : ℕ) (i : Fin N) :
    |((dnet.staleBlockTrajectory d0 s a t).2.1 i : ℝ) - (d0.2.1 i : ℝ)| ≤
      (t : ℝ) * ((N : ℝ) * dnet.toD2DNetwork.muMax + dnet.toD2DNetwork.muMax) := by
  let net := dnet.toD2DNetwork
  refine abs_sub_zero_le_of_step_le (fun m ↦ ((dnet.staleBlockTrajectory d0 s a m).2.1 i : ℝ)) _ t
    fun m _ ↦ ?_
  let dt := dnet.staleBlockTrajectory d0 s a m
  have hcast := congrArg (fun q : QueueBacklog N ↦ q.relayQ i)
    (dnet.staleBlockStep_toQueueBacklog d0 dt (s m) (a m))
  simp only [DiscreteQueueBacklog.toQueueBacklog_relayQ, D2DNetwork.queueStepSplit_relayQ,
    D2DNetwork.nextRelayQueueSplit_apply] at hcast
  rw [staleBlockTrajectory_succ, hcast]
  let dy : ℝ := if optOwnBSIndicator d0.toQueueBacklog i then 0 else
    net.rateBS (s m) (net.optScheduleIdx d0.toQueueBacklog (s m)) i
  let ay : ℝ := ∑ j : Fin N, net.rateD2D (s m) (net.optScheduleIdx d0.toQueueBacklog (s m)) j i
  have hdy0 : 0 ≤ dy := by dsimp [dy]; split_ifs <;> [exact le_rfl; exact net.rateBS_nonneg _ _ i]
  have hdy_le : dy ≤ net.muMax := by
    dsimp [dy]; split_ifs <;> [exact net.muMax_nonneg; exact net.rateBS_le_muMax _ _ i]
  exact abs_max_sub_add_sub_le (Nat.cast_nonneg _) hdy0
    (hdy_le.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) net.muMax_nonneg)))
    (net.sum_rateD2D_in_nonneg _ _ i)
    ((net.sum_rateD2D_in_le _ _ i).trans (le_add_of_nonneg_right net.muMax_nonneg))

lemma DiscreteD2DNetwork.abs_staleBlockTrajectory_virt_sub_le (d0 : DiscreteQueueBacklog N)
    (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ) (t : ℕ) (i : Fin N) :
    |((dnet.staleBlockTrajectory d0 s a t).2.2 i : ℝ) - (d0.2.2 i : ℝ)| ≤
      (t : ℝ) * max (dnet.toD2DNetwork.avgPowerLimit i) dnet.toD2DNetwork.pMax := by
  let net := dnet.toD2DNetwork
  refine abs_sub_zero_le_of_step_le (fun m ↦ ((dnet.staleBlockTrajectory d0 s a m).2.2 i : ℝ)) _ t
    fun m _ ↦ ?_
  let dt := dnet.staleBlockTrajectory d0 s a m
  have hcast := congrArg (fun q : QueueBacklog N ↦ q.virtQ i)
    (dnet.staleBlockStep_toQueueBacklog d0 dt (s m) (a m))
  simp only [DiscreteQueueBacklog.toQueueBacklog_virtQ, D2DNetwork.queueStepSplit_virtQ,
    D2DNetwork.nextVirtualQueue_apply] at hcast
  rw [staleBlockTrajectory_succ, hcast]
  exact abs_max_sub_add_sub_le (Nat.cast_nonneg _) (net.avgPowerLimit_nonneg i) (le_max_left _ _)
    (net.totalPower_nonneg _ i) ((net.totalPower_le _ i).trans (le_max_right _ _))

end StaleBacklog

section PerturbationBound

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

lemma D2DNetwork.backpressureWeightSplit_le_backpressureWeight (q : QueueBacklog N)
    (s : Fin S_card) (k : Fin M) (ownSel : Fin N → Bool) :
    net.backpressureWeightSplit q s k ownSel ≤ net.backpressureWeight q s k := by
  rw [backpressureWeightSplit_apply, backpressureWeight_apply]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ add_le_add le_rfl ?_) _
  refine mul_le_mul_of_nonneg_right ?_ (net.rateBS_nonneg s k i)
  cases ownSel i
  · exact le_max_right _ _
  · exact le_max_left _ _

lemma D2DNetwork.abs_backpressureWeightSplit_sub_le (q1 q2 : QueueBacklog N)
    (s : Fin S_card) (k : Fin M) (ownSel : Fin N → Bool)
    {dx dy du : ℝ} (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy) (hdu0 : 0 ≤ du)
    (hx : ∀ i, |q1.ownQ i - q2.ownQ i| ≤ dx)
    (hy : ∀ i, |q1.relayQ i - q2.relayQ i| ≤ dy)
    (hu : ∀ i, |q1.virtQ i - q2.virtQ i| ≤ du) :
    |net.backpressureWeightSplit q1 s k ownSel - net.backpressureWeightSplit q2 s k ownSel| ≤
      (N : ℝ) * ((dx + dy) * net.muMax + du * net.pMax) := by
  rw [backpressureWeightSplit_apply, backpressureWeightSplit_apply]
  have hdiff :
      ((∑ i : Fin N, ((∑ j ∈ Finset.univ.erase i, (q1.ownQ i - q1.relayQ j) * net.rateD2D s k i j) +
          (if ownSel i then q1.ownQ i else q1.relayQ i) * net.rateBS s k i)) -
        ∑ i : Fin N, q1.virtQ i * net.totalPower k i) -
      ((∑ i : Fin N, ((∑ j ∈ Finset.univ.erase i, (q2.ownQ i - q2.relayQ j) * net.rateD2D s k i j) +
          (if ownSel i then q2.ownQ i else q2.relayQ i) * net.rateBS s k i)) -
        ∑ i : Fin N, q2.virtQ i * net.totalPower k i) =
      ∑ i : Fin N, ((∑ j ∈ Finset.univ.erase i,
          ((q1.ownQ i - q2.ownQ i) - (q1.relayQ j - q2.relayQ j)) * net.rateD2D s k i j) +
        ((if ownSel i then q1.ownQ i else q1.relayQ i) -
          (if ownSel i then q2.ownQ i else q2.relayQ i)) * net.rateBS s k i -
        (q1.virtQ i - q2.virtQ i) * net.totalPower k i) := by
    have hsplit :
        ((∑ i : Fin N,
            ((∑ j ∈ Finset.univ.erase i, (q1.ownQ i - q1.relayQ j) * net.rateD2D s k i j) +
            (if ownSel i then q1.ownQ i else q1.relayQ i) * net.rateBS s k i)) -
          ∑ i : Fin N, q1.virtQ i * net.totalPower k i) -
        ((∑ i : Fin N,
            ((∑ j ∈ Finset.univ.erase i, (q2.ownQ i - q2.relayQ j) * net.rateD2D s k i j) +
            (if ownSel i then q2.ownQ i else q2.relayQ i) * net.rateBS s k i)) -
          ∑ i : Fin N, q2.virtQ i * net.totalPower k i) =
        (∑ i : Fin N,
            ((∑ j ∈ Finset.univ.erase i, (q1.ownQ i - q1.relayQ j) * net.rateD2D s k i j) +
            (if ownSel i then q1.ownQ i else q1.relayQ i) * net.rateBS s k i) -
          ∑ i : Fin N,
            ((∑ j ∈ Finset.univ.erase i, (q2.ownQ i - q2.relayQ j) * net.rateD2D s k i j) +
            (if ownSel i then q2.ownQ i else q2.relayQ i) * net.rateBS s k i)) -
        (∑ i : Fin N, q1.virtQ i * net.totalPower k i -
          ∑ i : Fin N, q2.virtQ i * net.totalPower k i) := by ring
    rw [hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd2d :
        (∑ j ∈ Finset.univ.erase i, (q1.ownQ i - q1.relayQ j) * net.rateD2D s k i j) -
          (∑ j ∈ Finset.univ.erase i, (q2.ownQ i - q2.relayQ j) * net.rateD2D s k i j) =
        ∑ j ∈ Finset.univ.erase i,
          ((q1.ownQ i - q2.ownQ i) - (q1.relayQ j - q2.relayQ j)) * net.rateD2D s k i j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hd2d, show ((if ownSel i then q1.ownQ i else q1.relayQ i) -
        (if ownSel i then q2.ownQ i else q2.relayQ i)) * net.rateBS s k i =
        (if ownSel i then q1.ownQ i else q1.relayQ i) * net.rateBS s k i -
        (if ownSel i then q2.ownQ i else q2.relayQ i) * net.rateBS s k i by ring,
      show (q1.virtQ i - q2.virtQ i) * net.totalPower k i =
        q1.virtQ i * net.totalPower k i - q2.virtQ i * net.totalPower k i by ring]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin N,
        |(∑ j ∈ Finset.univ.erase i,
            ((q1.ownQ i - q2.ownQ i) - (q1.relayQ j - q2.relayQ j)) * net.rateD2D s k i j) +
          ((if ownSel i then q1.ownQ i else q1.relayQ i) -
            (if ownSel i then q2.ownQ i else q2.relayQ i)) * net.rateBS s k i -
          (q1.virtQ i - q2.virtQ i) * net.totalPower k i|
      ≤ ∑ _i : Fin N, ((dx + dy) * net.muMax + du * net.pMax) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hd2d :
            |∑ j ∈ Finset.univ.erase i,
              ((q1.ownQ i - q2.ownQ i) - (q1.relayQ j - q2.relayQ j)) * net.rateD2D s k i j| ≤
              (dx + dy) * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (net.rateD2D_nonneg s k i j)]
          exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hx i) (hy j)))
            (net.rateD2D_nonneg s k i j)
        have hbs :
            |((if ownSel i then q1.ownQ i else q1.relayQ i) -
              (if ownSel i then q2.ownQ i else q2.relayQ i)) * net.rateBS s k i| ≤
              (dx + dy) * net.rateBS s k i := by
          rw [abs_mul, abs_of_nonneg (net.rateBS_nonneg s k i)]
          refine mul_le_mul_of_nonneg_right ?_ (net.rateBS_nonneg s k i)
          cases ownSel i
          · exact (hy i).trans (le_add_of_nonneg_left hdx0)
          · exact (hx i).trans (le_add_of_nonneg_right hdy0)
        have hcomb : (dx + dy) * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j +
            (dx + dy) * net.rateBS s k i ≤ (dx + dy) * net.muMax := by
          rw [← mul_add, net.sum_rateD2D_out_erase_eq, add_comm (∑ j : Fin N, net.rateD2D s k i j)]
          exact mul_le_mul_of_nonneg_left (net.single_receiver_rate s k i) (add_nonneg hdx0 hdy0)
        have hp : |(q1.virtQ i - q2.virtQ i) * net.totalPower k i| ≤ du * net.pMax := by
          rw [abs_mul, abs_of_nonneg (net.totalPower_nonneg k i)]
          exact mul_le_mul (hu i) (net.totalPower_le k i) (net.totalPower_nonneg k i) hdu0
        have htri1 := abs_sub
          ((∑ j ∈ Finset.univ.erase i,
            ((q1.ownQ i - q2.ownQ i) - (q1.relayQ j - q2.relayQ j)) * net.rateD2D s k i j) +
            ((if ownSel i then q1.ownQ i else q1.relayQ i) -
              (if ownSel i then q2.ownQ i else q2.relayQ i)) * net.rateBS s k i)
          ((q1.virtQ i - q2.virtQ i) * net.totalPower k i)
        have htri2 := abs_add_le
          (∑ j ∈ Finset.univ.erase i,
            ((q1.ownQ i - q2.ownQ i) - (q1.relayQ j - q2.relayQ j)) * net.rateD2D s k i j)
          (((if ownSel i then q1.ownQ i else q1.relayQ i) -
            (if ownSel i then q2.ownQ i else q2.relayQ i)) * net.rateBS s k i)
        linarith
    _ = (N : ℝ) * ((dx + dy) * net.muMax + du * net.pMax) := by simp; ring

/-- **Stale-backlog perturbation bound (`M_2 / 2` display, lines 301--305):** for any current
backlog `qt` and anchor backlog `q0` differing by at most `(dx, dy, du)`, both the optimal-at-`qt`
vs. optimal-at-`q0` objective gap and the optimal-at-`qt` vs. stale-evaluated-at-`qt` gap are
bounded linearly in `(dx, dy, du)`. -/
theorem D2DNetwork.backpressureWeight_stale_sub_le (q0 qt : QueueBacklog N) (s : Fin S_card)
    {dx dy du : ℝ} (hdx0 : 0 ≤ dx) (hdy0 : 0 ≤ dy) (hdu0 : 0 ≤ du)
    (hx : ∀ i, |qt.ownQ i - q0.ownQ i| ≤ dx)
    (hy : ∀ i, |qt.relayQ i - q0.relayQ i| ≤ dy)
    (hu : ∀ i, |qt.virtQ i - q0.virtQ i| ≤ du) :
    (net.backpressureWeight qt s (net.optScheduleIdx qt s) -
        net.backpressureWeightSplit q0 s (net.optScheduleIdx q0 s) (optOwnBSIndicator q0) ≤
      (N : ℝ) * ((dx + dy) * net.muMax + du * net.pMax)) ∧
    (net.backpressureWeight qt s (net.optScheduleIdx qt s) -
        net.backpressureWeightSplit qt s (net.optScheduleIdx q0 s) (optOwnBSIndicator q0) ≤
      2 * ((N : ℝ) * ((dx + dy) * net.muMax + du * net.pMax))) := by
  let L := (N : ℝ) * ((dx + dy) * net.muMax + du * net.pMax)
  have h1 : net.backpressureWeight qt s (net.optScheduleIdx qt s) -
      net.backpressureWeightSplit q0 s (net.optScheduleIdx q0 s) (optOwnBSIndicator q0) ≤ L := by
    have hsplit_eq := net.backpressureWeightSplit_optOwnBSIndicator qt s (net.optScheduleIdx qt s)
    have hlip := (le_abs_self _).trans (net.abs_backpressureWeightSplit_sub_le qt q0 s
      (net.optScheduleIdx qt s) (optOwnBSIndicator qt) hdx0 hdy0 hdu0 hx hy hu)
    have hle1 := net.backpressureWeightSplit_le_backpressureWeight q0 s
      (net.optScheduleIdx qt s) (optOwnBSIndicator qt)
    have hopt := net.backpressureWeight_le_optScheduleIdx q0 s (net.optScheduleIdx qt s)
    have h0eq := net.backpressureWeightSplit_optOwnBSIndicator q0 s (net.optScheduleIdx q0 s)
    linarith
  have h2 : net.backpressureWeightSplit q0 s (net.optScheduleIdx q0 s) (optOwnBSIndicator q0) -
      net.backpressureWeightSplit qt s (net.optScheduleIdx q0 s) (optOwnBSIndicator q0) ≤ L :=
    (neg_le_abs _).trans (net.abs_backpressureWeightSplit_sub_le qt q0 s
      (net.optScheduleIdx q0 s) (optOwnBSIndicator q0) hdx0 hdy0 hdu0 hx hy hu) |>.trans_eq
      (by rfl) |> fun h ↦ by linarith
  exact ⟨h1, by linarith⟩

end PerturbationBound

section StaleTrajectoryDrift

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- Uniform quadratic-drift step constant governing the $T^2$ stale-backlog perturbation over a
$T$-slot block. -/
def DiscreteD2DNetwork.staleDriftStepConst : ℝ :=
  let net := dnet.toD2DNetwork
  2 * ((N : ℝ) * max net.aMax net.muMax * net.aMax +
    ∑ i : Fin N, max (net.avgPowerLimit i) net.pMax * net.avgPowerLimit i +
    (N : ℝ) * ((max net.aMax net.muMax + ((N : ℝ) * net.muMax + net.muMax)) * net.muMax +
      (∑ j : Fin N, max (net.avgPowerLimit j) net.pMax) * net.pMax))

lemma DiscreteD2DNetwork.staleDriftStepConst_nonneg : 0 ≤ dnet.staleDriftStepConst := by
  rw [staleDriftStepConst]
  refine mul_nonneg zero_le_two (add_nonneg (add_nonneg ?_ ?_) ?_)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (le_max_of_le_left dnet.toD2DNetwork.aMax_nonneg)) dnet.toD2DNetwork.aMax_nonneg
  · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (le_max_of_le_right dnet.toD2DNetwork.pMax_nonneg) (dnet.toD2DNetwork.avgPowerLimit_nonneg i)
  · refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (add_nonneg
      (le_max_of_le_left dnet.toD2DNetwork.aMax_nonneg)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) dnet.toD2DNetwork.muMax_nonneg)
        dnet.toD2DNetwork.muMax_nonneg)) dnet.toD2DNetwork.muMax_nonneg)
      (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_of_le_right dnet.toD2DNetwork.pMax_nonneg)
        dnet.toD2DNetwork.pMax_nonneg))

/-- Master deterministic $T$-step stale-backlog quadratic Lyapunov drift inequality: bounds
`lyapunovSumSq(staleBlockTrajectory d0 s a T) - lyapunovSumSq d0` in terms of `T`, `T^2`, and
the anchor-backlog back-pressure drift along `(s t, a t)`. -/
theorem DiscreteD2DNetwork.lyapunovSumSq_staleBlockTrajectory_sub_le (d0 : DiscreteQueueBacklog N)
    (T : ℕ) (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ)
    (ha : ∀ t < T, ∀ i, a t i ≤ dnet.aMaxNat) :
    lyapunovSumSq (dnet.staleBlockTrajectory d0 s a T).toQueueBacklog -
        lyapunovSumSq d0.toQueueBacklog ≤
      (T : ℝ) * dnet.toD2DNetwork.oneStepDriftConst + (T : ℝ) ^ 2 * dnet.staleDriftStepConst +
        2 * ∑ t ∈ Finset.range T,
          (∑ i : Fin N, (d0.1 i : ℝ) * (a t i : ℝ) -
            ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
            dnet.toD2DNetwork.backpressureWeight d0.toQueueBacklog (s t)
              (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog (s t))) := by
  let net := dnet.toD2DNetwork
  let q0 := d0.toQueueBacklog
  have hstep (t : ℕ) (ht : t < T) :
      lyapunovSumSq (dnet.staleBlockTrajectory d0 s a (t + 1)).toQueueBacklog -
          lyapunovSumSq (dnet.staleBlockTrajectory d0 s a t).toQueueBacklog ≤
        net.oneStepDriftConst + (t : ℝ) * dnet.staleDriftStepConst +
          2 * (∑ i : Fin N, (d0.1 i : ℝ) * (a t i : ℝ) -
            ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
            net.backpressureWeight q0 (s t) (net.optScheduleIdx q0 (s t))) := by
    let dt := dnet.staleBlockTrajectory d0 s a t
    let qt := dt.toQueueBacklog
    let k0 := net.optScheduleIdx q0 (s t)
    let sel0 := optOwnBSIndicator q0
    have ha_t : ∀ i, (a t i : ℝ) ≤ net.aMax := fun i ↦ by
      dsimp only [net]; rw [dnet.toD2DNetwork_aMax]; exact_mod_cast ha t ht i
    have hlyap := net.lyapunovSumSq_queueStepSplit_sub_le (a := fun i ↦ (a t i : ℝ))
      dt.toQueueBacklog_nonneg (s t) k0 sel0 (fun _ ↦ Nat.cast_nonneg _) ha_t
    rw [staleBlockTrajectory_succ, dnet.staleBlockStep_toQueueBacklog]
    have hown_diff :
        ∑ i : Fin N, qt.ownQ i * (a t i : ℝ) - ∑ i : Fin N, q0.ownQ i * (a t i : ℝ) ≤
          (t : ℝ) * ((N : ℝ) * max net.aMax net.muMax * net.aMax) := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : Fin N, (qt.ownQ i * (a t i : ℝ) - q0.ownQ i * (a t i : ℝ))
          = ∑ i : Fin N, (qt.ownQ i - q0.ownQ i) * (a t i : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ _i : Fin N, ((t : ℝ) * max net.aMax net.muMax) * net.aMax :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul (by
              dsimp only [qt, dt, q0, net]
              rw [DiscreteQueueBacklog.toQueueBacklog_ownQ,
                DiscreteQueueBacklog.toQueueBacklog_ownQ]
              exact (le_abs_self _).trans (dnet.abs_staleBlockTrajectory_own_sub_le d0 s a t
                (fun τ hτ ↦ ha τ (hτ.trans ht)) i))
              (ha_t i) (Nat.cast_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left net.aMax_nonneg))
        _ = (t : ℝ) * ((N : ℝ) * max net.aMax net.muMax * net.aMax) := by simp; ring
    have hvirt_diff :
        ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
            ∑ i : Fin N, qt.virtQ i * net.avgPowerLimit i ≤
          (t : ℝ) * ∑ i : Fin N, max (net.avgPowerLimit i) net.pMax * net.avgPowerLimit i := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i : Fin N, (q0.virtQ i * net.avgPowerLimit i - qt.virtQ i * net.avgPowerLimit i)
          = ∑ i : Fin N, (q0.virtQ i - qt.virtQ i) * net.avgPowerLimit i :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i : Fin N,
              ((t : ℝ) * max (net.avgPowerLimit i) net.pMax) * net.avgPowerLimit i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
              dsimp only [q0, qt, dt, net]
              rw [DiscreteQueueBacklog.toQueueBacklog_virtQ,
                DiscreteQueueBacklog.toQueueBacklog_virtQ]
              have hle := (neg_le_abs _).trans
                (dnet.abs_staleBlockTrajectory_virt_sub_le d0 s a t i)
              linarith)
              (net.avgPowerLimit_nonneg i)
        _ = (t : ℝ) * ∑ i : Fin N, max (net.avgPowerLimit i) net.pMax * net.avgPowerLimit i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let dx : ℝ := (t : ℝ) * max net.aMax net.muMax
    let dy : ℝ := (t : ℝ) * ((N : ℝ) * net.muMax + net.muMax)
    let du : ℝ := (t : ℝ) * ∑ j : Fin N, max (net.avgPowerLimit j) net.pMax
    have hbp_diff :
        net.backpressureWeight q0 (s t) k0 - net.backpressureWeightSplit qt (s t) k0 sel0 ≤
          (t : ℝ) * ((N : ℝ) * ((max net.aMax net.muMax +
            ((N : ℝ) * net.muMax + net.muMax)) * net.muMax +
            (∑ j : Fin N, max (net.avgPowerLimit j) net.pMax) * net.pMax)) := by
      have hlip := (neg_le_abs _).trans (net.abs_backpressureWeightSplit_sub_le qt q0 (s t) k0 sel0
        (mul_nonneg (Nat.cast_nonneg _) (le_max_of_le_left net.aMax_nonneg))
        (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) net.muMax_nonneg) net.muMax_nonneg))
        (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ le_max_of_le_right net.pMax_nonneg))
        (fun i ↦ by
          dsimp only [qt, dt, q0, net]
          rw [DiscreteQueueBacklog.toQueueBacklog_ownQ, DiscreteQueueBacklog.toQueueBacklog_ownQ]
          exact dnet.abs_staleBlockTrajectory_own_sub_le d0 s a t
            (fun τ hτ ↦ ha τ (hτ.trans ht)) i)
        (fun i ↦ by
          dsimp only [qt, dt, q0, net]
          rw [DiscreteQueueBacklog.toQueueBacklog_relayQ,
            DiscreteQueueBacklog.toQueueBacklog_relayQ]
          exact dnet.abs_staleBlockTrajectory_relay_sub_le d0 s a t i)
        (fun i ↦ by
          dsimp only [qt, dt, q0, net]
          rw [DiscreteQueueBacklog.toQueueBacklog_virtQ, DiscreteQueueBacklog.toQueueBacklog_virtQ]
          exact (dnet.abs_staleBlockTrajectory_virt_sub_le d0 s a t i).trans
            (mul_le_mul_of_nonneg_left (Finset.single_le_sum
              (fun _ _ ↦ le_max_of_le_right net.pMax_nonneg) (Finset.mem_univ i))
              (Nat.cast_nonneg _))))
      have h0eq := net.backpressureWeightSplit_optOwnBSIndicator q0 (s t) k0
      have hL : (N : ℝ) * ((dx + dy) * net.muMax + du * net.pMax) =
          (t : ℝ) * ((N : ℝ) * ((max net.aMax net.muMax +
            ((N : ℝ) * net.muMax + net.muMax)) * net.muMax +
            (∑ j : Fin N, max (net.avgPowerLimit j) net.pMax) * net.pMax)) := by
        dsimp [dx, dy, du]; ring
      linarith
    have hstale_eq : (t : ℝ) * dnet.staleDriftStepConst =
        2 * ((t : ℝ) * ((N : ℝ) * max net.aMax net.muMax * net.aMax) +
          (t : ℝ) * ∑ i : Fin N, max (net.avgPowerLimit i) net.pMax * net.avgPowerLimit i +
          (t : ℝ) * ((N : ℝ) * ((max net.aMax net.muMax +
            ((N : ℝ) * net.muMax + net.muMax)) * net.muMax +
            (∑ j : Fin N, max (net.avgPowerLimit j) net.pMax) * net.pMax))) := by
      rw [staleDriftStepConst]; ring
    dsimp only [q0, qt, dt, k0, sel0, net] at hown_diff hvirt_diff hbp_diff hlyap hstale_eq ⊢
    simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ] at hown_diff
    simp only [DiscreteQueueBacklog.toQueueBacklog_virtQ] at hvirt_diff
    simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ,
      DiscreteQueueBacklog.toQueueBacklog_virtQ] at hlyap
    simp only [DiscreteD2DNetwork.toD2DNetwork_avgPowerLimit]
      at hvirt_diff hbp_diff hstale_eq hlyap
    linarith
  calc lyapunovSumSq (dnet.staleBlockTrajectory d0 s a T).toQueueBacklog -
        lyapunovSumSq d0.toQueueBacklog
      = ∑ t ∈ Finset.range T,
          (lyapunovSumSq (dnet.staleBlockTrajectory d0 s a (t + 1)).toQueueBacklog -
            lyapunovSumSq (dnet.staleBlockTrajectory d0 s a t).toQueueBacklog) := by
        rw [Finset.sum_range_sub
          (fun t ↦ lyapunovSumSq (dnet.staleBlockTrajectory d0 s a t).toQueueBacklog) T]
        simp
    _ ≤ ∑ t ∈ Finset.range T,
          (net.oneStepDriftConst + (t : ℝ) * dnet.staleDriftStepConst +
            2 * (∑ i : Fin N, (d0.1 i : ℝ) * (a t i : ℝ) -
              ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
              net.backpressureWeight q0 (s t) (net.optScheduleIdx q0 (s t)))) :=
        Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
    _ ≤ (T : ℝ) * net.oneStepDriftConst + (T : ℝ) ^ 2 * dnet.staleDriftStepConst +
          2 * ∑ t ∈ Finset.range T,
            (∑ i : Fin N, (d0.1 i : ℝ) * (a t i : ℝ) -
              ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
              net.backpressureWeight q0 (s t) (net.optScheduleIdx q0 (s t))) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have hquad : ∑ t ∈ Finset.range T, (t : ℝ) * dnet.staleDriftStepConst ≤
            (T : ℝ) ^ 2 * dnet.staleDriftStepConst := by
          calc ∑ t ∈ Finset.range T, (t : ℝ) * dnet.staleDriftStepConst
              ≤ ∑ _t ∈ Finset.range T, (T : ℝ) * dnet.staleDriftStepConst :=
                Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (Finset.mem_range.mp ht).le) dnet.staleDriftStepConst_nonneg
            _ = (T : ℝ) ^ 2 * dnet.staleDriftStepConst := by simp; ring
        linarith

end StaleTrajectoryDrift

/-! ### 3. $T$-step online IID policy kernel (`\Delta_{IID}^T`, Eq. 16) & Lemma 2 -/

section TStepOnlineIID

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- Finite support cube of `T`-step IID `(s, a)` block trajectories. -/
def DiscreteD2DNetwork.blockOutcomeSupport (T : ℕ) :
    Finset (Fin T → Fin S_card × (Fin N → ℕ)) :=
  Fintype.piFinset fun _ : Fin T ↦ dnet.slotOutcomeSupport

lemma DiscreteD2DNetwork.mem_blockOutcomeSupport_iff {T : ℕ}
    (x : Fin T → Fin S_card × (Fin N → ℕ)) :
    x ∈ dnet.blockOutcomeSupport T ↔ ∀ t : Fin T, (x t).2 ∈ dnet.jointArrivalBox := by
  simp [blockOutcomeSupport, Fintype.mem_piFinset, slotOutcomeSupport]

private lemma sum_slotOutcomeSupport_ennreal_eq_one (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ p ∈ dnet.slotOutcomeSupport, π p.1 * dnet.jointArrivalPMF arr harr p.2 = 1 := by
  rw [DiscreteD2DNetwork.slotOutcomeSupport, Finset.sum_product]
  have h1 : ∑ a ∈ dnet.jointArrivalBox, dnet.jointArrivalPMF arr harr a = 1 := by
    have hts := (dnet.jointArrivalPMF arr harr).tsum_coe
    rwa [tsum_eq_sum (s := dnet.jointArrivalBox) fun a ha ↦ by
      simp [dnet.jointArrivalPMF_apply, ha]] at hts
  have h2 : ∑ s : Fin S_card, π s = 1 := (tsum_fintype π).symm.trans π.tsum_coe
  simp_rw [← Finset.mul_sum, h1, mul_one, h2]

/-- Joint product distribution over `T`-slot IID topology and exogenous arrival blocks
`(Fin T → Fin S_card × (Fin N → ℕ))`. -/
noncomputable def DiscreteD2DNetwork.blockOutcomePMF (T : ℕ) (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    PMF (Fin T → Fin S_card × (Fin N → ℕ)) :=
  PMF.ofFinset
    (fun x ↦ if x ∈ dnet.blockOutcomeSupport T then
      ∏ t : Fin T, π (x t).1 * dnet.jointArrivalPMF arr harr (x t).2 else 0)
    (dnet.blockOutcomeSupport T)
    (by
      have h1 : (∑ x ∈ dnet.blockOutcomeSupport T,
          if x ∈ dnet.blockOutcomeSupport T then
            ∏ t : Fin T, π (x t).1 * dnet.jointArrivalPMF arr harr (x t).2
          else 0) =
          ∑ x ∈ dnet.blockOutcomeSupport T,
            ∏ t : Fin T, π (x t).1 * dnet.jointArrivalPMF arr harr (x t).2 :=
        Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      rw [h1, blockOutcomeSupport,
        ← Finset.prod_univ_sum (t := fun _ : Fin T ↦ dnet.slotOutcomeSupport)
          (f := fun _ p ↦ π p.1 * dnet.jointArrivalPMF arr harr p.2)]
      exact Finset.prod_eq_one fun _ _ ↦ sum_slotOutcomeSupport_ennreal_eq_one dnet π arr harr)
    (fun x hx ↦ by simp [hx])

lemma DiscreteD2DNetwork.blockOutcomePMF_apply (T : ℕ) (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (x : Fin T → Fin S_card × (Fin N → ℕ)) :
    dnet.blockOutcomePMF T π arr harr x =
      if x ∈ dnet.blockOutcomeSupport T then
        ∏ t : Fin T, π (x t).1 * dnet.jointArrivalPMF arr harr (x t).2
      else 0 := by
  simp [blockOutcomePMF]

lemma DiscreteD2DNetwork.blockOutcomePMF_eq_zero_of_notMem (T : ℕ) (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∀ x ∉ dnet.blockOutcomeSupport T, dnet.blockOutcomePMF T π arr harr x = 0 := by
  intro x hx
  simp [blockOutcomePMF_apply, hx]

lemma DiscreteD2DNetwork.blockOutcomePMF_toReal_of_mem {T : ℕ} (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    {x : Fin T → Fin S_card × (Fin N → ℕ)} (hx : x ∈ dnet.blockOutcomeSupport T) :
    (dnet.blockOutcomePMF T π arr harr x).toReal =
      ∏ t : Fin T, (π (x t).1).toReal * (dnet.jointArrivalPMF arr harr (x t).2).toReal := by
  simp only [blockOutcomePMF_apply, hx, ↓reduceIte, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun t _ ↦ ENNReal.toReal_mul

lemma DiscreteD2DNetwork.sum_blockOutcomeSupport_toReal_eq_one (T : ℕ) (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ x ∈ dnet.blockOutcomeSupport T, (dnet.blockOutcomePMF T π arr harr x).toReal = 1 := by
  have h1 : (∑ x ∈ dnet.blockOutcomeSupport T, (dnet.blockOutcomePMF T π arr harr x).toReal) =
      ∑ x ∈ dnet.blockOutcomeSupport T,
        ∏ t : Fin T, (π (x t).1).toReal * (dnet.jointArrivalPMF arr harr (x t).2).toReal :=
    Finset.sum_congr rfl fun x hx ↦ dnet.blockOutcomePMF_toReal_of_mem π arr harr hx
  rw [h1, blockOutcomeSupport,
    ← Finset.prod_univ_sum (t := fun _ : Fin T ↦ dnet.slotOutcomeSupport)
      (f := fun _ p ↦ (π p.1).toReal * (dnet.jointArrivalPMF arr harr p.2).toReal)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [slotOutcomeSupport, Finset.sum_product]
  simp_rw [← Finset.mul_sum, dnet.sum_jointArrivalBox_toReal_eq_one harr, mul_one,
    sum_pmf_fintype_toReal_eq_one]

/-- Marginal single-step expectation identity for any additive functional `∑ t : Fin T, f t (x t)`
under the `T`-slot IID product distribution `blockOutcomePMF`. -/
theorem DiscreteD2DNetwork.sum_blockOutcomePMF_mul_sum_eq (T : ℕ) (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (f : Fin T → (Fin S_card × (Fin N → ℕ)) → ℝ) :
    ∑ x ∈ dnet.blockOutcomeSupport T,
        (dnet.blockOutcomePMF T π arr harr x).toReal * (∑ t : Fin T, f t (x t)) =
      ∑ t : Fin T, ∑ s : Fin S_card, ∑ a ∈ dnet.jointArrivalBox,
        (π s).toReal * (dnet.jointArrivalPMF arr harr a).toReal * f t (s, a) := by
  classical
  have hswap :
      ∑ x ∈ dnet.blockOutcomeSupport T,
          (dnet.blockOutcomePMF T π arr harr x).toReal * (∑ t : Fin T, f t (x t)) =
        ∑ t₀ : Fin T, ∑ x ∈ dnet.blockOutcomeSupport T,
          (dnet.blockOutcomePMF T π arr harr x).toReal * f t₀ (x t₀) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun t₀ _ ↦ ?_
  let w : (Fin S_card × (Fin N → ℕ)) → ℝ :=
    fun p ↦ (π p.1).toReal * (dnet.jointArrivalPMF arr harr p.2).toReal
  have hw_sum : ∑ p ∈ dnet.slotOutcomeSupport, w p = 1 := by
    rw [slotOutcomeSupport, Finset.sum_product]
    simp_rw [w, ← Finset.mul_sum, dnet.sum_jointArrivalBox_toReal_eq_one harr, mul_one,
      sum_pmf_fintype_toReal_eq_one]
  have h1 :
      ∑ x ∈ dnet.blockOutcomeSupport T, (dnet.blockOutcomePMF T π arr harr x).toReal * f t₀ (x t₀) =
        ∑ x ∈ dnet.blockOutcomeSupport T,
          ∏ t : Fin T, (if t = t₀ then w (x t) * f t₀ (x t) else w (x t)) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [dnet.blockOutcomePMF_toReal_of_mem π arr harr hx,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
      simp only [↓reduceIte]
      have hp : (∏ t ∈ Finset.univ.erase t₀,
          if t = t₀ then w (x t) * f t₀ (x t) else w (x t)) =
          ∏ t ∈ Finset.univ.erase t₀, w (x t) :=
        Finset.prod_congr rfl fun t ht ↦ by simp [Finset.ne_of_mem_erase ht]
      rw [hp]; dsimp [w]; ring
  rw [h1, blockOutcomeSupport,
    ← Finset.prod_univ_sum (t := fun _ : Fin T ↦ dnet.slotOutcomeSupport)
      (f := fun t p ↦ if t = t₀ then w p * f t₀ p else w p),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  have hrest : (∏ t ∈ Finset.univ.erase t₀,
      ∑ p ∈ dnet.slotOutcomeSupport, if t = t₀ then w p * f t₀ p else w p) = 1 :=
    Finset.prod_eq_one fun t ht ↦ by simpa [Finset.ne_of_mem_erase ht] using hw_sum
  rw [hrest, one_mul]
  simp only [↓reduceIte, slotOutcomeSupport, Finset.sum_product]
  rfl

/-- Prefix evolution of `staleBlockTrajectory` driven by a finite `Fin T`-indexed block of slot
outcomes `(s, a)`. -/
noncomputable def DiscreteD2DNetwork.staleBlockPrefix (d0 : DiscreteQueueBacklog N)
    {T : ℕ} (x : Fin T → Fin S_card × (Fin N → ℕ)) : ℕ → DiscreteQueueBacklog N
  | 0 => d0
  | t + 1 =>
    if ht : t < T then
      dnet.staleBlockStep d0 (staleBlockPrefix d0 x t) (x ⟨t, ht⟩).1 (x ⟨t, ht⟩).2
    else staleBlockPrefix d0 x t

@[simp]
lemma DiscreteD2DNetwork.staleBlockPrefix_zero (d0 : DiscreteQueueBacklog N)
    {T : ℕ} (x : Fin T → Fin S_card × (Fin N → ℕ)) :
    dnet.staleBlockPrefix d0 x 0 = d0 := by rfl

@[simp]
lemma DiscreteD2DNetwork.staleBlockPrefix_succ (d0 : DiscreteQueueBacklog N)
    {T : ℕ} (x : Fin T → Fin S_card × (Fin N → ℕ)) (t : ℕ) :
    dnet.staleBlockPrefix d0 x (t + 1) =
      if ht : t < T then
        dnet.staleBlockStep d0 (dnet.staleBlockPrefix d0 x t) (x ⟨t, ht⟩).1 (x ⟨t, ht⟩).2
      else dnet.staleBlockPrefix d0 x t := by rfl

private lemma staleBlockPrefix_eq_trajectory {N S_card M : ℕ}
    (dnet : DiscreteD2DNetwork N S_card M) (d0 : DiscreteQueueBacklog N) (s0 : Fin S_card)
    {T : ℕ} (x : Fin T → Fin S_card × (Fin N → ℕ)) {t : ℕ} (ht : t ≤ T) :
    dnet.staleBlockPrefix d0 x t =
      dnet.staleBlockTrajectory d0
        (fun τ ↦ if hτ : τ < T then (x ⟨τ, hτ⟩).1 else s0)
        (fun τ ↦ if hτ : τ < T then (x ⟨τ, hτ⟩).2 else fun _ ↦ 0) t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    have hm : m < T := Nat.lt_of_succ_le ht
    rw [DiscreteD2DNetwork.staleBlockPrefix]
    simp only [hm, ↓reduceDIte, dnet.staleBlockTrajectory_succ]
    rw [ih hm.le]

/-- $T$-step block transition distribution on `DiscreteQueueBacklog N` induced by the stale-backlog
online IID policy `\Delta_{IID}^T`. -/
noncomputable def DiscreteD2DNetwork.onlineIIDTStepPMF (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ)
    (d0 : DiscreteQueueBacklog N) : PMF (DiscreteQueueBacklog N) :=
  (dnet.blockOutcomePMF T π arr harr).map fun x ↦ dnet.staleBlockPrefix d0 x T

lemma DiscreteD2DNetwork.onlineIIDTStepPMF_def (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ) :
    dnet.onlineIIDTStepPMF π arr harr T = fun d0 ↦
      (dnet.blockOutcomePMF T π arr harr).map fun x ↦ dnet.staleBlockPrefix d0 x T := by rfl

/-- $T$-step Markov kernel `\Delta_{IID}^T` on `DiscreteQueueBacklog N` sampled at block
boundaries `KT`. -/
noncomputable def DiscreteD2DNetwork.onlineIIDTStepKernel (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ) :
    Kernel (DiscreteQueueBacklog N) (DiscreteQueueBacklog N) :=
  Kernel.ofPMF (dnet.onlineIIDTStepPMF π arr harr T)

instance instIsMarkovKernelOnlineIIDTStepKernel (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ) :
    IsMarkovKernel (dnet.onlineIIDTStepKernel π arr harr T) := by
  rw [DiscreteD2DNetwork.onlineIIDTStepKernel]
  infer_instance

lemma DiscreteD2DNetwork.onlineIIDTStepKernel_apply (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ)
    (d0 : DiscreteQueueBacklog N) :
    dnet.onlineIIDTStepKernel π arr harr T d0 =
      (dnet.onlineIIDTStepPMF π arr harr T d0).toMeasure :=
  Kernel.ofPMF_apply _ d0

lemma DiscreteD2DNetwork.onlineIIDTStepKernel_real_singleton (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ)
    (d0 y : DiscreteQueueBacklog N) :
    (dnet.onlineIIDTStepKernel π arr harr T d0).real {y} =
      (dnet.onlineIIDTStepPMF π arr harr T d0 y).toReal := by
  rw [Measure.real_def, onlineIIDTStepKernel, Kernel.ofPMF_apply_singleton]

lemma DiscreteD2DNetwork.summable_onlineIIDTStepKernel_mul (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ)
    (d0 : DiscreteQueueBacklog N) (F : DiscreteQueueBacklog N → ℝ) :
    Summable fun y : DiscreteQueueBacklog N ↦
      (dnet.onlineIIDTStepKernel π arr harr T d0).real {y} * F y := by
  simp_rw [dnet.onlineIIDTStepKernel_real_singleton]
  exact summable_pmf_map_mul (dnet.blockOutcomePMF_eq_zero_of_notMem T π arr harr) _ F

lemma DiscreteD2DNetwork.tsum_onlineIIDTStepKernel_mul_eq (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) (T : ℕ)
    (d0 : DiscreteQueueBacklog N) (F : DiscreteQueueBacklog N → ℝ) :
    ∑' y : DiscreteQueueBacklog N,
        (dnet.onlineIIDTStepKernel π arr harr T d0).real {y} * F y =
      ∑ x ∈ dnet.blockOutcomeSupport T,
        (dnet.blockOutcomePMF T π arr harr x).toReal *
          F (dnet.staleBlockPrefix d0 x T) := by
  simp_rw [dnet.onlineIIDTStepKernel_real_singleton]
  rw [onlineIIDTStepPMF_def]
  exact tsum_pmf_map_mul_eq (dnet.blockOutcomePMF_eq_zero_of_notMem T π arr harr) _ F

/-- **Lemma 2 (`\Delta_{IID}^T` stability):** For any positive block length `0 < T`, IID topology
`π`, and bounded arrivals `arr`, if `dnet.arrivalMean arr` lies in the strict interior
`\Lambda_{IID}^\circ`, then the $T$-step stale-backlog kernel `onlineIIDTStepKernel` is stable. -/
theorem DiscreteD2DNetwork.isQueueChainStable_onlineIIDTStep (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) {T : ℕ} (hT : 0 < T)
    (hstab : dnet.toD2DNetwork.IsInteriorStabilizable (fun s ↦ (π s).toReal)
      (dnet.arrivalMean arr)) :
    IsQueueChainStable (dnet.onlineIIDTStepKernel π arr harr T) id := by
  let net := dnet.toD2DNetwork
  let πReal : Fin S_card → ℝ := fun s ↦ (π s).toReal
  have hπ0 : ∀ s, 0 ≤ πReal s := fun _ ↦ ENNReal.toReal_nonneg
  rcases (D2DNetwork.isInteriorStabilizable_iff net πReal (dnet.arrivalMean arr)).mp hstab with
    ⟨-, δ, rp, hδ, hown, hrel, hpow⟩
  obtain ⟨s0, -⟩ := π.support_nonempty
  let C : ℝ := (T : ℝ) * net.oneStepDriftConst + (T : ℝ) ^ 2 * dnet.staleDriftStepConst
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg _) net.oneStepDriftConst_nonneg)
    (mul_nonneg (sq_nonneg _) dnet.staleDriftStepConst_nonneg)
  have hc0 : 0 < 2 * (T : ℝ) * δ := mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hT)) hδ
  refine isQueueChainStable_of_linear_lyapunov_drift
    (dnet.onlineIIDTStepKernel π arr harr T) id (fun d ↦ Set.finite_singleton d)
    hc0 hC0 (fun d0 ↦ dnet.summable_onlineIIDTStepKernel_mul π arr harr T d0 _) fun d0 ↦ ?_
  dsimp only [id_eq]
  let q0 := d0.toQueueBacklog
  rw [dnet.tsum_onlineIIDTStepKernel_mul_eq π arr harr T d0 fun y ↦ lyapunovSumSq y.toQueueBacklog]
  let f : Fin T → (Fin S_card × (Fin N → ℕ)) → ℝ := fun _ sa ↦
    ∑ i : Fin N, (d0.1 i : ℝ) * (sa.2 i : ℝ) -
      ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
      net.backpressureWeight q0 sa.1 (net.optScheduleIdx q0 sa.1)
  have hstep (x : Fin T → Fin S_card × (Fin N → ℕ)) (hx : x ∈ dnet.blockOutcomeSupport T) :
      lyapunovSumSq (dnet.staleBlockPrefix d0 x T).toQueueBacklog ≤
        lyapunovSumSq q0 + C + 2 * ∑ t : Fin T, f t (x t) := by
    let sSeq : ℕ → Fin S_card := fun τ ↦ if hτ : τ < T then (x ⟨τ, hτ⟩).1 else s0
    let aSeq : ℕ → Fin N → ℕ := fun τ ↦ if hτ : τ < T then (x ⟨τ, hτ⟩).2 else fun _ ↦ 0
    rw [staleBlockPrefix_eq_trajectory dnet d0 s0 x le_rfl]
    have ha_bd : ∀ τ < T, ∀ i, aSeq τ i ≤ dnet.aMaxNat := fun τ hτ i ↦ by
      simp only [aSeq, hτ, ↓reduceDIte]
      exact (dnet.mem_jointArrivalBox_iff _).mp
        ((dnet.mem_blockOutcomeSupport_iff x).mp hx ⟨τ, hτ⟩) i
    have hlyap := dnet.lyapunovSumSq_staleBlockTrajectory_sub_le d0 T sSeq aSeq ha_bd
    have hsum_eq :
        (∑ t ∈ Finset.range T,
          (∑ i : Fin N, (d0.1 i : ℝ) * (aSeq t i : ℝ) -
            ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
            net.backpressureWeight q0 (sSeq t) (net.optScheduleIdx q0 (sSeq t)))) =
          ∑ t : Fin T, f t (x t) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [sSeq, aSeq, t.2, f]
    rw [hsum_eq] at hlyap
    linarith
  have hsum_le :
      (∑ x ∈ dnet.blockOutcomeSupport T,
        (dnet.blockOutcomePMF T π arr harr x).toReal *
          lyapunovSumSq (dnet.staleBlockPrefix d0 x T).toQueueBacklog) ≤
        ∑ x ∈ dnet.blockOutcomeSupport T,
          (dnet.blockOutcomePMF T π arr harr x).toReal *
            (lyapunovSumSq q0 + C + 2 * ∑ t : Fin T, f t (x t)) :=
    Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hstep x hx) ENNReal.toReal_nonneg
  have hmarg :
      ∑ x ∈ dnet.blockOutcomeSupport T,
          (dnet.blockOutcomePMF T π arr harr x).toReal * (∑ t : Fin T, f t (x t)) =
        (T : ℝ) * (∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
          ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
          ∑ s : Fin S_card, πReal s * net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) := by
    rw [dnet.sum_blockOutcomePMF_mul_sum_eq T π arr harr f]
    dsimp only [f, q0, net]
    simp_rw [expected_slot_drift_eq dnet π arr harr d0, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    rfl
  have hrhs :
      (∑ x ∈ dnet.blockOutcomeSupport T,
        (dnet.blockOutcomePMF T π arr harr x).toReal *
          (lyapunovSumSq q0 + C + 2 * ∑ t : Fin T, f t (x t))) =
        lyapunovSumSq q0 + C + 2 * (T : ℝ) *
          (∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
            ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
            ∑ s : Fin S_card, πReal s *
              net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) := by
    have hsplit : ∀ p r : ℝ,
        p * (lyapunovSumSq q0 + C + r) = p * (lyapunovSumSq q0 + C) + p * r :=
      fun p r ↦ mul_add p (lyapunovSumSq q0 + C) r
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
      dnet.sum_blockOutcomeSupport_toReal_eq_one T π arr harr, one_mul, mul_left_comm _ (2 : ℝ),
      ← Finset.mul_sum, hmarg]
    ring
  have hbracket := net.linear_lyapunov_bracket_le hπ0 δ rp hown hrel hpow d0.toQueueBacklog_nonneg
  have hmul_b : 2 * (T : ℝ) *
      (∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
        ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
        ∑ s : Fin S_card, πReal s * net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) ≤
      -(2 * (T : ℝ) * δ) * queueL1Norm q0 := by
    calc 2 * (T : ℝ) * _ ≤ 2 * (T : ℝ) * (-δ * queueL1Norm q0) :=
          mul_le_mul_of_nonneg_left hbracket (mul_nonneg zero_le_two (Nat.cast_nonneg _))
      _ = -(2 * (T : ℝ) * δ) * queueL1Norm q0 := by ring
  linarith

end TStepOnlineIID

end Papers.arxiv_1808_03881
