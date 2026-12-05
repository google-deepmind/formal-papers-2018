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

public import Papers.arxiv_1808_03881.Algorithms
public import Papers.arxiv_1808_03881.MixingError
public import Papers.arxiv_1808_03881.OnlineIID

import PaperLib.Probability.MarkovChain.MixingMcDiarmid
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Online Random-Walk Back-Pressure Policy (\Delta_{RW}^T) and Theorem 2

Formalizes Stage 3 of Section IV and Theorem 2 of Soubhik Deb, Prasanna Chaporkar, and Abhay
Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
(`arXiv:1808.03881v1`), under standard Lean axioms: the $T$-step online random-walk
back-pressure kernel `\Delta_{RW}^T` (Eq. 17 / `\label{eq:MaxOptTstepRW}`), back-pressure
comparison bounds (Eqs. 18--19 / `\label{eq:Wcomp2}`), Theorem 2 stability and asymptotic
power-constraint feasibility (using the finite-
horizon block laws and Cesàro mixing deficit `η(T) -> 0` from `MixingError`), and the
concrete `N = 2`, `G = 2` reflected grid walk witness.

## Main declarations

* `DiscreteD2DNetwork.rwBlockNextBacklog`, `DiscreteD2DNetwork.onlineRWTStepPMF`,
  `DiscreteD2DNetwork.onlineRWTStepKernel`: $T$-step stale-backlog online random-walk back-pressure
  Markov kernel `\Delta_{RW}^T` on `DiscreteQueueBacklog N × Fin S_card`.
* `D2DNetwork.backpressureWeight_optScheduleIdx_le`,
  `D2DNetwork.backpressureWeight_optScheduleIdx_eq_of_eq`,
  `D2DNetwork.backpressureWeight_optScheduleIdx_comp_le`: greedy back-pressure bounds and
  Eqs. (18)--(19) comparisons.
* `DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep`,
  `DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep_eventually`,
  `DiscreteD2DNetwork.invariant_expected_totalPower_le_onlineRWTStep`: Theorem 2 stability and
  invariant power-constraint feasibility.
* `jointGridWalk2Fin16`, `isIrreducible_jointGridWalk2Fin16`, `isAperiodic_jointGridWalk2Fin16`,
  `invariant_jointGridWalk2Fin16`, `exists_threshold_isQueueChainStable_witnessDNet`: `N = 2`,
  `G = 2` reflected grid walk instantiation.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section IV:
  - Eq. (17) (`\label{eq:MaxOptTstepRW}`, lines 308--317):
    `DiscreteD2DNetwork.onlineRWTStepPMF`, `DiscreteD2DNetwork.onlineRWTStepKernel`.
  - Eqs. (18)--(19) (`\label{eq:Wcomp2}`, lines 323--337):
    `D2DNetwork.backpressureWeight_optScheduleIdx_eq_of_eq`,
    `D2DNetwork.backpressureWeight_optScheduleIdx_comp_le`.
  - Theorem 2 (`\label{thm:RWoptimal}`, lines 319--347):
    `DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep`,
    `DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep_eventually`,
    `DiscreteD2DNetwork.invariant_expected_totalPower_le_onlineRWTStep`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix Topology

/-! ### 0. Shared PMF and expectation helpers -/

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
      ENNReal.toReal_sum]
    · exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    · intro a _
      split_ifs <;> simp [p.apply_ne_top a]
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

private lemma finite_fst_preimage_singleton {N S_card : ℕ} (d : DiscreteQueueBacklog N) :
    (Prod.fst ⁻¹' {d} : Set (DiscreteQueueBacklog N × Fin S_card)).Finite := by
  refine (Set.finite_range (fun s : Fin S_card ↦ (d, s))).subset ?_
  rintro ⟨d', s⟩ hd
  have hdd : d' = d := hd
  subst hdd
  exact ⟨s, rfl⟩

/-! ### 1. The `T`-step online random-walk policy kernel (`\Delta_{RW}^T`, Eq. 17) -/

section OnlineRWKernel

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- Terminal queue backlog after `T` slots of stale-backlog updates driven by finite-horizon
topology trajectory `σ : Fin (T + 1) → Fin S_card` and arrival block `a : Fin T → Fin N → ℕ`. -/
noncomputable def DiscreteD2DNetwork.rwBlockNextBacklog (d0 : DiscreteQueueBacklog N)
    (s0 : Fin S_card) {T : ℕ} (σ : Fin (T + 1) → Fin S_card) (a : Fin T → Fin N → ℕ) :
    DiscreteQueueBacklog N :=
  dnet.staleBlockTrajectory d0
    (fun τ ↦ if hτ : τ < T then σ ⟨τ, Nat.lt_succ_of_lt hτ⟩ else s0)
    (fun τ ↦ if hτ : τ < T then a ⟨τ, hτ⟩ else fun _ ↦ 0) T

lemma DiscreteD2DNetwork.rwBlockNextBacklog_def (d0 : DiscreteQueueBacklog N)
    (s0 : Fin S_card) {T : ℕ} (σ : Fin (T + 1) → Fin S_card) (a : Fin T → Fin N → ℕ) :
    dnet.rwBlockNextBacklog d0 s0 σ a =
      dnet.staleBlockTrajectory d0
        (fun τ ↦ if hτ : τ < T then σ ⟨τ, Nat.lt_succ_of_lt hτ⟩ else s0)
        (fun τ ↦ if hτ : τ < T then a ⟨τ, hτ⟩ else fun _ ↦ 0) T := by
  rfl

/-- $T$-step block transition distribution on `DiscreteQueueBacklog N × Fin S_card` induced by
the stale-backlog online random-walk back-pressure policy `\Delta_{RW}^T` (Eq. 17). -/
noncomputable def DiscreteD2DNetwork.onlineRWTStepPMF
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (state : DiscreteQueueBacklog N × Fin S_card) :
    PMF (DiscreteQueueBacklog N × Fin S_card) :=
  (dnet.rwBlockOutcomePMF κS T state.2 arr harr).map fun σa ↦
    (dnet.rwBlockNextBacklog state.1 state.2 σa.1 σa.2, σa.1 (Fin.last T))

lemma DiscreteD2DNetwork.onlineRWTStepPMF_def
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    dnet.onlineRWTStepPMF κS T arr harr = fun state ↦
      (dnet.rwBlockOutcomePMF κS T state.2 arr harr).map fun σa ↦
        (dnet.rwBlockNextBacklog state.1 state.2 σa.1 σa.2, σa.1 (Fin.last T)) := by
  rfl

/-- $T$-step Markov kernel `\Delta_{RW}^T` on `DiscreteQueueBacklog N × Fin S_card` sampled at
block boundaries `KT`. -/
noncomputable def DiscreteD2DNetwork.onlineRWTStepKernel
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    Kernel (DiscreteQueueBacklog N × Fin S_card) (DiscreteQueueBacklog N × Fin S_card) :=
  Kernel.ofPMF (dnet.onlineRWTStepPMF κS T arr harr)

instance instIsMarkovKernelOnlineRWTStepKernel
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr) :
    IsMarkovKernel (dnet.onlineRWTStepKernel κS T arr harr) := by
  rw [DiscreteD2DNetwork.onlineRWTStepKernel]
  infer_instance

lemma DiscreteD2DNetwork.onlineRWTStepKernel_apply
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (state : DiscreteQueueBacklog N × Fin S_card) :
    dnet.onlineRWTStepKernel κS T arr harr state =
      (dnet.onlineRWTStepPMF κS T arr harr state).toMeasure :=
  Kernel.ofPMF_apply _ state

lemma DiscreteD2DNetwork.onlineRWTStepKernel_real_singleton
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (state y : DiscreteQueueBacklog N × Fin S_card) :
    (dnet.onlineRWTStepKernel κS T arr harr state).real {y} =
      (dnet.onlineRWTStepPMF κS T arr harr state y).toReal := by
  rw [Measure.real_def, onlineRWTStepKernel, Kernel.ofPMF_apply_singleton]

lemma DiscreteD2DNetwork.summable_onlineRWTStepKernel_mul
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (state : DiscreteQueueBacklog N × Fin S_card)
    (F : DiscreteQueueBacklog N × Fin S_card → ℝ) :
    Summable fun y : DiscreteQueueBacklog N × Fin S_card ↦
      (dnet.onlineRWTStepKernel κS T arr harr state).real {y} * F y := by
  simp_rw [dnet.onlineRWTStepKernel_real_singleton]
  exact summable_pmf_map_mul
    (dnet.rwBlockOutcomePMF_eq_zero_of_notMem κS T state.2 arr harr) _ F

lemma DiscreteD2DNetwork.tsum_onlineRWTStepKernel_mul_eq
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS] (T : ℕ)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (state : DiscreteQueueBacklog N × Fin S_card)
    (F : DiscreteQueueBacklog N × Fin S_card → ℝ) :
    ∑' y : DiscreteQueueBacklog N × Fin S_card,
        (dnet.onlineRWTStepKernel κS T arr harr state).real {y} * F y =
      ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
        (dnet.rwBlockOutcomePMF κS T state.2 arr harr σa).toReal *
          F (dnet.rwBlockNextBacklog state.1 state.2 σa.1 σa.2, σa.1 (Fin.last T)) := by
  simp_rw [dnet.onlineRWTStepKernel_real_singleton]
  rw [onlineRWTStepPMF_def]
  exact tsum_pmf_map_mul_eq
    (dnet.rwBlockOutcomePMF_eq_zero_of_notMem κS T state.2 arr harr) _ F

end OnlineRWKernel

/-! ### 2. Back-pressure bounds and Eqs. (18)--(19) comparisons -/

section BackpressureBounds

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

lemma D2DNetwork.backpressureWeight_le_muMax_mul_own_add_relay {q : QueueBacklog N}
    (hq : q.Nonneg) (s : Fin S_card) (k : Fin M) :
    net.backpressureWeight q s k ≤ net.muMax * ∑ i : Fin N, (q.ownQ i + q.relayQ i) := by
  rcases (QueueBacklog.nonneg_iff q).mp hq with ⟨hq1, hq2, hq3⟩
  rw [backpressureWeight_apply, Finset.mul_sum]
  have hvirt : 0 ≤ ∑ i : Fin N, q.virtQ i * net.totalPower k i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq3 i) (net.totalPower_nonneg k i)
  refine (sub_le_self _ hvirt).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hd2d :
      ∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j ≤
        (q.ownQ i + q.relayQ i) * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right ?_ (net.rateD2D_nonneg s k i j)
    linarith [hq2 j, hq2 i]
  have hbs : max (q.ownQ i) (q.relayQ i) * net.rateBS s k i ≤
      (q.ownQ i + q.relayQ i) * net.rateBS s k i :=
    mul_le_mul_of_nonneg_right (max_le (by linarith [hq2 i]) (by linarith [hq1 i]))
      (net.rateBS_nonneg s k i)
  calc (∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j) +
        max (q.ownQ i) (q.relayQ i) * net.rateBS s k i
      ≤ (q.ownQ i + q.relayQ i) *
          (net.rateBS s k i + ∑ j : Fin N, net.rateD2D s k i j) := by
        rw [← net.sum_rateD2D_out_erase_eq s k i]
        linarith
    _ ≤ (q.ownQ i + q.relayQ i) * net.muMax :=
        mul_le_mul_of_nonneg_left (net.single_receiver_rate s k i) (add_nonneg (hq1 i) (hq2 i))
    _ = net.muMax * (q.ownQ i + q.relayQ i) := mul_comm _ _

/-- Uniform linear `\ell_1`-norm upper bound on the optimal greedy back-pressure objective. -/
theorem D2DNetwork.backpressureWeight_optScheduleIdx_le {q : QueueBacklog N} (hq : q.Nonneg)
    (s : Fin S_card) :
    0 ≤ net.backpressureWeight q s (net.optScheduleIdx q s) ∧
      net.backpressureWeight q s (net.optScheduleIdx q s) ≤ net.muMax * queueL1Norm q := by
  refine ⟨net.optScheduleIdx_weight_nonneg q s, ?_⟩
  rcases (QueueBacklog.nonneg_iff q).mp hq with ⟨_, _, hq3⟩
  refine (net.backpressureWeight_le_muMax_mul_own_add_relay hq s
    (net.optScheduleIdx q s)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ net.muMax_nonneg
  rw [queueL1Norm_apply]
  exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (hq3 i)

/-- **Eq. (18):** Equal topology realizations yield identical optimal
back-pressure weights. -/
lemma D2DNetwork.backpressureWeight_optScheduleIdx_eq_of_eq (q : QueueBacklog N)
    {s₁ s₂ : Fin S_card} (hs : s₁ = s₂) :
    net.backpressureWeight q s₁ (net.optScheduleIdx q s₁) =
      net.backpressureWeight q s₂ (net.optScheduleIdx q s₂) := by
  subst hs
  rfl

/-- **Eq. (19):** Cross-topology comparison bound for optimal back-pressure
weights under any nonnegative backlog `q`. -/
theorem D2DNetwork.backpressureWeight_optScheduleIdx_comp_le {q : QueueBacklog N} (hq : q.Nonneg)
    (s₁ s₂ : Fin S_card) :
    net.backpressureWeight q s₁ (net.optScheduleIdx q s₁) ≤
      net.backpressureWeight q s₂ (net.optScheduleIdx q s₂) +
        net.muMax * ((N : ℝ) + 1) * (∑ i : Fin N, (q.ownQ i + q.relayQ i)) +
        net.pMax * ∑ i : Fin N, q.virtQ i := by
  rcases (QueueBacklog.nonneg_iff q).mp hq with ⟨hq1, hq2, hq3⟩
  have h1 := net.backpressureWeight_le_muMax_mul_own_add_relay hq s₁ (net.optScheduleIdx q s₁)
  have h2 := net.optScheduleIdx_weight_nonneg q s₂
  have hsum_nn : 0 ≤ ∑ i : Fin N, (q.ownQ i + q.relayQ i) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg (hq1 i) (hq2 i)
  have hN : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hmu : net.muMax * ∑ i : Fin N, (q.ownQ i + q.relayQ i) ≤
      net.muMax * ((N : ℝ) + 1) * ∑ i : Fin N, (q.ownQ i + q.relayQ i) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hsum_nn hN) net.muMax_nonneg
  have hp : 0 ≤ net.pMax * ∑ i : Fin N, q.virtQ i :=
    mul_nonneg net.pMax_nonneg (Finset.sum_nonneg fun i _ ↦ hq3 i)
  linarith

end BackpressureBounds

/-! ### 3. Theorem 2, power feasibility, and witness instantiation -/

section Theorem2

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

private lemma expected_rwBlock_drift_eq
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (T : ℕ) (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    (d0 : DiscreteQueueBacklog N) (s0 : Fin S_card) :
    ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
      (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
        (∑ t : Fin T,
          (∑ i : Fin N, (d0.1 i : ℝ) * (σa.2 t i : ℝ) -
            ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
            dnet.toD2DNetwork.backpressureWeight d0.toQueueBacklog (σa.1 t.castSucc)
              (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog (σa.1 t.castSucc)))) =
      (T : ℝ) * (∑ i : Fin N, d0.toQueueBacklog.ownQ i * dnet.arrivalMean arr i -
          ∑ i : Fin N, d0.toQueueBacklog.virtQ i * dnet.toD2DNetwork.avgPowerLimit i) -
        ∑ t : Fin T, ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal *
          dnet.toD2DNetwork.backpressureWeight d0.toQueueBacklog s
            (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog s) := by
  let net := dnet.toD2DNetwork
  let q0 := d0.toQueueBacklog
  rw [DiscreteD2DNetwork.rwBlockOutcomeSupport_def]
  simp_rw [Finset.sum_product, dnet.rwBlockOutcomePMF_apply, ENNReal.toReal_mul]
  let arrTerm : Fin T → (Fin T → Fin N → ℕ) → ℝ := fun t a ↦
    ∑ i : Fin N, (d0.1 i : ℝ) * (a t i : ℝ)
  let virtConst : ℝ := ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ)
  let bpTerm : Fin T → (Fin (T + 1) → Fin S_card) → ℝ := fun t σ ↦
    net.backpressureWeight q0 (σ t.castSucc) (net.optScheduleIdx q0 (σ t.castSucc))
  have h1 :
      (∑ σ : Fin (T + 1) → Fin S_card, ∑ a ∈ dnet.blockArrivalSupport T,
        (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
          ∑ t : Fin T, arrTerm t a) =
        (T : ℝ) * ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i := by
    have ha_sum (t : Fin T) :
        (∑ a ∈ dnet.blockArrivalSupport T,
          (dnet.blockArrivalPMF T arr harr a).toReal * arrTerm t a) =
          ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i := by
      simp_rw [arrTerm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← mul_assoc, mul_comm (dnet.blockArrivalPMF T arr harr _).toReal (d0.1 i : ℝ),
        mul_assoc, ← Finset.mul_sum,
        dnet.sum_blockArrivalSupport_mul_coord_eq_arrivalMean arr harr t i]
      simp [q0]
    have hswap_a :
        (∑ a ∈ dnet.blockArrivalSupport T,
          (dnet.blockArrivalPMF T arr harr a).toReal * ∑ t : Fin T, arrTerm t a) =
        (T : ℝ) * ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [ha_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum]
    simp_rw [mul_assoc, ← Finset.mul_sum, hswap_a, ← Finset.sum_mul,
      sum_pmf_fintype_toReal_eq_one, one_mul]
  have h2 :
      (∑ σ : Fin (T + 1) → Fin S_card, ∑ a ∈ dnet.blockArrivalSupport T,
        (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
          ∑ _t : Fin T, virtConst) =
        (T : ℝ) * ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum,
      dnet.sum_blockArrivalSupport_toReal_eq_one T arr harr, mul_one,
      sum_pmf_fintype_toReal_eq_one, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp [virtConst, q0, net]
  have h3 :
      (∑ σ : Fin (T + 1) → Fin S_card, ∑ a ∈ dnet.blockArrivalSupport T,
        (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
          ∑ t : Fin T, bpTerm t σ) =
        ∑ t : Fin T, ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal *
          net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
    have hkill_a (σ : Fin (T + 1) → Fin S_card) :
        (∑ a ∈ dnet.blockArrivalSupport T,
          (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
            ∑ t : Fin T, bpTerm t σ) =
          (rwBlockTopologyPMF κS T s0 σ).toReal * ∑ t : Fin T, bpTerm t σ := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
        dnet.sum_blockArrivalSupport_toReal_eq_one T arr harr, one_mul]
    simp_rw [hkill_a, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simpa [bpTerm] using sum_rwBlockTopologyPMF_mul_eval κS T s0 t.castSucc
      (fun s ↦ net.backpressureWeight q0 s (net.optScheduleIdx q0 s))
  have hsplit : ∀ σ a,
      (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
        (∑ t : Fin T, (arrTerm t a - virtConst - bpTerm t σ)) =
      (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
          (∑ t : Fin T, arrTerm t a) -
        (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
          (∑ _t : Fin T, virtConst) -
        (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
          (∑ t : Fin T, bpTerm t σ) := fun σ a ↦ by
    simp only [Finset.sum_sub_distrib]; ring
  dsimp only [arrTerm, virtConst, bpTerm, net, q0] at h1 h2 h3 hsplit
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  ring

/-- **Theorem 2:** For any Markov topology kernel `κS`, reference
distribution `π`, bounded exogenous arrivals `arr`, and block length `T > 0`, if the arrival mean
vector lies in `lambdaEpsInterior πReal ε` with `rwMixingDeficit κS π T < 1` and
`muMax * rwMixingDeficit κS π T < ε`, then the $T$-step stale-backlog online random-walk policy
`\Delta_{RW}^T` stabilizes the system. -/
theorem DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (hη : rwMixingDeficit κS π T < 1)
    (hε : dnet.toD2DNetwork.muMax * rwMixingDeficit κS π T < ε)
    (hlam : dnet.arrivalMean arr ∈
      dnet.toD2DNetwork.lambdaEpsInterior (fun s ↦ (π s).toReal) ε) :
    IsQueueChainStable (dnet.onlineRWTStepKernel κS T arr harr) Prod.fst := by
  let net := dnet.toD2DNetwork
  let πReal : Fin S_card → ℝ := fun s ↦ (π s).toReal
  let η : ℝ := rwMixingDeficit κS π T
  have hπ0 : ∀ s, 0 ≤ πReal s := fun _ ↦ ENNReal.toReal_nonneg
  have hπ1 : ∑ s : Fin S_card, πReal s = 1 := sum_pmf_fintype_toReal_eq_one π
  have hη0 : 0 ≤ η := rwMixingDeficit_nonneg κS π T
  have h1η_pos : 0 < 1 - η := sub_pos.mpr hη
  obtain ⟨sInit, -⟩ := π.support_nonempty
  have : Nonempty (Fin S_card) := ⟨sInit⟩
  rcases (D2DNetwork.mem_lambdaEpsInterior_iff net πReal ε (dnet.arrivalMean arr)).mp hlam with
    ⟨-, -, δ, rp, hδ, hown, hrel, hpow⟩
  let gap : ℝ := min (ε - net.muMax * η + δ) ((1 - η) * δ)
  have hgap : 0 < gap := lt_min (by linarith) (mul_pos h1η_pos hδ)
  let C : ℝ := (T : ℝ) * net.oneStepDriftConst + (T : ℝ) ^ 2 * dnet.staleDriftStepConst
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (Nat.cast_nonneg _) net.oneStepDriftConst_nonneg)
    (mul_nonneg (sq_nonneg _) dnet.staleDriftStepConst_nonneg)
  have hc0 : 0 < 2 * (T : ℝ) * gap := mul_pos (mul_pos two_pos (Nat.cast_pos.mpr hT)) hgap
  refine isQueueChainStable_of_linear_lyapunov_drift
    (dnet.onlineRWTStepKernel κS T arr harr) Prod.fst finite_fst_preimage_singleton
    hc0 hC0 (fun state ↦ dnet.summable_onlineRWTStepKernel_mul κS T arr harr state _)
    fun state ↦ ?_
  rcases state with ⟨d0, s0⟩
  dsimp only
  let q0 := d0.toQueueBacklog
  rw [dnet.tsum_onlineRWTStepKernel_mul_eq κS T arr harr (d0, s0)
    fun y ↦ lyapunovSumSq y.1.toQueueBacklog]
  let f : (Fin (T + 1) → Fin S_card) → (Fin T → Fin N → ℕ) → ℝ := fun σ a ↦
    ∑ t : Fin T, (∑ i : Fin N, (d0.1 i : ℝ) * (a t i : ℝ) -
      ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
      net.backpressureWeight q0 (σ t.castSucc) (net.optScheduleIdx q0 (σ t.castSucc)))
  have hstep (σa : (Fin (T + 1) → Fin S_card) × (Fin T → Fin N → ℕ))
      (hσa : σa ∈ dnet.rwBlockOutcomeSupport T) :
      lyapunovSumSq (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2).toQueueBacklog ≤
        lyapunovSumSq q0 + C + 2 * f σa.1 σa.2 := by
    let sSeq : ℕ → Fin S_card := fun τ ↦ if hτ : τ < T then σa.1 ⟨τ, Nat.lt_succ_of_lt hτ⟩ else s0
    let aSeq : ℕ → Fin N → ℕ := fun τ ↦ if hτ : τ < T then σa.2 ⟨τ, hτ⟩ else fun _ ↦ 0
    have ha_bd : ∀ τ < T, ∀ i, aSeq τ i ≤ dnet.aMaxNat := fun τ hτ i ↦ by
      simp only [aSeq, hτ, ↓reduceDIte]
      exact (dnet.mem_jointArrivalBox_iff _).mp
        ((dnet.mem_blockArrivalSupport_iff _).mp
          ((dnet.mem_rwBlockOutcomeSupport_iff σa).mp hσa) ⟨τ, hτ⟩) i
    have hlyap := dnet.lyapunovSumSq_staleBlockTrajectory_sub_le d0 T sSeq aSeq ha_bd
    have hsum_eq :
        (∑ t ∈ Finset.range T,
          (∑ i : Fin N, (d0.1 i : ℝ) * (aSeq t i : ℝ) -
            ∑ i : Fin N, (d0.2.2 i : ℝ) * (dnet.avgPowerLimitNat i : ℝ) -
            net.backpressureWeight q0 (sSeq t) (net.optScheduleIdx q0 (sSeq t)))) =
          f σa.1 σa.2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [sSeq, aSeq, t.2]
      rfl
    rw [dnet.rwBlockNextBacklog_def]
    change lyapunovSumSq (dnet.staleBlockTrajectory d0 sSeq aSeq T).toQueueBacklog ≤ _
    rw [hsum_eq] at hlyap
    linarith
  have hsum_le :
      (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
        (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
          lyapunovSumSq (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2).toQueueBacklog) ≤
        ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
          (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
            (lyapunovSumSq q0 + C + 2 * f σa.1 σa.2) :=
    Finset.sum_le_sum fun σa hσa ↦ mul_le_mul_of_nonneg_left (hstep σa hσa) ENNReal.toReal_nonneg
  have hmarg :
      ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
        (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal * f σa.1 σa.2 =
      (T : ℝ) * (∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
          ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i) -
        ∑ t : Fin T, ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal *
          net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
    dsimp only [f]
    exact expected_rwBlock_drift_eq dnet κS T arr harr d0 s0
  have hrhs :
      (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
        (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
          (lyapunovSumSq q0 + C + 2 * f σa.1 σa.2)) =
        lyapunovSumSq q0 + C + 2 *
          ((T : ℝ) * (∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
              ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i) -
            ∑ t : Fin T, ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal *
              net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) := by
    have hsplit : ∀ p r : ℝ,
        p * (lyapunovSumSq q0 + C + r) = p * (lyapunovSumSq q0 + C) + p * r :=
      fun p r ↦ mul_add p (lyapunovSumSq q0 + C) r
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
      dnet.sum_rwBlockOutcomeSupport_toReal_eq_one κS T s0 arr harr, one_mul,
      mul_left_comm _ (2 : ℝ), ← Finset.mul_sum, hmarg]
  have hmix_lb :
      (T : ℝ) * ((1 - η) * ∑ s : Fin S_card, πReal s *
        net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) ≤
        ∑ t : Fin T, ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal *
          net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsum_s :
        (1 - η) * ∑ s : Fin S_card, πReal s *
          net.backpressureWeight q0 s (net.optScheduleIdx q0 s) ≤
          (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s : Fin S_card, ((κS ^ t.1) s0 {s}).toReal *
            net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
      rw [Finset.mul_sum]
      calc ∑ s : Fin S_card, (1 - η) *
              (πReal s * net.backpressureWeight q0 s (net.optScheduleIdx q0 s))
          = ∑ s : Fin S_card, ((1 - η) * πReal s) *
              net.backpressureWeight q0 s (net.optScheduleIdx q0 s) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ s : Fin S_card,
              ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ((κS ^ t) s0 {s}).toReal) *
                net.backpressureWeight q0 s (net.optScheduleIdx q0 s) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right
              (mul_le_cesaro_transition_of_rwMixingDeficit κS π T s0 s)
              (net.optScheduleIdx_weight_nonneg q0 s)
        _ = (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s : Fin S_card,
              ((κS ^ t.1) s0 {s}).toReal *
                net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
            simp_rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
    have hmul := mul_le_mul_of_nonneg_left hsum_s hTpos.le
    rwa [mul_inv_cancel_left₀ hTpos.ne'] at hmul
  have hstat_ge := net.sum_stationary_backpressureWeight_ge hπ0 rp q0
  have hscaled_ge :
      ∑ i : Fin N, (q0.ownQ i * ((1 - η) * net.stationaryOwnService πReal rp i) +
          q0.relayQ i * ((1 - η) * (net.stationaryRelayService πReal rp i -
            net.stationaryRelayArrival πReal rp i)) -
          q0.virtQ i * ((1 - η) * net.stationaryPower πReal rp i)) ≤
        (1 - η) * ∑ s : Fin S_card, πReal s *
          net.backpressureWeight q0 s (net.optScheduleIdx q0 s) := by
    have hmul := mul_le_mul_of_nonneg_left hstat_ge h1η_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    refine Finset.sum_le_sum fun i _ ↦ ?_
    ring_nf
    exact le_rfl
  have hbracket :
      ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
        ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
        (1 - η) * ∑ s : Fin S_card, πReal s *
          net.backpressureWeight q0 s (net.optScheduleIdx q0 s) ≤
        -gap * queueL1Norm q0 := by
    rcases (QueueBacklog.nonneg_iff q0).mp d0.toQueueBacklog_nonneg with
      ⟨hqown, hqrel, hqvirt⟩
    have hown_le (i : Fin N) :
        dnet.arrivalMean arr i - (1 - η) * net.stationaryOwnService πReal rp i ≤ -gap := by
      have hmu := net.stationaryOwnService_le_muMax hπ0 hπ1 rp i
      have hgap_le : gap ≤ ε - net.muMax * η + δ := min_le_left _ _
      nlinarith [hown i]
    have hrel_le (i : Fin N) :
        -((1 - η) * (net.stationaryRelayService πReal rp i -
          net.stationaryRelayArrival πReal rp i)) ≤ -gap := by
      have hgap_le : gap ≤ (1 - η) * δ := min_le_right _ _
      nlinarith [hrel i]
    have hvirt_le (i : Fin N) :
        (1 - η) * net.stationaryPower πReal rp i - net.avgPowerLimit i ≤ -gap := by
      have hgap_le : gap ≤ (1 - η) * δ := min_le_right _ _
      have hp_lim : 0 ≤ η * net.avgPowerLimit i :=
        mul_nonneg hη0 (net.avgPowerLimit_nonneg i)
      nlinarith [hpow i]
    calc ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
            ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
            (1 - η) * ∑ s : Fin S_card, πReal s *
              net.backpressureWeight q0 s (net.optScheduleIdx q0 s)
        ≤ ∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
            ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
            ∑ i : Fin N, (q0.ownQ i * ((1 - η) * net.stationaryOwnService πReal rp i) +
              q0.relayQ i * ((1 - η) * (net.stationaryRelayService πReal rp i -
                net.stationaryRelayArrival πReal rp i)) -
              q0.virtQ i * ((1 - η) * net.stationaryPower πReal rp i)) :=
            sub_le_sub_left hscaled_ge _
      _ = ∑ i : Fin N,
            (q0.ownQ i * (dnet.arrivalMean arr i -
                (1 - η) * net.stationaryOwnService πReal rp i) +
              q0.relayQ i * (-((1 - η) * (net.stationaryRelayService πReal rp i -
                net.stationaryRelayArrival πReal rp i))) +
              q0.virtQ i * ((1 - η) * net.stationaryPower πReal rp i -
                net.avgPowerLimit i)) := by
            simp only [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ ≤ ∑ i : Fin N, (q0.ownQ i * (-gap) + q0.relayQ i * (-gap) +
              q0.virtQ i * (-gap)) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left (hown_le i) (hqown i))
                (mul_le_mul_of_nonneg_left (hrel_le i) (hqrel i)))
              (mul_le_mul_of_nonneg_left (hvirt_le i) (hqvirt i))
      _ = -gap * queueL1Norm q0 := by
            rw [queueL1Norm_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  have hmul_b :
      (T : ℝ) * (∑ i : Fin N, q0.ownQ i * dnet.arrivalMean arr i -
          ∑ i : Fin N, q0.virtQ i * net.avgPowerLimit i -
          (1 - η) * ∑ s : Fin S_card, πReal s *
            net.backpressureWeight q0 s (net.optScheduleIdx q0 s)) ≤
        -(T : ℝ) * gap * queueL1Norm q0 := by
    calc (T : ℝ) * _ ≤ (T : ℝ) * (-gap * queueL1Norm q0) :=
          mul_le_mul_of_nonneg_left hbracket (Nat.cast_nonneg _)
      _ = -(T : ℝ) * gap * queueL1Norm q0 := by ring
  linarith

/-- Asymptotic threshold form of Theorem 2: for an irreducible aperiodic Markov topology `κS`
with stationary distribution `π`, any `ε > 0`, and any `dnet.arrivalMean arr ∈ lambdaEpsInterior
πReal ε`, there exists `T₀ > 0` such that `\Delta_{RW}^T` stabilizes the system for all
`T ≥ T₀`. -/
theorem DiscreteD2DNetwork.isQueueChainStable_onlineRWTStep_eventually
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (hirr : Kernel.IsIrreducible Measure.count κS) (hap : κS.IsAperiodic)
    (π : PMF (Fin S_card)) (hinv : κS.Invariant π.toMeasure)
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    {ε : ℝ} (hε : 0 < ε)
    (hlam : dnet.arrivalMean arr ∈
      dnet.toD2DNetwork.lambdaEpsInterior (fun s ↦ (π s).toReal) ε) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      IsQueueChainStable (dnet.onlineRWTStepKernel κS T arr harr) Prod.fst := by
  have hdef := tendsto_rwMixingDeficit κS hirr hap π hinv
  have h1_ev : ∀ᶠ T : ℕ in atTop, rwMixingDeficit κS π T < 1 :=
    hdef.eventually_lt tendsto_const_nhds zero_lt_one
  have h2_ev : ∀ᶠ T : ℕ in atTop, dnet.toD2DNetwork.muMax * rwMixingDeficit κS π T < ε := by
    have hmul : Tendsto (fun T : ℕ ↦ dnet.toD2DNetwork.muMax * rwMixingDeficit κS π T)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := dnet.toD2DNetwork.muMax)).mul hdef
    exact hmul.eventually_lt tendsto_const_nhds hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1_ev.and h2_ev)
  refine ⟨max N₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun T hT ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hT)
  obtain ⟨hη_lt, hε_lt⟩ := hN₀ T (le_trans (le_max_left _ _) hT)
  exact dnet.isQueueChainStable_onlineRWTStep κS π arr harr hTpos hη_lt hε_lt hlam

private lemma sum_totalPower_sub_le_staleBlockTrajectory_virt
    {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)
    (d0 : DiscreteQueueBacklog N) (s : ℕ → Fin S_card) (a : ℕ → Fin N → ℕ)
    (T : ℕ) (i : Fin N) :
    (∑ t ∈ Finset.range T, dnet.toD2DNetwork.totalPower
        (dnet.toD2DNetwork.optScheduleIdx d0.toQueueBacklog (s t)) i) -
      (T : ℝ) * dnet.toD2DNetwork.avgPowerLimit i ≤
      ((dnet.staleBlockTrajectory d0 s a T).2.2 i : ℝ) - (d0.2.2 i : ℝ) := by
  let net := dnet.toD2DNetwork
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hcast := congrArg (fun q : QueueBacklog N ↦ q.virtQ i)
      (dnet.staleBlockStep_toQueueBacklog d0 (dnet.staleBlockTrajectory d0 s a m) (s m) (a m))
    simp only [DiscreteQueueBacklog.toQueueBacklog_virtQ, D2DNetwork.queueStepSplit_virtQ,
      D2DNetwork.nextVirtualQueue_apply, DiscreteD2DNetwork.toD2DNetwork_avgPowerLimit] at hcast
    rw [dnet.staleBlockTrajectory_succ, hcast]
    have hmax : ((dnet.staleBlockTrajectory d0 s a m).2.2 i : ℝ) - net.avgPowerLimit i ≤
        max (((dnet.staleBlockTrajectory d0 s a m).2.2 i : ℝ) - net.avgPowerLimit i) 0 :=
      le_max_left _ _
    dsimp only [net] at hmax ih ⊢
    rw [← DiscreteD2DNetwork.toD2DNetwork_avgPowerLimit] at hcast ⊢
    linarith

/-- Under any invariant probability distribution `ν` of `onlineRWTStepKernel` in the stability
regime of Theorem 2, the block-averaged expected transmit power of every MS `i` satisfies the
average power constraint `avgPowerLimit i`. -/
theorem DiscreteD2DNetwork.invariant_expected_totalPower_le_onlineRWTStep
    (κS : Kernel (Fin S_card) (Fin S_card)) [IsMarkovKernel κS]
    (π : PMF (Fin S_card))
    (arr : Fin N → PMF ℕ) (harr : dnet.IsBoundedArrivalPMF arr)
    {T : ℕ} (hT : 0 < T) {ε : ℝ}
    (hη : rwMixingDeficit κS π T < 1)
    (hε : dnet.toD2DNetwork.muMax * rwMixingDeficit κS π T < ε)
    (hlam : dnet.arrivalMean arr ∈
      dnet.toD2DNetwork.lambdaEpsInterior (fun s ↦ (π s).toReal) ε)
    {ν : Measure (DiscreteQueueBacklog N × Fin S_card)} [IsProbabilityMeasure ν]
    (hν : (dnet.onlineRWTStepKernel κS T arr harr).Invariant ν) (i : Fin N) :
    ∑' x : DiscreteQueueBacklog N × Fin S_card, ν.real {x} *
      ((T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s : Fin S_card,
        ((κS ^ t.1) x.2 {s}).toReal *
          dnet.toD2DNetwork.totalPower
            (dnet.toD2DNetwork.optScheduleIdx x.1.toQueueBacklog s) i) ≤
      dnet.toD2DNetwork.avgPowerLimit i := by
  let net := dnet.toD2DNetwork
  let κ := dnet.onlineRWTStepKernel κS T arr harr
  have hstable := (isQueueChainStable_iff _ _).mp
    (dnet.isQueueChainStable_onlineRWTStep κS π arr harr hT hη hε hlam)
  have hvsumm : Summable fun x : DiscreteQueueBacklog N × Fin S_card ↦
      ν.real {x} * (x.1.2.2 i : ℝ) :=
    ((hstable.2.2 ν ‹IsProbabilityMeasure ν› hν).2 i).2.2
  let g : DiscreteQueueBacklog N × Fin S_card → ℝ := fun x ↦ (x.1.2.2 i : ℝ)
  have hg_int : Integrable g ν := integrable_of_summable_nonneg_mul ν
    (fun _ ↦ Nat.cast_nonneg _) hvsumm (fun x ↦ measure_ne_top ν {x})
  let powBlock : DiscreteQueueBacklog N × Fin S_card → ℝ := fun x ↦
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s : Fin S_card,
      ((κS ^ t.1) x.2 {s}).toReal * net.totalPower (net.optScheduleIdx x.1.toQueueBacklog s) i
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpowBlock_bdd (x : DiscreteQueueBacklog N × Fin S_card) :
      0 ≤ powBlock x ∧ powBlock x ≤ net.pMax := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hTpos.le) (Finset.sum_nonneg fun t _ ↦
      Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg
        (net.totalPower_nonneg _ i)), ?_⟩
    rw [show powBlock x = (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ s : Fin S_card,
      ((κS ^ t.1) x.2 {s}).toReal * net.totalPower (net.optScheduleIdx x.1.toQueueBacklog s) i
      from rfl, inv_mul_le_iff₀ hTpos]
    calc ∑ t : Fin T, ∑ s : Fin S_card,
          ((κS ^ t.1) x.2 {s}).toReal * net.totalPower (net.optScheduleIdx x.1.toQueueBacklog s) i
        ≤ ∑ _t : Fin T, ∑ s : Fin S_card, ((κS ^ _t.1) x.2 {s}).toReal * net.pMax :=
          Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (net.totalPower_le _ i) ENNReal.toReal_nonneg
      _ = (T : ℝ) * net.pMax := by
          have hrow (t : Fin T) : ∑ s : Fin S_card, ((κS ^ t.1) x.2 {s}).toReal = 1 := by
            rw [← ENNReal.toReal_sum (fun s _ ↦ measure_ne_top _ _),
              sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
          simp [← Finset.sum_mul, hrow]
  have hker_ge (x : DiscreteQueueBacklog N × Fin S_card) :
      (T : ℝ) * (powBlock x - net.avgPowerLimit i) ≤ (∫ y, g y ∂(κ x)) - g x := by
    rcases x with ⟨d0, s0⟩
    have hg_int_x : Integrable g (κ (d0, s0)) := integrable_of_summable_nonneg_mul (κ (d0, s0))
      (fun _ ↦ Nat.cast_nonneg _)
      (dnet.summable_onlineRWTStepKernel_mul κS T arr harr (d0, s0) g)
      (fun y ↦ measure_ne_top (κ (d0, s0)) {y})
    rw [MeasureTheory.integral_countable hg_int_x]
    simp_rw [smul_eq_mul]
    rw [dnet.tsum_onlineRWTStepKernel_mul_eq κS T arr harr (d0, s0) g]
    have htele (σa : (Fin (T + 1) → Fin S_card) × (Fin T → Fin N → ℕ)) :
        (∑ t : Fin T, net.totalPower (net.optScheduleIdx d0.toQueueBacklog (σa.1 t.castSucc)) i) -
          (T : ℝ) * net.avgPowerLimit i ≤
          g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T)) - g (d0, s0) := by
      let sSeq : ℕ → Fin S_card :=
        fun τ ↦ if hτ : τ < T then σa.1 ⟨τ, Nat.lt_succ_of_lt hτ⟩ else s0
      let aSeq : ℕ → Fin N → ℕ := fun τ ↦ if hτ : τ < T then σa.2 ⟨τ, hτ⟩ else fun _ ↦ 0
      have hsub := sum_totalPower_sub_le_staleBlockTrajectory_virt dnet d0 sSeq aSeq T i
      have hsum_eq :
          (∑ t ∈ Finset.range T,
            net.totalPower (net.optScheduleIdx d0.toQueueBacklog (sSeq t)) i) =
            ∑ t : Fin T, net.totalPower
              (net.optScheduleIdx d0.toQueueBacklog (σa.1 t.castSucc)) i := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [sSeq, t.2]
        rfl
      rw [hsum_eq] at hsub
      exact hsub
    have hsum_tele :
        (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
          (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
            ((∑ t : Fin T, net.totalPower
              (net.optScheduleIdx d0.toQueueBacklog (σa.1 t.castSucc)) i) -
              (T : ℝ) * net.avgPowerLimit i)) ≤
          (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
            (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
              g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T))) - g (d0, s0) := by
      have hsub_sum :
          (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
            (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
              (g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T)) - g (d0, s0))) =
            (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
              (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
                g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T))) -
              g (d0, s0) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          dnet.sum_rwBlockOutcomeSupport_toReal_eq_one κS T s0 arr harr, one_mul]
      rw [← hsub_sum]
      exact Finset.sum_le_sum fun σa _ ↦ mul_le_mul_of_nonneg_left (htele σa) ENNReal.toReal_nonneg
    have hpow_exp :
        (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
          (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
            ((∑ t : Fin T, net.totalPower
              (net.optScheduleIdx d0.toQueueBacklog (σa.1 t.castSucc)) i) -
              (T : ℝ) * net.avgPowerLimit i)) =
          (T : ℝ) * (powBlock (d0, s0) - net.avgPowerLimit i) := by
      have h1 :
          (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
            (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
              ∑ t : Fin T, net.totalPower
                (net.optScheduleIdx d0.toQueueBacklog (σa.1 t.castSucc)) i) =
            (T : ℝ) * powBlock (d0, s0) := by
        rw [DiscreteD2DNetwork.rwBlockOutcomeSupport_def]
        simp_rw [Finset.sum_product, dnet.rwBlockOutcomePMF_apply, ENNReal.toReal_mul]
        have hkill_a (σ : Fin (T + 1) → Fin S_card) :
            (∑ a ∈ dnet.blockArrivalSupport T,
              (rwBlockTopologyPMF κS T s0 σ).toReal * (dnet.blockArrivalPMF T arr harr a).toReal *
                ∑ t : Fin T, net.totalPower
                  (net.optScheduleIdx d0.toQueueBacklog (σ t.castSucc)) i) =
              (rwBlockTopologyPMF κS T s0 σ).toReal * ∑ t : Fin T, net.totalPower
                (net.optScheduleIdx d0.toQueueBacklog (σ t.castSucc)) i := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
            dnet.sum_blockArrivalSupport_toReal_eq_one T arr harr, one_mul]
        simp_rw [hkill_a, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hm := Finset.sum_congr rfl fun t (_ : t ∈ (Finset.univ : Finset (Fin T))) ↦
          sum_rwBlockTopologyPMF_mul_eval κS T s0 t.castSucc
            (fun s ↦ net.totalPower (net.optScheduleIdx d0.toQueueBacklog s) i)
        rw [hm]
        simp only [Fin.val_castSucc]
        dsimp only [powBlock]
        field_simp [hTpos.ne']
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        dnet.sum_rwBlockOutcomeSupport_toReal_eq_one κS T s0 arr harr, one_mul]
      rw [h1]
    linarith
  let h : DiscreteQueueBacklog N × Fin S_card → ℝ := fun x ↦ powBlock x - net.avgPowerLimit i
  have hh_int : Integrable h ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (net.pMax + net.avgPowerLimit i) (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h0 := (hpowBlock_bdd x).1; have h1 := (hpowBlock_bdd x).2
        have ha := net.avgPowerLimit_nonneg i
        constructor <;> dsimp [h] <;> linarith)
  have hdiff_bdd : ∀ x : DiscreteQueueBacklog N × Fin S_card,
      |(∫ y, g y ∂(κ x)) - g x| ≤ (T : ℝ) * max (net.avgPowerLimit i) net.pMax := fun x ↦ by
    rcases x with ⟨d0, s0⟩
    have hg_int_x : Integrable g (κ (d0, s0)) := integrable_of_summable_nonneg_mul (κ (d0, s0))
      (fun _ ↦ Nat.cast_nonneg _)
      (dnet.summable_onlineRWTStepKernel_mul κS T arr harr (d0, s0) g)
      (fun y ↦ measure_ne_top (κ (d0, s0)) {y})
    rw [MeasureTheory.integral_countable hg_int_x]
    simp_rw [smul_eq_mul]
    rw [dnet.tsum_onlineRWTStepKernel_mul_eq κS T arr harr (d0, s0) g]
    have hsub_eq :
        (∑ σa ∈ dnet.rwBlockOutcomeSupport T,
          (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
            g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T))) - g (d0, s0) =
          ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
            (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
              (g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T)) - g (d0, s0)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        dnet.sum_rwBlockOutcomeSupport_toReal_eq_one κS T s0 arr harr, one_mul]
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
          |(dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
            (g (dnet.rwBlockNextBacklog d0 s0 σa.1 σa.2, σa.1 (Fin.last T)) - g (d0, s0))|
        ≤ ∑ σa ∈ dnet.rwBlockOutcomeSupport T,
            (dnet.rwBlockOutcomePMF κS T s0 arr harr σa).toReal *
              ((T : ℝ) * max (net.avgPowerLimit i) net.pMax) := by
          refine Finset.sum_le_sum fun σa _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact dnet.abs_staleBlockTrajectory_virt_sub_le d0 _ _ T i
      _ = (T : ℝ) * max (net.avgPowerLimit i) net.pMax := by
          rw [← Finset.sum_mul,
            dnet.sum_rwBlockOutcomeSupport_toReal_eq_one κS T s0 arr harr, one_mul]
  have hdiff_int : Integrable (fun x ↦ (∫ y, g y ∂(κ x)) - g x) ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      ((T : ℝ) * max (net.avgPowerLimit i) net.pMax) (Filter.Eventually.of_forall hdiff_bdd)
  have hint_le : (T : ℝ) * ∫ x, h x ∂ν ≤ 0 := by
    rw [← integral_const_mul]
    exact (integral_mono (hh_int.const_mul (T : ℝ)) hdiff_int hker_ge).trans_eq
      (Kernel.integral_sub_eq_zero_of_invariant κ hν hg_int)
  have hnonpos : ∫ x, h x ∂ν ≤ 0 := by nlinarith [hTpos]
  have hpow_int : Integrable powBlock ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      net.pMax (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpowBlock_bdd x).1]; exact (hpowBlock_bdd x).2)
  have hint_eq : ∫ x, h x ∂ν = (∫ x, powBlock x ∂ν) - net.avgPowerLimit i := by
    simpa [h] using integral_sub hpow_int (integrable_const (net.avgPowerLimit i))
  rw [hint_eq, MeasureTheory.integral_countable hpow_int] at hnonpos
  simp_rw [smul_eq_mul] at hnonpos
  linarith

end Theorem2

section WitnessInstantiation

/-- `Fin 16` transport of the concrete two-station reflected grid walk `jointGridWalk2`. -/
noncomputable def jointGridWalk2Fin16 : Kernel (Fin 16) (Fin 16) :=
  Kernel.ofPMF fun s ↦ (jointGridWalk2.toPMF (gridPairEquivFin16.symm s)).map gridPairEquivFin16

private lemma jointGridWalk2Fin16_def :
    jointGridWalk2Fin16 = Kernel.ofPMF (fun s ↦
      (jointGridWalk2.toPMF (gridPairEquivFin16.symm s)).map gridPairEquivFin16) := by
  rfl

instance instIsMarkovKernelJointGridWalk2Fin16 : IsMarkovKernel jointGridWalk2Fin16 := by
  rw [jointGridWalk2Fin16_def]
  infer_instance

lemma jointGridWalk2Fin16_apply_singleton (s s' : Fin 16) :
    jointGridWalk2Fin16 s {s'} =
      jointGridWalk2 (gridPairEquivFin16.symm s) {gridPairEquivFin16.symm s'} := by
  rw [jointGridWalk2Fin16_def, Kernel.ofPMF_apply_singleton, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single (gridPairEquivFin16.symm s')]
  · simp [Kernel.toPMF_apply]
  · intro x _ hx
    have hne : s' ≠ gridPairEquivFin16 x := fun hy ↦ hx (gridPairEquivFin16.injective
      (hy.symm.trans (gridPairEquivFin16.apply_symm_apply s').symm))
    simp [hne]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

private lemma jointGridWalk2Fin16_pow_apply_singleton (n : ℕ) (s s' : Fin 16) :
    (jointGridWalk2Fin16 ^ n) s {s'} =
      (jointGridWalk2 ^ n) (gridPairEquivFin16.symm s) {gridPairEquivFin16.symm s'} := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : s = s'
    · subst h; simp
    · have hsymm : gridPairEquivFin16.symm s ≠ gridPairEquivFin16.symm s' :=
        fun heq ↦ h (gridPairEquivFin16.symm.injective heq)
      simp [h, hsymm]
  | succ m ih =>
    rw [show m + 1 = 1 + m by omega, Kernel.pow_add_apply_singleton jointGridWalk2Fin16 1 m,
      Kernel.pow_add_apply_singleton jointGridWalk2 1 m]
    simp_rw [pow_one, tsum_fintype, jointGridWalk2Fin16_apply_singleton, ih]
    exact Equiv.sum_comp gridPairEquivFin16.symm
      (fun x ↦ jointGridWalk2 (gridPairEquivFin16.symm s) {x} *
        (jointGridWalk2 ^ m) x {gridPairEquivFin16.symm s'})

/-- `jointGridWalk2Fin16` is irreducible with respect to counting measure. -/
theorem isIrreducible_jointGridWalk2Fin16 :
    Kernel.IsIrreducible Measure.count jointGridWalk2Fin16 := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro s s'
  have hr := (Kernel.isIrreducible_count_iff_forall_reaches.mp
    isIrreducible_jointGridWalk2) (gridPairEquivFin16.symm s) (gridPairEquivFin16.symm s')
  rw [Kernel.reaches_def] at hr ⊢
  obtain ⟨n, hn⟩ := hr
  refine ⟨n, ?_⟩
  rwa [jointGridWalk2Fin16_pow_apply_singleton]

/-- `jointGridWalk2Fin16` is aperiodic. -/
theorem isAperiodic_jointGridWalk2Fin16 : jointGridWalk2Fin16.IsAperiodic := by
  rw [Kernel.isAperiodic_iff]
  intro s
  have hper := (Kernel.isAperiodic_iff.mp isAperiodic_jointGridWalk2) (gridPairEquivFin16.symm s)
  have hsub : jointGridWalk2Fin16.returnLengths s =
      jointGridWalk2.returnLengths (gridPairEquivFin16.symm s) := by
    ext n
    simp only [Kernel.mem_returnLengths, jointGridWalk2Fin16_pow_apply_singleton]
  rw [Kernel.period_def] at hper ⊢
  rw [hsub]
  exact hper

/-- `pi2.toMeasure` is invariant under `jointGridWalk2Fin16`. -/
theorem invariant_jointGridWalk2Fin16 : jointGridWalk2Fin16.Invariant pi2.toMeasure := by
  rw [Kernel.invariant_iff_singleton]
  intro s'
  rw [tsum_fintype]
  have hpi : ∀ s : Fin 16, pi2.toMeasure {s} = (16 : ℝ≥0∞)⁻¹ := fun s ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), pi2_apply]
  have hu : ∀ x : Fin 2 → GridPos 2, uniformGrid2PMF.toMeasure {x} = (16 : ℝ≥0∞)⁻¹ := fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), uniformGrid2PMF_apply]
  simp_rw [hpi, jointGridWalk2Fin16_apply_singleton]
  have hswap :
      (∑ s : Fin 16, (16 : ℝ≥0∞)⁻¹ *
          jointGridWalk2 (gridPairEquivFin16.symm s) {gridPairEquivFin16.symm s'}) =
        ∑ x : Fin 2 → GridPos 2,
          uniformGrid2PMF.toMeasure {x} * jointGridWalk2 x {gridPairEquivFin16.symm s'} := by
    simp_rw [hu]
    exact Equiv.sum_comp gridPairEquivFin16.symm
      (fun x ↦ (16 : ℝ≥0∞)⁻¹ * jointGridWalk2 x {gridPairEquivFin16.symm s'})
  rw [hswap]
  have hinv := (Kernel.invariant_iff_singleton.mp invariant_jointGridWalk2)
    (gridPairEquivFin16.symm s')
  rw [tsum_fintype] at hinv
  exact hinv.trans (hu (gridPairEquivFin16.symm s'))

/-- Concrete `N = 2`, `G = 2` reflected grid walk instantiation of Theorem 2: for all
sufficiently large block lengths `T ≥ T₀`, `\Delta_{RW}^T` stabilizes `witnessDNet` under
`witnessArr`. -/
theorem exists_threshold_isQueueChainStable_witnessDNet :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      IsQueueChainStable
        (witnessDNet.onlineRWTStepKernel jointGridWalk2Fin16 T witnessArr
          isBoundedArrivalPMF_witnessArr)
        Prod.fst := by
  obtain ⟨T₀, _, hstab⟩ := witnessDNet.isQueueChainStable_onlineRWTStep_eventually
    jointGridWalk2Fin16 isIrreducible_jointGridWalk2Fin16 isAperiodic_jointGridWalk2Fin16
    pi2 invariant_jointGridWalk2Fin16 witnessArr isBoundedArrivalPMF_witnessArr
    (by norm_num : (0 : ℝ) < 1 / 16) witnessDNet_mem_lambdaEpsInterior
  exact ⟨T₀, hstab⟩

end WitnessInstantiation

end Papers.arxiv_1808_03881
