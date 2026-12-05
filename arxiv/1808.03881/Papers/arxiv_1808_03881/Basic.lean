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

public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import Papers.arxiv_1808_03881.Defs

import Mathlib.Data.Finset.Max
import TauCeti.Probability.Kernel.Invariance

/-!
# Mobility Product Chain, Stationary Rate Region, and Back-Pressure Objective

Formalizes the independent product mobility chain of Section II, the stationary randomized rate
region of Section III, and the discrete packet/token bridge and back-pressure objective of Section
IV of Soubhik Deb, Prasanna Chaporkar, and Abhay Karandikar, *Stability Analysis of
Device-to-Device Relay-Assisted Cellular Networks* (`arXiv:1808.03881v1`), under standard Lean
axioms.

## Main declarations

* `productTopologyKernel`, `isIrreducible_productTopologyKernel`,
  `isAperiodic_productTopologyKernel`, `existsUnique_stationary_productTopologyKernel`: product
  topology Markov chain of `N` independent reflected grid random walks and its unique stationary
  distribution.
* `D2DNetwork.stationaryOwnService`, `D2DNetwork.stationaryRelayService`,
  `D2DNetwork.stationaryRelayArrival`, `D2DNetwork.stationaryPower`, `D2DNetwork.lambdaIID`,
  `D2DNetwork.IsInteriorStabilizable`, `onesVec`, `D2DNetwork.lambdaEps`,
  `D2DNetwork.lambdaEpsInterior`: stationary randomized region `\Lambda_{IID}`, strict interior, and
  `\Lambda_\epsilon`.
* `DiscreteD2DNetwork.toD2DNetwork`, `DiscreteD2DNetwork.stepSplit`,
  `DiscreteD2DNetwork.toQueueBacklog_stepSplit`: integer-packet/token network bridge to
  `D2DNetwork.queueStepSplit`.
* `D2DNetwork.backpressureWeight`, `D2DNetwork.backpressureWeightSplit`, `optOwnBSIndicator`,
  `D2DNetwork.optScheduleIdx`, `D2DNetwork.backpressureWeight_le_optScheduleIdx`,
  `D2DNetwork.sum_stationary_backpressureWeight_ge`: back-pressure objective `W`, greedy argmax, and
  stationary randomized expectation lower bound.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section II:
  - Independent reflected random walk topology Markov chain (lines 121--127):
    `productTopologyKernel`, `isIrreducible_productTopologyKernel`,
    `isAperiodic_productTopologyKernel`, `existsUnique_stationary_productTopologyKernel`.
* Section III:
  - Equations (9)--(13) (`\label{eq:Quantlamb1}`--`\label{eq:Quantlamb5}`):
    `D2DNetwork.lambdaIID`, `D2DNetwork.IsInteriorStabilizable`.
* Section IV:
  - Equation (14): `D2DNetwork.backpressureWeight`,
    `D2DNetwork.optScheduleIdx`, `optOwnBSIndicator`,
    `D2DNetwork.sum_stationary_backpressureWeight_ge`.
  - `\Lambda_\epsilon`: `onesVec`, `D2DNetwork.lambdaEps`,
    `D2DNetwork.lambdaEpsInterior`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for details on compiled `arXiv:1808.03881v1` statement
discrepancies (inclusion of cellular BS power in `stationaryPower` and strict interior slack in
`IsInteriorStabilizable` and `lambdaEpsInterior`).
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Independent product topology Markov kernel on `Fin N → GridPos G` -/

/-- Joint product PMF of `N` independent single-MS transition distributions `p i`. -/
noncomputable def productStepPMF {N : ℕ} {α : Type*} [Fintype α]
    (p : Fin N → α → PMF α) (s : Fin N → α) : PMF (Fin N → α) :=
  PMF.ofFintype (fun s' : Fin N → α ↦ ∏ i : Fin N, p i (s i) (s' i)) (by
    classical
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (p i (s i)).tsum_coe)

@[simp]
lemma productStepPMF_apply {N : ℕ} {α : Type*} [Fintype α]
    (p : Fin N → α → PMF α) (s s' : Fin N → α) :
    productStepPMF p s s' = ∏ i : Fin N, p i (s i) (s' i) := by
  simp [productStepPMF]

/-- Independent product Markov kernel on joint network configurations `Fin N → GridPos G` induced
by `N` independent single-MS mobility kernels `κ i`. -/
noncomputable def productTopologyKernel {N G : ℕ}
    (κ : Fin N → Kernel (GridPos G) (GridPos G)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (Fin N → GridPos G) (Fin N → GridPos G) :=
  Kernel.ofPMF (productStepPMF fun i ↦ (κ i).toPMF)

instance instIsMarkovKernelProductTopologyKernel {N G : ℕ}
    (κ : Fin N → Kernel (GridPos G) (GridPos G)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (productTopologyKernel κ) := by
  unfold productTopologyKernel
  infer_instance

lemma productTopologyKernel_apply_singleton {N G : ℕ}
    (κ : Fin N → Kernel (GridPos G) (GridPos G)) [∀ i, IsMarkovKernel (κ i)]
    (s s' : Fin N → GridPos G) :
    productTopologyKernel κ s {s'} = ∏ i : Fin N, κ i (s i) {s' i} := by
  rw [productTopologyKernel, Kernel.ofPMF_apply_singleton, productStepPMF_apply]
  exact Finset.prod_congr rfl fun i _ ↦ Kernel.toPMF_apply (κ i) (s i) (s' i)

private lemma productTopologyKernel_pow_apply_singleton {N G : ℕ}
    (κ : Fin N → Kernel (GridPos G) (GridPos G)) [∀ i, IsMarkovKernel (κ i)]
    (n : ℕ) (s s' : Fin N → GridPos G) :
    ((productTopologyKernel κ) ^ n) s {s'} = ∏ i : Fin N, ((κ i) ^ n) (s i) {s' i} := by
  classical
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Kernel.one_def, Kernel.id_apply]
    by_cases h : s' = s
    · subst h
      simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
    · have hex : ∃ i : Fin N, s' i ≠ s i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm h))
          (1 : (Fin N → GridPos G) → ℝ≥0∞)]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
      exact indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hi₀))
        (1 : GridPos G → ℝ≥0∞)
  | succ m ih =>
    rw [show m + 1 = 1 + m by omega, Kernel.pow_add_apply_singleton (productTopologyKernel κ) 1 m]
    simp_rw [pow_one, tsum_fintype, ih, productTopologyKernel_apply_singleton,
      ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x_i ↦ (κ i (s i)) {x_i} * ((κ i ^ m) x_i) {s' i})]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Kernel.pow_add_apply_singleton (κ i) 1 m (s i) (s' i), pow_one, tsum_fintype]

/-- Independent irreducible and aperiodic single-MS reflected random walks induce an irreducible
joint topology Markov kernel on `Fin N → GridPos G`. -/
theorem isIrreducible_productTopologyKernel {N G : ℕ}
    (κ : Fin N → Kernel (GridPos G) (GridPos G))
    (hw : ∀ i, IsReflectedGridWalk (κ i)) :
    have : ∀ i, IsMarkovKernel (κ i) := fun i ↦ ((isReflectedGridWalk_iff _).mp (hw i)).1
    Kernel.IsIrreducible Measure.count (productTopologyKernel κ) := by
  intro hM
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro s s'
  have hev : ∀ i : Fin N, ∀ᶠ n in atTop, 0 < ((κ i) ^ n) (s i) {s' i} := fun i ↦ by
    obtain ⟨_, hirr, hap, -⟩ := (isReflectedGridWalk_iff _).mp (hw i)
    exact hap.eventually_pos_pow_apply_singleton (s i) (s' i)
  obtain ⟨n, hn⟩ := (eventually_all.mpr hev).exists
  rw [Kernel.reaches_def]
  refine ⟨n, ?_⟩
  rw [productTopologyKernel_pow_apply_singleton]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hn i).ne')

/-- Independent irreducible and aperiodic single-MS reflected random walks induce an aperiodic
joint topology Markov kernel on `Fin N → GridPos G`. -/
theorem isAperiodic_productTopologyKernel {N G : ℕ}
    (κ : Fin N → Kernel (GridPos G) (GridPos G))
    (hw : ∀ i, IsReflectedGridWalk (κ i)) :
    have : ∀ i, IsMarkovKernel (κ i) := fun i ↦ ((isReflectedGridWalk_iff _).mp (hw i)).1
    (productTopologyKernel κ).IsAperiodic := by
  intro hM
  rw [Kernel.isAperiodic_iff]
  intro s
  have hall : ∀ᶠ n in atTop, ∀ i : Fin N, 0 < ((κ i) ^ n) (s i) {s i} :=
    eventually_all.mpr fun i ↦ by
      obtain ⟨_, hirr, hap, -⟩ := (isReflectedGridWalk_iff _).mp (hw i)
      exact hap.eventually_pos_pow_apply_singleton (s i) (s i)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
  have hm1 : N₀ + 1 ∈ (productTopologyKernel κ).returnLengths s := by
    rw [Kernel.mem_returnLengths]
    refine ⟨Nat.succ_pos N₀, ?_⟩
    rw [productTopologyKernel_pow_apply_singleton]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (hN₀ (N₀ + 1) (by omega) i).ne')
  have hm2 : N₀ + 2 ∈ (productTopologyKernel κ).returnLengths s := by
    rw [Kernel.mem_returnLengths]
    refine ⟨by omega, ?_⟩
    rw [productTopologyKernel_pow_apply_singleton]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (hN₀ (N₀ + 2) (by omega) i).ne')
  have hd1 := Kernel.period_dvd_of_mem_returnLengths hm1
  have hd2 := Kernel.period_dvd_of_mem_returnLengths hm2
  have hdvd1 : (productTopologyKernel κ).period s ∣ 1 := by
    have hsub := Nat.dvd_sub hd2 hd1
    simpa [show N₀ + 2 - (N₀ + 1) = 1 by omega] using hsub
  exact Nat.eq_one_of_dvd_one hdvd1

/-- Existence and uniqueness of the stationary probability distribution of the joint reflected
random walk topology chain `productTopologyKernel κ`. -/
theorem existsUnique_stationary_productTopologyKernel {N G : ℕ} [NeZero G]
    (κ : Fin N → Kernel (GridPos G) (GridPos G))
    (hw : ∀ i, IsReflectedGridWalk (κ i)) :
    have : ∀ i, IsMarkovKernel (κ i) := fun i ↦ ((isReflectedGridWalk_iff _).mp (hw i)).1
    ∃! π : Measure (Fin N → GridPos G),
      IsProbabilityMeasure π ∧ (productTopologyKernel κ).Invariant π := by
  intro hM
  have hirr : Kernel.IsIrreducible Measure.count (productTopologyKernel κ) :=
    isIrreducible_productTopologyKernel κ hw
  exact Kernel.existsUnique_invariant_probabilityMeasure (productTopologyKernel κ)

/-! ### 2. Stationary randomized rate regions -/

section LambdaRegions

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Expected own-queue departure capacity of MS `i` under topology weights `π` and stationary
randomized policy `rp`. -/
def D2DNetwork.stationaryOwnService (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) : ℝ :=
  ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k *
    (net.rateBS s k i * rp.q i s k + ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j)

/-- Expected relay-queue cellular departure capacity of MS `i` under `(π, rp)`. -/
def D2DNetwork.stationaryRelayService (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) : ℝ :=
  ∑ s : Fin S_card, ∑ k : Fin M, π s * (1 - rp.q i s k) * rp.w s k * net.rateBS s k i

/-- Expected relay-queue D2D arrival rate into MS `i` from other mobile stations under `(π, rp)`. -/
def D2DNetwork.stationaryRelayArrival (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) : ℝ :=
  ∑ s : Fin S_card, ∑ k : Fin M, ∑ j ∈ Finset.univ.erase i,
    π s * rp.w s k * net.rateD2D s k j i

/-- Expected total outgoing transmit power expended by MS `i` under `(π, rp)` across both cellular
and D2D links. -/
def D2DNetwork.stationaryPower (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) : ℝ :=
  ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k * net.totalPower k i

@[simp]
lemma D2DNetwork.stationaryOwnService_apply (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) :
    net.stationaryOwnService π rp i =
      ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k *
        (net.rateBS s k i * rp.q i s k +
          ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j) := by rfl

@[simp]
lemma D2DNetwork.stationaryRelayService_apply (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) :
    net.stationaryRelayService π rp i =
      ∑ s : Fin S_card, ∑ k : Fin M, π s * (1 - rp.q i s k) * rp.w s k * net.rateBS s k i := by
  rfl

@[simp]
lemma D2DNetwork.stationaryRelayArrival_apply (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) :
    net.stationaryRelayArrival π rp i =
      ∑ s : Fin S_card, ∑ k : Fin M, ∑ j ∈ Finset.univ.erase i,
        π s * rp.w s k * net.rateD2D s k j i := by rfl

@[simp]
lemma D2DNetwork.stationaryPower_apply (π : Fin S_card → ℝ)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) :
    net.stationaryPower π rp i =
      ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k * net.totalPower k i := by rfl

lemma D2DNetwork.stationaryOwnService_le_muMax {π : Fin S_card → ℝ}
    (hπ0 : ∀ s, 0 ≤ π s) (hπ1 : ∑ s : Fin S_card, π s = 1)
    (rp : StationaryRandomizedPolicy N S_card M) (i : Fin N) :
    net.stationaryOwnService π rp i ≤ net.muMax := by
  rw [stationaryOwnService_apply]
  have hinner (s : Fin S_card) (k : Fin M) :
      net.rateBS s k i * rp.q i s k + ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j ≤
        net.muMax := by
    have h1 : net.rateBS s k i * rp.q i s k ≤ net.rateBS s k i :=
      mul_le_of_le_one_right (net.rateBS_nonneg s k i) (rp.q_le_one i s k)
    have h2 : ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j =
        ∑ j : Fin N, net.rateD2D s k i j := net.sum_rateD2D_out_erase_eq s k i
    linarith [net.single_receiver_rate s k i]
  have hk (s : Fin S_card) :
      ∑ k : Fin M, π s * rp.w s k *
        (net.rateBS s k i * rp.q i s k + ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j) ≤
        π s * net.muMax := by
    calc ∑ k : Fin M, π s * rp.w s k *
            (net.rateBS s k i * rp.q i s k + ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j)
        ≤ ∑ k : Fin M, π s * rp.w s k * net.muMax :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hinner s k)
            (mul_nonneg (hπ0 s) (rp.w_nonneg s k))
      _ = π s * (∑ k : Fin M, rp.w s k) * net.muMax := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ π s * 1 * net.muMax :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rp.sum_w_le_one s) (hπ0 s))
            net.muMax_nonneg
      _ = π s * net.muMax := by ring
  calc ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k *
          (net.rateBS s k i * rp.q i s k + ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j)
      ≤ ∑ s : Fin S_card, π s * net.muMax := Finset.sum_le_sum fun s _ ↦ hk s
    _ = (∑ s : Fin S_card, π s) * net.muMax := (Finset.sum_mul _ _ _).symm
    _ = net.muMax := by rw [hπ1, one_mul]

/-- Stationary randomized rate region for nonnegative arrival rate vectors under topology
distribution `π`. -/
def D2DNetwork.lambdaIID (π : Fin S_card → ℝ) : Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧
    ∃ rp : StationaryRandomizedPolicy N S_card M,
      (∀ i, lam i ≤ net.stationaryOwnService π rp i) ∧
      (∀ i, net.stationaryRelayArrival π rp i ≤ net.stationaryRelayService π rp i) ∧
      (∀ i, net.stationaryPower π rp i ≤ net.avgPowerLimit i)}

@[simp]
lemma D2DNetwork.mem_lambdaIID_iff (π : Fin S_card → ℝ) (lam : Fin N → ℝ) :
    lam ∈ net.lambdaIID π ↔
      (∀ i, 0 ≤ lam i) ∧
      ∃ rp : StationaryRandomizedPolicy N S_card M,
        (∀ i, lam i ≤ net.stationaryOwnService π rp i) ∧
        (∀ i, net.stationaryRelayArrival π rp i ≤ net.stationaryRelayService π rp i) ∧
        (∀ i, net.stationaryPower π rp i ≤ net.avgPowerLimit i) := by rfl

/-- Strict-interior stabilizability (Slater slack `0 < δ` across own-queue, relay-queue, and
average-power constraints) required for positive recurrence of countable queue Markov chains. -/
def D2DNetwork.IsInteriorStabilizable (π : Fin S_card → ℝ) (lam : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧
  ∃ (δ : ℝ) (rp : StationaryRandomizedPolicy N S_card M), 0 < δ ∧
    (∀ i, lam i + δ ≤ net.stationaryOwnService π rp i) ∧
    (∀ i, net.stationaryRelayArrival π rp i + δ ≤ net.stationaryRelayService π rp i) ∧
    (∀ i, net.stationaryPower π rp i + δ ≤ net.avgPowerLimit i)

@[simp]
lemma D2DNetwork.isInteriorStabilizable_iff (π : Fin S_card → ℝ) (lam : Fin N → ℝ) :
    net.IsInteriorStabilizable π lam ↔
      (∀ i, 0 ≤ lam i) ∧
      ∃ (δ : ℝ) (rp : StationaryRandomizedPolicy N S_card M), 0 < δ ∧
        (∀ i, lam i + δ ≤ net.stationaryOwnService π rp i) ∧
        (∀ i, net.stationaryRelayArrival π rp i + δ ≤ net.stationaryRelayService π rp i) ∧
        (∀ i, net.stationaryPower π rp i + δ ≤ net.avgPowerLimit i) := by rfl

lemma D2DNetwork.IsInteriorStabilizable.mem_lambdaIID {π : Fin S_card → ℝ} {lam : Fin N → ℝ}
    (h : net.IsInteriorStabilizable π lam) :
    lam ∈ net.lambdaIID π := by
  rcases (isInteriorStabilizable_iff net π lam).mp h with ⟨hlam, δ, rp, hδ, hown, hrel, hpow⟩
  rw [mem_lambdaIID_iff]
  exact ⟨hlam, rp, fun i ↦ by linarith [hown i], fun i ↦ by linarith [hrel i],
    fun i ↦ by linarith [hpow i]⟩

/-- All-ones vector of dimension `N`. -/
def onesVec (N : ℕ) : Fin N → ℝ := fun _ ↦ 1

@[simp]
lemma onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by rfl

/-- Arrival-rate region shrunk by `ε • onesVec N` inside `lambdaIID π`. -/
def D2DNetwork.lambdaEps (π : Fin S_card → ℝ) (ε : ℝ) : Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ (lam + ε • onesVec N) ∈ net.lambdaIID π}

@[simp]
lemma D2DNetwork.mem_lambdaEps_iff (π : Fin S_card → ℝ) (ε : ℝ) (lam : Fin N → ℝ) :
    lam ∈ net.lambdaEps π ε ↔
      (∀ i, 0 ≤ lam i) ∧ (lam + ε • onesVec N) ∈ net.lambdaIID π := by rfl

/-- Strict-interior `ε`-shrunk arrival-rate region requiring `lam + ε • onesVec N` to lie in the
strict interior `IsInteriorStabilizable π` of `\Lambda_{IID}` (`0 < δ`). -/
def D2DNetwork.lambdaEpsInterior (π : Fin S_card → ℝ) (ε : ℝ) : Set (Fin N → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ net.IsInteriorStabilizable π (lam + ε • onesVec N)}

@[simp]
lemma D2DNetwork.mem_lambdaEpsInterior_iff (π : Fin S_card → ℝ) (ε : ℝ) (lam : Fin N → ℝ) :
    lam ∈ net.lambdaEpsInterior π ε ↔
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, 0 ≤ lam i + ε) ∧
      ∃ (δ : ℝ) (rp : StationaryRandomizedPolicy N S_card M), 0 < δ ∧
        (∀ i, lam i + ε + δ ≤ net.stationaryOwnService π rp i) ∧
        (∀ i, net.stationaryRelayArrival π rp i + δ ≤ net.stationaryRelayService π rp i) ∧
        (∀ i, net.stationaryPower π rp i + δ ≤ net.avgPowerLimit i) := by
  simp only [lambdaEpsInterior, Set.mem_ofPred_eq, isInteriorStabilizable_iff,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]

lemma D2DNetwork.mem_lambdaEps_of_mem_lambdaEpsInterior {π : Fin S_card → ℝ} {ε : ℝ}
    {lam : Fin N → ℝ} (h : lam ∈ net.lambdaEpsInterior π ε) :
    lam ∈ net.lambdaEps π ε :=
  ⟨h.1, h.2.mem_lambdaIID⟩

lemma D2DNetwork.isInteriorStabilizable_of_mem_lambdaEpsInterior {π : Fin S_card → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) {lam : Fin N → ℝ} (h : lam ∈ net.lambdaEpsInterior π ε) :
    net.IsInteriorStabilizable π lam := by
  rcases (mem_lambdaEpsInterior_iff net π ε lam).mp h with
    ⟨hlam, -, δ, rp, hδ, hown, hrel, hpow⟩
  rw [D2DNetwork.isInteriorStabilizable_iff]
  exact ⟨hlam, δ, rp, hδ, fun i ↦ by linarith [hown i], hrel, hpow⟩

end LambdaRegions

/-! ### 3. Discrete integer-packet/token network bridge -/

section DiscreteCarrierAPI

variable {N S_card M : ℕ} (dnet : DiscreteD2DNetwork N S_card M)

/-- Real-valued `D2DNetwork` canonically associated with `dnet : DiscreteD2DNetwork N S_card M`. -/
def DiscreteD2DNetwork.toD2DNetwork : D2DNetwork N S_card M where
  zeroIdx := dnet.zeroIdx
  powerBS k i := (dnet.powerBSNat k i : ℝ)
  powerD2D k i j := (dnet.powerD2DNat k i j : ℝ)
  rateBS s k i := (dnet.rateBSNat s k i : ℝ)
  rateD2D s k i j := (dnet.rateD2DNat s k i j : ℝ)
  avgPowerLimit i := (dnet.avgPowerLimitNat i : ℝ)
  aMax := (dnet.aMaxNat : ℝ)
  muMax := (dnet.muMaxNat : ℝ)
  pMax := (dnet.pMaxNat : ℝ)
  powerBS_zeroIdx i := by simp [dnet.powerBSNat_zeroIdx]
  powerD2D_zeroIdx i j := by simp [dnet.powerD2DNat_zeroIdx]
  rateBS_zeroIdx s i := by simp [dnet.rateBSNat_zeroIdx]
  rateD2D_zeroIdx s i j := by simp [dnet.rateD2DNat_zeroIdx]
  powerBS_nonneg _ _ := Nat.cast_nonneg _
  powerD2D_nonneg _ _ _ := Nat.cast_nonneg _
  powerD2D_diag k i := by simp [dnet.powerD2DNat_diag]
  rateBS_nonneg _ _ _ := Nat.cast_nonneg _
  rateD2D_nonneg _ _ _ _ := Nat.cast_nonneg _
  rateD2D_diag s k i := by simp [dnet.rateD2DNat_diag]
  rateBS_le_muMax s k i := by
    exact_mod_cast le_trans (Nat.le_add_right _ _) (dnet.single_receiver_rateNat s k i)
  rateD2D_le_muMax s k i j := by
    have hsum : dnet.rateD2DNat s k i j ≤ ∑ j' : Fin N, dnet.rateD2DNat s k i j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact_mod_cast le_trans hsum (le_trans (Nat.le_add_left _ _)
      (dnet.single_receiver_rateNat s k i))
  single_receiver_rate s k i := by exact_mod_cast dnet.single_receiver_rateNat s k i
  totalPower_le_pMax k i := by exact_mod_cast dnet.totalPowerNat_le_pMaxNat k i
  avgPowerLimit_nonneg _ := Nat.cast_nonneg _
  aMax_nonneg := Nat.cast_nonneg _
  muMax_nonneg := Nat.cast_nonneg _
  pMax_nonneg := Nat.cast_nonneg _

@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_zeroIdx :
    dnet.toD2DNetwork.zeroIdx = dnet.zeroIdx := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_powerBS (k : Fin M) (i : Fin N) :
    dnet.toD2DNetwork.powerBS k i = (dnet.powerBSNat k i : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_powerD2D (k : Fin M) (i j : Fin N) :
    dnet.toD2DNetwork.powerD2D k i j = (dnet.powerD2DNat k i j : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_rateBS (s : Fin S_card) (k : Fin M) (i : Fin N) :
    dnet.toD2DNetwork.rateBS s k i = (dnet.rateBSNat s k i : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_rateD2D (s : Fin S_card) (k : Fin M) (i j : Fin N) :
    dnet.toD2DNetwork.rateD2D s k i j = (dnet.rateD2DNat s k i j : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_avgPowerLimit (i : Fin N) :
    dnet.toD2DNetwork.avgPowerLimit i = (dnet.avgPowerLimitNat i : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_aMax :
    dnet.toD2DNetwork.aMax = (dnet.aMaxNat : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_muMax :
    dnet.toD2DNetwork.muMax = (dnet.muMaxNat : ℝ) := by rfl
@[simp] lemma DiscreteD2DNetwork.toD2DNetwork_pMax :
    dnet.toD2DNetwork.pMax = (dnet.pMaxNat : ℝ) := by rfl

/-- One-step natural-number queue update on `DiscreteQueueBacklog N` with cellular own/relay split
`ownSel`. -/
def DiscreteD2DNetwork.stepSplit (d : DiscreteQueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℕ) : DiscreteQueueBacklog N :=
  (fun i ↦ (d.1 i - (∑ j : Fin N, dnet.rateD2DNat s k i j +
      if ownSel i then dnet.rateBSNat s k i else 0)) + a i,
   fun i ↦ (d.2.1 i - (if ownSel i then 0 else dnet.rateBSNat s k i)) +
      ∑ j : Fin N, dnet.rateD2DNat s k j i,
   fun i ↦ (d.2.2 i - dnet.avgPowerLimitNat i) +
      (dnet.powerBSNat k i + ∑ j : Fin N, dnet.powerD2DNat k i j))

@[simp]
lemma DiscreteD2DNetwork.stepSplit_own (d : DiscreteQueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℕ) (i : Fin N) :
    (dnet.stepSplit d s k ownSel a).1 i =
      (d.1 i - (∑ j : Fin N, dnet.rateD2DNat s k i j +
        if ownSel i then dnet.rateBSNat s k i else 0)) + a i := by rfl

@[simp]
lemma DiscreteD2DNetwork.stepSplit_relay (d : DiscreteQueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℕ) (i : Fin N) :
    (dnet.stepSplit d s k ownSel a).2.1 i =
      (d.2.1 i - (if ownSel i then 0 else dnet.rateBSNat s k i)) +
        ∑ j : Fin N, dnet.rateD2DNat s k j i := by rfl

@[simp]
lemma DiscreteD2DNetwork.stepSplit_virt (d : DiscreteQueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℕ) (i : Fin N) :
    (dnet.stepSplit d s k ownSel a).2.2 i =
      (d.2.2 i - dnet.avgPowerLimitNat i) +
        (dnet.powerBSNat k i + ∑ j : Fin N, dnet.powerD2DNat k i j) := by rfl

private lemma natCast_sub_eq_max (m n : ℕ) : ((m - n : ℕ) : ℝ) = max ((m : ℝ) - (n : ℝ)) 0 := by
  rcases le_or_gt n m with hle | hgt
  · rw [Nat.cast_sub hle, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr hgt.le))]

/-- Casting `DiscreteD2DNetwork.stepSplit` into `QueueBacklog N` matches `D2DNetwork.queueStepSplit`
exactly. -/
theorem DiscreteD2DNetwork.toQueueBacklog_stepSplit (d : DiscreteQueueBacklog N) (s : Fin S_card)
    (k : Fin M) (ownSel : Fin N → Bool) (a : Fin N → ℕ) :
    (dnet.stepSplit d s k ownSel a).toQueueBacklog =
      dnet.toD2DNetwork.queueStepSplit d.toQueueBacklog s k ownSel (fun i ↦ (a i : ℝ)) := by
  ext i
  · simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ, stepSplit_own, Nat.cast_add,
      natCast_sub_eq_max, D2DNetwork.queueStepSplit_ownQ, D2DNetwork.nextOwnQueueSplit_apply,
      toD2DNetwork_rateD2D, toD2DNetwork_rateBS, sub_sub]
    congr 2
    cases ownSel i <;> simp
  · simp only [DiscreteQueueBacklog.toQueueBacklog_relayQ, stepSplit_relay, Nat.cast_add,
      natCast_sub_eq_max, D2DNetwork.queueStepSplit_relayQ, D2DNetwork.nextRelayQueueSplit_apply,
      toD2DNetwork_rateBS, toD2DNetwork_rateD2D, Nat.cast_sum]
    congr 2
    cases ownSel i <;> simp
  · simp only [DiscreteQueueBacklog.toQueueBacklog_virtQ, stepSplit_virt, Nat.cast_add,
      natCast_sub_eq_max, D2DNetwork.queueStepSplit_virtQ, D2DNetwork.nextVirtualQueue_apply,
      toD2DNetwork_avgPowerLimit, D2DNetwork.totalPower_apply, toD2DNetwork_powerBS,
      toD2DNetwork_powerD2D, Nat.cast_sum]

/-- Single-slot exogenous arrival distributions `arr i : PMF ℕ` supported in `{0, ..., aMaxNat}`. -/
def DiscreteD2DNetwork.IsBoundedArrivalPMF (arr : Fin N → PMF ℕ) : Prop :=
  ∀ i a, dnet.aMaxNat < a → arr i a = 0

@[simp]
lemma DiscreteD2DNetwork.isBoundedArrivalPMF_iff (arr : Fin N → PMF ℕ) :
    dnet.IsBoundedArrivalPMF arr ↔ ∀ i a, dnet.aMaxNat < a → arr i a = 0 := by rfl

/-- Expected packet arrivals per slot at MS `i` under bounded arrival distribution `arr i`. -/
noncomputable def DiscreteD2DNetwork.arrivalMean (arr : Fin N → PMF ℕ) (i : Fin N) : ℝ :=
  ∑ a ∈ Finset.Iic dnet.aMaxNat, (arr i a).toReal * (a : ℝ)

@[simp]
lemma DiscreteD2DNetwork.arrivalMean_apply (arr : Fin N → PMF ℕ) (i : Fin N) :
    dnet.arrivalMean arr i = ∑ a ∈ Finset.Iic dnet.aMaxNat, (arr i a).toReal * (a : ℝ) := by rfl

lemma DiscreteD2DNetwork.arrivalMean_nonneg (arr : Fin N → PMF ℕ) (i : Fin N) :
    0 ≤ dnet.arrivalMean arr i :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg a)

/-- Finite support cube `{0, ..., aMaxNat}^N` for joint single-slot arrivals. -/
def DiscreteD2DNetwork.jointArrivalBox : Finset (Fin N → ℕ) :=
  Fintype.piFinset fun _ : Fin N ↦ Finset.Iic dnet.aMaxNat

lemma DiscreteD2DNetwork.mem_jointArrivalBox_iff (a : Fin N → ℕ) :
    a ∈ dnet.jointArrivalBox ↔ ∀ i, a i ≤ dnet.aMaxNat := by
  simp [jointArrivalBox, Fintype.mem_piFinset]

lemma DiscreteD2DNetwork.sum_arrival_Iic_eq_one {arr : Fin N → PMF ℕ}
    (harr : dnet.IsBoundedArrivalPMF arr) (i : Fin N) :
    ∑ a ∈ Finset.Iic dnet.aMaxNat, arr i a = 1 := by
  have htsum : (∑' a : ℕ, arr i a) = ∑ a ∈ Finset.Iic dnet.aMaxNat, arr i a :=
    tsum_eq_sum fun a ha ↦ harr i a (not_le.mp (Finset.mem_Iic.not.mp ha))
  exact htsum.symm.trans (arr i).tsum_coe

lemma DiscreteD2DNetwork.sum_arrival_toReal_Iic_eq_one {arr : Fin N → PMF ℕ}
    (harr : dnet.IsBoundedArrivalPMF arr) (i : Fin N) :
    ∑ a ∈ Finset.Iic dnet.aMaxNat, (arr i a).toReal = 1 := by
  have h1 := congrArg ENNReal.toReal (dnet.sum_arrival_Iic_eq_one harr i)
  rwa [ENNReal.toReal_sum (fun a _ ↦ (arr i).apply_ne_top a), ENNReal.toReal_one] at h1

/-- Joint independent single-slot arrival distribution `∏ i, arr i (a i)` on `Fin N → ℕ`. -/
noncomputable def DiscreteD2DNetwork.jointArrivalPMF (arr : Fin N → PMF ℕ)
    (harr : dnet.IsBoundedArrivalPMF arr) : PMF (Fin N → ℕ) :=
  PMF.ofFinset
    (fun a ↦ if a ∈ dnet.jointArrivalBox then ∏ i : Fin N, arr i (a i) else 0)
    dnet.jointArrivalBox
    (by
      have h1 : (∑ a ∈ dnet.jointArrivalBox,
          if a ∈ dnet.jointArrivalBox then ∏ i : Fin N, arr i (a i) else 0) =
          ∑ a ∈ dnet.jointArrivalBox, ∏ i : Fin N, arr i (a i) :=
        Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [h1, jointArrivalBox,
        ← Finset.prod_univ_sum (t := fun _ : Fin N ↦ Finset.Iic dnet.aMaxNat)
          (f := fun i x ↦ arr i x)]
      exact Finset.prod_eq_one fun i _ ↦ dnet.sum_arrival_Iic_eq_one harr i)
    (fun a ha ↦ by simp [ha])

lemma DiscreteD2DNetwork.jointArrivalPMF_apply {arr : Fin N → PMF ℕ}
    (harr : dnet.IsBoundedArrivalPMF arr) (a : Fin N → ℕ) :
    dnet.jointArrivalPMF arr harr a =
      if a ∈ dnet.jointArrivalBox then ∏ i : Fin N, arr i (a i) else 0 := by
  simp [jointArrivalPMF]

lemma DiscreteD2DNetwork.jointArrivalPMF_toReal_of_mem {arr : Fin N → PMF ℕ}
    (harr : dnet.IsBoundedArrivalPMF arr) {a : Fin N → ℕ} (ha : a ∈ dnet.jointArrivalBox) :
    (dnet.jointArrivalPMF arr harr a).toReal = ∏ i : Fin N, (arr i (a i)).toReal := by
  rw [jointArrivalPMF_apply]
  simp [ha, ENNReal.toReal_prod]

lemma DiscreteD2DNetwork.sum_jointArrivalBox_toReal_eq_one {arr : Fin N → PMF ℕ}
    (harr : dnet.IsBoundedArrivalPMF arr) :
    ∑ a ∈ dnet.jointArrivalBox, (dnet.jointArrivalPMF arr harr a).toReal = 1 := by
  have h1 : (∑ a ∈ dnet.jointArrivalBox, (dnet.jointArrivalPMF arr harr a).toReal) =
      ∑ a ∈ dnet.jointArrivalBox, ∏ i : Fin N, (arr i (a i)).toReal :=
    Finset.sum_congr rfl fun a ha ↦ dnet.jointArrivalPMF_toReal_of_mem harr ha
  rw [h1, jointArrivalBox,
    ← Finset.prod_univ_sum (t := fun _ : Fin N ↦ Finset.Iic dnet.aMaxNat)
      (f := fun i x ↦ (arr i x).toReal)]
  exact Finset.prod_eq_one fun i _ ↦ dnet.sum_arrival_toReal_Iic_eq_one harr i

lemma DiscreteD2DNetwork.sum_jointArrivalBox_mul_coord_eq_arrivalMean {arr : Fin N → PMF ℕ}
    (harr : dnet.IsBoundedArrivalPMF arr) (i₀ : Fin N) :
    ∑ a ∈ dnet.jointArrivalBox, (dnet.jointArrivalPMF arr harr a).toReal * (a i₀ : ℝ) =
      dnet.arrivalMean arr i₀ := by
  classical
  have h1 : (∑ a ∈ dnet.jointArrivalBox, (dnet.jointArrivalPMF arr harr a).toReal * (a i₀ : ℝ)) =
      ∑ a ∈ dnet.jointArrivalBox,
        ∏ i : Fin N, (if i = i₀ then (arr i (a i)).toReal * (a i : ℝ) else (arr i (a i)).toReal) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [dnet.jointArrivalPMF_toReal_of_mem harr ha,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      have hp : (∏ x ∈ Finset.univ.erase i₀,
          if x = i₀ then (arr x (a x)).toReal * (a x : ℝ) else (arr x (a x)).toReal) =
          ∏ x ∈ Finset.univ.erase i₀, (arr x (a x)).toReal :=
        Finset.prod_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hp, mul_assoc]
  rw [h1, jointArrivalBox,
    ← Finset.prod_univ_sum (t := fun _ : Fin N ↦ Finset.Iic dnet.aMaxNat)
      (f := fun i x ↦ if i = i₀ then (arr i x).toReal * (x : ℝ) else (arr i x).toReal),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i₀)]
  have hrest : (∏ i ∈ Finset.univ.erase i₀,
      ∑ x ∈ Finset.Iic dnet.aMaxNat,
        if i = i₀ then (arr i x).toReal * (x : ℝ) else (arr i x).toReal) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simpa [hne] using dnet.sum_arrival_toReal_Iic_eq_one harr i
  rw [hrest, one_mul]
  simp

end DiscreteCarrierAPI

/-! ### 4. Back-pressure objective `W`, greedy argmax, and quadratic Lyapunov drift -/

/-- Greedy cellular own-versus-relay indicator selecting own queue on `(i, 0)` iff
`q.relayQ i ≤ q.ownQ i`. -/
noncomputable def optOwnBSIndicator {N : ℕ} (q : QueueBacklog N) (i : Fin N) : Bool :=
  decide (q.relayQ i ≤ q.ownQ i)

@[simp]
lemma optOwnBSIndicator_apply {N : ℕ} (q : QueueBacklog N) (i : Fin N) :
    optOwnBSIndicator q i = decide (q.relayQ i ≤ q.ownQ i) := by rfl

section BackpressureAPI

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Back-pressure and virtual-power objective `W(q, s, k)` maximizing D2D differential backlog plus
`max(ownQ i, relayQ i) * rateBS` minus virtual-power cost `virtQ i * totalPower`. -/
def D2DNetwork.backpressureWeight (q : QueueBacklog N) (s : Fin S_card) (k : Fin M) : ℝ :=
  (∑ i : Fin N,
    ((∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j) +
      max (q.ownQ i) (q.relayQ i) * net.rateBS s k i)) -
  ∑ i : Fin N, q.virtQ i * net.totalPower k i

/-- Split back-pressure objective parameterized by an arbitrary cellular queue-selection indicator
`ownSel : Fin N → Bool`. -/
def D2DNetwork.backpressureWeightSplit (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) : ℝ :=
  (∑ i : Fin N,
    ((∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j) +
      (if ownSel i then q.ownQ i else q.relayQ i) * net.rateBS s k i)) -
  ∑ i : Fin N, q.virtQ i * net.totalPower k i

@[simp]
lemma D2DNetwork.backpressureWeight_apply (q : QueueBacklog N) (s : Fin S_card) (k : Fin M) :
    net.backpressureWeight q s k =
      (∑ i : Fin N,
        ((∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j) +
          max (q.ownQ i) (q.relayQ i) * net.rateBS s k i)) -
      ∑ i : Fin N, q.virtQ i * net.totalPower k i := by rfl

@[simp]
lemma D2DNetwork.backpressureWeightSplit_apply (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) :
    net.backpressureWeightSplit q s k ownSel =
      (∑ i : Fin N,
        ((∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j) +
          (if ownSel i then q.ownQ i else q.relayQ i) * net.rateBS s k i)) -
      ∑ i : Fin N, q.virtQ i * net.totalPower k i := by rfl

lemma D2DNetwork.backpressureWeightSplit_optOwnBSIndicator (q : QueueBacklog N) (s : Fin S_card)
    (k : Fin M) :
    net.backpressureWeightSplit q s k (optOwnBSIndicator q) = net.backpressureWeight q s k := by
  simp only [backpressureWeightSplit_apply, backpressureWeight_apply, sub_left_inj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [optOwnBSIndicator_apply]
  by_cases h : q.relayQ i ≤ q.ownQ i
  · simp [h]
  · simp [h, max_eq_right (le_of_not_ge h)]

lemma D2DNetwork.backpressureWeight_zeroIdx (q : QueueBacklog N) (s : Fin S_card) :
    net.backpressureWeight q s net.zeroIdx = 0 := by
  simp [backpressureWeight_apply, net.rateD2D_zeroIdx, net.rateBS_zeroIdx,
    net.powerBS_zeroIdx, net.powerD2D_zeroIdx]

private lemma exists_optScheduleIdx (q : QueueBacklog N) (s : Fin S_card) :
    ∃ kStar : Fin M, ∀ k : Fin M,
      net.backpressureWeight q s k ≤ net.backpressureWeight q s kStar := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨net.zeroIdx, Finset.mem_univ _⟩
  obtain ⟨kStar, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k ↦ net.backpressureWeight q s k) hne
  exact ⟨kStar, fun k ↦ hk k (Finset.mem_univ k)⟩

/-- Greedy power-vector index maximizing `backpressureWeight q s` over `Fin M`. -/
noncomputable def D2DNetwork.optScheduleIdx (q : QueueBacklog N) (s : Fin S_card) : Fin M :=
  (exists_optScheduleIdx net q s).choose

/-- Optimality of `optScheduleIdx` over all feasible schedules `k : Fin M`. -/
theorem D2DNetwork.backpressureWeight_le_optScheduleIdx (q : QueueBacklog N) (s : Fin S_card)
    (k : Fin M) :
    net.backpressureWeight q s k ≤ net.backpressureWeight q s (net.optScheduleIdx q s) :=
  (exists_optScheduleIdx net q s).choose_spec k

lemma D2DNetwork.optScheduleIdx_weight_nonneg (q : QueueBacklog N) (s : Fin S_card) :
    0 ≤ net.backpressureWeight q s (net.optScheduleIdx q s) := by
  have h := net.backpressureWeight_le_optScheduleIdx q s net.zeroIdx
  rwa [net.backpressureWeight_zeroIdx] at h

/-- Lower bound on the `π`-weighted optimal back-pressure objective against any stationary
randomized policy `rp`. -/
theorem D2DNetwork.sum_stationary_backpressureWeight_ge {π : Fin S_card → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (rp : StationaryRandomizedPolicy N S_card M)
    (q : QueueBacklog N) :
    ∑ i : Fin N, (q.ownQ i * net.stationaryOwnService π rp i +
        q.relayQ i * (net.stationaryRelayService π rp i - net.stationaryRelayArrival π rp i) -
        q.virtQ i * net.stationaryPower π rp i) ≤
      ∑ s : Fin S_card, π s * net.backpressureWeight q s (net.optScheduleIdx q s) := by
  have hstep1 : ∀ s : Fin S_card,
      ∑ k : Fin M, rp.w s k * net.backpressureWeight q s k ≤
        net.backpressureWeight q s (net.optScheduleIdx q s) := fun s ↦ by
    calc ∑ k : Fin M, rp.w s k * net.backpressureWeight q s k
        ≤ ∑ k : Fin M, rp.w s k * net.backpressureWeight q s (net.optScheduleIdx q s) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (net.backpressureWeight_le_optScheduleIdx q s k) (rp.w_nonneg s k)
      _ = (∑ k : Fin M, rp.w s k) * net.backpressureWeight q s (net.optScheduleIdx q s) := by
          rw [Finset.sum_mul]
      _ ≤ 1 * net.backpressureWeight q s (net.optScheduleIdx q s) :=
          mul_le_mul_of_nonneg_right (rp.sum_w_le_one s) (net.optScheduleIdx_weight_nonneg q s)
      _ = net.backpressureWeight q s (net.optScheduleIdx q s) := one_mul _
  have hstep2 : ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k * net.backpressureWeight q s k ≤
      ∑ s : Fin S_card, π s * net.backpressureWeight q s (net.optScheduleIdx q s) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    calc ∑ k : Fin M, π s * rp.w s k * net.backpressureWeight q s k
        = π s * ∑ k : Fin M, rp.w s k * net.backpressureWeight q s k := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ ≤ π s * net.backpressureWeight q s (net.optScheduleIdx q s) :=
          mul_le_mul_of_nonneg_left (hstep1 s) (hπ s)
  refine le_trans ?_ hstep2
  have hmax_ge (s : Fin S_card) (k : Fin M) (i : Fin N) :
      (q.ownQ i * rp.q i s k + q.relayQ i * (1 - rp.q i s k)) * net.rateBS s k i ≤
        max (q.ownQ i) (q.relayQ i) * net.rateBS s k i := by
    refine mul_le_mul_of_nonneg_right ?_ (net.rateBS_nonneg s k i)
    have hq0 := rp.q_nonneg i s k
    have hq1 : 0 ≤ 1 - rp.q i s k := sub_nonneg.mpr (rp.q_le_one i s k)
    have hx : q.ownQ i ≤ max (q.ownQ i) (q.relayQ i) := le_max_left _ _
    have hy : q.relayQ i ≤ max (q.ownQ i) (q.relayQ i) := le_max_right _ _
    calc q.ownQ i * rp.q i s k + q.relayQ i * (1 - rp.q i s k)
        ≤ max (q.ownQ i) (q.relayQ i) * rp.q i s k +
            max (q.ownQ i) (q.relayQ i) * (1 - rp.q i s k) :=
          add_le_add (mul_le_mul_of_nonneg_right hx hq0) (mul_le_mul_of_nonneg_right hy hq1)
      _ = max (q.ownQ i) (q.relayQ i) := by ring
  have hswap_d2d (s : Fin S_card) (k : Fin M) :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j =
        ∑ i : Fin N, (q.ownQ i * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j -
          q.relayQ i * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k j i) := by
    simp_rw [net.sum_rateD2D_out_erase_eq, net.sum_rateD2D_in_erase_eq]
    have h1 : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (q.ownQ i - q.relayQ j) * net.rateD2D s k i j =
        ∑ j : Fin N, (q.ownQ i - q.relayQ j) * net.rateD2D s k i j := fun i ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), net.rateD2D_diag, mul_zero, sub_zero]
    simp_rw [h1, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hswap : ∑ i : Fin N, ∑ j : Fin N, q.relayQ j * net.rateD2D s k i j =
        ∑ i : Fin N, q.relayQ i * ∑ j : Fin N, net.rateD2D s k j i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap]
  have h_eq : ∑ i : Fin N, (q.ownQ i * net.stationaryOwnService π rp i +
        q.relayQ i * (net.stationaryRelayService π rp i - net.stationaryRelayArrival π rp i) -
        q.virtQ i * net.stationaryPower π rp i) =
      ∑ s : Fin S_card, ∑ k : Fin M, π s * rp.w s k *
        ((∑ i : Fin N, ((∑ j ∈ Finset.univ.erase i,
            (q.ownQ i - q.relayQ j) * net.rateD2D s k i j) +
            (q.ownQ i * rp.q i s k + q.relayQ i * (1 - rp.q i s k)) * net.rateBS s k i)) -
          ∑ i : Fin N, q.virtQ i * net.totalPower k i) := by
    trans (∑ i : Fin N, ∑ s : Fin S_card, ∑ k : Fin M,
      (π s * rp.w s k * ((q.ownQ i * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j -
        q.relayQ i * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k j i) +
        (q.ownQ i * rp.q i s k + q.relayQ i * (1 - rp.q i s k)) * net.rateBS s k i) -
        π s * rp.w s k * (q.virtQ i * net.totalPower k i)))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hown : q.ownQ i * net.stationaryOwnService π rp i =
          ∑ s : Fin S_card, ∑ k : Fin M, q.ownQ i * (π s * rp.w s k *
            (net.rateBS s k i * rp.q i s k +
              ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j)) := by
        rw [stationaryOwnService_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      have hrel : q.relayQ i * (net.stationaryRelayService π rp i -
            net.stationaryRelayArrival π rp i) =
          ∑ s : Fin S_card, ∑ k : Fin M, q.relayQ i *
            (π s * (1 - rp.q i s k) * rp.w s k * net.rateBS s k i -
              π s * rp.w s k * ∑ j ∈ Finset.univ.erase i, net.rateD2D s k j i) := by
        rw [stationaryRelayService_apply, stationaryRelayArrival_apply,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
      have hpow : q.virtQ i * net.stationaryPower π rp i =
          ∑ s : Fin S_card, ∑ k : Fin M, q.virtQ i * (π s * rp.w s k * net.totalPower k i) := by
        rw [stationaryPower_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [hown, hrel, hpow, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← mul_sub,
        hswap_d2d]
  rw [h_eq]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ s) (rp.w_nonneg s k))
  rw [backpressureWeight_apply]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ add_le_add_right (hmax_ge s k i) _) _

end BackpressureAPI

end Papers.arxiv_1808_03881
