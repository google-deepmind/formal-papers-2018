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

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Papers.arxiv_1808_03881.Basic
public import TauCeti.Probability.Kernel.ClosedClass.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.Invariance

/-!
# Quadratic Lyapunov Function, One-Step Drift, and Foster–Lyapunov Queue Stability

Formalizes the sum-of-squares Lyapunov function, the master one-step quadratic drift bound along
`D2DNetwork.queueStepSplit`, finiteness of bounded-backlog sublevel sets on
`DiscreteQueueBacklog N`, and the irreducibility-free Foster–Lyapunov stability theorem for
countable-state queue Markov chains in Section IV of Soubhik Deb, Prasanna Chaporkar, and Abhay
Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
(`arXiv:1808.03881v1`), under standard Lean axioms.

## Main declarations

* `lyapunovSumSq`, `queueL1Norm`: quadratic Lyapunov function across own, relay, and virtual queues
  and aggregate `\ell_1` queue norm.
* `D2DNetwork.oneStepDriftConst`, `D2DNetwork.lyapunovSumSq_queueStepSplit_sub_le`: uniform
  second-order drift constant and one-step quadratic Lyapunov inequality along `queueStepSplit`.
* `finite_discreteQueueBacklog_sublevel`: finiteness of `\ell_1`-norm sublevel sets on
  `DiscreteQueueBacklog N`.
* `IsQueueChainStable`, `isQueueChainStable_of_linear_lyapunov_drift`: countable-state Markov-chain
  stability predicate and Foster–Lyapunov linear-drift theorem without assuming global
  irreducibility of unreachable virtual/relay queue states.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section IV:
  - Equation (15) (`\label{eq:Lyaopt}`, line 264): `lyapunovSumSq`,
    `D2DNetwork.lyapunovSumSq_queueStepSplit_sub_le`.
  - Foster's theorem stability bridge (lines 266--280, 299--306, 338--346):
    `finite_discreteQueueBacklog_sublevel`, `IsQueueChainStable`,
    `isQueueChainStable_of_linear_lyapunov_drift`.
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Topology

/-- Sum-of-squares Lyapunov function across own, relay, and virtual queues. -/
def lyapunovSumSq {N : ℕ} (q : QueueBacklog N) : ℝ :=
  ∑ i : Fin N, (q.ownQ i ^ 2 + q.relayQ i ^ 2 + q.virtQ i ^ 2)

lemma lyapunovSumSq_def {N : ℕ} :
    (lyapunovSumSq (N := N)) =
      fun q ↦ ∑ i : Fin N, (q.ownQ i ^ 2 + q.relayQ i ^ 2 + q.virtQ i ^ 2) := by rfl

@[simp]
lemma lyapunovSumSq_apply {N : ℕ} (q : QueueBacklog N) :
    lyapunovSumSq q = ∑ i : Fin N, (q.ownQ i ^ 2 + q.relayQ i ^ 2 + q.virtQ i ^ 2) := by rfl

lemma lyapunovSumSq_nonneg {N : ℕ} (q : QueueBacklog N) : 0 ≤ lyapunovSumSq q :=
  Finset.sum_nonneg fun i _ ↦
    add_nonneg (add_nonneg (sq_nonneg (q.ownQ i)) (sq_nonneg (q.relayQ i)))
      (sq_nonneg (q.virtQ i))

/-- Aggregate `\ell_1` queue norm `∑ i, (ownQ i + relayQ i + virtQ i)`. -/
def queueL1Norm {N : ℕ} (q : QueueBacklog N) : ℝ :=
  ∑ i : Fin N, (q.ownQ i + q.relayQ i + q.virtQ i)

@[simp]
lemma queueL1Norm_apply {N : ℕ} (q : QueueBacklog N) :
    queueL1Norm q = ∑ i : Fin N, (q.ownQ i + q.relayQ i + q.virtQ i) := by rfl

lemma queueL1Norm_nonneg {N : ℕ} {q : QueueBacklog N} (hq : q.Nonneg) : 0 ≤ queueL1Norm q := by
  rcases (QueueBacklog.nonneg_iff q).mp hq with ⟨h1, h2, h3⟩
  exact Finset.sum_nonneg fun i _ ↦ add_nonneg (add_nonneg (h1 i) (h2 i)) (h3 i)

private lemma sq_max_sub_add_le {x d a : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (ha : 0 ≤ a) :
    (max (x - d) 0 + a) ^ 2 - x ^ 2 ≤ d ^ 2 + a ^ 2 + 2 * x * a - 2 * x * d := by
  have hm_sq : max (x - d) 0 ^ 2 ≤ (x - d) ^ 2 := by
    rcases le_total (x - d) 0 with hle | hge
    · rw [max_eq_right hle, zero_pow two_ne_zero]
      exact sq_nonneg (x - d)
    · rw [max_eq_left hge]
  have hm_le : max (x - d) 0 ≤ x := max_le (sub_le_self x hd) hx
  have hmul : 2 * a * max (x - d) 0 ≤ 2 * a * x :=
    mul_le_mul_of_nonneg_left hm_le (mul_nonneg zero_le_two ha)
  nlinarith

section OneStepDrift

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Uniform one-step quadratic drift constant bounding the second-order arrival, service, and
power terms across all `N` mobile stations. -/
def D2DNetwork.oneStepDriftConst : ℝ :=
  ∑ i : Fin N, (net.muMax ^ 2 + net.aMax ^ 2 + net.muMax ^ 2 + ((N : ℝ) * net.muMax) ^ 2 +
    net.avgPowerLimit i ^ 2 + net.pMax ^ 2)

lemma D2DNetwork.oneStepDriftConst_nonneg : 0 ≤ net.oneStepDriftConst :=
  Finset.sum_nonneg fun i _ ↦ by positivity

/-- Master one-step quadratic Lyapunov inequality along `queueStepSplit` for any schedule `k` and
cellular split indicator `ownSel`. -/
theorem D2DNetwork.lyapunovSumSq_queueStepSplit_sub_le {q : QueueBacklog N} (hq : q.Nonneg)
    (s : Fin S_card) (k : Fin M) (ownSel : Fin N → Bool) {a : Fin N → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (haMax : ∀ i, a i ≤ net.aMax) :
    lyapunovSumSq (net.queueStepSplit q s k ownSel a) - lyapunovSumSq q ≤
      net.oneStepDriftConst + 2 * ∑ i : Fin N, q.ownQ i * a i -
        2 * ∑ i : Fin N, q.virtQ i * net.avgPowerLimit i -
        2 * net.backpressureWeightSplit q s k ownSel := by
  rcases (QueueBacklog.nonneg_iff q).mp hq with ⟨hq1, hq2, hq3⟩
  rw [lyapunovSumSq_apply, lyapunovSumSq_apply, ← Finset.sum_sub_distrib]
  have hterm (i : Fin N) :
      ((net.queueStepSplit q s k ownSel a).ownQ i ^ 2 +
        (net.queueStepSplit q s k ownSel a).relayQ i ^ 2 +
        (net.queueStepSplit q s k ownSel a).virtQ i ^ 2) -
        (q.ownQ i ^ 2 + q.relayQ i ^ 2 + q.virtQ i ^ 2) ≤
      (net.muMax ^ 2 + net.aMax ^ 2 + net.muMax ^ 2 + ((N : ℝ) * net.muMax) ^ 2 +
        net.avgPowerLimit i ^ 2 + net.pMax ^ 2) +
        2 * q.ownQ i * a i - 2 * q.virtQ i * net.avgPowerLimit i -
        2 * (q.ownQ i * (∑ j : Fin N, net.rateD2D s k i j +
          if ownSel i then net.rateBS s k i else 0)) +
        2 * q.relayQ i * (∑ j : Fin N, net.rateD2D s k j i) -
        2 * q.relayQ i * (if ownSel i then 0 else net.rateBS s k i) +
        2 * q.virtQ i * net.totalPower k i := by
    let dx : ℝ := ∑ j : Fin N, net.rateD2D s k i j + if ownSel i then net.rateBS s k i else 0
    let dy : ℝ := if ownSel i then 0 else net.rateBS s k i
    let ay : ℝ := ∑ j : Fin N, net.rateD2D s k j i
    have hdx0 : 0 ≤ dx := add_nonneg (net.sum_rateD2D_out_nonneg s k i)
      (by split_ifs <;> [exact net.rateBS_nonneg s k i; exact le_rfl])
    have hdx_le : dx ≤ net.muMax := by
      have hsr := net.single_receiver_rate s k i
      have hb0 := net.rateBS_nonneg s k i
      dsimp [dx]; split_ifs <;> linarith
    have hdy0 : 0 ≤ dy := by dsimp [dy]; split_ifs <;> [exact le_rfl; exact net.rateBS_nonneg s k i]
    have hdy_le : dy ≤ net.muMax := by
      dsimp [dy]; split_ifs <;> [exact net.muMax_nonneg; exact net.rateBS_le_muMax s k i]
    have hay0 : 0 ≤ ay := net.sum_rateD2D_in_nonneg s k i
    have hay_le : ay ≤ (N : ℝ) * net.muMax := net.sum_rateD2D_in_le s k i
    have hown_eq : (net.queueStepSplit q s k ownSel a).ownQ i = max (q.ownQ i - dx) 0 + a i := by
      simp [dx, sub_sub]
    have hrel_eq : (net.queueStepSplit q s k ownSel a).relayQ i =
        max (q.relayQ i - dy) 0 + ay := by
      simp [dy, ay]
    have hvirt_eq : (net.queueStepSplit q s k ownSel a).virtQ i =
        max (q.virtQ i - net.avgPowerLimit i) 0 + net.totalPower k i := by simp
    have hx := sq_max_sub_add_le (hq1 i) hdx0 (ha0 i)
    have hy := sq_max_sub_add_le (hq2 i) hdy0 hay0
    have hu := sq_max_sub_add_le (hq3 i) (net.avgPowerLimit_nonneg i) (net.totalPower_nonneg k i)
    have hdx2 : dx ^ 2 ≤ net.muMax ^ 2 := sq_le_sq' (by linarith [net.muMax_nonneg]) hdx_le
    have ha2 : a i ^ 2 ≤ net.aMax ^ 2 := sq_le_sq' (by linarith [ha0 i, net.aMax_nonneg]) (haMax i)
    have hdy2 : dy ^ 2 ≤ net.muMax ^ 2 := sq_le_sq' (by linarith [net.muMax_nonneg]) hdy_le
    have hay2 : ay ^ 2 ≤ ((N : ℝ) * net.muMax) ^ 2 :=
      sq_le_sq' (by linarith [hay0, hay_le]) hay_le
    have hp2 : net.totalPower k i ^ 2 ≤ net.pMax ^ 2 :=
      sq_le_sq' (by linarith [net.totalPower_nonneg k i, net.pMax_nonneg]) (net.totalPower_le k i)
    rw [hown_eq, hrel_eq, hvirt_eq]
    dsimp [dx, dy, ay] at hx hy ⊢
    linarith
  calc ∑ i : Fin N, (((net.queueStepSplit q s k ownSel a).ownQ i ^ 2 +
        (net.queueStepSplit q s k ownSel a).relayQ i ^ 2 +
        (net.queueStepSplit q s k ownSel a).virtQ i ^ 2) -
        (q.ownQ i ^ 2 + q.relayQ i ^ 2 + q.virtQ i ^ 2))
      ≤ ∑ i : Fin N, ((net.muMax ^ 2 + net.aMax ^ 2 + net.muMax ^ 2 +
          ((N : ℝ) * net.muMax) ^ 2 + net.avgPowerLimit i ^ 2 + net.pMax ^ 2) +
          2 * q.ownQ i * a i - 2 * q.virtQ i * net.avgPowerLimit i -
          2 * (q.ownQ i * (∑ j : Fin N, net.rateD2D s k i j +
            if ownSel i then net.rateBS s k i else 0)) +
          2 * q.relayQ i * (∑ j : Fin N, net.rateD2D s k j i) -
          2 * q.relayQ i * (if ownSel i then 0 else net.rateBS s k i) +
          2 * q.virtQ i * net.totalPower k i) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = net.oneStepDriftConst + 2 * ∑ i : Fin N, q.ownQ i * a i -
          2 * ∑ i : Fin N, q.virtQ i * net.avgPowerLimit i -
          2 * net.backpressureWeightSplit q s k ownSel := by
      rw [oneStepDriftConst, backpressureWeightSplit_apply]
      have hswap : ∑ i : Fin N, q.relayQ i * ∑ j : Fin N, net.rateD2D s k j i =
          ∑ i : Fin N, ∑ j : Fin N, q.relayQ j * net.rateD2D s k i j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      have herase (i : Fin N) : ∑ j ∈ Finset.univ.erase i,
          (q.ownQ i - q.relayQ j) * net.rateD2D s k i j =
          q.ownQ i * ∑ j : Fin N, net.rateD2D s k i j -
            ∑ j : Fin N, q.relayQ j * net.rateD2D s k i j := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), net.rateD2D_diag, mul_zero, sub_zero]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hbs (i : Fin N) :
          q.ownQ i * (if ownSel i then net.rateBS s k i else 0) +
            q.relayQ i * (if ownSel i then 0 else net.rateBS s k i) =
          (if ownSel i then q.ownQ i else q.relayQ i) * net.rateBS s k i := by
        cases ownSel i <;> simp
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
        mul_add, mul_sub]
      simp_rw [herase, hswap, ← hbs]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
      ring

end OneStepDrift

/-- Sublevel sets of `queueL1Norm` on `DiscreteQueueBacklog N` are finite for every real bound
`B`. -/
theorem finite_discreteQueueBacklog_sublevel (N : ℕ) (B : ℝ) :
    {d : DiscreteQueueBacklog N | queueL1Norm d.toQueueBacklog ≤ B}.Finite := by
  by_cases hB : B < 0
  · refine Set.Finite.subset Set.finite_empty fun d hd ↦ ?_
    exact absurd (hB.trans_le (queueL1Norm_nonneg d.toQueueBacklog_nonneg)) (not_lt_of_ge hd)
  · push Not at hB
    let M_nat : ℕ := Nat.floor B + 1
    let box : Set (DiscreteQueueBacklog N) :=
      {d | (∀ i, d.1 i < M_nat) ∧ (∀ i, d.2.1 i < M_nat) ∧ (∀ i, d.2.2 i < M_nat)}
    have hbox_fin : box.Finite := by
      let e : (Fin N → Fin M_nat) × (Fin N → Fin M_nat) × (Fin N → Fin M_nat) →
          DiscreteQueueBacklog N :=
        fun p ↦ (fun i ↦ (p.1 i).1, fun i ↦ (p.2.1 i).1, fun i ↦ (p.2.2 i).1)
      refine (Set.finite_range e).subset fun d hd ↦ ?_
      rcases hd with ⟨h1, h2, h3⟩
      exact ⟨(fun i ↦ ⟨d.1 i, h1 i⟩, fun i ↦ ⟨d.2.1 i, h2 i⟩, fun i ↦ ⟨d.2.2 i, h3 i⟩), rfl⟩
    refine hbox_fin.subset fun d hd ↦ ?_
    have hterm (i : Fin N) : (d.1 i : ℝ) + (d.2.1 i : ℝ) + (d.2.2 i : ℝ) ≤ B := by
      have hnn := (QueueBacklog.nonneg_iff _).mp d.toQueueBacklog_nonneg
      have hle : d.toQueueBacklog.ownQ i + d.toQueueBacklog.relayQ i + d.toQueueBacklog.virtQ i ≤
          queueL1Norm d.toQueueBacklog := by
        rw [queueL1Norm_apply]
        exact Finset.single_le_sum
          (fun j _ ↦ add_nonneg (add_nonneg (hnn.1 j) (hnn.2.1 j)) (hnn.2.2 j))
          (Finset.mem_univ i)
      simp only [DiscreteQueueBacklog.toQueueBacklog_ownQ,
        DiscreteQueueBacklog.toQueueBacklog_relayQ,
        DiscreteQueueBacklog.toQueueBacklog_virtQ] at hle
      exact hle.trans hd
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · exact Nat.lt_succ_of_le (Nat.le_floor (by
        linarith [hterm i, Nat.cast_nonneg (α := ℝ) (d.2.1 i), Nat.cast_nonneg (α := ℝ) (d.2.2 i)]))
    · exact Nat.lt_succ_of_le (Nat.le_floor (by
        linarith [hterm i, Nat.cast_nonneg (α := ℝ) (d.1 i), Nat.cast_nonneg (α := ℝ) (d.2.2 i)]))
    · exact Nat.lt_succ_of_le (Nat.le_floor (by
        linarith [hterm i, Nat.cast_nonneg (α := ℝ) (d.1 i), Nat.cast_nonneg (α := ℝ) (d.2.1 i)]))

/-- Countable-state Markov-chain queue stability predicate for a transition kernel `κ` on `State`
with queue projection `proj : State → DiscreteQueueBacklog N`:
(1) there exists a finite nonempty bounded-backlog set `A` with finite mean return time from every
    initial state `x`,
(2) `κ` admits at least one invariant probability distribution `π`, and
(3) under *every* invariant probability distribution `π` of `κ`, every state in the support of `π`
    is positive recurrent and every own, relay, and virtual queue has finite expected length. -/
def IsQueueChainStable {N : ℕ} {State : Type*} [MeasurableSpace State]
    (κ : Kernel State State) [IsMarkovKernel κ]
    (proj : State → DiscreteQueueBacklog N) : Prop :=
  (∃ A : Set State, A.Finite ∧ A.Nonempty ∧ ∀ x : State, κ.meanSetReturnTime A x < ∞) ∧
  (∃ π : Measure State, IsProbabilityMeasure π ∧ κ.Invariant π) ∧
  ∀ (π : Measure State), IsProbabilityMeasure π → κ.Invariant π →
    (∀ x : State, 0 < π {x} → κ.IsPositiveRecurrent x) ∧
    ∀ i : Fin N,
      Summable (fun x : State ↦ π.real {x} * ((proj x).1 i : ℝ)) ∧
      Summable (fun x : State ↦ π.real {x} * ((proj x).2.1 i : ℝ)) ∧
      Summable (fun x : State ↦ π.real {x} * ((proj x).2.2 i : ℝ))

@[simp]
lemma isQueueChainStable_iff {N : ℕ} {State : Type*} [MeasurableSpace State]
    (κ : Kernel State State) [IsMarkovKernel κ]
    (proj : State → DiscreteQueueBacklog N) :
    IsQueueChainStable κ proj ↔
      (∃ A : Set State, A.Finite ∧ A.Nonempty ∧ ∀ x : State, κ.meanSetReturnTime A x < ∞) ∧
      (∃ π : Measure State, IsProbabilityMeasure π ∧ κ.Invariant π) ∧
      ∀ (π : Measure State), IsProbabilityMeasure π → κ.Invariant π →
        (∀ x : State, 0 < π {x} → κ.IsPositiveRecurrent x) ∧
        ∀ i : Fin N,
          Summable (fun x : State ↦ π.real {x} * ((proj x).1 i : ℝ)) ∧
          Summable (fun x : State ↦ π.real {x} * ((proj x).2.1 i : ℝ)) ∧
          Summable (fun x : State ↦ π.real {x} * ((proj x).2.2 i : ℝ)) := by rfl

private lemma tsum_mul_ofReal_eq_local {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] {g : S → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hs : Summable fun y ↦ μ.real {y} * g y) :
    ∑' y, μ {y} * ENNReal.ofReal (g y) = ENNReal.ofReal (∑' y, μ.real {y} * g y) := by
  have hterm (y : S) : μ {y} * ENNReal.ofReal (g y) = ENNReal.ofReal (μ.real {y} * g y) := by
    rw [Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ {y})]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg (f := fun y ↦ μ.real {y} * g y)
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 y)) hs).symm

private lemma exists_invariant_probabilityMeasure_finite {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (K : Kernel α α) [IsMarkovKernel K] :
    ∃ ν : Measure α, IsProbabilityMeasure ν ∧ K.Invariant ν := by
  classical
  have : Countable α := Finite.to_countable
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨y₀, hclosed⟩ := K.exists_isClosedSet_communicatingClass
  let C : Set α := K.communicatingClass y₀
  have hC : MeasurableSet C := K.measurableSet_communicatingClass y₀
  have : Nonempty C :=
    ⟨⟨y₀, (K.mem_communicatingClass_iff y₀ y₀).mpr (Kernel.Communicates.refl y₀)⟩⟩
  have hMK : IsMarkovKernel (K.subtype hC) :=
    (K.isMarkovKernel_subtype_iff_isClosedSet hC).mpr hclosed
  have hirr : Kernel.IsIrreducible Measure.count (K.subtype hC) :=
    K.isIrreducible_subtype_communicatingClass y₀
  obtain ⟨ν₀, ⟨hν₀_prob, hν₀_inv⟩, -⟩ := Kernel.existsUnique_invariant_probabilityMeasure
    (K.subtype hC)
  have : IsProbabilityMeasure ν₀ := hν₀_prob
  have hprob_map : IsProbabilityMeasure (ν₀.map Subtype.val) :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨ν₀.map Subtype.val, hprob_map, ?_⟩
  rw [Kernel.invariant_iff_singleton]
  intro y
  rw [tsum_fintype]
  have hmap_sing (z : α) :
      (ν₀.map Subtype.val) {z} = if hz : z ∈ C then ν₀ {⟨z, hz⟩} else 0 := by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton z)]
    by_cases hz : z ∈ C
    · simp only [hz, ↓reduceDIte]
      have hpre : Subtype.val ⁻¹' ({z} : Set α) = ({⟨z, hz⟩} : Set C) := by
        ext ⟨w, hw⟩; simp
      rw [hpre]
    · simp only [hz, ↓reduceDIte]
      have hpre : Subtype.val ⁻¹' ({z} : Set α) = (∅ : Set C) := by
        ext ⟨w, hw⟩; simp [show w ≠ z from fun h ↦ hz (h ▸ hw)]
      rw [hpre, measure_empty]
  simp_rw [hmap_sing]
  have hsum_sub : (∑ x : α, (if hx : x ∈ C then ν₀ {⟨x, hx⟩} else 0) * K x {y}) =
      ∑ x : C, ν₀ {x} * K x.1 {y} := by
    let f : α → ℝ≥0∞ := fun x ↦ if hx : x ∈ C then ν₀ {⟨x, hx⟩} * K x {y} else 0
    have h1 : (∑ x : α, (if hx : x ∈ C then ν₀ {⟨x, hx⟩} else 0) * K x {y}) =
        ∑ x ∈ Finset.univ.filter (· ∈ C), f x := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ C <;> simp [f, hx]
    have h2 : ∑ x ∈ Finset.univ.filter (· ∈ C), f x = ∑ x : C, f x.1 :=
      Finset.sum_subtype (Finset.univ.filter (· ∈ C)) (fun _ ↦ by simp) f
    have h3 : ∑ x : C, f x.1 = ∑ x : C, ν₀ {x} * K x.1 {y} :=
      Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by simp [f, hx]
    exact h1.trans (h2.trans h3)
  rw [hsum_sub]
  by_cases hyC : y ∈ C
  · simp only [hyC, ↓reduceDIte]
    have hinv_y := (Kernel.invariant_iff_singleton.mp hν₀_inv) ⟨y, hyC⟩
    rw [tsum_fintype] at hinv_y
    simpa only [Kernel.subtype_apply_singleton] using hinv_y
  · simp only [hyC, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h0 : K x.1 {y} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hyC)
        ((K.isClosedSet_def C).mp hclosed x.1 x.2)
    simp [h0]

/-- Foster–Lyapunov linear-norm stability theorem (without global irreducibility): if a Markov
kernel `κ` on a countable state space `State` with finite-fiber queue projection `proj` satisfies
`∑' y, (κ x).real {y} * V(y) ≤ V(x) + C - c * queueL1Norm(proj x)` for `V = lyapunovSumSq ∘ proj`
with `c > 0` and `C ≥ 0`, then `IsQueueChainStable κ proj` holds. -/
theorem isQueueChainStable_of_linear_lyapunov_drift {N : ℕ}
    {State : Type*} [Countable State] [Nonempty State] [MeasurableSpace State]
    [MeasurableSingletonClass State]
    (κ : Kernel State State) [IsMarkovKernel κ]
    (proj : State → DiscreteQueueBacklog N)
    (hfiber : ∀ d : DiscreteQueueBacklog N, (proj ⁻¹' {d}).Finite)
    {C c : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hsumm : ∀ x : State,
      Summable (fun y : State ↦ (κ x).real {y} * lyapunovSumSq (proj y).toQueueBacklog))
    (hdrift : ∀ x : State,
      (∑' y : State, (κ x).real {y} * lyapunovSumSq (proj y).toQueueBacklog) ≤
        lyapunovSumSq (proj x).toQueueBacklog + C - c * queueL1Norm (proj x).toQueueBacklog) :
    IsQueueChainStable κ proj := by
  classical
  let V : State → ℝ := fun x ↦ lyapunovSumSq (proj x).toQueueBacklog
  have hV0 : ∀ x, 0 ≤ V x := fun _ ↦ lyapunovSumSq_nonneg _
  let B : ℝ := (C + 1) / c
  let A_q : Set (DiscreteQueueBacklog N) := {d | queueL1Norm d.toQueueBacklog ≤ B}
  let A : Set State := proj ⁻¹' A_q
  have hA_fin : A.Finite :=
    ((finite_discreteQueueBacklog_sublevel N B).biUnion fun d _ ↦ hfiber d).subset fun x hx ↦
      Set.mem_biUnion hx rfl
  obtain ⟨x₀⟩ := ‹Nonempty State›
  let A' : Set State := insert x₀ A
  have hA'_fin : A'.Finite := hA_fin.insert x₀
  have hA'_ne : A'.Nonempty := Set.insert_nonempty x₀ A
  have hA'_meas : MeasurableSet A' := hA'_fin.countable.measurableSet
  have hP_eq (x : State) :
      κ.transitionOp (fun y ↦ ENNReal.ofReal (V y)) x =
        ENNReal.ofReal (∑' y, (κ x).real {y} * V y) := by
    rw [Kernel.transitionOp_apply, lintegral_countable',
      ← tsum_mul_ofReal_eq_local (κ x) hV0 (hsumm x)]
    exact tsum_congr fun _ ↦ mul_comm _ _
  have hdrift_enn : ∀ x ∉ A',
      (1 : ℝ≥0∞) + κ.transitionOp (fun y ↦ ENNReal.ofReal (V y)) x ≤ ENNReal.ofReal (V x) := by
    intro x hxA'
    have hxA : x ∉ A := fun h ↦ hxA' (Set.mem_insert_of_mem x₀ h)
    have hgt : B < queueL1Norm (proj x).toQueueBacklog := not_le.mp hxA
    have hmul : C + 1 < c * queueL1Norm (proj x).toQueueBacklog := by
      have := (div_lt_iff₀' hc).mp hgt
      linarith
    have hle : 1 + ∑' y, (κ x).real {y} * V y ≤ V x := by linarith [hdrift x]
    have hnn : 0 ≤ ∑' y, (κ x).real {y} * V y :=
      tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hV0 y)
    rw [hP_eq x, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      ← ENNReal.ofReal_add zero_le_one hnn]
    exact ENNReal.ofReal_le_ofReal hle
  have hret_lt : ∀ x : State, κ.meanSetReturnTime A' x < ∞ := fun x ↦
    κ.meanSetReturnTime_lt_top_of_foster hA'_meas zero_lt_one ENNReal.one_ne_top
      Measurable.of_discrete hdrift_enn (by rw [hP_eq x]; exact ENNReal.ofReal_ne_top)
  have hret_ae (a : State) (ha : a ∈ A') : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ,
      hittingAfter (fun k ω ↦ ω k) A' 1 ω ≠ ⊤ :=
    κ.ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top hA'_meas (hret_lt a).ne
  have : Finite A' := hA'_fin.to_subtype
  have : Nonempty A' := hA'_ne.to_subtype
  have : Fintype A' := Fintype.ofFinite A'
  let K : Kernel A' A' := κ.firstReturnKernel hA'_fin.countable
  have : IsMarkovKernel K := κ.isMarkovKernel_firstReturnKernel hA'_fin.countable hret_ae
  obtain ⟨ν, hν_prob, hν_inv⟩ := exists_invariant_probabilityMeasure_finite K
  have : IsProbabilityMeasure ν := hν_prob
  let μ : Measure State := Measure.sum fun a : A' ↦ ν {a} • κ.excursionSetMeasure A' a.1
  have hμ_apply {S : Set State} (hS : MeasurableSet S) :
      μ S = ∑ a : A', ν {a} * κ.excursionSetMeasure A' a.1 S := by
    rw [Measure.sum_apply _ hS, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_apply MeasurableSet.univ]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [κ.excursionSetMeasure_univ hA'_meas a.1]
    exact ENNReal.mul_lt_top (measure_lt_top ν {a}) (hret_lt a.1)⟩
  have hμ_A' : μ A' = 1 := by
    rw [hμ_apply hA'_meas]
    simp_rw [κ.excursionSetMeasure_apply_self hA'_meas (Subtype.coe_prop _), mul_one]
    rw [show (∑ a : A', ν {a}) = ν Set.univ by rw [← Finset.coe_univ, ← sum_measure_singleton],
      measure_univ]
  have hμ_inv : κ.Invariant μ := by
    rw [Kernel.Invariant]
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := measurableSet_singleton y
    have hbind : (κ ∘ₘ μ) {y} = ∑ a : A', ν {a} * (κ ∘ₘ κ.excursionSetMeasure A' a.1) {y} := by
      rw [Measure.bind_apply hy κ.aemeasurable, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hy κ.aemeasurable]
    let νS : ℝ≥0∞ := ∑ a : A', ν {a} * Measure.dirac a.1 {y}
    have hνS_eq : νS = ∑ a : A', ν {a} * κ.firstReturnMeasure A' a.1 {y} := by
      by_cases hyA : y ∈ A'
      · have hi := (Kernel.invariant_iff_singleton.mp hν_inv) ⟨y, hyA⟩
        rw [tsum_fintype] at hi
        simp only [K, Kernel.firstReturnKernel_apply_singleton] at hi
        rw [hi]
        refine (Finset.sum_eq_single ⟨y, hyA⟩ (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
        have hne' : a.1 ≠ y := mt (fun h ↦ Subtype.ext h) hne
        simp [Measure.dirac_apply' _ hy, hne']
      · have h0 (a : A') : κ.firstReturnMeasure A' a.1 {y} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hyA)
            (κ.firstReturnMeasure_compl hA'_meas a.1)
        have h1 (a : A') : a.1 ≠ y := fun h ↦ hyA (h ▸ a.2)
        simp [νS, h0, Measure.dirac_apply' _ hy, h1]
    have htele : νS + (κ ∘ₘ μ) {y} = νS + μ {y} := by
      rw [hbind, hμ_apply hy]; conv_rhs => rw [hνS_eq]
      simp only [νS, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (ν {a} * ·) <| by
        simpa only [add_apply] using congrArg (fun m : Measure State ↦ m {y})
          (κ.dirac_add_comp_excursionSetMeasure_eq hA'_meas (hret_ae a.1 a.2))
    exact (ENNReal.add_right_inj (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.mul_lt_top (measure_lt_top ν {a}) (measure_lt_top _ _)).ne).mp htele
  have hμ_ne : μ Set.univ ≠ 0 := fun h0 ↦ by
    have : μ A' ≤ 0 := h0 ▸ measure_mono (Set.subset_univ A')
    simp [hμ_A'] at this
  let π₀ : Measure State := (μ Set.univ)⁻¹ • μ
  have hπ₀_prob : IsProbabilityMeasure π₀ :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne (measure_ne_top μ Set.univ)]⟩
  have hπ₀_inv : κ.Invariant π₀ := by rw [Kernel.Invariant, Measure.comp_smul, hμ_inv.def]
  rw [isQueueChainStable_iff]
  refine ⟨⟨A', hA'_fin, hA'_ne, hret_lt⟩, ⟨π₀, hπ₀_prob, hπ₀_inv⟩, fun π hπ_prob hπ_inv ↦ ?_⟩
  have : IsProbabilityMeasure π := hπ_prob
  have hpos_rec : ∀ x : State, 0 < π {x} → κ.IsPositiveRecurrent x := fun x hx ↦ by
    rw [Kernel.isPositiveRecurrent_iff]
    have hdom : π {x} * κ.meanReturnTime x ≤ 1 := by
      simpa only [smul_apply, smul_eq_mul, Kernel.excursionMeasure_univ, measure_univ] using
        Kernel.smul_excursionMeasure_le_of_invariant hπ_inv x Set.univ
    refine lt_top_iff_ne_top.mpr fun htop ↦ ENNReal.one_ne_top (top_unique ?_)
    rwa [htop, ENNReal.mul_top hx.ne'] at hdom
  have hprob_sum : Summable (fun x : State ↦ π.real {x}) := by
    have h1 : ∑' x : State, π {x} = 1 := by
      simpa only [Set.indicator_univ, measure_univ] using
        Measure.tsum_indicator_apply_singleton π Set.univ MeasurableSet.univ
    exact ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  have hf_foster := κ.tsum_mul_le_of_foster_invariant hπ_inv
    (f := fun x ↦ c * queueL1Norm (proj x).toQueueBacklog)
    (c := fun _ ↦ C)
    (V := V)
    (fun x ↦ mul_nonneg hc.le (queueL1Norm_nonneg (proj x).toQueueBacklog_nonneg))
    (fun _ ↦ hC)
    hV0
    hsumm
    (fun x ↦ by linarith [hdrift x])
    (hprob_sum.mul_right C)
  have hL1_summ : Summable (fun x : State ↦ π.real {x} * queueL1Norm (proj x).toQueueBacklog) := by
    have h1 := hf_foster.1.mul_right c⁻¹
    refine h1.congr fun x ↦ ?_
    have hne : c ≠ 0 := hc.ne'
    field_simp [hne]
  have hbound_comp : ∀ g : State → ℝ, (∀ x, 0 ≤ g x) →
      (∀ x, g x ≤ queueL1Norm (proj x).toQueueBacklog) →
      Summable (fun x : State ↦ π.real {x} * g x) := fun g hg0 hgle ↦
    Summable.of_nonneg_of_le
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 x))
      (fun x ↦ mul_le_mul_of_nonneg_left (hgle x) ENNReal.toReal_nonneg)
      hL1_summ
  have hterm_le (x : State) (i : Fin N) :
      ((proj x).1 i : ℝ) + ((proj x).2.1 i : ℝ) + ((proj x).2.2 i : ℝ) ≤
        queueL1Norm (proj x).toQueueBacklog := by
    have hnn := (QueueBacklog.nonneg_iff _).mp (proj x).toQueueBacklog_nonneg
    have hle : (proj x).toQueueBacklog.ownQ i + (proj x).toQueueBacklog.relayQ i +
        (proj x).toQueueBacklog.virtQ i ≤ queueL1Norm (proj x).toQueueBacklog := by
      rw [queueL1Norm_apply]
      exact Finset.single_le_sum
        (fun j _ ↦ add_nonneg (add_nonneg (hnn.1 j) (hnn.2.1 j)) (hnn.2.2 j))
        (Finset.mem_univ i)
    simpa only [DiscreteQueueBacklog.toQueueBacklog_ownQ,
      DiscreteQueueBacklog.toQueueBacklog_relayQ,
      DiscreteQueueBacklog.toQueueBacklog_virtQ] using hle
  refine ⟨hpos_rec, fun i ↦ ⟨hbound_comp _ (fun _ ↦ Nat.cast_nonneg _) (fun x ↦ by
      linarith [hterm_le x i, Nat.cast_nonneg (α := ℝ) ((proj x).2.1 i),
        Nat.cast_nonneg (α := ℝ) ((proj x).2.2 i)]),
    hbound_comp _ (fun _ ↦ Nat.cast_nonneg _) (fun x ↦ by
      linarith [hterm_le x i, Nat.cast_nonneg (α := ℝ) ((proj x).1 i),
        Nat.cast_nonneg (α := ℝ) ((proj x).2.2 i)]),
    hbound_comp _ (fun _ ↦ Nat.cast_nonneg _) (fun x ↦ by
      linarith [hterm_le x i, Nat.cast_nonneg (α := ℝ) ((proj x).1 i),
        Nat.cast_nonneg (α := ℝ) ((proj x).2.1 i)])⟩⟩

end Papers.arxiv_1808_03881
