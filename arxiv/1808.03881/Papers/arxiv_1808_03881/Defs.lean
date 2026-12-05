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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.Order.Filter.IsBounded
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# System Model, Network Carriers, Queue Dynamics, and Rate Stability

Formalizes Section II and the core carrier structures of Soubhik Deb, Prasanna Chaporkar, and Abhay
Karandikar, *Stability Analysis of Device-to-Device Relay-Assisted Cellular Networks*
(`arXiv:1808.03881v1`), under standard Lean axioms.

## Main declarations

* `GridPos`, `IsGridNeighbor`, `IsReflectedGridWalk`: two-dimensional square-grid coordinates,
  nearest-neighbor adjacency, and generalized reflected random walk predicate for single-MS
  mobility kernels.
* `D2DNetwork`, `DiscreteD2DNetwork`, `StationaryRandomizedPolicy`: physical-layer and
  power-constraint structure of an `N`-MS underlay D2D relay-assisted cellular network, its
  integer-quantized packet/token specialization, and stationary randomized policy weights `(w, q)`.
* `QueueBacklog`, `DiscreteQueueBacklog`, `D2DNetwork.queueStep`, `D2DNetwork.queueStepSplit`,
  `D2DNetwork.queueTrajectory`, `D2DNetwork.queueTrajectorySplit`,
  `D2DNetwork.avgPower_le_of_virtualQueue_sublinear`: real and countable packet-quantized backlog
  vectors, discrete-time queue evolution, and virtual-queue telescoping implying the average power
  constraint.
* `Policy`, `D2DNetwork.avgPower`, `D2DNetwork.avgLinkRate`, `D2DNetwork.avgOwnBSRate`,
  `D2DNetwork.avgRelayBSRate`, `D2DNetwork.avgRelayArrivalRate`: resource allocation and power
  control policies, time-average transmit power, and time-average link, own, and relay rates.
* `D2DNetwork.IsFeasible`, `D2DNetwork.IsRateStable`, `D2DNetwork.IsRateStableLiteral`,
  `D2DNetwork.stabilityRegion`, `D2DNetwork.systemStabilityRegion`,
  `D2DNetwork.IsThroughputOptimal`, `D2DNetwork.systemStabilityRegionIID`: policy feasibility, rate
  stability, policy and system stability regions, and throughput optimality.

## Source correspondence

In `conference_041818.tex` (`arXiv:1808.03881v1`):
* Section II:
  - Generalized reflected random walk mobility (lines 121--127): `GridPos`, `IsGridNeighbor`,
    `IsReflectedGridWalk`.
  - Equation (1): `D2DNetwork.avgPower_le_of_virtualQueue_sublinear`.
  - Equations (2)--(4):
    `D2DNetwork.nextOwnQueue`, `D2DNetwork.nextRelayQueue`, `D2DNetwork.nextVirtualQueue`,
    `D2DNetwork.nextOwnQueueSplit`, `D2DNetwork.nextRelayQueueSplit`, `D2DNetwork.queueStep`,
    `D2DNetwork.queueStepSplit`, `D2DNetwork.queueTrajectory`, `D2DNetwork.queueTrajectorySplit`,
    `DiscreteD2DNetwork`, `DiscreteD2DNetwork.stepSplit`.
  - Unlabelled Definition 1 (lines 155--157): `Policy`.
  - Equations (5)--(8): `D2DNetwork.avgPower`, `D2DNetwork.avgLinkRate`,
    `D2DNetwork.avgOwnBSRate`, `D2DNetwork.avgRelayBSRate`, `D2DNetwork.avgRelayArrivalRate`.
  - Definition 2: `D2DNetwork.IsFeasible`, `D2DNetwork.IsRateStable`,
    `D2DNetwork.IsRateStableLiteral`.
  - Definition 3: `D2DNetwork.stabilityRegion`,
    `D2DNetwork.systemStabilityRegion`, `D2DNetwork.systemStabilityRegionIID`.
  - Unlabelled Definition 4 (lines 189--191): `D2DNetwork.IsThroughputOptimal`.
* Section III:
  - Equations (9)--(10):
    `StationaryRandomizedPolicy`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for details on compiled `arXiv:1808.03881v1` statement
discrepancies, including the `limsup` incoming relay arrival rate in `IsRateStable` versus
`IsRateStableLiteral` (Definition 2).
-/

public section

namespace Papers.arxiv_1808_03881

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Square-grid generalized reflected random walk predicate -/

/-- Coordinates on a `G × G` uniform square coverage grid. -/
abbrev GridPos (G : ℕ) : Type := Fin G × Fin G

/-- Nearest-neighbor relation on `GridPos G`: a mobile station either stays at its current grid
point or moves to an orthogonally adjacent grid point (`\ell_1` step distance at most `1`). -/
def IsGridNeighbor {G : ℕ} (p q : GridPos G) : Prop :=
  Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1

lemma isGridNeighbor_def {G : ℕ} (p q : GridPos G) :
    IsGridNeighbor p q =
      (Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1) := by rfl

@[simp]
lemma isGridNeighbor_iff {G : ℕ} (p q : GridPos G) :
    IsGridNeighbor p q ↔
      Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ≤ 1 := by rfl

lemma isGridNeighbor_refl {G : ℕ} (p : GridPos G) : IsGridNeighbor p p := by
  simp [IsGridNeighbor]

/-- A Markov kernel `κ` on `GridPos G` is a generalized reflected random walk if it is a Markov
kernel, irreducible with respect to counting measure, aperiodic, and assigns zero transition
probability to non-neighboring grid points. -/
def IsReflectedGridWalk {G : ℕ} (κ : Kernel (GridPos G) (GridPos G)) : Prop :=
  IsMarkovKernel κ ∧ Kernel.IsIrreducible Measure.count κ ∧ κ.IsAperiodic ∧
    ∀ p q : GridPos G, ¬ IsGridNeighbor p q → κ p {q} = 0

lemma isReflectedGridWalk_def {G : ℕ} (κ : Kernel (GridPos G) (GridPos G)) :
    IsReflectedGridWalk κ =
      (IsMarkovKernel κ ∧ Kernel.IsIrreducible Measure.count κ ∧ κ.IsAperiodic ∧
        ∀ p q : GridPos G, ¬ IsGridNeighbor p q → κ p {q} = 0) := by rfl

@[simp]
lemma isReflectedGridWalk_iff {G : ℕ} (κ : Kernel (GridPos G) (GridPos G)) :
    IsReflectedGridWalk κ ↔
      IsMarkovKernel κ ∧ Kernel.IsIrreducible Measure.count κ ∧ κ.IsAperiodic ∧
        ∀ p q : GridPos G, ¬ IsGridNeighbor p q → κ p {q} = 0 := by rfl

/-! ### 2. Network, discrete packet/token, and stationary randomized policy structures -/

/-- Physical-layer and power-constraint structure of an underlay D2D relay-assisted cellular
network with one base station and `N` mobile stations, finite topology set `Fin S_card`, and finite
feasible power-allocation set `Fin M` including an idle zero-power allocation `zeroIdx` and
satisfying the single-receiver transmission constraint. -/
@[ext]
structure D2DNetwork (N S_card M : ℕ) where
  /-- Index of the idle zero-power vector in the feasible power-allocation set. -/
  zeroIdx : Fin M
  /-- Direct cellular transmit power from MS `i` to the base station under schedule `k`. -/
  powerBS : Fin M → Fin N → ℝ
  /-- D2D transmit power from MS `i` to relay MS `j` under schedule `k`. -/
  powerD2D : Fin M → Fin N → Fin N → ℝ
  /-- Cellular link transmission rate in packets per slot under topology `s` and schedule `k`. -/
  rateBS : Fin S_card → Fin M → Fin N → ℝ
  /-- D2D link transmission rate in packets per slot under topology `s` and schedule `k`. -/
  rateD2D : Fin S_card → Fin M → Fin N → Fin N → ℝ
  /-- Average transmit power limit for each MS `i`. -/
  avgPowerLimit : Fin N → ℝ
  /-- Uniform per-slot exogenous packet arrival bound. -/
  aMax : ℝ
  /-- Uniform per-slot single-link transmission rate bound. -/
  muMax : ℝ
  /-- Uniform per-slot total MS transmit power bound. -/
  pMax : ℝ
  /-- Idle allocation expends zero cellular transmit power. -/
  powerBS_zeroIdx : ∀ i, powerBS zeroIdx i = 0
  /-- Idle allocation expends zero D2D transmit power. -/
  powerD2D_zeroIdx : ∀ i j, powerD2D zeroIdx i j = 0
  /-- Idle allocation yields zero cellular transmission rate. -/
  rateBS_zeroIdx : ∀ s i, rateBS s zeroIdx i = 0
  /-- Idle allocation yields zero D2D transmission rate. -/
  rateD2D_zeroIdx : ∀ s i j, rateD2D s zeroIdx i j = 0
  /-- Nonnegativity of cellular transmit powers. -/
  powerBS_nonneg : ∀ k i, 0 ≤ powerBS k i
  /-- Nonnegativity of D2D transmit powers. -/
  powerD2D_nonneg : ∀ k i j, 0 ≤ powerD2D k i j
  /-- Absence of self-loop D2D transmit power. -/
  powerD2D_diag : ∀ k i, powerD2D k i i = 0
  /-- Nonnegativity of cellular link rates. -/
  rateBS_nonneg : ∀ s k i, 0 ≤ rateBS s k i
  /-- Nonnegativity of D2D link rates. -/
  rateD2D_nonneg : ∀ s k i j, 0 ≤ rateD2D s k i j
  /-- Absence of self-loop D2D link transmission. -/
  rateD2D_diag : ∀ s k i, rateD2D s k i i = 0
  /-- Cellular link rate is bounded by `muMax`. -/
  rateBS_le_muMax : ∀ s k i, rateBS s k i ≤ muMax
  /-- D2D link rate is bounded by `muMax`. -/
  rateD2D_le_muMax : ∀ s k i j, rateD2D s k i j ≤ muMax
  /-- Single-receiver rate constraint: in each slot and schedule `k`, each MS `i` transmits to at
  most one receiver, so its total outgoing link rate is at most `muMax`. -/
  single_receiver_rate : ∀ s k i, rateBS s k i + ∑ j : Fin N, rateD2D s k i j ≤ muMax
  /-- Total outgoing transmit power of MS `i` in any slot is bounded by `pMax`. -/
  totalPower_le_pMax : ∀ k i, powerBS k i + ∑ j : Fin N, powerD2D k i j ≤ pMax
  /-- Nonnegativity of average transmit power limits. -/
  avgPowerLimit_nonneg : ∀ i, 0 ≤ avgPowerLimit i
  /-- Nonnegativity of `aMax`. -/
  aMax_nonneg : 0 ≤ aMax
  /-- Nonnegativity of `muMax`. -/
  muMax_nonneg : 0 ≤ muMax
  /-- Nonnegativity of `pMax`. -/
  pMax_nonneg : 0 ≤ pMax

/-- Integer-quantized packet and power-token D2D network over `N` mobile stations, finite topology
set `Fin S_card`, and finite schedule set `Fin M`, inducing countable-state queue Markov chains on
`DiscreteQueueBacklog N`. -/
@[ext]
structure DiscreteD2DNetwork (N S_card M : ℕ) where
  /-- Index of the idle zero-power schedule. -/
  zeroIdx : Fin M
  /-- Integer cellular transmit power tokens from MS `i` to the base station under schedule `k`. -/
  powerBSNat : Fin M → Fin N → ℕ
  /-- Integer D2D transmit power tokens from MS `i` to MS `j` under schedule `k`. -/
  powerD2DNat : Fin M → Fin N → Fin N → ℕ
  /-- Integer cellular transmission rate (packets/slot) under topology `s` and schedule `k`. -/
  rateBSNat : Fin S_card → Fin M → Fin N → ℕ
  /-- Integer D2D transmission rate (packets/slot) under topology `s` and schedule `k`. -/
  rateD2DNat : Fin S_card → Fin M → Fin N → Fin N → ℕ
  /-- Integer average power token limit per slot for MS `i`. -/
  avgPowerLimitNat : Fin N → ℕ
  /-- Per-slot integer exogenous arrival bound. -/
  aMaxNat : ℕ
  /-- Per-slot integer single-link rate bound. -/
  muMaxNat : ℕ
  /-- Per-slot integer MS total power bound. -/
  pMaxNat : ℕ
  /-- Zero cellular power under `zeroIdx`. -/
  powerBSNat_zeroIdx : ∀ i, powerBSNat zeroIdx i = 0
  /-- Zero D2D power under `zeroIdx`. -/
  powerD2DNat_zeroIdx : ∀ i j, powerD2DNat zeroIdx i j = 0
  /-- Zero cellular rate under `zeroIdx`. -/
  rateBSNat_zeroIdx : ∀ s i, rateBSNat s zeroIdx i = 0
  /-- Zero D2D rate under `zeroIdx`. -/
  rateD2DNat_zeroIdx : ∀ s i j, rateD2DNat s zeroIdx i j = 0
  /-- Zero diagonal D2D power. -/
  powerD2DNat_diag : ∀ k i, powerD2DNat k i i = 0
  /-- Zero diagonal D2D rate. -/
  rateD2DNat_diag : ∀ s k i, rateD2DNat s k i i = 0
  /-- Single-receiver outgoing rate bound per MS. -/
  single_receiver_rateNat : ∀ s k i,
    rateBSNat s k i + ∑ j : Fin N, rateD2DNat s k i j ≤ muMaxNat
  /-- Total outgoing power bound per MS. -/
  totalPowerNat_le_pMaxNat : ∀ k i,
    powerBSNat k i + ∑ j : Fin N, powerD2DNat k i j ≤ pMaxNat

/-- Stationary randomized policy probabilities `(w, q)` assigning conditional schedule weight
`w s k` in `[0, 1]` with `∑ k, w s k ≤ 1` (remaining probability mass assigned to `zeroIdx`) and
conditional cellular own-queue selection probability `q i s k` in `[0, 1]`. -/
@[ext]
structure StationaryRandomizedPolicy (N S_card M : ℕ) where
  /-- Conditional probability `w s k` of selecting schedule `k` given topology `s`. -/
  w : Fin S_card → Fin M → ℝ
  /-- Conditional probability `q i s k` that MS `i` serves its own queue on `(i, 0)` given
  `(s, k)`. -/
  q : Fin N → Fin S_card → Fin M → ℝ
  /-- Nonnegativity of schedule probabilities. -/
  w_nonneg : ∀ s k, 0 ≤ w s k
  /-- Sub-probability sum of schedule weights per topology. -/
  sum_w_le_one : ∀ s, ∑ k : Fin M, w s k ≤ 1
  /-- Nonnegativity of cellular split probabilities. -/
  q_nonneg : ∀ i s k, 0 ≤ q i s k
  /-- Upper bound `1` on cellular split probabilities. -/
  q_le_one : ∀ i s k, q i s k ≤ 1

section NetworkAPI

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Total outgoing transmit power of MS `i` under schedule `k` across cellular and D2D links. -/
def D2DNetwork.totalPower (k : Fin M) (i : Fin N) : ℝ :=
  net.powerBS k i + ∑ j : Fin N, net.powerD2D k i j

lemma D2DNetwork.totalPower_def :
    net.totalPower = fun k i ↦ net.powerBS k i + ∑ j : Fin N, net.powerD2D k i j := by rfl

@[simp]
lemma D2DNetwork.totalPower_apply (k : Fin M) (i : Fin N) :
    net.totalPower k i = net.powerBS k i + ∑ j : Fin N, net.powerD2D k i j := by rfl

lemma D2DNetwork.totalPower_zeroIdx (i : Fin N) :
    net.totalPower net.zeroIdx i = 0 := by
  simp [D2DNetwork.totalPower_apply, net.powerBS_zeroIdx, net.powerD2D_zeroIdx]

lemma D2DNetwork.sum_powerD2D_erase_eq (k : Fin M) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, net.powerD2D k i j = ∑ j : Fin N, net.powerD2D k i j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), net.powerD2D_diag, sub_zero]

lemma D2DNetwork.sum_rateD2D_out_erase_eq (s : Fin S_card) (k : Fin M) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, net.rateD2D s k i j = ∑ j : Fin N, net.rateD2D s k i j := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), net.rateD2D_diag, sub_zero]

lemma D2DNetwork.sum_rateD2D_in_erase_eq (s : Fin S_card) (k : Fin M) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, net.rateD2D s k j i = ∑ j : Fin N, net.rateD2D s k j i := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), net.rateD2D_diag, sub_zero]

lemma D2DNetwork.totalPower_nonneg (k : Fin M) (i : Fin N) : 0 ≤ net.totalPower k i :=
  add_nonneg (net.powerBS_nonneg k i) (Finset.sum_nonneg fun j _ ↦ net.powerD2D_nonneg k i j)

lemma D2DNetwork.totalPower_le (k : Fin M) (i : Fin N) : net.totalPower k i ≤ net.pMax :=
  net.totalPower_le_pMax k i

lemma D2DNetwork.sum_rateD2D_out_nonneg (s : Fin S_card) (k : Fin M) (i : Fin N) :
    0 ≤ ∑ j : Fin N, net.rateD2D s k i j :=
  Finset.sum_nonneg fun j _ ↦ net.rateD2D_nonneg s k i j

lemma D2DNetwork.sum_rateD2D_out_le_muMax (s : Fin S_card) (k : Fin M) (i : Fin N) :
    ∑ j : Fin N, net.rateD2D s k i j ≤ net.muMax := by
  linarith [net.single_receiver_rate s k i, net.rateBS_nonneg s k i]

lemma D2DNetwork.sum_rateD2D_in_nonneg (s : Fin S_card) (k : Fin M) (i : Fin N) :
    0 ≤ ∑ j : Fin N, net.rateD2D s k j i :=
  Finset.sum_nonneg fun j _ ↦ net.rateD2D_nonneg s k j i

lemma D2DNetwork.sum_rateD2D_in_le (s : Fin S_card) (k : Fin M) (i : Fin N) :
    ∑ j : Fin N, net.rateD2D s k j i ≤ (N : ℝ) * net.muMax := by
  calc ∑ j : Fin N, net.rateD2D s k j i
      ≤ ∑ _j : Fin N, net.muMax := Finset.sum_le_sum fun j _ ↦ net.rateD2D_le_muMax s k j i
    _ = (N : ℝ) * net.muMax := by simp

end NetworkAPI

/-! ### 3. Queue backlogs, discrete-time queue evolution, and virtual power queue -/

/-- Joint real-valued queue backlog vector across `N` mobile stations: own queue `ownQ`, relay
queue `relayQ`, and virtual power queue `virtQ`. -/
@[ext]
structure QueueBacklog (N : ℕ) where
  /-- Own-queue packet backlogs. -/
  ownQ : Fin N → ℝ
  /-- Relay-queue packet backlogs. -/
  relayQ : Fin N → ℝ
  /-- Virtual power-queue backlogs. -/
  virtQ : Fin N → ℝ

/-- Empty initial queue backlog vector. -/
def zeroQueueBacklog (N : ℕ) : QueueBacklog N := ⟨0, 0, 0⟩

@[simp] lemma zeroQueueBacklog_ownQ (N : ℕ) : (zeroQueueBacklog N).ownQ = 0 := by rfl
@[simp] lemma zeroQueueBacklog_relayQ (N : ℕ) : (zeroQueueBacklog N).relayQ = 0 := by rfl
@[simp] lemma zeroQueueBacklog_virtQ (N : ℕ) : (zeroQueueBacklog N).virtQ = 0 := by rfl

/-- Componentwise nonnegativity of all own, relay, and virtual queues. -/
def QueueBacklog.Nonneg {N : ℕ} (q : QueueBacklog N) : Prop :=
  (∀ i, 0 ≤ q.ownQ i) ∧ (∀ i, 0 ≤ q.relayQ i) ∧ (∀ i, 0 ≤ q.virtQ i)

@[simp]
lemma QueueBacklog.nonneg_iff {N : ℕ} (q : QueueBacklog N) :
    q.Nonneg ↔ (∀ i, 0 ≤ q.ownQ i) ∧ (∀ i, 0 ≤ q.relayQ i) ∧ (∀ i, 0 ≤ q.virtQ i) := by rfl

lemma zeroQueueBacklog_nonneg (N : ℕ) : (zeroQueueBacklog N).Nonneg :=
  ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Countable natural-number-valued queue backlog triple `(own, relay, virtual)` for countable
Markov-chain stability analysis. -/
abbrev DiscreteQueueBacklog (N : ℕ) : Type :=
  (Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)

/-- Real-valued queue backlog obtained by casting `DiscreteQueueBacklog N` into `QueueBacklog N`. -/
def DiscreteQueueBacklog.toQueueBacklog {N : ℕ} (d : DiscreteQueueBacklog N) : QueueBacklog N where
  ownQ i := (d.1 i : ℝ)
  relayQ i := (d.2.1 i : ℝ)
  virtQ i := (d.2.2 i : ℝ)

@[simp]
lemma DiscreteQueueBacklog.toQueueBacklog_ownQ {N : ℕ} (d : DiscreteQueueBacklog N) (i : Fin N) :
    d.toQueueBacklog.ownQ i = (d.1 i : ℝ) := by rfl

@[simp]
lemma DiscreteQueueBacklog.toQueueBacklog_relayQ {N : ℕ} (d : DiscreteQueueBacklog N) (i : Fin N) :
    d.toQueueBacklog.relayQ i = (d.2.1 i : ℝ) := by rfl

@[simp]
lemma DiscreteQueueBacklog.toQueueBacklog_virtQ {N : ℕ} (d : DiscreteQueueBacklog N) (i : Fin N) :
    d.toQueueBacklog.virtQ i = (d.2.2 i : ℝ) := by rfl

lemma DiscreteQueueBacklog.toQueueBacklog_nonneg {N : ℕ} (d : DiscreteQueueBacklog N) :
    d.toQueueBacklog.Nonneg :=
  ⟨fun i ↦ Nat.cast_nonneg (d.1 i),
   fun i ↦ Nat.cast_nonneg (d.2.1 i),
   fun i ↦ Nat.cast_nonneg (d.2.2 i)⟩

section QueueDynamics

variable {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Next-slot own-queue backlog update without cellular split indicator. -/
def D2DNetwork.nextOwnQueue (x : ℝ) (s : Fin S_card) (k : Fin M) (a : ℝ) (i : Fin N) : ℝ :=
  max (x - ∑ j : Fin N, net.rateD2D s k i j - net.rateBS s k i) 0 + a

/-- Next-slot relay-queue backlog update without cellular split indicator. -/
def D2DNetwork.nextRelayQueue (y : ℝ) (s : Fin S_card) (k : Fin M) (i : Fin N) : ℝ :=
  max (y - net.rateBS s k i) 0 + ∑ j : Fin N, net.rateD2D s k j i

/-- Next-slot virtual power queue update with arrival `totalPower k i` and service
`avgPowerLimit i`. -/
def D2DNetwork.nextVirtualQueue (u : ℝ) (k : Fin M) (i : Fin N) : ℝ :=
  max (u - net.avgPowerLimit i) 0 + net.totalPower k i

/-- Next-slot own-queue backlog update when cellular link `(i, 0)` serves own traffic iff
`ownSel = true`. -/
def D2DNetwork.nextOwnQueueSplit (x : ℝ) (s : Fin S_card) (k : Fin M) (ownSel : Bool)
    (a : ℝ) (i : Fin N) : ℝ :=
  max (x - ∑ j : Fin N, net.rateD2D s k i j - (if ownSel then net.rateBS s k i else 0)) 0 + a

/-- Next-slot relay-queue backlog update when cellular link `(i, 0)` serves relay traffic iff
`ownSel = false`. -/
def D2DNetwork.nextRelayQueueSplit (y : ℝ) (s : Fin S_card) (k : Fin M) (ownSel : Bool)
    (i : Fin N) : ℝ :=
  max (y - (if ownSel then 0 else net.rateBS s k i)) 0 + ∑ j : Fin N, net.rateD2D s k j i

@[simp]
lemma D2DNetwork.nextOwnQueue_apply (x : ℝ) (s : Fin S_card) (k : Fin M) (a : ℝ) (i : Fin N) :
    net.nextOwnQueue x s k a i =
      max (x - ∑ j : Fin N, net.rateD2D s k i j - net.rateBS s k i) 0 + a := by rfl

@[simp]
lemma D2DNetwork.nextRelayQueue_apply (y : ℝ) (s : Fin S_card) (k : Fin M) (i : Fin N) :
    net.nextRelayQueue y s k i =
      max (y - net.rateBS s k i) 0 + ∑ j : Fin N, net.rateD2D s k j i := by rfl

@[simp]
lemma D2DNetwork.nextVirtualQueue_apply (u : ℝ) (k : Fin M) (i : Fin N) :
    net.nextVirtualQueue u k i = max (u - net.avgPowerLimit i) 0 + net.totalPower k i := by rfl

@[simp]
lemma D2DNetwork.nextOwnQueueSplit_apply (x : ℝ) (s : Fin S_card) (k : Fin M) (ownSel : Bool)
    (a : ℝ) (i : Fin N) :
    net.nextOwnQueueSplit x s k ownSel a i =
      max (x - ∑ j : Fin N, net.rateD2D s k i j -
        (if ownSel then net.rateBS s k i else 0)) 0 + a := by rfl

@[simp]
lemma D2DNetwork.nextRelayQueueSplit_apply (y : ℝ) (s : Fin S_card) (k : Fin M) (ownSel : Bool)
    (i : Fin N) :
    net.nextRelayQueueSplit y s k ownSel i =
      max (y - (if ownSel then 0 else net.rateBS s k i)) 0 +
        ∑ j : Fin N, net.rateD2D s k j i := by rfl

/-- One-step unsplit joint queue backlog update. -/
def D2DNetwork.queueStep (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (a : Fin N → ℝ) : QueueBacklog N where
  ownQ i := net.nextOwnQueue (q.ownQ i) s k (a i) i
  relayQ i := net.nextRelayQueue (q.relayQ i) s k i
  virtQ i := net.nextVirtualQueue (q.virtQ i) k i

/-- One-step split joint queue backlog update with cellular own/relay indicator `ownSel`. -/
def D2DNetwork.queueStepSplit (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℝ) : QueueBacklog N where
  ownQ i := net.nextOwnQueueSplit (q.ownQ i) s k (ownSel i) (a i) i
  relayQ i := net.nextRelayQueueSplit (q.relayQ i) s k (ownSel i) i
  virtQ i := net.nextVirtualQueue (q.virtQ i) k i

@[simp]
lemma D2DNetwork.queueStep_ownQ (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (a : Fin N → ℝ) (i : Fin N) :
    (net.queueStep q s k a).ownQ i = net.nextOwnQueue (q.ownQ i) s k (a i) i := by rfl

@[simp]
lemma D2DNetwork.queueStep_relayQ (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (a : Fin N → ℝ) (i : Fin N) :
    (net.queueStep q s k a).relayQ i = net.nextRelayQueue (q.relayQ i) s k i := by rfl

@[simp]
lemma D2DNetwork.queueStep_virtQ (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (a : Fin N → ℝ) (i : Fin N) :
    (net.queueStep q s k a).virtQ i = net.nextVirtualQueue (q.virtQ i) k i := by rfl

@[simp]
lemma D2DNetwork.queueStepSplit_ownQ (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℝ) (i : Fin N) :
    (net.queueStepSplit q s k ownSel a).ownQ i =
      net.nextOwnQueueSplit (q.ownQ i) s k (ownSel i) (a i) i := by rfl

@[simp]
lemma D2DNetwork.queueStepSplit_relayQ (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℝ) (i : Fin N) :
    (net.queueStepSplit q s k ownSel a).relayQ i =
      net.nextRelayQueueSplit (q.relayQ i) s k (ownSel i) i := by rfl

@[simp]
lemma D2DNetwork.queueStepSplit_virtQ (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) (a : Fin N → ℝ) (i : Fin N) :
    (net.queueStepSplit q s k ownSel a).virtQ i = net.nextVirtualQueue (q.virtQ i) k i := by rfl

lemma D2DNetwork.queueStep_nonneg (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (net.queueStep q s k a).Nonneg :=
  ⟨fun i ↦ add_nonneg (le_max_right _ _) (ha i),
   fun i ↦ add_nonneg (le_max_right _ _) (net.sum_rateD2D_in_nonneg s k i),
   fun i ↦ add_nonneg (le_max_right _ _) (net.totalPower_nonneg k i)⟩

lemma D2DNetwork.queueStepSplit_nonneg (q : QueueBacklog N) (s : Fin S_card) (k : Fin M)
    (ownSel : Fin N → Bool) {a : Fin N → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (net.queueStepSplit q s k ownSel a).Nonneg :=
  ⟨fun i ↦ add_nonneg (le_max_right _ _) (ha i),
   fun i ↦ add_nonneg (le_max_right _ _) (net.sum_rateD2D_in_nonneg s k i),
   fun i ↦ add_nonneg (le_max_right _ _) (net.totalPower_nonneg k i)⟩

/-- Sample-path unsplit queue trajectory generated from initial backlog `q₀`. -/
def D2DNetwork.queueTrajectory (q₀ : QueueBacklog N) (s : ℕ → Fin S_card) (k : ℕ → Fin M)
    (a : ℕ → Fin N → ℝ) : ℕ → QueueBacklog N
  | 0 => q₀
  | n + 1 => net.queueStep (queueTrajectory q₀ s k a n) (s n) (k n) (a n)

/-- Sample-path split queue trajectory generated from initial backlog `q₀`, schedule sequence `k`,
and cellular own/relay indicator sequence `ownSel`. -/
def D2DNetwork.queueTrajectorySplit (q₀ : QueueBacklog N) (s : ℕ → Fin S_card) (k : ℕ → Fin M)
    (ownSel : ℕ → Fin N → Bool) (a : ℕ → Fin N → ℝ) : ℕ → QueueBacklog N
  | 0 => q₀
  | n + 1 => net.queueStepSplit (queueTrajectorySplit q₀ s k ownSel a n) (s n) (k n)
      (ownSel n) (a n)

@[simp]
lemma D2DNetwork.queueTrajectory_zero (q₀ : QueueBacklog N) (s : ℕ → Fin S_card) (k : ℕ → Fin M)
    (a : ℕ → Fin N → ℝ) :
    net.queueTrajectory q₀ s k a 0 = q₀ := by rfl

@[simp]
lemma D2DNetwork.queueTrajectory_succ (q₀ : QueueBacklog N) (s : ℕ → Fin S_card) (k : ℕ → Fin M)
    (a : ℕ → Fin N → ℝ) (n : ℕ) :
    net.queueTrajectory q₀ s k a (n + 1) =
      net.queueStep (net.queueTrajectory q₀ s k a n) (s n) (k n) (a n) := by rfl

@[simp]
lemma D2DNetwork.queueTrajectorySplit_zero (q₀ : QueueBacklog N) (s : ℕ → Fin S_card)
    (k : ℕ → Fin M) (ownSel : ℕ → Fin N → Bool) (a : ℕ → Fin N → ℝ) :
    net.queueTrajectorySplit q₀ s k ownSel a 0 = q₀ := by rfl

@[simp]
lemma D2DNetwork.queueTrajectorySplit_succ (q₀ : QueueBacklog N) (s : ℕ → Fin S_card)
    (k : ℕ → Fin M) (ownSel : ℕ → Fin N → Bool) (a : ℕ → Fin N → ℝ) (n : ℕ) :
    net.queueTrajectorySplit q₀ s k ownSel a (n + 1) =
      net.queueStepSplit (net.queueTrajectorySplit q₀ s k ownSel a n) (s n) (k n)
        (ownSel n) (a n) := by rfl

lemma D2DNetwork.queueTrajectorySplit_nonneg {q₀ : QueueBacklog N} (hq₀ : q₀.Nonneg)
    (s : ℕ → Fin S_card) (k : ℕ → Fin M) (ownSel : ℕ → Fin N → Bool)
    {a : ℕ → Fin N → ℝ} (ha : ∀ n i, 0 ≤ a n i) (n : ℕ) :
    (net.queueTrajectorySplit q₀ s k ownSel a n).Nonneg := by
  induction n with
  | zero => exact hq₀
  | succ m _ => exact net.queueStepSplit_nonneg _ _ _ _ (ha m)

/-- Virtual-queue telescoping bound: cumulative transmit power minus `T * avgPowerLimit i` is at
most `virtQ(T) - virtQ(0)` along `queueTrajectorySplit`. -/
theorem D2DNetwork.sum_totalPower_sub_le_virtQ_split (q₀ : QueueBacklog N) (s : ℕ → Fin S_card)
    (k : ℕ → Fin M) (ownSel : ℕ → Fin N → Bool) (a : ℕ → Fin N → ℝ) (T : ℕ) (i : Fin N) :
    (∑ n ∈ Finset.range T, net.totalPower (k n) i) - (T : ℝ) * net.avgPowerLimit i ≤
      (net.queueTrajectorySplit q₀ s k ownSel a T).virtQ i - q₀.virtQ i := by
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, D2DNetwork.queueTrajectorySplit_succ,
      D2DNetwork.queueStepSplit_virtQ, D2DNetwork.nextVirtualQueue_apply]
    have hmax : (net.queueTrajectorySplit q₀ s k ownSel a m).virtQ i - net.avgPowerLimit i ≤
        max ((net.queueTrajectorySplit q₀ s k ownSel a m).virtQ i - net.avgPowerLimit i) 0 :=
      le_max_left _ _
    linarith

lemma D2DNetwork.queueTrajectory_virtQ_eq_split (q₀ : QueueBacklog N) (s : ℕ → Fin S_card)
    (k : ℕ → Fin M) (ownSel : ℕ → Fin N → Bool) (a : ℕ → Fin N → ℝ) (n : ℕ) (i : Fin N) :
    (net.queueTrajectory q₀ s k a n).virtQ i =
      (net.queueTrajectorySplit q₀ s k ownSel a n).virtQ i := by
  induction n with
  | zero => rfl
  | succ m ih => simp [ih]

end QueueDynamics

/-! ### 4. Policies, time-average power and service rates, and stability regions -/

/-- A resource allocation and power control policy on sample space `Ω`, selecting in every slot `n`
a valid power-vector index `schedule n ω : Fin M` and a cellular own-versus-relay indicator
`ownBSIndicator n ω i : Bool`. -/
@[ext]
structure Policy (Ω : Type*) (N M : ℕ) where
  /-- Selected power-vector index in slot `n`. -/
  schedule : ℕ → Ω → Fin M
  /-- Cellular link queue-selection indicator (`true` for own queue, `false` for relay queue). -/
  ownBSIndicator : ℕ → Ω → Fin N → Bool

/-- Real-valued `{0, 1}` indicator associated with `Policy.ownBSIndicator`. -/
def Policy.indReal {Ω : Type*} {N M : ℕ} (Δ : Policy Ω N M) (n : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  if Δ.ownBSIndicator n ω i then 1 else 0

@[simp]
lemma Policy.indReal_apply {Ω : Type*} {N M : ℕ} (Δ : Policy Ω N M) (n : ℕ) (ω : Ω) (i : Fin N) :
    Δ.indReal n ω i = if Δ.ownBSIndicator n ω i then 1 else 0 := by rfl

lemma Policy.indReal_mem_Icc {Ω : Type*} {N M : ℕ} (Δ : Policy Ω N M) (n : ℕ) (ω : Ω)
    (i : Fin N) :
    Δ.indReal n ω i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Policy.indReal_apply]
  split_ifs <;> constructor <;> norm_num

section PathwiseAverages

variable {Ω : Type*} {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- Empirical average transmit power over the first `T` slots. -/
noncomputable def D2DNetwork.empPower (Δ : Policy Ω N M) (T : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, net.totalPower (Δ.schedule n ω) i

/-- Empirical average D2D transmission rate on link `(i, j)` over `T` slots. -/
noncomputable def D2DNetwork.empLinkRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (T : ℕ) (ω : Ω) (i j : Fin N) : ℝ :=
  (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, net.rateD2D (s n ω) (Δ.schedule n ω) i j

/-- Empirical average cellular service rate for the own queue of MS `i` over `T` slots. -/
noncomputable def D2DNetwork.empOwnBSRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (T : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, net.rateBS (s n ω) (Δ.schedule n ω) i * Δ.indReal n ω i

/-- Empirical average cellular service rate for the relay queue of MS `i` over `T` slots. -/
noncomputable def D2DNetwork.empRelayBSRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (T : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T,
    net.rateBS (s n ω) (Δ.schedule n ω) i * (1 - Δ.indReal n ω i)

/-- Empirical average aggregate D2D arrival rate into the relay queue of MS `i` over `T` slots. -/
noncomputable def D2DNetwork.empRelayArrivalRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (T : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
  (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, ∑ j ∈ Finset.univ.erase i,
    net.rateD2D (s n ω) (Δ.schedule n ω) j i

@[simp]
lemma D2DNetwork.empPower_apply (Δ : Policy Ω N M) (T : ℕ) (ω : Ω) (i : Fin N) :
    net.empPower Δ T ω i =
      (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, net.totalPower (Δ.schedule n ω) i := by rfl

@[simp]
lemma D2DNetwork.empLinkRate_apply (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (T : ℕ)
    (ω : Ω) (i j : Fin N) :
    net.empLinkRate s Δ T ω i j =
      (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, net.rateD2D (s n ω) (Δ.schedule n ω) i j := by rfl

@[simp]
lemma D2DNetwork.empOwnBSRate_apply (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (T : ℕ)
    (ω : Ω) (i : Fin N) :
    net.empOwnBSRate s Δ T ω i =
      (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T,
        net.rateBS (s n ω) (Δ.schedule n ω) i * Δ.indReal n ω i := by rfl

@[simp]
lemma D2DNetwork.empRelayBSRate_apply (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (T : ℕ)
    (ω : Ω) (i : Fin N) :
    net.empRelayBSRate s Δ T ω i =
      (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T,
        net.rateBS (s n ω) (Δ.schedule n ω) i * (1 - Δ.indReal n ω i) := by rfl

@[simp]
lemma D2DNetwork.empRelayArrivalRate_apply (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (T : ℕ)
    (ω : Ω) (i : Fin N) :
    net.empRelayArrivalRate s Δ T ω i =
      (T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, ∑ j ∈ Finset.univ.erase i,
        net.rateD2D (s n ω) (Δ.schedule n ω) j i := by rfl

lemma D2DNetwork.empRelayArrivalRate_eq_sum_empLinkRate (s : ℕ → Ω → Fin S_card)
    (Δ : Policy Ω N M) (T : ℕ) (ω : Ω) (i : Fin N) :
    net.empRelayArrivalRate s Δ T ω i =
      ∑ j ∈ Finset.univ.erase i, net.empLinkRate s Δ T ω j i := by
  simp only [empRelayArrivalRate_apply, empLinkRate_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma D2DNetwork.empPower_mem_Icc (Δ : Policy Ω N M) {T : ℕ} (hT : 0 < T) (ω : Ω) (i : Fin N) :
    net.empPower Δ T ω i ∈ Set.Icc 0 net.pMax := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨mul_nonneg (inv_nonneg.mpr hTr.le)
    (Finset.sum_nonneg fun n _ ↦ net.totalPower_nonneg (Δ.schedule n ω) i), ?_⟩
  rw [empPower_apply, inv_mul_le_iff₀ hTr]
  calc ∑ n ∈ Finset.range T, net.totalPower (Δ.schedule n ω) i
      ≤ ∑ _n ∈ Finset.range T, net.pMax :=
        Finset.sum_le_sum fun n _ ↦ net.totalPower_le (Δ.schedule n ω) i
    _ = (T : ℝ) * net.pMax := by simp

lemma D2DNetwork.empLinkRate_mem_Icc (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) {T : ℕ}
    (hT : 0 < T) (ω : Ω) (i j : Fin N) :
    net.empLinkRate s Δ T ω i j ∈ Set.Icc 0 net.muMax := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨mul_nonneg (inv_nonneg.mpr hTr.le)
    (Finset.sum_nonneg fun n _ ↦ net.rateD2D_nonneg (s n ω) (Δ.schedule n ω) i j), ?_⟩
  rw [empLinkRate_apply, inv_mul_le_iff₀ hTr]
  calc ∑ n ∈ Finset.range T, net.rateD2D (s n ω) (Δ.schedule n ω) i j
      ≤ ∑ _n ∈ Finset.range T, net.muMax :=
        Finset.sum_le_sum fun n _ ↦ net.rateD2D_le_muMax (s n ω) (Δ.schedule n ω) i j
    _ = (T : ℝ) * net.muMax := by simp

lemma D2DNetwork.empOwnBSRate_mem_Icc (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) {T : ℕ}
    (hT : 0 < T) (ω : Ω) (i : Fin N) :
    net.empOwnBSRate s Δ T ω i ∈ Set.Icc 0 net.muMax := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨mul_nonneg (inv_nonneg.mpr hTr.le) (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (net.rateBS_nonneg (s n ω) (Δ.schedule n ω) i) (Δ.indReal_mem_Icc n ω i).1), ?_⟩
  rw [empOwnBSRate_apply, inv_mul_le_iff₀ hTr]
  calc ∑ n ∈ Finset.range T, net.rateBS (s n ω) (Δ.schedule n ω) i * Δ.indReal n ω i
      ≤ ∑ _n ∈ Finset.range T, net.muMax := Finset.sum_le_sum fun n _ ↦ by
        calc net.rateBS (s n ω) (Δ.schedule n ω) i * Δ.indReal n ω i
            ≤ net.rateBS (s n ω) (Δ.schedule n ω) i * 1 :=
              mul_le_mul_of_nonneg_left (Δ.indReal_mem_Icc n ω i).2
                (net.rateBS_nonneg (s n ω) (Δ.schedule n ω) i)
          _ ≤ net.muMax := by simpa using net.rateBS_le_muMax (s n ω) (Δ.schedule n ω) i
    _ = (T : ℝ) * net.muMax := by simp

lemma D2DNetwork.empRelayBSRate_mem_Icc (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) {T : ℕ}
    (hT : 0 < T) (ω : Ω) (i : Fin N) :
    net.empRelayBSRate s Δ T ω i ∈ Set.Icc 0 net.muMax := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨mul_nonneg (inv_nonneg.mpr hTr.le) (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (net.rateBS_nonneg (s n ω) (Δ.schedule n ω) i)
      (sub_nonneg.mpr (Δ.indReal_mem_Icc n ω i).2)), ?_⟩
  rw [empRelayBSRate_apply, inv_mul_le_iff₀ hTr]
  calc ∑ n ∈ Finset.range T, net.rateBS (s n ω) (Δ.schedule n ω) i * (1 - Δ.indReal n ω i)
      ≤ ∑ _n ∈ Finset.range T, net.muMax := Finset.sum_le_sum fun n _ ↦ by
        have h1 : 1 - Δ.indReal n ω i ≤ 1 := sub_le_self _ (Δ.indReal_mem_Icc n ω i).1
        calc net.rateBS (s n ω) (Δ.schedule n ω) i * (1 - Δ.indReal n ω i)
            ≤ net.rateBS (s n ω) (Δ.schedule n ω) i * 1 :=
              mul_le_mul_of_nonneg_left h1 (net.rateBS_nonneg (s n ω) (Δ.schedule n ω) i)
          _ ≤ net.muMax := by simpa using net.rateBS_le_muMax (s n ω) (Δ.schedule n ω) i
    _ = (T : ℝ) * net.muMax := by simp

lemma D2DNetwork.empRelayArrivalRate_mem_Icc (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) {T : ℕ}
    (hT : 0 < T) (ω : Ω) (i : Fin N) :
    net.empRelayArrivalRate s Δ T ω i ∈ Set.Icc 0 ((N : ℝ) * net.muMax) := by
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨mul_nonneg (inv_nonneg.mpr hTr.le) (Finset.sum_nonneg fun n _ ↦
    Finset.sum_nonneg fun j _ ↦ net.rateD2D_nonneg (s n ω) (Δ.schedule n ω) j i), ?_⟩
  rw [empRelayArrivalRate_apply, inv_mul_le_iff₀ hTr]
  calc ∑ n ∈ Finset.range T, ∑ j ∈ Finset.univ.erase i,
        net.rateD2D (s n ω) (Δ.schedule n ω) j i
      ≤ ∑ _n ∈ Finset.range T, (N : ℝ) * net.muMax := Finset.sum_le_sum fun n _ ↦ by
        rw [net.sum_rateD2D_in_erase_eq]
        exact net.sum_rateD2D_in_le (s n ω) (Δ.schedule n ω) i
    _ = (T : ℝ) * ((N : ℝ) * net.muMax) := by simp

/-- Asymptotic time-average transmit power `limsup_{T -> infty} empPower Δ T ω i`. -/
noncomputable def D2DNetwork.avgPower (Δ : Policy Ω N M) (ω : Ω) (i : Fin N) : ℝ :=
  limsup (fun T : ℕ ↦ net.empPower Δ T ω i) atTop

/-- Asymptotic time-average D2D link service rate `liminf_{T -> infty} empLinkRate s Δ T ω i j`. -/
noncomputable def D2DNetwork.avgLinkRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω : Ω) (i j : Fin N) : ℝ :=
  liminf (fun T : ℕ ↦ net.empLinkRate s Δ T ω i j) atTop

/-- Asymptotic time-average own-queue cellular service rate. -/
noncomputable def D2DNetwork.avgOwnBSRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω : Ω) (i : Fin N) : ℝ :=
  liminf (fun T : ℕ ↦ net.empOwnBSRate s Δ T ω i) atTop

/-- Asymptotic time-average relay-queue cellular service rate. -/
noncomputable def D2DNetwork.avgRelayBSRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω : Ω) (i : Fin N) : ℝ :=
  liminf (fun T : ℕ ↦ net.empRelayBSRate s Δ T ω i) atTop

/-- Asymptotic worst-case time-average aggregate D2D arrival rate into the relay queue of MS `i`,
defined via `limsup` to match incoming traffic stability over general non-stationary policies. -/
noncomputable def D2DNetwork.avgRelayArrivalRate (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (ω : Ω) (i : Fin N) : ℝ :=
  limsup (fun T : ℕ ↦ net.empRelayArrivalRate s Δ T ω i) atTop

lemma D2DNetwork.avgPower_def (Δ : Policy Ω N M) (ω : Ω) (i : Fin N) :
    net.avgPower Δ ω i = limsup (fun T : ℕ ↦ net.empPower Δ T ω i) atTop := by rfl

lemma D2DNetwork.avgLinkRate_def (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω : Ω)
    (i j : Fin N) :
    net.avgLinkRate s Δ ω i j = liminf (fun T : ℕ ↦ net.empLinkRate s Δ T ω i j) atTop := by rfl

lemma D2DNetwork.avgOwnBSRate_def (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω : Ω) (i : Fin N) :
    net.avgOwnBSRate s Δ ω i = liminf (fun T : ℕ ↦ net.empOwnBSRate s Δ T ω i) atTop := by rfl

lemma D2DNetwork.avgRelayBSRate_def (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω : Ω)
    (i : Fin N) :
    net.avgRelayBSRate s Δ ω i = liminf (fun T : ℕ ↦ net.empRelayBSRate s Δ T ω i) atTop := by rfl

lemma D2DNetwork.avgRelayArrivalRate_def (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M) (ω : Ω)
    (i : Fin N) :
    net.avgRelayArrivalRate s Δ ω i =
      limsup (fun T : ℕ ↦ net.empRelayArrivalRate s Δ T ω i) atTop := by rfl

/-- Sublinear virtual power queue growth `virtQ(T) / T -> 0` implies the asymptotic average power
constraint `avgPower Δ ω i ≤ avgPowerLimit i`. -/
theorem D2DNetwork.avgPower_le_of_virtualQueue_sublinear (q₀ : QueueBacklog N)
    (s : ℕ → Fin S_card) (Δ : Policy Ω N M) (a : ℕ → Fin N → ℝ) (ω : Ω) (i : Fin N)
    (hsub : Tendsto (fun T : ℕ ↦
      (net.queueTrajectorySplit q₀ s (fun n ↦ Δ.schedule n ω)
        (fun n ↦ Δ.ownBSIndicator n ω) a T).virtQ i / (T : ℝ)) atTop (𝓝 0)) :
    net.avgPower Δ ω i ≤ net.avgPowerLimit i := by
  let uTraj := fun T : ℕ ↦
    (net.queueTrajectorySplit q₀ s (fun n ↦ Δ.schedule n ω)
      (fun n ↦ Δ.ownBSIndicator n ω) a T).virtQ i
  have hlim : Tendsto (fun T : ℕ ↦ net.avgPowerLimit i + (uTraj T - q₀.virtQ i) / (T : ℝ))
      atTop (𝓝 (net.avgPowerLimit i)) := by
    have h0 : Tendsto (fun T : ℕ ↦ q₀.virtQ i / (T : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun T : ℕ ↦ (uTraj T - q₀.virtQ i) / (T : ℝ)) atTop (𝓝 0) := by
      simpa [sub_div] using hsub.sub h0
    simpa using tendsto_const_nhds.add hdiff
  rw [avgPower_def, ← hlim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with T hT
    have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have htele := net.sum_totalPower_sub_le_virtQ_split q₀ s (fun n ↦ Δ.schedule n ω)
      (fun n ↦ Δ.ownBSIndicator n ω) a T i
    rw [empPower_apply, inv_mul_eq_div]
    have hdiv : (∑ n ∈ Finset.range T, net.totalPower (Δ.schedule n ω) i -
        (T : ℝ) * net.avgPowerLimit i) / (T : ℝ) ≤ (uTraj T - q₀.virtQ i) / (T : ℝ) :=
      div_le_div_of_nonneg_right htele hTr.le
    rw [sub_div, mul_div_cancel_left₀ _ hTr.ne'] at hdiv
    linarith
  · refine Filter.isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact (net.empPower_mem_Icc Δ hT ω i).1

end PathwiseAverages

section RateStability

variable {Ω : Type*} [MeasurableSpace Ω] {N S_card M : ℕ} (net : D2DNetwork N S_card M)

/-- A policy `Δ` is feasible under `P` if `avgPower Δ ω i ≤ avgPowerLimit i` almost surely for
every mobile station `i`. -/
def D2DNetwork.IsFeasible (P : Measure Ω) (Δ : Policy Ω N M) : Prop :=
  ∀ i : Fin N, ∀ᵐ ω ∂P, net.avgPower Δ ω i ≤ net.avgPowerLimit i

@[simp]
lemma D2DNetwork.isFeasible_iff (P : Measure Ω) (Δ : Policy Ω N M) :
    net.IsFeasible P Δ ↔ ∀ i : Fin N, ∀ᵐ ω ∂P, net.avgPower Δ ω i ≤ net.avgPowerLimit i := by rfl

/-- Rate stability of policy `Δ` for arrival rate vector `lam` (`0 ≤ lam i`), requiring almost-sure
feasibility, own-queue service at least `lam i`, and relay-queue cellular service at least the
`limsup` aggregate incoming D2D relay traffic `avgRelayArrivalRate`. -/
def D2DNetwork.IsRateStable (P : Measure Ω) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (lam : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧
  net.IsFeasible P Δ ∧
  (∀ i : Fin N, ∀ᵐ ω ∂P,
    lam i ≤ net.avgOwnBSRate s Δ ω i + ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω i j) ∧
  (∀ i : Fin N, ∀ᵐ ω ∂P,
    net.avgRelayArrivalRate s Δ ω i ≤ net.avgRelayBSRate s Δ ω i)

@[simp]
lemma D2DNetwork.isRateStable_iff (P : Measure Ω) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (lam : Fin N → ℝ) :
    net.IsRateStable P s Δ lam ↔
      (∀ i, 0 ≤ lam i) ∧
      net.IsFeasible P Δ ∧
      (∀ i : Fin N, ∀ᵐ ω ∂P,
        lam i ≤ net.avgOwnBSRate s Δ ω i + ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω i j) ∧
      (∀ i : Fin N, ∀ᵐ ω ∂P,
        net.avgRelayArrivalRate s Δ ω i ≤ net.avgRelayBSRate s Δ ω i) := by rfl

/-- Literal `liminf`-incoming variant of rate stability where incoming relay traffic is measured by
`∑ j ≠ i, avgLinkRate s Δ ω j i`; coincides with `IsRateStable` whenever empirical link rates
converge (e.g. under stationary or ergodic policies), and is used for the non-stationary
counterexample documented in `README.md` (`## Formalization Notes`). -/
def D2DNetwork.IsRateStableLiteral (P : Measure Ω) (s : ℕ → Ω → Fin S_card) (Δ : Policy Ω N M)
    (lam : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧
  net.IsFeasible P Δ ∧
  (∀ i : Fin N, ∀ᵐ ω ∂P,
    lam i ≤ net.avgOwnBSRate s Δ ω i + ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω i j) ∧
  (∀ i : Fin N, ∀ᵐ ω ∂P,
    ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω j i ≤ net.avgRelayBSRate s Δ ω i)

@[simp]
lemma D2DNetwork.isRateStableLiteral_iff (P : Measure Ω) (s : ℕ → Ω → Fin S_card)
    (Δ : Policy Ω N M) (lam : Fin N → ℝ) :
    net.IsRateStableLiteral P s Δ lam ↔
      (∀ i, 0 ≤ lam i) ∧
      net.IsFeasible P Δ ∧
      (∀ i : Fin N, ∀ᵐ ω ∂P,
        lam i ≤ net.avgOwnBSRate s Δ ω i + ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω i j) ∧
      (∀ i : Fin N, ∀ᵐ ω ∂P,
        ∑ j ∈ Finset.univ.erase i, net.avgLinkRate s Δ ω j i ≤ net.avgRelayBSRate s Δ ω i) := by
  rfl

/-- Stability region of a policy `Δ` under `(P, s)`. -/
def D2DNetwork.stabilityRegion (P : Measure Ω) (s : ℕ → Ω → Fin S_card)
    (Δ : Policy Ω N M) : Set (Fin N → ℝ) :=
  {lam | net.IsRateStable P s Δ lam}

@[simp]
lemma D2DNetwork.mem_stabilityRegion_iff (P : Measure Ω) (s : ℕ → Ω → Fin S_card)
    (Δ : Policy Ω N M) (lam : Fin N → ℝ) :
    lam ∈ net.stabilityRegion P s Δ ↔ net.IsRateStable P s Δ lam := by rfl

/-- System stability region under `(P, s)`, defined as the union of `stabilityRegion P s Δ` over
all policies `Δ`. -/
def D2DNetwork.systemStabilityRegion (P : Measure Ω) (s : ℕ → Ω → Fin S_card) :
    Set (Fin N → ℝ) :=
  ⋃ Δ : Policy Ω N M, net.stabilityRegion P s Δ

@[simp]
lemma D2DNetwork.mem_systemStabilityRegion_iff (P : Measure Ω) (s : ℕ → Ω → Fin S_card)
    (lam : Fin N → ℝ) :
    lam ∈ net.systemStabilityRegion P s ↔ ∃ Δ : Policy Ω N M, net.IsRateStable P s Δ lam :=
  Set.mem_iUnion

/-- Policy `Δstar` is throughput optimal under `(P, s)` if its stability region equals the full
system stability region. -/
def D2DNetwork.IsThroughputOptimal (P : Measure Ω) (s : ℕ → Ω → Fin S_card)
    (Δstar : Policy Ω N M) : Prop :=
  net.stabilityRegion P s Δstar = net.systemStabilityRegion P s

@[simp]
lemma D2DNetwork.isThroughputOptimal_iff (P : Measure Ω) (s : ℕ → Ω → Fin S_card)
    (Δstar : Policy Ω N M) :
    net.IsThroughputOptimal P s Δstar ↔
      net.stabilityRegion P s Δstar = net.systemStabilityRegion P s := by rfl

/-- Intrinsic IID system stability region for topology distribution `π : PMF (Fin S_card)`: arrival
rate vectors `lam` admitting a probability space carrying an IID topology process `s` with marginal
`π` and a rate-stable policy `Δ`. -/
def D2DNetwork.systemStabilityRegionIID (π : PMF (Fin S_card)) : Set (Fin N → ℝ) :=
  {lam | ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
    (s : ℕ → Ω' → Fin S_card),
    (∀ n, Measurable (s n)) ∧
    ProbabilityTheory.iIndepFun s P ∧
    (∀ n, HasLaw (s n) π.toMeasure P) ∧
    ∃ Δ : Policy Ω' N M, net.IsRateStable P s Δ lam}

@[simp]
lemma D2DNetwork.mem_systemStabilityRegionIID_iff (π : PMF (Fin S_card)) (lam : Fin N → ℝ) :
    lam ∈ net.systemStabilityRegionIID π ↔
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P : Measure Ω') (_ : IsProbabilityMeasure P)
        (s : ℕ → Ω' → Fin S_card),
        (∀ n, Measurable (s n)) ∧
        ProbabilityTheory.iIndepFun s P ∧
        (∀ n, HasLaw (s n) π.toMeasure P) ∧
        ∃ Δ : Policy Ω' N M, net.IsRateStable P s Δ lam := by rfl

end RateStability

end Papers.arxiv_1808_03881
