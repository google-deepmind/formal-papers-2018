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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# UAV-Enabled Wireless Powered MEC System Model and Problem Formulation

This module formalizes the system model, wireless channel power gain, linear energy harvesting
model, user offloading transmit power, local and UAV computation energies, UAV propulsion energy,
and the joint energy minimization problem $\mathrm{P}_1$ from Section II and Section III.A of
Fuhui Zhou, Yongpeng Wu, Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge Computing:
Offloading Optimization and Trajectory Design* (`arXiv:1802.03906v1`).

## Main declarations

* `SystemParams`: physical and system parameters of the $K$-user, $N$-slot UAV-enabled wireless
  powered mobile edge computing (MEC) network.
* `SystemParams.tdmaSlotDuration`, `SystemParams.propulsionCoeff`: derived TDMA sub-slot duration
  $\lambda = T / (NK)$ and UAV propulsion energy coefficient $\kappa = W T / (2 N)$.
* `SystemParams.channelGain`: line-of-sight channel power gain $h_k[n]$ (Equation (1)).
* `SystemParams.slotHarvestedEnergy`, `SystemParams.harvestedEnergy`: per-slot and cumulative
  linearly harvested energy $E_k[n]$ at user $k$ (Equation (2)).
* `SystemParams.transmitPower`: user $k$ transmit power $P_k[n]$ for offloading $l_k[n]$ bits
  (Equation (3)).
* `SystemParams.userLocalEnergy`, `SystemParams.uavOffloadEnergy`: cubic CPU computation energy
  models $E_{k,l}[n]$ and $E_{u,o}[n]$ (Equations (4a)–(4b)).
* `SystemParams.uavSpeed`, `SystemParams.propulsionEnergy`: UAV flying speed $v_u[n]$ and
  propulsion energy $E_s[n]$ (Equations (5a)–(5b)).
* `Trajectory`, `Allocation`, `SystemParams.totalUavEnergy`, `SystemParams.IsFeasibleP1`:
  decision variables, objective function, and constraints $C1$–$C8$ of Problem $\mathrm{P}_1$
  (Equations (6a)–(6i)).
* `SystemParams.straightLineTrajectory`, `SystemParams.semicircularTrajectory`,
  `benchmarkSystemParams`, `benchmarkAllocation`, `benchmarkSystemParams_isFeasibleP1`:
  benchmark trajectories from Section IV and non-vacuity instantiation.

## Source correspondence

* Section II (`ICC4.tex:58-95`): Equations (1)–(5b).
* Section III.A (`ICC4.tex:97-116`): Problem $\mathrm{P}_1$, Equations (6a)–(6i).
* Section IV (`ICC4.tex:238-266`): Benchmark Schemes 1–2 and simulation parameters.

## Formalization notes

In Equation (2) (`ICC4.tex:73`), $E_k[n] = \sum_{i=1}^n T\eta h_k[i] P_u / N$ is already defined as
the cumulative harvested energy over slots $1, \dots, n$, and Equations (10a) and (12c) use this
cumulative energy directly as the right-hand side of the energy-causality bound $C2$, whereas
Equation (6c) writes $\sum_{i=1}^n E_k[i]$. Here `ConstraintC2` uses the cumulative harvested
energy `harvestedEnergy` from Equation (2) and Equation (12c).
-/

public section

namespace Papers.arxiv_1802_03906

open Finset
open scoped RealInnerProductSpace

/-- System and physical parameters for the UAV-enabled wireless powered mobile edge computing
network with $K$ ground users and $N$ time slots (`arXiv:1802.03906v1`, Sections II and III.A).
Slot indices `n : Fin N` correspond to 1-based slots $1, \dots, N$, and waypoint indices
`n : Fin (N + 1)` correspond to 1-based instants $1, \dots, N + 1$. -/
@[ext]
structure SystemParams where
  /-- Number of ground users $K \ge 1$. -/
  numUsers : ℕ
  /-- Number of equal-duration time slots $N \ge 2$. -/
  numSlots : ℕ
  /-- Fixed UAV flying altitude $H > 0$ (in meters). -/
  altitude : ℝ
  /-- Total finite mission duration $T > 0$ (in seconds). -/
  horizon : ℝ
  /-- Reference channel power gain $\beta_0 > 0$ at distance $d_0 = 1\text{ m}$. -/
  refGain : ℝ
  /-- Radio-frequency energy conversion efficiency $\eta \in (0, 1]$. -/
  harvestEff : ℝ
  /-- Constant UAV wireless power transfer transmit power $P_u > 0$ (in watts). -/
  uavPower : ℝ
  /-- Communication bandwidth $B > 0$ (in Hz). -/
  bandwidth : ℝ
  /-- Receiver noise power $\sigma^2 > 0$ (in watts). -/
  noisePower : ℝ
  /-- Channel capacity gap constant $\Gamma > 0$ ($\Gamma = 1$ in the nominal model). -/
  capacityGap : ℝ
  /-- Effective switched capacitance $\gamma_c > 0$ of the user and UAV CPUs. -/
  capacitance : ℝ
  /-- Mass $W > 0$ of the UAV (in kg). -/
  uavMass : ℝ
  /-- Number of CPU cycles $M > 0$ required to compute one bit. -/
  cyclesPerBit : ℝ
  /-- Maximum horizontal flying speed $V_{\max} > 0$ of the UAV (in m/s). -/
  maxSpeed : ℝ
  /-- Horizontal plane coordinates $\mathbf{q}_k = [x_k, y_k]$ of the $K$ ground users. -/
  userPos : Fin numUsers → EuclideanSpace ℝ (Fin 2)
  /-- Initial horizontal location $\mathbf{q}_0$ of the UAV at slot $1$. -/
  initPos : EuclideanSpace ℝ (Fin 2)
  /-- Final horizontal location $\mathbf{q}_F$ of the UAV at instant $N + 1$. -/
  finalPos : EuclideanSpace ℝ (Fin 2)
  /-- Total required computation bits $R_k \ge 0$ for each user $k$. -/
  reqBits : Fin numUsers → ℝ
  /-- Positivity of the user count $K > 0$. -/
  numUsers_pos : 0 < numUsers
  /-- At least two time slots $2 \le N$. -/
  two_le_numSlots : 2 ≤ numSlots
  /-- Positivity of the UAV altitude $H > 0$. -/
  altitude_pos : 0 < altitude
  /-- Positivity of the mission horizon $T > 0$. -/
  horizon_pos : 0 < horizon
  /-- Positivity of the reference channel gain $\beta_0 > 0$. -/
  refGain_pos : 0 < refGain
  /-- Positivity of the energy conversion efficiency $\eta > 0$. -/
  harvestEff_pos : 0 < harvestEff
  /-- Upper bound $\eta \le 1$ on the energy conversion efficiency. -/
  harvestEff_le_one : harvestEff ≤ 1
  /-- Positivity of the UAV transmit power $P_u > 0$. -/
  uavPower_pos : 0 < uavPower
  /-- Positivity of the communication bandwidth $B > 0$. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of the receiver noise power $\sigma^2 > 0$. -/
  noisePower_pos : 0 < noisePower
  /-- Positivity of the capacity gap $\Gamma > 0$. -/
  capacityGap_pos : 0 < capacityGap
  /-- Positivity of the CPU switched capacitance $\gamma_c > 0$. -/
  capacitance_pos : 0 < capacitance
  /-- Positivity of the UAV mass $W > 0$. -/
  uavMass_pos : 0 < uavMass
  /-- Positivity of the CPU cycles per bit $M > 0$. -/
  cyclesPerBit_pos : 0 < cyclesPerBit
  /-- Positivity of the maximum UAV speed $V_{\max} > 0$. -/
  maxSpeed_pos : 0 < maxSpeed
  /-- Nonnegativity of each user's required computation bits $R_k \ge 0$. -/
  reqBits_nonneg : ∀ k, 0 ≤ reqBits k

namespace SystemParams

variable (sys : SystemParams)

/-- Positivity of the number of time slots $N > 0$. -/
theorem numSlots_pos : 0 < sys.numSlots :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) sys.two_le_numSlots

/-- TDMA sub-slot duration $\lambda = T / (N K)$ (`ICC4.tex:75`). -/
noncomputable def tdmaSlotDuration : ℝ :=
  sys.horizon / ((sys.numSlots : ℝ) * (sys.numUsers : ℝ))

theorem tdmaSlotDuration_def :
    sys.tdmaSlotDuration = sys.horizon / ((sys.numSlots : ℝ) * (sys.numUsers : ℝ)) := by
  rw [tdmaSlotDuration]

/-- Positivity of the TDMA sub-slot duration $\lambda > 0$. -/
theorem tdmaSlotDuration_pos : 0 < sys.tdmaSlotDuration := by
  rw [tdmaSlotDuration_def]
  have hN : (0 : ℝ) < sys.numSlots := Nat.cast_pos.mpr sys.numSlots_pos
  have hK : (0 : ℝ) < sys.numUsers := Nat.cast_pos.mpr sys.numUsers_pos
  exact div_pos sys.horizon_pos (mul_pos hN hK)

/-- Identity $K \lambda = T / N$ relating the full slot duration to the TDMA sub-slot duration. -/
theorem numUsers_mul_tdmaSlotDuration :
    (sys.numUsers : ℝ) * sys.tdmaSlotDuration = sys.horizon / (sys.numSlots : ℝ) := by
  rw [tdmaSlotDuration_def]
  have hK : (sys.numUsers : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt sys.numUsers_pos)
  field_simp [hK]

/-- Positivity of $K \lambda = T / N$. -/
theorem numUsers_mul_tdmaSlotDuration_pos :
    0 < (sys.numUsers : ℝ) * sys.tdmaSlotDuration := by
  have hK : (0 : ℝ) < sys.numUsers := Nat.cast_pos.mpr sys.numUsers_pos
  exact mul_pos hK sys.tdmaSlotDuration_pos

/-- Propulsion energy coefficient $\kappa = 0.5 W T / N$ (`ICC4.tex:95`). -/
noncomputable def propulsionCoeff : ℝ :=
  (1 / 2 : ℝ) * sys.uavMass * sys.horizon / (sys.numSlots : ℝ)

theorem propulsionCoeff_def :
    sys.propulsionCoeff = (1 / 2 : ℝ) * sys.uavMass * sys.horizon / (sys.numSlots : ℝ) := by
  rw [propulsionCoeff]

/-- Positivity of the propulsion energy coefficient $\kappa > 0$. -/
theorem propulsionCoeff_pos : 0 < sys.propulsionCoeff := by
  rw [propulsionCoeff_def]
  have hN : (0 : ℝ) < sys.numSlots := Nat.cast_pos.mpr sys.numSlots_pos
  positivity [sys.uavMass_pos, sys.horizon_pos]

/-- Line-of-sight channel power gain
$h_k[n] = \beta_0 / (H^2 + \|\mathbf{q}_u[n] - \mathbf{q}_k\|^2)$
between the UAV at position `q` and ground user `k` (Equation (1), `ICC4.tex:69`). -/
noncomputable def channelGain (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sys.refGain / (sys.altitude ^ 2 + ‖q - sys.userPos k‖ ^ 2)

theorem channelGain_def (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    sys.channelGain k q = sys.refGain / (sys.altitude ^ 2 + ‖q - sys.userPos k‖ ^ 2) := by
  rw [channelGain]

/-- Strict positivity of the denominator $H^2 + \|\mathbf{q} - \mathbf{q}_k\|^2 > 0$. -/
theorem altitude_sq_add_dist_sq_pos (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < sys.altitude ^ 2 + ‖q - sys.userPos k‖ ^ 2 := by
  have hH : 0 < sys.altitude ^ 2 := sq_pos_of_pos sys.altitude_pos
  have hd : 0 ≤ ‖q - sys.userPos k‖ ^ 2 := sq_nonneg _
  linarith

/-- Strict positivity of the channel power gain $h_k[n] > 0$. -/
theorem channelGain_pos (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < sys.channelGain k q := by
  rw [channelGain_def]
  exact div_pos sys.refGain_pos (sys.altitude_sq_add_dist_sq_pos k q)

/-- Energy harvested by user $k$ during a single slot $i$ at UAV position `q`, equal to
$(T / N) \eta h_k[i] P_u = K \lambda \eta h_k[i] P_u$ (`ICC4.tex:73`). -/
noncomputable def slotHarvestedEnergy (k : Fin sys.numUsers)
    (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sys.horizon * sys.harvestEff * sys.channelGain k q * sys.uavPower / (sys.numSlots : ℝ)

theorem slotHarvestedEnergy_def (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    sys.slotHarvestedEnergy k q =
      sys.horizon * sys.harvestEff * sys.channelGain k q * sys.uavPower / (sys.numSlots : ℝ) := by
  rw [slotHarvestedEnergy]

/-- Alternative expression $K \lambda \eta P_u h_k[i]$ for single-slot harvested energy. -/
theorem slotHarvestedEnergy_eq_tdma (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    sys.slotHarvestedEnergy k q =
      (sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower *
        sys.channelGain k q := by
  rw [slotHarvestedEnergy_def, sys.numUsers_mul_tdmaSlotDuration]
  ring

/-- Nonnegativity of single-slot harvested energy. -/
theorem slotHarvestedEnergy_nonneg (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sys.slotHarvestedEnergy k q := by
  rw [slotHarvestedEnergy_def]
  have hN : (0 : ℝ) ≤ sys.numSlots := Nat.cast_nonneg _
  have hh : 0 ≤ sys.channelGain k q := le_of_lt (sys.channelGain_pos k q)
  positivity [sys.horizon_pos, sys.harvestEff_pos, sys.uavPower_pos]

/-- Strict positivity of single-slot harvested energy. -/
theorem slotHarvestedEnergy_pos (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < sys.slotHarvestedEnergy k q := by
  rw [slotHarvestedEnergy_def]
  have hN : (0 : ℝ) < sys.numSlots := Nat.cast_pos.mpr sys.numSlots_pos
  have hh : 0 < sys.channelGain k q := sys.channelGain_pos k q
  positivity [sys.horizon_pos, sys.harvestEff_pos, sys.uavPower_pos]

/-- Cumulative harvested energy $E_k[n] = \sum_{i=1}^n \frac{T \eta h_k[i] P_u}{N}$ at user $k$
through slot $n$ (Equation (2), `ICC4.tex:73`). -/
noncomputable def harvestedEnergy (q_u : Fin (sys.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
    sys.slotHarvestedEnergy k (q_u i.castSucc)

theorem harvestedEnergy_def (q_u : Fin (sys.numSlots + 1) → EuclideanSpace ℝ (Fin 2))
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    sys.harvestedEnergy q_u k n =
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.slotHarvestedEnergy k (q_u i.castSucc) := by
  rw [harvestedEnergy]

/-- Transmit power $P_k[n] = \frac{\Gamma \sigma^2 (2^{l_k[n]/(B\lambda)} - 1)}{h_k[n]}$ of
user $k$ at slot $n$ for offloading $l_k[n]$ bits (Equation (3), `ICC4.tex:79`). -/
noncomputable def transmitPower (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2))
    (bits : ℝ) : ℝ :=
  sys.capacityGap * sys.noisePower *
      ((2 : ℝ) ^ (bits / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) /
    sys.channelGain k q

theorem transmitPower_def (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) (bits : ℝ) :
    sys.transmitPower k q bits =
      sys.capacityGap * sys.noisePower *
          ((2 : ℝ) ^ (bits / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) /
        sys.channelGain k q := by
  rw [transmitPower]

/-- Offloading zero bits requires zero transmit power: $P_k[n](0) = 0$. -/
@[simp]
theorem transmitPower_zero (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2)) :
    sys.transmitPower k q 0 = 0 := by
  rw [transmitPower_def]
  simp

/-- Nonnegativity of transmit power for nonnegative offloaded bits `0 ≤ bits`. -/
theorem transmitPower_nonneg (k : Fin sys.numUsers) (q : EuclideanSpace ℝ (Fin 2))
    {bits : ℝ} (hbits : 0 ≤ bits) : 0 ≤ sys.transmitPower k q bits := by
  rw [transmitPower_def]
  have hden : 0 < sys.bandwidth * sys.tdmaSlotDuration :=
    mul_pos sys.bandwidth_pos sys.tdmaSlotDuration_pos
  have hexp : 0 ≤ bits / (sys.bandwidth * sys.tdmaSlotDuration) := div_nonneg hbits hden.le
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (bits / (sys.bandwidth * sys.tdmaSlotDuration)) :=
    Real.one_le_rpow (by norm_num) hexp
  have hh : 0 < sys.channelGain k q := sys.channelGain_pos k q
  exact div_nonneg
    (mul_nonneg (mul_pos sys.capacityGap_pos sys.noisePower_pos).le (sub_nonneg.mpr hpow))
    hh.le

/-- Energy consumed for local computation $E_{k,l}[n] = \gamma_c K \lambda (f_k[n])^3$ at user $k$
in slot $n$ (Equation (4a), `ICC4.tex:84`). -/
noncomputable def userLocalEnergy (freq : ℝ) : ℝ :=
  sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * freq ^ 3

theorem userLocalEnergy_def (freq : ℝ) :
    sys.userLocalEnergy freq =
      sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * freq ^ 3 := by
  rw [userLocalEnergy]

@[simp]
theorem userLocalEnergy_zero : sys.userLocalEnergy 0 = 0 := by
  rw [userLocalEnergy_def]
  ring

theorem userLocalEnergy_nonneg {freq : ℝ} (hfreq : 0 ≤ freq) : 0 ≤ sys.userLocalEnergy freq := by
  rw [userLocalEnergy_def]
  have hK : (0 : ℝ) ≤ sys.numUsers := Nat.cast_nonneg _
  positivity [sys.capacitance_pos, sys.tdmaSlotDuration_pos]

/-- Energy consumed for offloading computation $E_{u,o}[n] = \gamma_c K \lambda (f_u[n])^3$ at the
UAV in slot $n$ (Equation (4b), `ICC4.tex:85`). -/
noncomputable def uavOffloadEnergy (freq : ℝ) : ℝ :=
  sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * freq ^ 3

theorem uavOffloadEnergy_def (freq : ℝ) :
    sys.uavOffloadEnergy freq =
      sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * freq ^ 3 := by
  rw [uavOffloadEnergy]

@[simp]
theorem uavOffloadEnergy_zero : sys.uavOffloadEnergy 0 = 0 := by
  rw [uavOffloadEnergy_def]
  ring

theorem uavOffloadEnergy_nonneg {freq : ℝ} (hfreq : 0 ≤ freq) : 0 ≤ sys.uavOffloadEnergy freq := by
  rw [uavOffloadEnergy_def]
  have hK : (0 : ℝ) ≤ sys.numUsers := Nat.cast_nonneg _
  positivity [sys.capacitance_pos, sys.tdmaSlotDuration_pos]

/-- UAV horizontal flying speed $v_u[n] = \|\mathbf{q}_u[n+1] - \mathbf{q}_u[n]\| / (K\lambda)$
during slot $n$ (Equation (5b), `ICC4.tex:92`). -/
noncomputable def uavSpeed (q_next q_curr : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖q_next - q_curr‖ / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration)

theorem uavSpeed_def (q_next q_curr : EuclideanSpace ℝ (Fin 2)) :
    sys.uavSpeed q_next q_curr =
      ‖q_next - q_curr‖ / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) := by
  rw [uavSpeed]

theorem uavSpeed_nonneg (q_next q_curr : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sys.uavSpeed q_next q_curr := by
  rw [uavSpeed_def]
  exact div_nonneg (norm_nonneg _) sys.numUsers_mul_tdmaSlotDuration_pos.le

/-- UAV propulsion energy consumption $E_s[n] = \kappa (v_u[n])^2$ during slot $n$
(Equation (5a), `ICC4.tex:91`). -/
noncomputable def propulsionEnergy (q_next q_curr : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sys.propulsionCoeff * (sys.uavSpeed q_next q_curr) ^ 2

theorem propulsionEnergy_def (q_next q_curr : EuclideanSpace ℝ (Fin 2)) :
    sys.propulsionEnergy q_next q_curr =
      sys.propulsionCoeff * (sys.uavSpeed q_next q_curr) ^ 2 := by
  rw [propulsionEnergy]

theorem propulsionEnergy_nonneg (q_next q_curr : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sys.propulsionEnergy q_next q_curr := by
  rw [propulsionEnergy_def]
  exact mul_nonneg sys.propulsionCoeff_pos.le (sq_nonneg _)

/-- Discrete UAV trajectory $\mathbf{q}_u[1], \dots, \mathbf{q}_u[N+1]$ in the horizontal plane. -/
abbrev Trajectory :=
  Fin (sys.numSlots + 1) → EuclideanSpace ℝ (Fin 2)

/-- Resource allocation decision variables $(f_u, l, f)$ for a fixed slot count $N$ and user
count $K$: UAV CPU frequencies $f_u[n]$, user offloading bits $l_k[n]$, and user local CPU
frequencies $f_k[n]$ (`ICC4.tex:112-114`). -/
@[ext]
structure Allocation where
  /-- UAV CPU frequency $f_u[n]$ (cycles/s) at slot $n \in \{1, \dots, N\}$. -/
  uavFreq : Fin sys.numSlots → ℝ
  /-- Offloading computation bits $l_k[n]$ of user $k$ at slot $n \in \{1, \dots, N\}$. -/
  offloadBits : Fin sys.numUsers → Fin sys.numSlots → ℝ
  /-- Local CPU frequency $f_k[n]$ (cycles/s) of user $k$ at slot $n \in \{1, \dots, N\}$. -/
  userFreq : Fin sys.numUsers → Fin sys.numSlots → ℝ

/-- Total energy consumed at the UAV in Problem $\mathrm{P}_1$ (Equation (6a), `ICC4.tex:101`):
$\sum_{n=1}^N \kappa \|v_u[n]\|^2 + T P_u + \sum_{n=2}^N \gamma_c K \lambda (f_u[n])^3$. -/
noncomputable def totalUavEnergy (q_u : sys.Trajectory) (alloc : sys.Allocation) : ℝ :=
  (∑ n : Fin sys.numSlots, sys.propulsionEnergy (q_u n.succ) (q_u n.castSucc)) +
    sys.horizon * sys.uavPower +
    ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
      sys.uavOffloadEnergy (alloc.uavFreq n)

theorem totalUavEnergy_def (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.totalUavEnergy q_u alloc =
      (∑ n : Fin sys.numSlots, sys.propulsionEnergy (q_u n.succ) (q_u n.castSucc)) +
        sys.horizon * sys.uavPower +
        ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
          sys.uavOffloadEnergy (alloc.uavFreq n) := by
  rw [totalUavEnergy]

/-- Constraint $C1$ (Equation (6b), `ICC4.tex:102`): total local and offloaded computation bits
of each user $k$ equal $R_k$. -/
def ConstraintC1 (alloc : sys.Allocation) : Prop :=
  ∀ k : Fin sys.numUsers,
    (∑ n : Fin sys.numSlots,
        sys.tdmaSlotDuration * (sys.numUsers : ℝ) * alloc.userFreq k n / sys.cyclesPerBit) +
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
        alloc.offloadBits k n) = sys.reqBits k

theorem constraintC1_def (alloc : sys.Allocation) :
    sys.ConstraintC1 alloc =
      (∀ k : Fin sys.numUsers,
        (∑ n : Fin sys.numSlots,
            sys.tdmaSlotDuration * (sys.numUsers : ℝ) * alloc.userFreq k n / sys.cyclesPerBit) +
          (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
            alloc.offloadBits k n) = sys.reqBits k) := by
  rw [ConstraintC1]

/-- Constraint $C2$ (Equation (6c), `ICC4.tex:103`): causal energy harvesting constraint at each
user $k$ and time slot $n$. -/
def ConstraintC2 (q_u : sys.Trajectory) (alloc : sys.Allocation) : Prop :=
  ∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots),
    (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.userLocalEnergy (alloc.userFreq k i)) +
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) ≤
      sys.harvestedEnergy q_u k n

theorem constraintC2_def (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.ConstraintC2 q_u alloc =
      (∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots),
        (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) ≤
          sys.harvestedEnergy q_u k n) := by
  rw [ConstraintC2]

/-- Constraint $C3$ (Equation (6d), `ICC4.tex:104`): computation causality at the UAV for all
slots $n \in \{1, \dots, N-1\}$ (1-based). -/
def ConstraintC3 (alloc : sys.Allocation) : Prop :=
  ∀ n : Fin sys.numSlots, n.val < sys.numSlots - 1 →
    (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
        alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) ≤
      ∑ k : Fin sys.numUsers,
        ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val), alloc.offloadBits k i

theorem constraintC3_def (alloc : sys.Allocation) :
    sys.ConstraintC3 alloc =
      (∀ n : Fin sys.numSlots, n.val < sys.numSlots - 1 →
        (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
            alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) ≤
          ∑ k : Fin sys.numUsers,
            ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
              alloc.offloadBits k i) := by
  rw [ConstraintC3]

/-- Constraint $C4$ (Equation (6e), `ICC4.tex:105`): all offloaded computation bits of all users
are processed by the UAV by slot $N$. -/
def ConstraintC4 (alloc : sys.Allocation) : Prop :=
  (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
      alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) =
    ∑ k : Fin sys.numUsers,
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
        alloc.offloadBits k i

theorem constraintC4_def (alloc : sys.Allocation) :
    sys.ConstraintC4 alloc =
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
          alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) =
        ∑ k : Fin sys.numUsers,
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
            alloc.offloadBits k i) := by
  rw [ConstraintC4]

/-- Constraint $C5$ (Equation (6f), `ICC4.tex:106`): users do not offload in slot $N$ and the UAV
does not compute in slot $1$. -/
def ConstraintC5 (alloc : sys.Allocation) : Prop :=
  (∀ k : Fin sys.numUsers,
    alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ = 0) ∧
    alloc.uavFreq ⟨0, sys.numSlots_pos⟩ = 0

theorem constraintC5_def (alloc : sys.Allocation) :
    sys.ConstraintC5 alloc =
      ((∀ k : Fin sys.numUsers,
          alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ = 0) ∧
        alloc.uavFreq ⟨0, sys.numSlots_pos⟩ = 0) := by
  rw [ConstraintC5]

/-- Constraint $C6$ (Equation (6g), `ICC4.tex:107`): maximum UAV flying speed per time slot. -/
def ConstraintC6 (q_u : sys.Trajectory) : Prop :=
  ∀ n : Fin sys.numSlots,
    ‖q_u n.succ - q_u n.castSucc‖ ≤ sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration

theorem constraintC6_def (q_u : sys.Trajectory) :
    sys.ConstraintC6 q_u =
      (∀ n : Fin sys.numSlots,
        ‖q_u n.succ - q_u n.castSucc‖ ≤
          sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) := by
  rw [ConstraintC6]

/-- Constraint $C7$ (Equation (6h), `ICC4.tex:108`): prescribed initial and final UAV locations. -/
def ConstraintC7 (q_u : sys.Trajectory) : Prop :=
  q_u 0 = sys.initPos ∧ q_u (Fin.last sys.numSlots) = sys.finalPos

theorem constraintC7_def (q_u : sys.Trajectory) :
    sys.ConstraintC7 q_u = (q_u 0 = sys.initPos ∧ q_u (Fin.last sys.numSlots) = sys.finalPos) := by
  rw [ConstraintC7]

/-- Constraint $C8$ (Equation (6i), `ICC4.tex:109`): nonnegativity of UAV and user CPU
frequencies. -/
def ConstraintC8 (alloc : sys.Allocation) : Prop :=
  (∀ n : Fin sys.numSlots, 0 ≤ alloc.uavFreq n) ∧
    (∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots), 0 ≤ alloc.userFreq k n)

theorem constraintC8_def (alloc : sys.Allocation) :
    sys.ConstraintC8 alloc =
      ((∀ n : Fin sys.numSlots, 0 ≤ alloc.uavFreq n) ∧
        (∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots), 0 ≤ alloc.userFreq k n)) := by
  rw [ConstraintC8]

/-- Lower bound $T P_u \le \text{totalUavEnergy}(q_u, \text{alloc})$ under $C8$. -/
theorem totalUavEnergy_ge_horizon_mul_uavPower {q_u : sys.Trajectory} {alloc : sys.Allocation}
    (hc8 : sys.ConstraintC8 alloc) :
    sys.horizon * sys.uavPower ≤ sys.totalUavEnergy q_u alloc := by
  rw [totalUavEnergy_def]
  rw [constraintC8_def] at hc8
  have h1 : 0 ≤ ∑ n : Fin sys.numSlots, sys.propulsionEnergy (q_u n.succ) (q_u n.castSucc) :=
    Finset.sum_nonneg fun n _ => sys.propulsionEnergy_nonneg _ _
  have h2 : 0 ≤ ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
      sys.uavOffloadEnergy (alloc.uavFreq n) :=
    Finset.sum_nonneg fun n _ => sys.uavOffloadEnergy_nonneg (hc8.1 n)
  linarith

/-- Joint feasibility predicate for Problem $\mathrm{P}_1$ (Equations (6b)–(6i),
`ICC4.tex:102-109`). -/
def IsFeasibleP1 (q_u : sys.Trajectory) (alloc : sys.Allocation) : Prop :=
  sys.ConstraintC1 alloc ∧
    sys.ConstraintC2 q_u alloc ∧
    sys.ConstraintC3 alloc ∧
    sys.ConstraintC4 alloc ∧
    sys.ConstraintC5 alloc ∧
    sys.ConstraintC6 q_u ∧
    sys.ConstraintC7 q_u ∧
    sys.ConstraintC8 alloc

theorem isFeasibleP1_def (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.IsFeasibleP1 q_u alloc =
      (sys.ConstraintC1 alloc ∧ sys.ConstraintC2 q_u alloc ∧ sys.ConstraintC3 alloc ∧
        sys.ConstraintC4 alloc ∧ sys.ConstraintC5 alloc ∧ sys.ConstraintC6 q_u ∧
        sys.ConstraintC7 q_u ∧ sys.ConstraintC8 alloc) := by
  rw [IsFeasibleP1]

/-- Benchmark Scheme 1 (`ICC4.tex:239`): straight-line constant-speed trajectory
$\mathbf{q}_u^{(1)}[n] = \mathbf{q}_0 + \frac{n}{N}(\mathbf{q}_F - \mathbf{q}_0)$ from
$\mathbf{q}_0$ to $\mathbf{q}_F$. -/
noncomputable def straightLineTrajectory : sys.Trajectory :=
  fun n => sys.initPos + ((n.val : ℝ) / (sys.numSlots : ℝ)) • (sys.finalPos - sys.initPos)

theorem straightLineTrajectory_def (n : Fin (sys.numSlots + 1)) :
    sys.straightLineTrajectory n =
      sys.initPos + ((n.val : ℝ) / (sys.numSlots : ℝ)) • (sys.finalPos - sys.initPos) := by
  rw [straightLineTrajectory]

/-- Benchmark Scheme 1 satisfies the boundary condition $C7$. -/
theorem straightLineTrajectory_constraintC7 :
    sys.ConstraintC7 sys.straightLineTrajectory := by
  rw [constraintC7_def]
  refine ⟨?_, ?_⟩
  · simp [straightLineTrajectory_def]
  · rw [straightLineTrajectory_def, Fin.val_last]
    have hN : (sys.numSlots : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt sys.numSlots_pos)
    simp [div_self hN]

/-- Benchmark Scheme 1 satisfies the maximum-speed constraint $C6$ whenever
$\|\mathbf{q}_F - \mathbf{q}_0\| \le V_{\max} T$. -/
theorem straightLineTrajectory_constraintC6
    (hdist : ‖sys.finalPos - sys.initPos‖ ≤ sys.maxSpeed * sys.horizon) :
    sys.ConstraintC6 sys.straightLineTrajectory := by
  rw [constraintC6_def]
  intro n
  rw [straightLineTrajectory_def, straightLineTrajectory_def]
  have hN : (0 : ℝ) < sys.numSlots := Nat.cast_pos.mpr sys.numSlots_pos
  have hdiff :
      (sys.initPos + (((n.succ).val : ℝ) / (sys.numSlots : ℝ)) • (sys.finalPos - sys.initPos)) -
        (sys.initPos + (((n.castSucc).val : ℝ) / (sys.numSlots : ℝ)) •
          (sys.finalPos - sys.initPos)) =
        ((1 : ℝ) / (sys.numSlots : ℝ)) • (sys.finalPos - sys.initPos) := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hstep : (1 : ℝ) / (sys.numSlots : ℝ) * ‖sys.finalPos - sys.initPos‖ ≤
      (1 : ℝ) / (sys.numSlots : ℝ) * (sys.maxSpeed * sys.horizon) :=
    mul_le_mul_of_nonneg_left hdist (by positivity)
  have hrhs : sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration =
      (1 : ℝ) / (sys.numSlots : ℝ) * (sys.maxSpeed * sys.horizon) := by
    rw [mul_assoc sys.maxSpeed, sys.numUsers_mul_tdmaSlotDuration]
    ring
  rw [hrhs]
  exact hstep

/-- Benchmark Scheme 2 (`ICC4.tex:239`): semicircular trajectory with diameter
$\|\mathbf{q}_F - \mathbf{q}_0\|$ connecting $\mathbf{q}_0$ to $\mathbf{q}_F$, parameterized
by angle $\phi_n = \pi (1 - n / N)$ around the midpoint $\frac{1}{2}(\mathbf{q}_0 + \mathbf{q}_F)$
along the unit chord direction $\mathbf{e}_1$ and its perpendicular $\mathbf{e}_2$. -/
noncomputable def semicircularTrajectory (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) : sys.Trajectory :=
  fun n =>
    ((1 / 2 : ℝ) • (sys.initPos + sys.finalPos)) +
      (‖sys.finalPos - sys.initPos‖ / 2) •
        (Real.cos (Real.pi * (1 - (n.val : ℝ) / (sys.numSlots : ℝ))) • e₁ +
          Real.sin (Real.pi * (1 - (n.val : ℝ) / (sys.numSlots : ℝ))) • e₂)

theorem semicircularTrajectory_def (e₁ e₂ : EuclideanSpace ℝ (Fin 2))
    (n : Fin (sys.numSlots + 1)) :
    sys.semicircularTrajectory e₁ e₂ n =
      ((1 / 2 : ℝ) • (sys.initPos + sys.finalPos)) +
        (‖sys.finalPos - sys.initPos‖ / 2) •
          (Real.cos (Real.pi * (1 - (n.val : ℝ) / (sys.numSlots : ℝ))) • e₁ +
            Real.sin (Real.pi * (1 - (n.val : ℝ) / (sys.numSlots : ℝ))) • e₂) := by
  rw [semicircularTrajectory]

/-- Benchmark Scheme 2 satisfies the boundary condition $C7$ whenever
$\|\mathbf{q}_F - \mathbf{q}_0\| \cdot \mathbf{e}_1 = \mathbf{q}_F - \mathbf{q}_0$. -/
theorem semicircularTrajectory_constraintC7 {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (he₁ : ‖sys.finalPos - sys.initPos‖ • e₁ = sys.finalPos - sys.initPos) :
    sys.ConstraintC7 (sys.semicircularTrajectory e₁ e₂) := by
  rw [constraintC7_def]
  have hN : (sys.numSlots : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt sys.numSlots_pos)
  refine ⟨?_, ?_⟩
  · rw [semicircularTrajectory_def]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_div, sub_zero, mul_one,
      Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul, smul_neg]
    have hsm : (‖sys.finalPos - sys.initPos‖ / 2) • e₁ =
        (1 / 2 : ℝ) • (sys.finalPos - sys.initPos) := by
      rw [div_eq_mul_inv, mul_comm, mul_smul, he₁, one_div]
    rw [hsm]
    ext i
    simp
    ring
  · rw [semicircularTrajectory_def, Fin.val_last, div_self hN]
    simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    have hsm : (‖sys.finalPos - sys.initPos‖ / 2) • e₁ =
        (1 / 2 : ℝ) • (sys.finalPos - sys.initPos) := by
      rw [div_eq_mul_inv, mul_comm, mul_smul, he₁, one_div]
    rw [hsm]
    ext i
    simp
    ring

/-- Benchmark Scheme 2 satisfies the speed bound $C6$ whenever $\mathbf{e}_1, \mathbf{e}_2$ are
orthonormal and $\pi \|\mathbf{q}_F - \mathbf{q}_0\| \le 2 V_{\max} T$. -/
theorem semicircularTrajectory_constraintC6 {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = (0 : ℝ))
    (harc : Real.pi * ‖sys.finalPos - sys.initPos‖ ≤ 2 * sys.maxSpeed * sys.horizon) :
    sys.ConstraintC6 (sys.semicircularTrajectory e₁ e₂) := by
  rw [constraintC6_def]
  intro n
  rw [semicircularTrajectory_def, semicircularTrajectory_def]
  set φ₁ := Real.pi * (1 - ((n.succ).val : ℝ) / (sys.numSlots : ℝ))
  set φ₀ := Real.pi * (1 - ((n.castSucc).val : ℝ) / (sys.numSlots : ℝ))
  have hdiff :
      (((1 / 2 : ℝ) • (sys.initPos + sys.finalPos)) +
          (‖sys.finalPos - sys.initPos‖ / 2) • (Real.cos φ₁ • e₁ + Real.sin φ₁ • e₂)) -
        (((1 / 2 : ℝ) • (sys.initPos + sys.finalPos)) +
          (‖sys.finalPos - sys.initPos‖ / 2) • (Real.cos φ₀ • e₁ + Real.sin φ₀ • e₂)) =
        (‖sys.finalPos - sys.initPos‖ / 2) •
          ((Real.cos φ₁ - Real.cos φ₀) • e₁ + (Real.sin φ₁ - Real.sin φ₀) • e₂) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]
    congr 1
    ext i
    simp
    ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hvec_sq : ‖(Real.cos φ₁ - Real.cos φ₀) • e₁ + (Real.sin φ₁ - Real.sin φ₀) • e₂‖ ^ 2 =
      (Real.cos φ₁ - Real.cos φ₀) ^ 2 + (Real.sin φ₁ - Real.sin φ₀) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h1, h2,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, h12]
    ring
  have htrig : (Real.cos φ₁ - Real.cos φ₀) ^ 2 + (Real.sin φ₁ - Real.sin φ₀) ^ 2 =
      4 * Real.sin ((φ₁ - φ₀) / 2) ^ 2 := by
    have hc := Real.cos_sub_cos φ₁ φ₀
    have hs := Real.sin_sub_sin φ₁ φ₀
    have hid : Real.sin ((φ₁ + φ₀) / 2) ^ 2 + Real.cos ((φ₁ + φ₀) / 2) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    calc
      (Real.cos φ₁ - Real.cos φ₀) ^ 2 + (Real.sin φ₁ - Real.sin φ₀) ^ 2
        = (-2 * Real.sin ((φ₁ + φ₀) / 2) * Real.sin ((φ₁ - φ₀) / 2)) ^ 2 +
            (2 * Real.sin ((φ₁ - φ₀) / 2) * Real.cos ((φ₁ + φ₀) / 2)) ^ 2 := by
          rw [hc, hs]
      _ = 4 * Real.sin ((φ₁ - φ₀) / 2) ^ 2 *
            (Real.sin ((φ₁ + φ₀) / 2) ^ 2 + Real.cos ((φ₁ + φ₀) / 2) ^ 2) := by ring
      _ = 4 * Real.sin ((φ₁ - φ₀) / 2) ^ 2 := by rw [hid, mul_one]
  have hnorm_eq : ‖(Real.cos φ₁ - Real.cos φ₀) • e₁ + (Real.sin φ₁ - Real.sin φ₀) • e₂‖ =
      2 * |Real.sin ((φ₁ - φ₀) / 2)| := by
    rw [← Real.sqrt_sq (norm_nonneg _), hvec_sq, htrig]
    have : (4 : ℝ) * Real.sin ((φ₁ - φ₀) / 2) ^ 2 = (2 * Real.sin ((φ₁ - φ₀) / 2)) ^ 2 := by ring
    rw [this, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
  have hangle : (φ₁ - φ₀) / 2 = -(Real.pi / (2 * (sys.numSlots : ℝ))) := by
    dsimp only [φ₁, φ₀]
    have hN : (sys.numSlots : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt sys.numSlots_pos)
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    field_simp [hN]
    ring
  rw [hnorm_eq, hangle, Real.sin_neg, abs_neg]
  have hsin_le : |Real.sin (Real.pi / (2 * (sys.numSlots : ℝ)))| ≤
      Real.pi / (2 * (sys.numSlots : ℝ)) := by
    have hpos : 0 ≤ Real.pi / (2 * (sys.numSlots : ℝ)) := by positivity
    simpa [abs_of_nonneg hpos] using
      (Real.abs_sin_le_abs (x := Real.pi / (2 * (sys.numSlots : ℝ))))
  have hrhs : sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration =
      sys.maxSpeed * sys.horizon / (sys.numSlots : ℝ) := by
    rw [mul_assoc sys.maxSpeed, sys.numUsers_mul_tdmaSlotDuration]
    ring
  rw [hrhs]
  have h1 : ‖sys.finalPos - sys.initPos‖ / 2 *
      (2 * |Real.sin (Real.pi / (2 * (sys.numSlots : ℝ)))|) ≤
      ‖sys.finalPos - sys.initPos‖ / 2 * (2 * (Real.pi / (2 * (sys.numSlots : ℝ)))) := by
    gcongr
  have h2 : ‖sys.finalPos - sys.initPos‖ / 2 * (2 * (Real.pi / (2 * (sys.numSlots : ℝ)))) =
      (Real.pi * ‖sys.finalPos - sys.initPos‖) / (2 * (sys.numSlots : ℝ)) := by
    have hN : (sys.numSlots : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt sys.numSlots_pos)
    field_simp [hN]
  have h3 : (Real.pi * ‖sys.finalPos - sys.initPos‖) / (2 * (sys.numSlots : ℝ)) ≤
      (2 * sys.maxSpeed * sys.horizon) / (2 * (sys.numSlots : ℝ)) := by
    gcongr
  have h4 : (2 * sys.maxSpeed * sys.horizon) / (2 * (sys.numSlots : ℝ)) =
      sys.maxSpeed * sys.horizon / (sys.numSlots : ℝ) := by ring
  linarith

end SystemParams

/-- Helper constructor for a 2D Euclidean point $[x, y] \in \mathbb{R}^2$. -/
noncomputable def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ![x, y]

theorem point2D_def (x y : ℝ) :
    point2D x y = (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ![x, y] := by
  rw [point2D]

@[simp]
theorem point2D_apply (x y : ℝ) (i : Fin 2) :
    point2D x y i = ![x, y] i := by
  rw [point2D_def]
  rfl

theorem point2D_norm_sq_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖point2D x₁ y₁ - point2D x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  have heq : point2D x₁ y₁ - point2D x₂ y₂ =
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ![x₁ - x₂, y₁ - y₂] := by
    ext i
    fin_cases i <;> simp
  rw [heq, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Non-degenerate intended-domain instantiation of `SystemParams` using the $K = 4$ user
geometry $\mathbf{q}_1 = [0,0], \mathbf{q}_2 = [0,10], \mathbf{q}_3 = [10,10],
\mathbf{q}_4 = [10,0]$ and benchmark parameters from Section IV (`ICC4.tex:239-265`). -/
noncomputable def benchmarkSystemParams : SystemParams where
  numUsers := 4
  numSlots := 50
  altitude := 10
  horizon := 2
  refGain := (10 : ℝ) ^ (-5 : ℤ)
  harvestEff := 4 / 5
  uavPower := (10 : ℝ) ^ (7 : ℤ)
  bandwidth := 4 * (10 : ℝ) ^ (7 : ℤ)
  noisePower := (10 : ℝ) ^ (-9 : ℤ)
  capacityGap := 1
  capacitance := (10 : ℝ) ^ (-28 : ℤ)
  uavMass := 965 / 100
  cyclesPerBit := 1000
  maxSpeed := 10
  userPos := ![point2D 0 0, point2D 0 10, point2D 10 10, point2D 10 0]
  initPos := point2D 0 0
  finalPos := point2D 10 0
  reqBits := ![2 * (10 : ℝ) ^ (6 : ℤ), 4 * (10 : ℝ) ^ (6 : ℤ),
    6 * (10 : ℝ) ^ (6 : ℤ), 3 * (10 : ℝ) ^ (6 : ℤ)]
  numUsers_pos := by decide
  two_le_numSlots := by decide
  altitude_pos := by norm_num
  horizon_pos := by norm_num
  refGain_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le_one := by norm_num
  uavPower_pos := by norm_num
  bandwidth_pos := by norm_num
  noisePower_pos := by norm_num
  capacityGap_pos := by norm_num
  capacitance_pos := by norm_num
  uavMass_pos := by norm_num
  cyclesPerBit_pos := by norm_num
  maxSpeed_pos := by norm_num
  reqBits_nonneg := by
    intro k
    fin_cases k <;> norm_num

/-- Concrete uniform-offloading resource allocation for `benchmarkSystemParams` in which each
user offloads $R_k / 49$ bits per slot during slots $1, \dots, 49$ (`0 .. 48`), $0$ bits in slot
$50$ (`49`), and the UAV processes all offloaded bits uniformly at slots $2, \dots, 50$
(`1 .. 49`). -/
noncomputable def benchmarkAllocation : benchmarkSystemParams.Allocation where
  uavFreq := fun n =>
    if n.val = 0 then 0
    else benchmarkSystemParams.cyclesPerBit *
        (∑ k : Fin benchmarkSystemParams.numUsers, benchmarkSystemParams.reqBits k / 49) /
      ((benchmarkSystemParams.numUsers : ℝ) * benchmarkSystemParams.tdmaSlotDuration)
  offloadBits := fun k n => if n.val < 49 then benchmarkSystemParams.reqBits k / 49 else 0
  userFreq := fun _ _ => 0

private lemma benchmark_straightLine_channelGain_ge (k : Fin benchmarkSystemParams.numUsers)
    (n : Fin benchmarkSystemParams.numSlots) :
    (10 : ℝ) ^ (-5 : ℤ) / 300 ≤
      benchmarkSystemParams.channelGain k
        (benchmarkSystemParams.straightLineTrajectory n.castSucc) := by
  rw [SystemParams.channelGain_def, SystemParams.straightLineTrajectory_def]
  have hpos : benchmarkSystemParams.initPos +
      (((n.castSucc).val : ℝ) / (benchmarkSystemParams.numSlots : ℝ)) •
        (benchmarkSystemParams.finalPos - benchmarkSystemParams.initPos) =
      point2D (((n.val : ℝ) / 50) * 10) 0 := by
    rw [Fin.val_castSucc]
    ext i
    fin_cases i <;> simp [benchmarkSystemParams, point2D]
  rw [hpos]
  have hn0 : (0 : ℝ) ≤ n.val := Nat.cast_nonneg _
  have hn50 : (n.val : ℝ) ≤ 50 := by exact_mod_cast le_of_lt n.isLt
  have ht0 : 0 ≤ (n.val : ℝ) / 50 := by positivity
  have ht1 : (n.val : ℝ) / 50 ≤ 1 := by linarith
  have hbound : benchmarkSystemParams.altitude ^ 2 +
      ‖point2D (((n.val : ℝ) / 50) * 10) 0 - benchmarkSystemParams.userPos k‖ ^ 2 ≤ 300 := by
    fin_cases k <;>
      simp [benchmarkSystemParams, point2D_norm_sq_sub] <;>
      nlinarith
  have hden_pos : 0 < benchmarkSystemParams.altitude ^ 2 +
      ‖point2D (((n.val : ℝ) / 50) * 10) 0 - benchmarkSystemParams.userPos k‖ ^ 2 :=
    benchmarkSystemParams.altitude_sq_add_dist_sq_pos k _
  have href : benchmarkSystemParams.refGain = (10 : ℝ) ^ (-5 : ℤ) := rfl
  rw [href]
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hbound

/-- Non-vacuity witness: `benchmarkAllocation` together with `straightLineTrajectory` is
jointly feasible for Problem $\mathrm{P}_1$ on `benchmarkSystemParams`. -/
theorem benchmarkSystemParams_isFeasibleP1 :
    benchmarkSystemParams.IsFeasibleP1
      benchmarkSystemParams.straightLineTrajectory benchmarkAllocation := by
  rw [SystemParams.isFeasibleP1_def]
  have hlam : benchmarkSystemParams.tdmaSlotDuration = (1 : ℝ) / 100 := by
    rw [SystemParams.tdmaSlotDuration_def]
    norm_num [benchmarkSystemParams]
  have hklam : (benchmarkSystemParams.numUsers : ℝ) *
      benchmarkSystemParams.tdmaSlotDuration = (1 : ℝ) / 25 := by
    rw [hlam]
    norm_num [benchmarkSystemParams]
  have hC1 : benchmarkSystemParams.ConstraintC1 benchmarkAllocation := by
    rw [SystemParams.constraintC1_def]
    intro k
    have hzero : (∑ n : Fin benchmarkSystemParams.numSlots,
        benchmarkSystemParams.tdmaSlotDuration * (benchmarkSystemParams.numUsers : ℝ) *
          benchmarkAllocation.userFreq k n / benchmarkSystemParams.cyclesPerBit) = 0 := by
      simp [benchmarkAllocation]
    rw [hzero, zero_add]
    have hfilt : (univ.filter (fun n : Fin benchmarkSystemParams.numSlots =>
        n.val < benchmarkSystemParams.numSlots - 1)).card = 49 := by
      decide
    have hsum : (∑ n ∈ univ.filter (fun n : Fin benchmarkSystemParams.numSlots =>
        n.val < benchmarkSystemParams.numSlots - 1), benchmarkAllocation.offloadBits k n) =
        ∑ _n ∈ univ.filter (fun n : Fin benchmarkSystemParams.numSlots =>
          n.val < benchmarkSystemParams.numSlots - 1),
          benchmarkSystemParams.reqBits k / 49 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hlt : n.val < 49 := by
        simpa [benchmarkSystemParams] using (Finset.mem_filter.mp hn).2
      simp [benchmarkAllocation, hlt]
    rw [hsum, Finset.sum_const, hfilt, nsmul_eq_mul]
    ring
  have hC2 : benchmarkSystemParams.ConstraintC2
      benchmarkSystemParams.straightLineTrajectory benchmarkAllocation := by
    rw [SystemParams.constraintC2_def]
    intro k n
    have hloc : (∑ i ∈ univ.filter (fun i : Fin benchmarkSystemParams.numSlots => i.val ≤ n.val),
        benchmarkSystemParams.userLocalEnergy (benchmarkAllocation.userFreq k i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [benchmarkAllocation]
    rw [hloc, zero_add, SystemParams.harvestedEnergy_def]
    refine Finset.sum_le_sum fun i _ => ?_
    have hslot : (1 : ℝ) / 100 ≤ benchmarkSystemParams.slotHarvestedEnergy k
        (benchmarkSystemParams.straightLineTrajectory i.castSucc) := by
      rw [SystemParams.slotHarvestedEnergy_def]
      have hch := benchmark_straightLine_channelGain_ge k i
      have hN : (benchmarkSystemParams.numSlots : ℝ) = 50 := by norm_num [benchmarkSystemParams]
      have hT : benchmarkSystemParams.horizon = 2 := rfl
      have heff : benchmarkSystemParams.harvestEff = 4 / 5 := rfl
      have hP : benchmarkSystemParams.uavPower = (10 : ℝ) ^ (7 : ℤ) := rfl
      rw [hN, hT, heff, hP]
      have hmul : (2 : ℝ) * (4 / 5) * ((10 : ℝ) ^ (-5 : ℤ) / 300) * (10 : ℝ) ^ (7 : ℤ) / 50 ≤
          (2 : ℝ) * (4 / 5) *
            benchmarkSystemParams.channelGain k
              (benchmarkSystemParams.straightLineTrajectory i.castSucc) *
            (10 : ℝ) ^ (7 : ℤ) / 50 := by
        gcongr
      norm_num at hmul ⊢
      linarith
    have htx : benchmarkSystemParams.tdmaSlotDuration * benchmarkSystemParams.transmitPower k
        (benchmarkSystemParams.straightLineTrajectory i.castSucc)
        (benchmarkAllocation.offloadBits k i) ≤ (1 : ℝ) / 100 := by
      rw [SystemParams.transmitPower_def]
      have hch := benchmark_straightLine_channelGain_ge k i
      have hch_pos : 0 < benchmarkSystemParams.channelGain k
          (benchmarkSystemParams.straightLineTrajectory i.castSucc) :=
        benchmarkSystemParams.channelGain_pos k _
      have hreq_le : benchmarkSystemParams.reqBits k ≤ 6 * (10 : ℝ) ^ (6 : ℤ) := by
        fin_cases k <;> simp [benchmarkSystemParams] <;> norm_num
      have hbits_le : benchmarkAllocation.offloadBits k i ≤
          benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration := by
        have hbw : benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration =
            4 * (10 : ℝ) ^ (5 : ℤ) := by
          rw [hlam]
          norm_num [benchmarkSystemParams]
        rw [hbw]
        by_cases hi : i.val < 49
        · simp only [benchmarkAllocation, hi, ↓reduceIte]
          linarith
        · simp only [benchmarkAllocation, hi, ↓reduceIte]
          norm_num
      have hexp_le : benchmarkAllocation.offloadBits k i /
          (benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration) ≤ 1 := by
        have hden : 0 < benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration :=
          mul_pos benchmarkSystemParams.bandwidth_pos benchmarkSystemParams.tdmaSlotDuration_pos
        exact (div_le_one hden).mpr hbits_le
      have hpow_le : (2 : ℝ) ^ (benchmarkAllocation.offloadBits k i /
          (benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration)) - 1 ≤ 1 := by
        have h1 : (2 : ℝ) ^ (benchmarkAllocation.offloadBits k i /
            (benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration)) ≤
            (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        linarith [show (2 : ℝ) ^ (1 : ℝ) = 2 by norm_num]
      have hnum_le : benchmarkSystemParams.capacityGap * benchmarkSystemParams.noisePower *
          ((2 : ℝ) ^ (benchmarkAllocation.offloadBits k i /
            (benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration)) - 1) ≤
          (10 : ℝ) ^ (-9 : ℤ) := by
        have hcap : benchmarkSystemParams.capacityGap = 1 := rfl
        have hnoise : benchmarkSystemParams.noisePower = (10 : ℝ) ^ (-9 : ℤ) := rfl
        rw [hcap, hnoise, one_mul]
        nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-9 : ℤ) by norm_num]
      have hdiv_le : benchmarkSystemParams.capacityGap * benchmarkSystemParams.noisePower *
          ((2 : ℝ) ^ (benchmarkAllocation.offloadBits k i /
            (benchmarkSystemParams.bandwidth * benchmarkSystemParams.tdmaSlotDuration)) - 1) /
          benchmarkSystemParams.channelGain k
            (benchmarkSystemParams.straightLineTrajectory i.castSucc) ≤
          (10 : ℝ) ^ (-9 : ℤ) / ((10 : ℝ) ^ (-5 : ℤ) / 300) := by
        calc
          _ ≤ (10 : ℝ) ^ (-9 : ℤ) / benchmarkSystemParams.channelGain k
                (benchmarkSystemParams.straightLineTrajectory i.castSucc) :=
            div_le_div_of_nonneg_right hnum_le hch_pos.le
          _ ≤ (10 : ℝ) ^ (-9 : ℤ) / ((10 : ℝ) ^ (-5 : ℤ) / 300) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hch
      have hmul_le :=
        mul_le_mul_of_nonneg_left hdiv_le benchmarkSystemParams.tdmaSlotDuration_pos.le
      rw [hlam] at hmul_le
      norm_num at hmul_le
      rw [hlam]
      linarith
    exact htx.trans hslot
  have hC3 : benchmarkSystemParams.ConstraintC3 benchmarkAllocation := by
    rw [SystemParams.constraintC3_def]
    intro n hn
    set S := ∑ k : Fin benchmarkSystemParams.numUsers, benchmarkSystemParams.reqBits k / 49
    have hlhs : (∑ j ∈ univ.filter (fun j : Fin benchmarkSystemParams.numSlots =>
          0 < j.val ∧ j.val ≤ n.val),
        benchmarkAllocation.uavFreq j * (benchmarkSystemParams.numUsers : ℝ) *
          benchmarkSystemParams.tdmaSlotDuration / benchmarkSystemParams.cyclesPerBit) =
        ∑ _j ∈ univ.filter (fun j : Fin benchmarkSystemParams.numSlots =>
          0 < j.val ∧ j.val ≤ n.val), S := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hj).2.1
      have hM : benchmarkSystemParams.cyclesPerBit ≠ 0 := benchmarkSystemParams.cyclesPerBit_pos.ne'
      have hkl :
          (benchmarkSystemParams.numUsers : ℝ) * benchmarkSystemParams.tdmaSlotDuration ≠ 0 :=
        benchmarkSystemParams.numUsers_mul_tdmaSlotDuration_pos.ne'
      simp only [benchmarkAllocation, hj0, ↓reduceIte, S]
      rw [mul_assoc _ (benchmarkSystemParams.numUsers : ℝ), div_mul_cancel₀ _ hkl,
        mul_comm benchmarkSystemParams.cyclesPerBit, mul_div_cancel_right₀ _ hM]
    have hrhs : (∑ k : Fin benchmarkSystemParams.numUsers,
        ∑ i ∈ univ.filter (fun i : Fin benchmarkSystemParams.numSlots => i.val < n.val),
          benchmarkAllocation.offloadBits k i) =
        ∑ _i ∈ univ.filter (fun i : Fin benchmarkSystemParams.numSlots => i.val < n.val), S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hn49 : n.val < 49 := by simpa [benchmarkSystemParams] using hn
      have hi49 : i.val < 49 := Nat.lt_trans (Finset.mem_filter.mp hi).2 hn49
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [benchmarkAllocation, hi49]
    have hcard : (univ.filter (fun j : Fin benchmarkSystemParams.numSlots =>
        0 < j.val ∧ j.val ≤ n.val)).card =
        (univ.filter (fun i : Fin benchmarkSystemParams.numSlots => i.val < n.val)).card := by
      refine Finset.card_bij (fun j _ => ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
        ?_ ?_ ?_
      · intro j hj
        have hmem := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro a ha b hb hab
        have ha0 := (Finset.mem_filter.mp ha).2.1
        have hb0 := (Finset.mem_filter.mp hb).2.1
        ext
        have hval : a.val - 1 = b.val - 1 := congrArg Fin.val hab
        omega
      · intro i hi
        have hilt : i.val < n.val := (Finset.mem_filter.mp hi).2
        have hltN : i.val + 1 < benchmarkSystemParams.numSlots := by
          have := n.isLt
          omega
        refine ⟨⟨i.val + 1, hltN⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · ext; simp
    rw [hlhs, hrhs, Finset.sum_const, Finset.sum_const, hcard]
  have hC4 : benchmarkSystemParams.ConstraintC4 benchmarkAllocation := by
    rw [SystemParams.constraintC4_def]
    set S := ∑ k : Fin benchmarkSystemParams.numUsers, benchmarkSystemParams.reqBits k / 49
    have hlhs : (∑ j ∈ univ.filter (fun j : Fin benchmarkSystemParams.numSlots => 0 < j.val),
        benchmarkAllocation.uavFreq j * (benchmarkSystemParams.numUsers : ℝ) *
          benchmarkSystemParams.tdmaSlotDuration / benchmarkSystemParams.cyclesPerBit) =
        ∑ _j ∈ univ.filter (fun j : Fin benchmarkSystemParams.numSlots => 0 < j.val), S := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j.val ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hj).2
      have hM : benchmarkSystemParams.cyclesPerBit ≠ 0 := benchmarkSystemParams.cyclesPerBit_pos.ne'
      have hkl :
          (benchmarkSystemParams.numUsers : ℝ) * benchmarkSystemParams.tdmaSlotDuration ≠ 0 :=
        benchmarkSystemParams.numUsers_mul_tdmaSlotDuration_pos.ne'
      simp only [benchmarkAllocation, hj0, ↓reduceIte, S]
      rw [mul_assoc _ (benchmarkSystemParams.numUsers : ℝ), div_mul_cancel₀ _ hkl,
        mul_comm benchmarkSystemParams.cyclesPerBit, mul_div_cancel_right₀ _ hM]
    have hrhs : (∑ k : Fin benchmarkSystemParams.numUsers,
        ∑ i ∈ univ.filter (fun i : Fin benchmarkSystemParams.numSlots =>
          i.val < benchmarkSystemParams.numSlots - 1),
          benchmarkAllocation.offloadBits k i) =
        ∑ _i ∈ univ.filter (fun i : Fin benchmarkSystemParams.numSlots =>
          i.val < benchmarkSystemParams.numSlots - 1), S := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi49 : i.val < 49 := by
        simpa [benchmarkSystemParams] using (Finset.mem_filter.mp hi).2
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [benchmarkAllocation, hi49]
    have hcard : (univ.filter (fun j : Fin benchmarkSystemParams.numSlots => 0 < j.val)).card =
        (univ.filter (fun i : Fin benchmarkSystemParams.numSlots =>
          i.val < benchmarkSystemParams.numSlots - 1)).card := by
      decide
    rw [hlhs, hrhs, Finset.sum_const, Finset.sum_const, hcard]
  have hC5 : benchmarkSystemParams.ConstraintC5 benchmarkAllocation := by
    rw [SystemParams.constraintC5_def]
    refine ⟨fun k => ?_, ?_⟩
    · simp [benchmarkAllocation, benchmarkSystemParams]
    · simp [benchmarkAllocation]
  have hC6 : benchmarkSystemParams.ConstraintC6 benchmarkSystemParams.straightLineTrajectory := by
    apply SystemParams.straightLineTrajectory_constraintC6
    dsimp only [benchmarkSystemParams]
    rw [← Real.sqrt_sq (norm_nonneg _), point2D_norm_sq_sub]
    norm_num
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hC7 : benchmarkSystemParams.ConstraintC7 benchmarkSystemParams.straightLineTrajectory :=
    benchmarkSystemParams.straightLineTrajectory_constraintC7
  have hC8 : benchmarkSystemParams.ConstraintC8 benchmarkAllocation := by
    rw [SystemParams.constraintC8_def]
    refine ⟨fun n => ?_, fun _ _ => le_rfl⟩
    by_cases hn : n.val = 0
    · simp [benchmarkAllocation, hn]
    · simp only [benchmarkAllocation, hn, ↓reduceIte]
      have hsum_nn : 0 ≤ ∑ k : Fin benchmarkSystemParams.numUsers,
          benchmarkSystemParams.reqBits k / 49 :=
        Finset.sum_nonneg fun k _ =>
          div_nonneg (benchmarkSystemParams.reqBits_nonneg k) (by norm_num)
      exact div_nonneg (mul_nonneg benchmarkSystemParams.cyclesPerBit_pos.le hsum_nn)
        benchmarkSystemParams.numUsers_mul_tdmaSlotDuration_pos.le
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩

end Papers.arxiv_1802_03906

end
