module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hazim Shakhatreh, Abdallah Khreishah,
   "Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices", arXiv:1804.02144
   (v1), https://arxiv.org/abs/1804.02144. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# UAV Uplink System Model and Optimization Problem Formulation

Formalizes Section II (System Model) and Section III (Problem Formulation, Equations (1)–(5) and
(9)–(10)) of Hazim Shakhatreh and Abdallah Khreishah,
*Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices* (`arXiv:1804.02144v1`).

## Main declarations

- `Papers.arxiv_1804_02144.UAVPlacementNetwork`: parameters of an FDMA single-UAV uplink network
  with ground users indexed by a finite type `I` in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.IsWellPosed`: positivity and box-consistency
  hypotheses on network parameters.
- `Papers.arxiv_1804_02144.uavDistance3D`, `Papers.arxiv_1804_02144.uavDistanceAtZ`,
  `Papers.arxiv_1804_02144.lift2DWithZ`: Euclidean distances between ground users and a 3D UAV.
- `Papers.arxiv_1804_02144.freeSpacePathLoss`, `Papers.arxiv_1804_02144.shannonRate`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.requiredTransmitPower`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.pathLossFactor`: path loss (Eq. (1)), FDMA uplink
  rate (Eq. (2)), minimum required transmit power (Eq. (3)), and path-loss constant `K` (Eq. (5)).
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.IsFeasible3D`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.totalLifetime`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.reducedObjective`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.lifetimeAtZMin`: full 3D optimization problem
  (Eq. (4)) and reduced 2D optimization problem at `Z_u = z_min` (Eqs. (9)–(10)).
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.isFeasible3D_reduce_to_zMin`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.totalLifetime_le_lifetimeAtZMin`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.exists_feasible_durations_iff`: reduction of the 3D
  problem (4) to altitude `z_min` and optimal duration characterization.

## Source correspondence

- `bare_conf.tex` (`arXiv:1804.02144v1`): Section II (`L76-116`, Eq. (1), Fig. 1) and
  Section III (`L117-221`, Eqs. (2)–(5), (9)–(10)).
-/

@[expose] public section

namespace Papers.arxiv_1804_02144

open scoped BigOperators

/-! ### Coordinate Embeddings and Euclidean Distances -/

/-- Lift a 2D ground coordinate `(x, y) : EuclideanSpace ℝ (Fin 2)` to 3D `(x, y, z)`. -/
noncomputable def lift2DWithZ (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xy 0, xy 1, z]

/-- Definitional unfolding of `lift2DWithZ`. -/
theorem lift2DWithZ_def (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift2DWithZ xy z = WithLp.toLp 2 ![xy 0, xy 1, z] := rfl

@[simp] theorem lift2DWithZ_zero (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift2DWithZ xy z 0 = xy 0 := rfl

@[simp] theorem lift2DWithZ_one (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift2DWithZ xy z 1 = xy 1 := rfl

@[simp] theorem lift2DWithZ_two (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    lift2DWithZ xy z 2 = z := rfl

/-- Horizontal 2D projection `(X_u, Y_u)` of a 3D UAV position `(X_u, Y_u, Z_u)`. -/
noncomputable def proj3DTo2D (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 0, u 1]

/-- Definitional unfolding of `proj3DTo2D`. -/
theorem proj3DTo2D_def (u : EuclideanSpace ℝ (Fin 3)) :
    proj3DTo2D u = WithLp.toLp 2 ![u 0, u 1] := rfl

@[simp] theorem proj3DTo2D_zero (u : EuclideanSpace ℝ (Fin 3)) :
    proj3DTo2D u 0 = u 0 := rfl

@[simp] theorem proj3DTo2D_one (u : EuclideanSpace ℝ (Fin 3)) :
    proj3DTo2D u 1 = u 1 := rfl

@[simp] theorem proj3DTo2D_lift2DWithZ (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    proj3DTo2D (lift2DWithZ xy z) = xy := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem lift2DWithZ_proj3DTo2D (u : EuclideanSpace ℝ (Fin 3)) :
    lift2DWithZ (proj3DTo2D u) (u 2) = u := by
  ext i
  fin_cases i <;> rfl

/-- 3D Euclidean distance `d_i = √((X_u - x_i)^2 + (Y_u - y_i)^2 + Z_u^2)` between a UAV at `u` and
a ground user at `p = (x_i, y_i, 0)`. -/
noncomputable def uavDistance3D (u : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 + (u 2) ^ 2)

/-- Definitional unfolding of `uavDistance3D`. -/
theorem uavDistance3D_def (u : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    uavDistance3D u p = Real.sqrt ((u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 + (u 2) ^ 2) := rfl

/-- 2D-parameterized distance `√((X_u - x_i)^2 + (Y_u - y_i)^2 + z^2)` at fixed altitude `z`. -/
noncomputable def uavDistanceAtZ (z : ℝ) (xy p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + z ^ 2)

/-- Definitional unfolding of `uavDistanceAtZ`. -/
theorem uavDistanceAtZ_def (z : ℝ) (xy p : EuclideanSpace ℝ (Fin 2)) :
    uavDistanceAtZ z xy p = Real.sqrt ((xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + z ^ 2) := rfl

@[simp] theorem uavDistance3D_lift2DWithZ (xy p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    uavDistance3D (lift2DWithZ xy z) p = uavDistanceAtZ z xy p := rfl

theorem uavDistance3D_nonneg (u : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uavDistance3D u p :=
  Real.sqrt_nonneg _

theorem uavDistanceAtZ_nonneg (z : ℝ) (xy p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ uavDistanceAtZ z xy p :=
  Real.sqrt_nonneg _

theorem uavDistance3D_sq (u : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    uavDistance3D u p ^ 2 = (u 0 - p 0) ^ 2 + (u 1 - p 1) ^ 2 + (u 2) ^ 2 := by
  rw [uavDistance3D_def, Real.sq_sqrt (by positivity)]

theorem uavDistanceAtZ_sq (z : ℝ) (xy p : EuclideanSpace ℝ (Fin 2)) :
    uavDistanceAtZ z xy p ^ 2 = (xy 0 - p 0) ^ 2 + (xy 1 - p 1) ^ 2 + z ^ 2 := by
  rw [uavDistanceAtZ_def, Real.sq_sqrt (by positivity)]

theorem norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem uavDistanceAtZ_sq_eq_norm_sq (z : ℝ) (xy p : EuclideanSpace ℝ (Fin 2)) :
    uavDistanceAtZ z xy p ^ 2 = ‖xy - p‖ ^ 2 + z ^ 2 := by
  rw [uavDistanceAtZ_sq, norm_sq_fin2]
  simp [PiLp.sub_apply]

theorem uavDistance3D_eq_norm (u : EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 2)) :
    uavDistance3D u p = ‖u - lift2DWithZ p 0‖ := by
  rw [uavDistance3D_def, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_three]
  simp [lift2DWithZ, Real.norm_eq_abs, sq_abs]

theorem uavDistanceAtZ_pos_of_ne_zero {z : ℝ} (hz : z ≠ 0) (xy p : EuclideanSpace ℝ (Fin 2)) :
    0 < uavDistanceAtZ z xy p := by
  rw [uavDistanceAtZ_def]
  exact Real.sqrt_pos.mpr (by positivity)

theorem uavDistanceAtZ_mono_of_nonneg {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hz : z₁ ≤ z₂)
    (xy p : EuclideanSpace ℝ (Fin 2)) :
    uavDistanceAtZ z₁ xy p ≤ uavDistanceAtZ z₂ xy p := by
  rw [uavDistanceAtZ_def, uavDistanceAtZ_def]
  apply Real.sqrt_le_sqrt
  have hsq : z₁ ^ 2 ≤ z₂ ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hz₁, abs_of_nonneg (hz₁.trans hz)]
    exact hz)
  linarith

/-! ### Path Loss, Shannon Uplink Rate, and Network Parameters -/

/-- Free-space path loss `L_i = (4 π d_i f / c)^2` (Equation (1)). -/
noncomputable def freeSpacePathLoss (f c d : ℝ) : ℝ :=
  (4 * Real.pi * d * f / c) ^ 2

/-- Definitional unfolding of `freeSpacePathLoss`. -/
theorem freeSpacePathLoss_def (f c d : ℝ) :
    freeSpacePathLoss f c d = (4 * Real.pi * d * f / c) ^ 2 := rfl

theorem freeSpacePathLoss_nonneg (f c d : ℝ) : 0 ≤ freeSpacePathLoss f c d :=
  sq_nonneg _

theorem freeSpacePathLoss_pos {f c d : ℝ} (hf : 0 < f) (hc : 0 < c) (hd : 0 < d) :
    0 < freeSpacePathLoss f c d := by
  rw [freeSpacePathLoss_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- FDMA uplink Shannon rate `C_i = B_i * log_2(1 + (p_i / L_i) / N)` (Equation (2)). -/
noncomputable def shannonRate (B_i p_i L_i N : ℝ) : ℝ :=
  B_i * Real.logb 2 (1 + (p_i / L_i) / N)

/-- Definitional unfolding of `shannonRate`. -/
theorem shannonRate_def (B_i p_i L_i N : ℝ) :
    shannonRate B_i p_i L_i N = B_i * Real.logb 2 (1 + (p_i / L_i) / N) := rfl

/-- Derivation of Equation (3) from Equation (2): for `B_i > 0`, `L_i > 0`, `N > 0`, and
`p_i ≥ 0`, the uplink rate satisfies `C_i ≥ R` if and only if
`p_i ≥ (2 ^ (R / B_i) - 1) * N * L_i`. -/
theorem shannonRate_ge_iff {B_i p_i L_i N R : ℝ}
    (hB : 0 < B_i) (hL : 0 < L_i) (hN : 0 < N) (hp : 0 ≤ p_i) :
    R ≤ shannonRate B_i p_i L_i N ↔ ((2 : ℝ) ^ (R / B_i) - 1) * N * L_i ≤ p_i := by
  rw [shannonRate_def]
  have h1 : 0 < 1 + (p_i / L_i) / N := by positivity
  rw [← div_le_iff₀' hB, Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h1]
  constructor
  · intro h
    have h2 : ((2 : ℝ) ^ (R / B_i) - 1) * N ≤ p_i / L_i :=
      (le_div_iff₀ hN).mp (by linarith)
    exact (le_div_iff₀ hL).mp h2
  · intro h
    have h2 : ((2 : ℝ) ^ (R / B_i) - 1) * N ≤ p_i / L_i := (le_div_iff₀ hL).mpr h
    have h3 : (2 : ℝ) ^ (R / B_i) - 1 ≤ (p_i / L_i) / N := (le_div_iff₀ hN).mpr h2
    linarith

/-- Exact rate-power equality (Equation (3) from Equation (2)). -/
theorem shannonRate_eq_iff {B_i p_i L_i N R : ℝ}
    (hB : 0 < B_i) (hL : 0 < L_i) (hN : 0 < N) (hp : 0 ≤ p_i) :
    shannonRate B_i p_i L_i N = R ↔ p_i = ((2 : ℝ) ^ (R / B_i) - 1) * N * L_i := by
  rw [shannonRate_def]
  have h1 : 0 < 1 + (p_i / L_i) / N := by positivity
  have h0 : Real.logb 2 (1 + (p_i / L_i) / N) = R / B_i ↔
      B_i * Real.logb 2 (1 + (p_i / L_i) / N) = R := by
    rw [eq_div_iff hB.ne', mul_comm]
  rw [← h0, Real.logb_eq_iff_rpow_eq (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1]
  constructor
  · intro h
    have h2 : (p_i / L_i) / N = (2 : ℝ) ^ (R / B_i) - 1 := by linarith
    have h3 : p_i / L_i = ((2 : ℝ) ^ (R / B_i) - 1) * N := (div_eq_iff hN.ne').mp h2
    exact (div_eq_iff hL.ne').mp h3
  · intro h
    have h2 : p_i / L_i = ((2 : ℝ) ^ (R / B_i) - 1) * N := (div_eq_iff hL.ne').mpr h
    have h3 : (p_i / L_i) / N = (2 : ℝ) ^ (R / B_i) - 1 := (div_eq_iff hN.ne').mpr h2
    linarith

/-- Parameters of a single-UAV FDMA wireless uplink placement instance (Sections II–III). -/
@[ext]
structure UAVPlacementNetwork (I : Type*) [Fintype I] where
  /-- 2D ground coordinates `(x_i, y_i)` of each wireless device `i ∈ I`. -/
  userPos : I → EuclideanSpace ℝ (Fin 2)
  /-- Residual battery energy `E_i` (in Joules) of each wireless device `i ∈ I`. -/
  energy : I → ℝ
  /-- Maximum allowed transmit power `P_max` (in Watts) of each device. -/
  maxPower : ℝ
  /-- Target uplink data rate `R` (in bps) required by each user. -/
  dataRate : ℝ
  /-- Total UAV bandwidth `B` (in Hz), split equally into `B / |I|` per user. -/
  bandwidth : ℝ
  /-- Receiver noise power `N` (in Watts). -/
  noisePower : ℝ
  /-- Carrier frequency `f` (in Hz). -/
  frequency : ℝ
  /-- Speed of light `c` (in m/s). -/
  speedOfLight : ℝ
  /-- Minimum required uplink transmission duration `τ_th` (in seconds). -/
  minDuration : ℝ
  /-- Lower bound `x_min` on the UAV x-coordinate `X_u`. -/
  xMin : ℝ
  /-- Upper bound `x_max` on the UAV x-coordinate `X_u`. -/
  xMax : ℝ
  /-- Lower bound `y_min` on the UAV y-coordinate `Y_u`. -/
  yMin : ℝ
  /-- Upper bound `y_max` on the UAV y-coordinate `Y_u`. -/
  yMax : ℝ
  /-- Minimum allowed UAV altitude `z_min` (in meters). -/
  zMin : ℝ
  /-- Maximum allowed UAV altitude `z_max` (in meters). -/
  zMax : ℝ

namespace UAVPlacementNetwork

variable {I : Type*} [Fintype I]

/-- Physical positivity and box-consistency conditions on a `UAVPlacementNetwork`. -/
structure IsWellPosed (net : UAVPlacementNetwork I) : Prop where
  /-- At least one ground user is present (`|I| ≥ 1`). -/
  nonempty_users : Nonempty I
  /-- Each device has strictly positive residual battery energy `E_i > 0`. -/
  energy_pos : ∀ i : I, 0 < net.energy i
  /-- Maximum transmit power `P_max > 0`. -/
  maxPower_pos : 0 < net.maxPower
  /-- Target uplink rate `R > 0`. -/
  dataRate_pos : 0 < net.dataRate
  /-- Total bandwidth `B > 0`. -/
  bandwidth_pos : 0 < net.bandwidth
  /-- Noise power `N > 0`. -/
  noisePower_pos : 0 < net.noisePower
  /-- Carrier frequency `f > 0`. -/
  frequency_pos : 0 < net.frequency
  /-- Speed of light `c > 0`. -/
  speedOfLight_pos : 0 < net.speedOfLight
  /-- Threshold transmission duration `τ_th > 0`. -/
  minDuration_pos : 0 < net.minDuration
  /-- Minimum altitude `z_min > 0`. -/
  zMin_pos : 0 < net.zMin
  /-- Nonempty altitude interval `z_min ≤ z_max`. -/
  zMin_le_zMax : net.zMin ≤ net.zMax
  /-- Nonempty x-coordinate interval `x_min ≤ x_max`. -/
  xMin_le_xMax : net.xMin ≤ net.xMax
  /-- Nonempty y-coordinate interval `y_min ≤ y_max`. -/
  yMin_le_yMax : net.yMin ≤ net.yMax

/-- Minimum transmit power `p_i = (2^{R|I|/B} - 1) N L_i` required for rate `R` (Equation (3)). -/
noncomputable def requiredTransmitPower (net : UAVPlacementNetwork I) (L_i : ℝ) : ℝ :=
  ((2 : ℝ) ^ (net.dataRate * Fintype.card I / net.bandwidth) - 1) * net.noisePower * L_i

/-- Definitional unfolding of `requiredTransmitPower`. -/
theorem requiredTransmitPower_def (net : UAVPlacementNetwork I) (L_i : ℝ) :
    net.requiredTransmitPower L_i =
      ((2 : ℝ) ^ (net.dataRate * Fintype.card I / net.bandwidth) - 1) * net.noisePower * L_i := rfl

/-- Constant `K = (2^{R|I|/B} - 1) N (4π f / c)^2` factoring `p_i = K d_i^2` (Equation (5)). -/
noncomputable def pathLossFactor (net : UAVPlacementNetwork I) : ℝ :=
  ((2 : ℝ) ^ (net.dataRate * Fintype.card I / net.bandwidth) - 1) * net.noisePower *
    (4 * Real.pi * net.frequency / net.speedOfLight) ^ 2

/-- Definitional unfolding of `pathLossFactor`. -/
theorem pathLossFactor_def (net : UAVPlacementNetwork I) :
    net.pathLossFactor =
      ((2 : ℝ) ^ (net.dataRate * Fintype.card I / net.bandwidth) - 1) * net.noisePower *
        (4 * Real.pi * net.frequency / net.speedOfLight) ^ 2 := rfl

/-- Equation (5): `p_i = K d_i^2`. -/
theorem requiredTransmitPower_freeSpacePathLoss (net : UAVPlacementNetwork I) (d : ℝ) :
    net.requiredTransmitPower (freeSpacePathLoss net.frequency net.speedOfLight d) =
      net.pathLossFactor * d ^ 2 := by
  rw [requiredTransmitPower_def, freeSpacePathLoss_def, pathLossFactor_def]
  ring

/-- Positivity of `K` under well-posedness hypotheses. -/
theorem pathLossFactor_pos {net : UAVPlacementNetwork I} (h : net.IsWellPosed) :
    0 < net.pathLossFactor := by
  rw [pathLossFactor_def]
  have : Nonempty I := h.nonempty_users
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hexp : 0 < net.dataRate * Fintype.card I / net.bandwidth :=
    div_pos (mul_pos h.dataRate_pos hcard) h.bandwidth_pos
  have hpow : (1 : ℝ) < (2 : ℝ) ^ (net.dataRate * Fintype.card I / net.bandwidth) :=
    Real.one_lt_rpow (by norm_num) hexp
  have hsub : 0 < (2 : ℝ) ^ (net.dataRate * Fintype.card I / net.bandwidth) - 1 := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfreq : 0 < 4 * Real.pi * net.frequency / net.speedOfLight :=
    div_pos (mul_pos (mul_pos (by norm_num) hpi) h.frequency_pos) h.speedOfLight_pos
  exact mul_pos (mul_pos hsub h.noisePower_pos) (sq_pos_of_pos hfreq)

/-! ### Full 3D Problem (Eq. (4)) and Reduced 2D Problem (Eq. (10)) -/

/-- Feasibility predicate for the 3D UAV placement and uplink duration problem (Equation (4)):
constraints (4.a)–(4.f). -/
def IsFeasible3D (net : UAVPlacementNetwork I) (u : EuclideanSpace ℝ (Fin 3))
    (τ : I → ℝ) : Prop :=
  (∀ i : I, net.requiredTransmitPower
      (freeSpacePathLoss net.frequency net.speedOfLight (uavDistance3D u (net.userPos i))) ≤
      net.maxPower) ∧
  (∀ i : I, net.minDuration ≤ τ i) ∧
  (∀ i : I, τ i * net.requiredTransmitPower
      (freeSpacePathLoss net.frequency net.speedOfLight (uavDistance3D u (net.userPos i))) ≤
      net.energy i) ∧
  (net.xMin ≤ u 0 ∧ u 0 ≤ net.xMax) ∧
  (net.yMin ≤ u 1 ∧ u 1 ≤ net.yMax) ∧
  (net.zMin ≤ u 2 ∧ u 2 ≤ net.zMax)

/-- Network lifetime `T = ∑_{i ∈ I} τ_i`, the sum of uplink transmission durations (Eq. (4)). -/
def totalLifetime (τ : I → ℝ) : ℝ :=
  ∑ i : I, τ i

/-- Definitional unfolding of `totalLifetime`. -/
theorem totalLifetime_def (τ : I → ℝ) : totalLifetime τ = ∑ i : I, τ i := rfl

/-- Reduced 2D objective `∑_{i ∈ I} E_i / ((X_u - x_i)^2 + (Y_u - y_i)^2 + z_min^2)` (Eq. (10)). -/
noncomputable def reducedObjective (net : UAVPlacementNetwork I)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : I, net.energy i /
    ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2)

/-- Definitional unfolding of `reducedObjective`. -/
theorem reducedObjective_def (net : UAVPlacementNetwork I) (xy : EuclideanSpace ℝ (Fin 2)) :
    net.reducedObjective xy = ∑ i : I, net.energy i /
      ((xy 0 - net.userPos i 0) ^ 2 + (xy 1 - net.userPos i 1) ^ 2 + net.zMin ^ 2) := rfl

/-- Maximum achievable lifetime `∑_{i ∈ I} E_i / (K d_i^2)` at fixed altitude `z_min` (Eq. (9)). -/
noncomputable def lifetimeAtZMin (net : UAVPlacementNetwork I)
    (xy : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : I, net.energy i /
    (net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2)

/-- Definitional unfolding of `lifetimeAtZMin`. -/
theorem lifetimeAtZMin_def (net : UAVPlacementNetwork I) (xy : EuclideanSpace ℝ (Fin 2)) :
    net.lifetimeAtZMin xy = ∑ i : I, net.energy i /
      (net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2) := rfl

/-- Equation (9): `∑ E_i / (K d_i^2) = K⁻¹ * ∑ E_i / ((X_u - x_i)^2 + (Y_u - y_i)^2 + z_min^2)`. -/
theorem lifetimeAtZMin_eq_inv_mul_reducedObjective (net : UAVPlacementNetwork I)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    net.lifetimeAtZMin xy = net.pathLossFactor⁻¹ * net.reducedObjective xy := by
  rw [lifetimeAtZMin_def, reducedObjective_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [uavDistanceAtZ_sq]
  field_simp

/-- Altitude reduction: lowering `Z_u` to `z_min` preserves feasibility in (4) whenever
`0 ≤ z_min` and `0 ≤ K` (and `0 ≤ τ_i`). -/
theorem isFeasible3D_reduce_to_zMin {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    {u : EuclideanSpace ℝ (Fin 3)} {τ : I → ℝ} (hfeas : net.IsFeasible3D u τ) :
    net.IsFeasible3D (lift2DWithZ (proj3DTo2D u) net.zMin) τ := by
  rcases hfeas with ⟨h4a, h4b, h4c, hx, hy, hz⟩
  have hK : 0 < net.pathLossFactor := net.pathLossFactor_pos h
  have hdist : ∀ i : I, uavDistanceAtZ net.zMin (proj3DTo2D u) (net.userPos i) ^ 2 ≤
      uavDistance3D u (net.userPos i) ^ 2 := by
    intro i
    rw [uavDistanceAtZ_sq, uavDistance3D_sq, proj3DTo2D_zero, proj3DTo2D_one]
    have hsq : net.zMin ^ 2 ≤ (u 2) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg h.zMin_pos.le, abs_of_nonneg (h.zMin_pos.le.trans hz.1)]
      exact hz.1)
    linarith
  refine ⟨?_, h4b, ?_, ?_, ?_, ?_⟩
  · intro i
    have h1 := h4a i
    rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss]
    rw [net.requiredTransmitPower_freeSpacePathLoss] at h1
    exact (mul_le_mul_of_nonneg_left (hdist i) hK.le).trans h1
  · intro i
    have h1 := h4c i
    have hτ : 0 ≤ τ i := h.minDuration_pos.le.trans (h4b i)
    rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss]
    rw [net.requiredTransmitPower_freeSpacePathLoss] at h1
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hdist i) hK.le) hτ).trans h1
  · simpa using hx
  · simpa using hy
  · simp [h.zMin_le_zMax]

/-- For any feasible `(u, τ)` of (4), the total lifetime satisfies
`∑ τ_i ≤ lifetimeAtZMin net (X_u, Y_u)`. -/
theorem totalLifetime_le_lifetimeAtZMin {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    {u : EuclideanSpace ℝ (Fin 3)} {τ : I → ℝ} (hfeas : net.IsFeasible3D u τ) :
    totalLifetime τ ≤ net.lifetimeAtZMin (proj3DTo2D u) := by
  have hred := net.isFeasible3D_reduce_to_zMin h hfeas
  rcases hred with ⟨_, _, h4c, _, _, _⟩
  have hK : 0 < net.pathLossFactor := net.pathLossFactor_pos h
  rw [totalLifetime_def, lifetimeAtZMin_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hd : 0 < uavDistanceAtZ net.zMin (proj3DTo2D u) (net.userPos i) :=
    uavDistanceAtZ_pos_of_ne_zero h.zMin_pos.ne' _ _
  have hden : 0 < net.pathLossFactor * uavDistanceAtZ net.zMin (proj3DTo2D u) (net.userPos i) ^ 2 :=
    mul_pos hK (sq_pos_of_pos hd)
  have h1 := h4c i
  rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss] at h1
  exact (le_div_iff₀ hden).mpr h1

/-- At `Z_u = z_min`, a 2D location `xy` admits feasible durations `τ` for (4) if and only if
every device's required power at `(xy, z_min)` is bounded by `min P_max (E_i / τ_th)`, and the
optimal durations `τ*_i = E_i / (K d_i^2)` achieve `lifetimeAtZMin net xy`. -/
theorem exists_feasible_durations_iff {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    (∃ τ : I → ℝ, net.IsFeasible3D (lift2DWithZ xy net.zMin) τ) ↔
      (∀ i : I, net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 ≤
        min net.maxPower (net.energy i / net.minDuration)) ∧
      (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧
      (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax) := by
  have hK : 0 < net.pathLossFactor := net.pathLossFactor_pos h
  constructor
  · rintro ⟨τ, h4a, h4b, h4c, hx, hy, _⟩
    refine ⟨fun i ↦ le_min ?_ ?_, by simpa using hx, by simpa using hy⟩
    · have h1 := h4a i
      rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss] at h1
      exact h1
    · have h1 := h4c i
      rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss] at h1
      have hp_nonneg : 0 ≤ net.pathLossFactor *
          uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 := by positivity
      have h2 : net.minDuration *
          (net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2) ≤ net.energy i :=
        (mul_le_mul_of_nonneg_right (h4b i) hp_nonneg).trans h1
      exact (le_div_iff₀' h.minDuration_pos).mpr h2
  · rintro ⟨hbound, hx, hy⟩
    refine ⟨fun i ↦ net.energy i /
        (net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2), ?_, ?_, ?_,
        by simpa using hx, by simpa using hy, by simp [h.zMin_le_zMax]⟩
    · intro i
      rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss]
      exact (hbound i).trans (min_le_left _ _)
    · intro i
      have hd : 0 < uavDistanceAtZ net.zMin xy (net.userPos i) :=
        uavDistanceAtZ_pos_of_ne_zero h.zMin_pos.ne' _ _
      have hden : 0 < net.pathLossFactor *
          uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 :=
        mul_pos hK (sq_pos_of_pos hd)
      rw [le_div_iff₀' hden]
      exact (le_div_iff₀ h.minDuration_pos).mp ((hbound i).trans (min_le_right _ _))
    · intro i
      have hd : 0 < uavDistanceAtZ net.zMin xy (net.userPos i) :=
        uavDistanceAtZ_pos_of_ne_zero h.zMin_pos.ne' _ _
      have hden : 0 < net.pathLossFactor *
          uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 :=
        mul_pos hK (sq_pos_of_pos hd)
      rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss,
        div_mul_cancel₀ _ hden.ne']

end UAVPlacementNetwork

end Papers.arxiv_1804_02144
