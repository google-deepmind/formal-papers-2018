module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Esrafilian, Rajeev Gangula, David
   Gesbert, "Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches",
   arXiv:1806.05165 (v2), https://arxiv.org/abs/1806.05165. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Core Definitions for UAV-Aided Wireless Channel Learning and Trajectory Optimization

Defines the canonical 3D Euclidean system model, propagation segment classification (`LoS`/`NLoS`),
city height map and line-of-sight geometry, channel attenuation in linear and dB scales, UAV
kinematic constraints, learning phase estimation error (with `WithTop ℝ` for rank-deficient
segments), TDMA communication scheduling, logistic map-compressed LoS probability, average channel
gain, achievable throughput and its Jensen upper bound, and the optimization problem formulations.

## Main declarations

* `Papers.arxiv_1806_05165.PropagationSegment`, `PropagationSegment.los`,
  `PropagationSegment.nlos`: LoS and NLoS propagation regimes.
* `Papers.arxiv_1806_05165.CityBuilding`, `Papers.arxiv_1806_05165.CityMap`, `isLosLink`:
  3D city building map and geometric LoS predicate.
* `Papers.arxiv_1806_05165.ChannelModelParams`, `linearChannelGain`, `dbChannelGain`,
  `logDistanceScale`: linear and dB channel gain models.
* `Papers.arxiv_1806_05165.UavControlInput`, `uavNextPos`, `IsAdmissibleUavControl`,
  `IsValidLearningTrajectory`, `IsValidCommTrajectory`: UAV kinematics and constraints.
* `Papers.arxiv_1806_05165.regressorRow`, `slotDesignMatrix`, `stackedGram`, `segmentError`,
  `slotErrorImprovement`, `totalLearningObjective`: regression design matrices and learning
  estimation error objective.
* `Papers.arxiv_1806_05165.IsValidBinarySchedule`, `IsValidRelaxedSchedule`, `LoSModelCoeffs`,
  `losProb`, `avgChannelGain`, `slotThroughputUp`, `avgUserThroughputUp`, `minUserThroughputUp`,
  `auxThroughput`, `IsFeasibleRelaxedComm`: communication scheduling and map-compressed throughput
  optimization formulations.

## Source correspondence

Corresponds to Sections II, III, IV, and V (up to eq. (29) and eq. (33)) of Omid Esrafilian,
Rajeev Gangula, and David Gesbert, *"Learning to Communicate in UAV-aided Wireless Networks:
Map-based Approaches"* (`arXiv:1806.05165v2`, `TrajectoryDesign.tex`):
* Section II, eq. (2), eq. (3), eq. (4a), eq. (4b).
* Section III, eq. (5), eq. (8), eq. (12), eq. (13).
* Section IV and Section V, eq. (20), eq. (21), eq. (24), eq. (25), eq. (26), eq. (28), eq. (29),
  eq. (33).
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real Matrix

/-- Propagation segment label distinguishing line-of-sight (`LoS`) and non-line-of-sight
(`NLoS`) wireless links. -/
inductive PropagationSegment : Type
  | los
  | nlos
  deriving DecidableEq, Repr

/-- Finite enumeration `{.los, .nlos}` of `PropagationSegment`. -/
instance instFintypePropagationSegment : Fintype PropagationSegment where
  elems := {.los, .nlos}
  complete x := by cases x <;> simp

@[simp]
lemma card_propagationSegment : Fintype.card PropagationSegment = 2 := rfl

/-- Construct a 3D Euclidean position `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def pos3D (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

lemma pos3D_def (x y z : ℝ) :
    pos3D x y z = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z] := by
  dsimp [pos3D]

@[simp]
lemma pos3D_apply_zero (x y z : ℝ) : pos3D x y z 0 = x := by
  simp [pos3D_def]

@[simp]
lemma pos3D_apply_one (x y z : ℝ) : pos3D x y z 1 = y := by
  simp [pos3D_def]

@[simp]
lemma pos3D_apply_two (x y z : ℝ) : pos3D x y z 2 = z := by
  simp [pos3D_def]

/-- Construct a 2D Euclidean horizontal position `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pos2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

lemma pos2D_def (x y : ℝ) :
    pos2D x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by
  dsimp [pos2D]

@[simp]
lemma pos2D_apply_zero (x y : ℝ) : pos2D x y 0 = x := by
  simp [pos2D_def]

@[simp]
lemma pos2D_apply_one (x y : ℝ) : pos2D x y 1 = y := by
  simp [pos2D_def]

/-- Lift a 2D horizontal position `(x, y)` and altitude `z` into 3D space. -/
noncomputable def liftPos2D (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pos3D (p 0) (p 1) z

lemma liftPos2D_def (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftPos2D p z = pos3D (p 0) (p 1) z := by
  dsimp [liftPos2D]

@[simp]
lemma liftPos2D_apply_zero (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftPos2D p z 0 = p 0 := by
  simp [liftPos2D_def]

@[simp]
lemma liftPos2D_apply_one (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftPos2D p z 1 = p 1 := by
  simp [liftPos2D_def]

@[simp]
lemma liftPos2D_apply_two (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    liftPos2D p z 2 = z := by
  simp [liftPos2D_def]

/-- Horizontal projection `(x, y)` of a 3D Euclidean position. -/
noncomputable def horizProj (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  pos2D (v 0) (v 1)

lemma horizProj_def (v : EuclideanSpace ℝ (Fin 3)) :
    horizProj v = pos2D (v 0) (v 1) := by
  dsimp [horizProj]

@[simp]
lemma horizProj_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : horizProj v 0 = v 0 := by
  simp [horizProj_def]

@[simp]
lemma horizProj_apply_one (v : EuclideanSpace ℝ (Fin 3)) : horizProj v 1 = v 1 := by
  simp [horizProj_def]

@[simp]
lemma horizProj_liftPos2D (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    horizProj (liftPos2D p z) = p := by
  ext i
  fin_cases i <;> simp

/-- Ground-level node at `(x, y, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def groundNode (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pos3D x y 0

lemma groundNode_def (x y : ℝ) : groundNode x y = pos3D x y 0 := by
  dsimp [groundNode]

@[simp]
lemma groundNode_apply_zero (x y : ℝ) : groundNode x y 0 = x := by
  simp [groundNode_def]

@[simp]
lemma groundNode_apply_one (x y : ℝ) : groundNode x y 1 = y := by
  simp [groundNode_def]

@[simp]
lemma groundNode_apply_two (x y : ℝ) : groundNode x y 2 = 0 := by
  simp [groundNode_def]

/-- A 3D building footprint with planar footprint and height `height`. -/
@[ext]
structure CityBuilding : Type where
  /-- Planar 2D footprint of the building. -/
  footprint : Set (EuclideanSpace ℝ (Fin 2))
  /-- Non-negative building height in meters. -/
  height : ℝ
  /-- Non-negativity of building height. -/
  height_nonneg : 0 ≤ height

/-- A 3D city map given by a finite collection of buildings and the tallest-building threshold
`hMin` above which the UAV flies. -/
@[ext]
structure CityMap : Type where
  /-- Finite set of 3D buildings in the urban environment. -/
  buildings : Finset CityBuilding
  /-- Minimum operational UAV altitude (above all buildings). -/
  hMin : ℝ
  /-- Maximum operational UAV altitude. -/
  hMax : ℝ
  /-- Positivity of minimum operational altitude. -/
  hMin_pos : 0 < hMin
  /-- Minimum altitude does not exceed maximum altitude. -/
  hMin_le_hMax : hMin ≤ hMax
  /-- Every building height is bounded above by `hMin`. -/
  buildings_le_hMin : ∀ b ∈ buildings, b.height ≤ hMin

/-- Line-of-sight predicate: the segment from ground node `u` to UAV position `v` lies strictly
above every building height along its horizontal shadow. -/
def isLosLink (city : CityMap) (u v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ b ∈ city.buildings, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    horizProj (u + t • (v - u)) ∈ b.footprint → b.height < (u + t • (v - u)) 2

lemma isLosLink_def (city : CityMap) (u v : EuclideanSpace ℝ (Fin 3)) :
    isLosLink city u v =
      ∀ b ∈ city.buildings, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        horizProj (u + t • (v - u)) ∈ b.footprint → b.height < (u + t • (v - u)) 2 := by
  have _ := city.buildings
  dsimp [isLosLink]

lemma isLosLink_iff (city : CityMap) (u v : EuclideanSpace ℝ (Fin 3)) :
    isLosLink city u v ↔
      ∀ b ∈ city.buildings, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        horizProj (u + t • (v - u)) ∈ b.footprint → b.height < (u + t • (v - u)) 2 := by
  rw [isLosLink_def city]

/-- Segment classification of a link between ground node `u` and UAV position `v` given a 3D city
map. -/
noncomputable def linkSegment (city : CityMap) (u v : EuclideanSpace ℝ (Fin 3)) :
    PropagationSegment := by
  classical
  exact if isLosLink city u v then .los else .nlos

@[simp]
lemma linkSegment_eq_los_iff (city : CityMap) (u v : EuclideanSpace ℝ (Fin 3)) :
    linkSegment city u v = .los ↔ isLosLink city u v := by
  classical
  change (if isLosLink city u v then PropagationSegment.los else PropagationSegment.nlos) = .los ↔
    isLosLink city u v
  split_ifs <;> simp_all

@[simp]
lemma linkSegment_eq_nlos_iff (city : CityMap) (u v : EuclideanSpace ℝ (Fin 3)) :
    linkSegment city u v = .nlos ↔ ¬isLosLink city u v := by
  classical
  change (if isLosLink city u v then PropagationSegment.los else PropagationSegment.nlos) = .nlos ↔
    ¬isLosLink city u v
  split_ifs <;> simp_all

/-- Path-loss exponent `alpha`, reference gain `beta` at `1` m, and log-shadowing standard
deviation `sigma` for a single propagation segment. -/
@[ext]
structure SegmentChannelParams : Type where
  /-- Path-loss exponent `α_s > 0`. -/
  alpha : ℝ
  /-- Reference linear channel gain `β_s > 0` at 1 meter. -/
  beta : ℝ
  /-- Log-normal shadowing standard deviation `σ_s > 0` in dB. -/
  sigma : ℝ
  /-- Positivity of path-loss exponent. -/
  alpha_pos : 0 < alpha
  /-- Positivity of reference channel gain. -/
  beta_pos : 0 < beta
  /-- Positivity of shadowing standard deviation. -/
  sigma_pos : 0 < sigma

/-- Propagation parameters for both `LoS` and `NLoS` regimes together with their variance ratio
`kappa` satisfying `sigma_NLoS^2 = kappa * sigma_LoS^2` (`kappa ≥ 1`). -/
@[ext]
structure ChannelModelParams : Type where
  /-- Line-of-sight propagation segment parameters. -/
  los : SegmentChannelParams
  /-- Non-line-of-sight propagation segment parameters. -/
  nlos : SegmentChannelParams
  /-- Ordering `α_LoS ≤ α_NLoS` between LoS and NLoS path-loss exponents. -/
  alpha_los_le_nlos : los.alpha ≤ nlos.alpha
  /-- Ordering `σ_LoS ≤ σ_NLoS` between LoS and NLoS shadowing standard deviations. -/
  sigma_los_le_nlos : los.sigma ≤ nlos.sigma

/-- Extract segment parameters for `s ∈ {LoS, NLoS}`. -/
def ChannelModelParams.segment (p : ChannelModelParams) :
    PropagationSegment → SegmentChannelParams
  | .los => p.los
  | .nlos => p.nlos

@[simp]
lemma ChannelModelParams.segment_los (p : ChannelModelParams) : p.segment .los = p.los := by
  have _ := p.los
  dsimp [ChannelModelParams.segment]

@[simp]
lemma ChannelModelParams.segment_nlos (p : ChannelModelParams) : p.segment .nlos = p.nlos := by
  have _ := p.nlos
  dsimp [ChannelModelParams.segment]

/-- Ratio `kappa = sigma_NLoS^2 / sigma_LoS^2 ≥ 1` between NLoS and LoS shadowing variances. -/
noncomputable def ChannelModelParams.kappa (p : ChannelModelParams) : ℝ :=
  p.nlos.sigma ^ 2 / p.los.sigma ^ 2

lemma ChannelModelParams.kappa_def (p : ChannelModelParams) :
    p.kappa = p.nlos.sigma ^ 2 / p.los.sigma ^ 2 := by
  have _ := p.los
  dsimp [ChannelModelParams.kappa]

lemma ChannelModelParams.one_le_kappa (p : ChannelModelParams) : 1 ≤ p.kappa := by
  rw [ChannelModelParams.kappa_def, one_le_div (sq_pos_of_pos p.los.sigma_pos)]
  exact sq_le_sq' (by linarith [p.los.sigma_pos, p.nlos.sigma_pos]) p.sigma_los_le_nlos

lemma ChannelModelParams.kappa_pos (p : ChannelModelParams) : 0 < p.kappa :=
  lt_of_lt_of_le zero_lt_one p.one_le_kappa

/-- Exponent ratio `A = alpha_NLoS / alpha_LoS ≥ 1` in eq. (26). -/
noncomputable def ChannelModelParams.alphaRatio (p : ChannelModelParams) : ℝ :=
  p.nlos.alpha / p.los.alpha

lemma ChannelModelParams.alphaRatio_def (p : ChannelModelParams) :
    p.alphaRatio = p.nlos.alpha / p.los.alpha := by
  have _ := p.los
  dsimp [ChannelModelParams.alphaRatio]

lemma ChannelModelParams.one_le_alphaRatio (p : ChannelModelParams) : 1 ≤ p.alphaRatio := by
  rw [ChannelModelParams.alphaRatio_def, one_le_div p.los.alpha_pos]
  exact p.alpha_los_le_nlos

/-- Reference-gain ratio `B = beta_NLoS / beta_LoS > 0` in eq. (26). -/
noncomputable def ChannelModelParams.betaRatio (p : ChannelModelParams) : ℝ :=
  p.nlos.beta / p.los.beta

lemma ChannelModelParams.betaRatio_def (p : ChannelModelParams) :
    p.betaRatio = p.nlos.beta / p.los.beta := by
  have _ := p.los
  dsimp [ChannelModelParams.betaRatio]

lemma ChannelModelParams.betaRatio_pos (p : ChannelModelParams) : 0 < p.betaRatio :=
  div_pos p.nlos.beta_pos p.los.beta_pos

/-- Logarithmic distance scale `phi(d) = 10 log10(d)` in eq. (3). -/
noncomputable def logDistanceScale (d : ℝ) : ℝ :=
  10 * Real.logb 10 d

lemma logDistanceScale_def (d : ℝ) : logDistanceScale d = 10 * Real.logb 10 d := by
  dsimp [logDistanceScale]

/-- Reference channel gain in dB: `beta_dB = 10 log10(beta)`. -/
noncomputable def gainToDb (γ : ℝ) : ℝ :=
  10 * Real.logb 10 γ

lemma gainToDb_def (γ : ℝ) : gainToDb γ = 10 * Real.logb 10 γ := by
  dsimp [gainToDb]

/-- Linear channel gain eq. (2): `gamma_s = (beta_s / d^{alpha_s}) * xi_s`. -/
noncomputable def linearChannelGain (beta alpha d xi : ℝ) : ℝ :=
  (beta / d ^ alpha) * xi

lemma linearChannelGain_def (beta alpha d xi : ℝ) :
    linearChannelGain beta alpha d xi = (beta / d ^ alpha) * xi := by
  dsimp [linearChannelGain]

/-- Channel gain in dB eq. (3): `g_s = beta_dB - alpha_s * phi(d) + eta_s`. -/
noncomputable def dbChannelGain (betaDb alpha d eta : ℝ) : ℝ :=
  betaDb - alpha * logDistanceScale d + eta

lemma dbChannelGain_def (betaDb alpha d eta : ℝ) :
    dbChannelGain betaDb alpha d eta = betaDb - alpha * logDistanceScale d + eta := by
  dsimp [dbChannelGain]

/-- One-step UAV kinematic control input `(phi, psi, rho)` in eq. (4a): heading `phi`, elevation
`psi`, and travel distance `rho`. -/
@[ext]
structure UavControlInput : Type where
  /-- Azimuth heading angle `φ ∈ [0, 2π)` in radians. -/
  phi : ℝ
  /-- Elevation pitch angle `ψ ∈ [-π/2, π/2]` in radians. -/
  psi : ℝ
  /-- Step travel distance `ρ ≥ 0` in meters. -/
  rho : ℝ

/-- Next UAV position produced by control input `u` in eq. (4a). -/
noncomputable def uavNextPos (v : EuclideanSpace ℝ (Fin 3)) (u : UavControlInput) :
    EuclideanSpace ℝ (Fin 3) :=
  v + u.rho • pos3D (Real.cos u.phi * Real.cos u.psi)
      (Real.sin u.phi * Real.cos u.psi) (Real.sin u.psi)

lemma uavNextPos_def (v : EuclideanSpace ℝ (Fin 3)) (u : UavControlInput) :
    uavNextPos v u = v + u.rho • pos3D (Real.cos u.phi * Real.cos u.psi)
      (Real.sin u.phi * Real.cos u.psi) (Real.sin u.psi) := by
  have _ := u.rho
  dsimp [uavNextPos]

/-- Admissibility of a UAV control step in eq. (4a)–(4b) and eq. (13)/(16). -/
@[expose] def IsAdmissibleUavControl (rhoMax : ℝ) (u : UavControlInput) : Prop :=
  0 ≤ u.phi ∧ u.phi < 2 * Real.pi ∧
  -(Real.pi / 2) ≤ u.psi ∧ u.psi ≤ Real.pi / 2 ∧
  0 ≤ u.rho ∧ u.rho ≤ rhoMax

lemma isAdmissibleUavControl_def (rhoMax : ℝ) (u : UavControlInput) :
    IsAdmissibleUavControl rhoMax u =
      (0 ≤ u.phi ∧ u.phi < 2 * Real.pi ∧
       -(Real.pi / 2) ≤ u.psi ∧ u.psi ≤ Real.pi / 2 ∧
       0 ≤ u.rho ∧ u.rho ≤ rhoMax) := by
  have _ := u.rho
  dsimp [IsAdmissibleUavControl]

/-- Norm of the unit spherical direction vector in eq. (4a) is `1`. -/
@[simp]
lemma norm_uavDirectionVec (phi psi : ℝ) :
    ‖pos3D (Real.cos phi * Real.cos psi) (Real.sin phi * Real.cos psi) (Real.sin psi)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, pos3D_apply_zero, pos3D_apply_one, pos3D_apply_two,
    Real.norm_eq_abs, sq_abs]
  have h :
      (Real.cos phi * Real.cos psi) ^ 2 + (Real.sin phi * Real.cos psi) ^ 2 + Real.sin psi ^ 2 =
        1 := by
    calc
      (Real.cos phi * Real.cos psi) ^ 2 + (Real.sin phi * Real.cos psi) ^ 2 + Real.sin psi ^ 2
        = (Real.cos phi ^ 2 + Real.sin phi ^ 2) * Real.cos psi ^ 2 + Real.sin psi ^ 2 := by ring
      _ = 1 * Real.cos psi ^ 2 + Real.sin psi ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.cos psi ^ 2 + Real.sin psi ^ 2 := by rw [one_mul]
      _ = 1 := Real.cos_sq_add_sin_sq psi
  rw [h, Real.sqrt_one]

/-- Distance traveled by a control step `u` is `|u.rho|`. -/
@[simp]
lemma dist_uavNextPos (v : EuclideanSpace ℝ (Fin 3)) (u : UavControlInput) :
    ‖uavNextPos v u - v‖ = |u.rho| := by
  rw [uavNextPos_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    norm_uavDirectionVec u.phi u.psi, mul_one]

/-- Feasibility of a discretized learning trajectory of `N_l` slots under kinematics eq. (4),
altitude bounds `[hMin, hMax]`, and boundary conditions eq. (5) (`v[1] = x_b`, `v[N_l] = x_t`). -/
@[expose] def IsValidLearningTrajectory {N : ℕ} (hN : 0 < N) (hMin hMax rhoMax : ℝ)
    (xb xt : EuclideanSpace ℝ (Fin 3))
    (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (ctrl : Fin (N - 1) → UavControlInput) : Prop :=
  v ⟨0, hN⟩ = xb ∧
  v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = xt ∧
  (∀ n : Fin N, hMin ≤ v n 2 ∧ v n 2 ≤ hMax) ∧
  (∀ n : Fin (N - 1),
    IsAdmissibleUavControl rhoMax (ctrl n) ∧
    v ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ =
      uavNextPos (v ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le N 1)⟩) (ctrl n))

lemma isValidLearningTrajectory_def {N : ℕ} (hN : 0 < N) (hMin hMax rhoMax : ℝ)
    (xb xt : EuclideanSpace ℝ (Fin 3))
    (v : Fin N → EuclideanSpace ℝ (Fin 3))
    (ctrl : Fin (N - 1) → UavControlInput) :
    IsValidLearningTrajectory hN hMin hMax rhoMax xb xt v ctrl =
      (v ⟨0, hN⟩ = xb ∧
       v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = xt ∧
       (∀ n : Fin N, hMin ≤ v n 2 ∧ v n 2 ≤ hMax) ∧
       (∀ n : Fin (N - 1),
         IsAdmissibleUavControl rhoMax (ctrl n) ∧
         v ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ =
           uavNextPos (v ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le N 1)⟩) (ctrl n))) := by
  dsimp [IsValidLearningTrajectory]

/-- Single measurement regressor vector `a_{s,i} = [-phi(d_i), 1]^T` in eq. (6). -/
noncomputable def regressorRow (d : ℝ) : Fin 2 → ℝ :=
  ![-logDistanceScale d, 1]

lemma regressorRow_def (d : ℝ) : regressorRow d = ![-logDistanceScale d, 1] := by
  dsimp [regressorRow]

@[simp]
lemma regressorRow_zero (d : ℝ) : regressorRow d 0 = -logDistanceScale d := by
  simp [regressorRow_def]

@[simp]
lemma regressorRow_one (d : ℝ) : regressorRow d 1 = 1 := by
  simp [regressorRow_def]

/-- Design matrix `A_{s,n} ∈ ℝ^{δ_{s,n} × 2}` formed from distances `d` of measurements in slot
`n` for segment `s` in eq. (7). -/
noncomputable def slotDesignMatrix {m : ℕ} (d : Fin m → ℝ) : Matrix (Fin m) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ regressorRow (d i) j

lemma slotDesignMatrix_def {m : ℕ} (d : Fin m → ℝ) :
    slotDesignMatrix d = Matrix.of fun i j ↦ regressorRow (d i) j := by
  dsimp [slotDesignMatrix]

@[simp]
lemma slotDesignMatrix_apply {m : ℕ} (d : Fin m → ℝ) (i : Fin m) (j : Fin 2) :
    slotDesignMatrix d i j = regressorRow (d i) j := by
  simp [slotDesignMatrix_def]

/-- Stacked Gram matrix `G = Ā^T Ā ∈ ℝ^{2 × 2}` accumulated over blocks `A_0, ..., A_{n-1}`. -/
def stackedGram {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k : Fin N, if k.1 < n then (A k)ᵀ * A k else 0

lemma stackedGram_def {N : ℕ} (rowCount : Fin N → ℕ)
    (A : ∀ k : Fin N, Matrix (Fin (rowCount k)) (Fin 2) ℝ) (n : ℕ) :
    stackedGram rowCount A n =
      ∑ k : Fin N, if k.1 < n then (A k)ᵀ * A k else 0 := by
  dsimp [stackedGram]

/-- Segment estimation error `e_s[n] = tr((Ā_{s,n}^T Ā_{s,n})^{-1})` in eq. (11)–(12), assigned
`⊤` in `WithTop ℝ` when the stacked Gram matrix is not positive definite (insufficient
measurements). -/
noncomputable def segmentError (G : Matrix (Fin 2) (Fin 2) ℝ) : WithTop ℝ := by
  classical
  exact if G.PosDef then (G⁻¹.trace : ℝ) else ⊤

@[simp]
lemma segmentError_of_posDef {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) :
    segmentError G = (G⁻¹.trace : ℝ) := by
  classical
  simp [segmentError, hG]

@[simp]
lemma segmentError_of_not_posDef {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : ¬G.PosDef) :
    segmentError G = ⊤ := by
  classical
  simp [segmentError, hG]

/-- Per-slot estimation improvement `r_s[n] = tr(H A_n^T (I + A_n H A_n^T)^{-1} A_n H)` in
eq. (15) with `H = G^{-1}`. -/
noncomputable def slotErrorImprovement {m : ℕ} (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin m) (Fin 2) ℝ) : ℝ :=
  let H := G⁻¹
  (H * Aᵀ * (1 + A * H * Aᵀ)⁻¹ * A * H).trace

lemma slotErrorImprovement_def {m : ℕ} (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin m) (Fin 2) ℝ) :
    slotErrorImprovement G A = (G⁻¹ * Aᵀ * (1 + A * G⁻¹ * Aᵀ)⁻¹ * A * G⁻¹).trace := by
  dsimp [slotErrorImprovement]

/-- Total weighted estimation error objective `e_LoS[N_l] + kappa * e_NLoS[N_l]` in eq. (13a). -/
noncomputable def totalLearningObjective (kappa : ℝ)
    (GLos GNlos : Matrix (Fin 2) (Fin 2) ℝ) : WithTop ℝ :=
  segmentError GLos + (kappa : ℝ) * segmentError GNlos

lemma totalLearningObjective_def (kappa : ℝ)
    (GLos GNlos : Matrix (Fin 2) (Fin 2) ℝ) :
    totalLearningObjective kappa GLos GNlos =
      segmentError GLos + (kappa : ℝ) * segmentError GNlos := by
  dsimp [totalLearningObjective]

/-- Feasibility of a binary TDMA schedule `Q` in eq. (20)–(21). -/
@[expose] def IsValidBinarySchedule {K Nc : ℕ} (Q : Fin K → Fin Nc → ℝ) : Prop :=
  (∀ k n, Q k n = 0 ∨ Q k n = 1) ∧
  (∀ n, ∑ k : Fin K, Q k n ≤ 1)

lemma isValidBinarySchedule_def {K Nc : ℕ} (Q : Fin K → Fin Nc → ℝ) :
    IsValidBinarySchedule Q =
      ((∀ k n, Q k n = 0 ∨ Q k n = 1) ∧ (∀ n, ∑ k : Fin K, Q k n ≤ 1)) := by
  dsimp [IsValidBinarySchedule]

/-- Feasibility of a continuous-relaxed TDMA schedule `Q` in eq. (20) and eq. (29c). -/
@[expose] def IsValidRelaxedSchedule {K Nc : ℕ} (Q : Fin K → Fin Nc → ℝ) : Prop :=
  (∀ k n, 0 ≤ Q k n ∧ Q k n ≤ 1) ∧
  (∀ n, ∑ k : Fin K, Q k n ≤ 1)

lemma isValidRelaxedSchedule_def {K Nc : ℕ} (Q : Fin K → Fin Nc → ℝ) :
    IsValidRelaxedSchedule Q =
      ((∀ k n, 0 ≤ Q k n ∧ Q k n ≤ 1) ∧ (∀ n, ∑ k : Fin K, Q k n ≤ 1)) := by
  dsimp [IsValidRelaxedSchedule]

lemma IsValidBinarySchedule.toRelaxed {K Nc : ℕ} {Q : Fin K → Fin Nc → ℝ}
    (hQ : IsValidBinarySchedule Q) : IsValidRelaxedSchedule Q := by
  refine ⟨fun k n ↦ ?_, hQ.2⟩
  rcases hQ.1 k n with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- Feasibility of a fixed-altitude horizontal communication trajectory `(X, z)` in eq. (24b)–(24d)
(`‖v[n] - v[n-1]‖ ≤ rhoMax`, `v[0] = v[N_c - 1]`, `hMin ≤ z ≤ hMax`). -/
@[expose] def IsValidCommTrajectory {Nc : ℕ} (hNc : 0 < Nc) (hMin hMax rhoMax : ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  hMin ≤ z ∧ z ≤ hMax ∧
  X ⟨0, hNc⟩ = X ⟨Nc - 1, Nat.sub_lt hNc zero_lt_one⟩ ∧
  ∀ n : Fin (Nc - 1),
    ‖X ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
      X ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩‖ ≤ rhoMax

lemma isValidCommTrajectory_def {Nc : ℕ} (hNc : 0 < Nc) (hMin hMax rhoMax : ℝ)
    (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    IsValidCommTrajectory hNc hMin hMax rhoMax X z =
      (hMin ≤ z ∧ z ≤ hMax ∧
       X ⟨0, hNc⟩ = X ⟨Nc - 1, Nat.sub_lt hNc zero_lt_one⟩ ∧
       ∀ n : Fin (Nc - 1),
         ‖X ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
           X ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le Nc 1)⟩‖ ≤ rhoMax) := by
  dsimp [IsValidCommTrajectory]

/-- Local logistic LoS probability model parameters `{a_k, b_k}` for a ground node in eq. (25). -/
@[ext]
structure LoSModelCoeffs : Type where
  /-- Logistic elevation slope parameter `a_k > 0`. -/
  a : ℝ
  /-- Logistic elevation offset parameter `b_k`. -/
  b : ℝ
  /-- Positivity of the logistic slope parameter. -/
  a_pos : 0 < a

/-- Logistic LoS probability `p_k[n] = (1 + exp(-a * theta + b))^{-1}` in eq. (25). -/
noncomputable def losProb (c : LoSModelCoeffs) (theta : ℝ) : ℝ :=
  (1 + Real.exp (-c.a * theta + c.b))⁻¹

lemma losProb_def (c : LoSModelCoeffs) (theta : ℝ) :
    losProb c theta = (1 + Real.exp (-c.a * theta + c.b))⁻¹ := by
  have _ := c.a
  dsimp [losProb]

lemma losProb_pos (c : LoSModelCoeffs) (theta : ℝ) : 0 < losProb c theta := by
  rw [losProb_def]
  exact inv_pos.mpr (by positivity)

lemma losProb_lt_one (c : LoSModelCoeffs) (theta : ℝ) : losProb c theta < 1 := by
  rw [losProb_def, inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-c.a * theta + c.b)]

/-- Ground-projected squared distance `r_k^2 = ‖x_UAV - u_k_xy‖^2`. -/
@[expose] noncomputable def horizDistSq (xUav uNode : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖xUav - uNode‖ ^ 2

lemma horizDistSq_def (xUav uNode : EuclideanSpace ℝ (Fin 2)) :
    horizDistSq xUav uNode = ‖xUav - uNode‖ ^ 2 := by
  dsimp [horizDistSq]

lemma horizDistSq_nonneg (xUav uNode : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ horizDistSq xUav uNode :=
  sq_nonneg _

/-- 3D distance `d_k = √(z^2 + r_k^2)`. -/
noncomputable def dist3DFromHoriz (z r : ℝ) : ℝ :=
  Real.sqrt (z ^ 2 + r ^ 2)

lemma dist3DFromHoriz_def (z r : ℝ) : dist3DFromHoriz z r = Real.sqrt (z ^ 2 + r ^ 2) := by
  dsimp [dist3DFromHoriz]

lemma dist3DFromHoriz_pos {z r : ℝ} (hz : 0 < z) : 0 < dist3DFromHoriz z r := by
  rw [dist3DFromHoriz_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Elevation angle `theta = arctan(z / r)` for `r ≠ 0` and `π / 2` directly overhead (`r = 0`)
in eq. (25). -/
noncomputable def elevationAngle (z r : ℝ) : ℝ :=
  if r = 0 then Real.pi / 2 else Real.arctan (z / r)

lemma elevationAngle_def (z r : ℝ) :
    elevationAngle z r = if r = 0 then Real.pi / 2 else Real.arctan (z / r) := by
  dsimp [elevationAngle]

@[simp]
lemma elevationAngle_zero (z : ℝ) : elevationAngle z 0 = Real.pi / 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma elevationAngle_of_ne_zero (z : ℝ) {r : ℝ} (hr : r ≠ 0) :
    elevationAngle z r = Real.arctan (z / r) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hr

lemma elevationAngle_nonneg {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) : 0 ≤ elevationAngle z r := by
  rw [elevationAngle_def]
  split_ifs
  · exact div_nonneg Real.pi_pos.le (by norm_num)
  · exact Real.arctan_nonneg.mpr (div_nonneg hz hr)

lemma elevationAngle_le_pi_div_two (z r : ℝ) : elevationAngle z r ≤ Real.pi / 2 := by
  rw [elevationAngle_def]
  split_ifs
  · exact le_rfl
  · exact (Real.arctan_lt_pi_div_two _).le

/-- Average channel gain eq. (26): `E[gamma] = ((d^{(A-1) alpha_LoS} - B)/(1 + exp(-a theta + b))
+ B) * (beta_LoS / d^{alpha_NLoS})`. -/
noncomputable def avgChannelGain (p : ChannelModelParams) (c : LoSModelCoeffs)
    (d theta : ℝ) : ℝ :=
  ((d ^ ((p.alphaRatio - 1) * p.los.alpha) - p.betaRatio) /
    (1 + Real.exp (-c.a * theta + c.b)) + p.betaRatio) * (p.los.beta / d ^ p.nlos.alpha)

lemma avgChannelGain_def (p : ChannelModelParams) (c : LoSModelCoeffs) (d theta : ℝ) :
    avgChannelGain p c d theta =
      ((d ^ ((p.alphaRatio - 1) * p.los.alpha) - p.betaRatio) /
        (1 + Real.exp (-c.a * theta + c.b)) + p.betaRatio) *
        (p.los.beta / d ^ p.nlos.alpha) := by
  have _ := p.los
  have _ := c.a
  dsimp [avgChannelGain]

/-- Slot throughput upper bound eq. (28): `C_k^{up}[n] = log2(1 + P * E[gamma_k[n]] / sigma^2)`.
-/
noncomputable def slotThroughputUp (P noiseVar avgGain : ℝ) : ℝ :=
  Real.logb 2 (1 + P * avgGain / noiseVar)

lemma slotThroughputUp_def (P noiseVar avgGain : ℝ) :
    slotThroughputUp P noiseVar avgGain = Real.logb 2 (1 + P * avgGain / noiseVar) := by
  dsimp [slotThroughputUp]

/-- Average throughput upper bound of user `k` eq. (27): `(1 / N_c) * ∑ n, q[n] * C_k^{up}[n]`.
-/
@[expose] noncomputable def avgUserThroughputUp {Nc : ℕ} (q cUp : Fin Nc → ℝ) : ℝ :=
  (∑ n : Fin Nc, q n * cUp n) / (Nc : ℝ)

lemma avgUserThroughputUp_def {Nc : ℕ} (q cUp : Fin Nc → ℝ) :
    avgUserThroughputUp q cUp = (∑ n : Fin Nc, q n * cUp n) / (Nc : ℝ) := by
  dsimp [avgUserThroughputUp]

/-- Slot average channel gain for node `k` at horizontal UAV position `x`, altitude `z`, and
channel/LoS model `(p, c)`. -/
noncomputable def nodeSlotAvgGain (p : ChannelModelParams) (c : LoSModelCoeffs)
    (uNode xUav : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  let r := ‖xUav - uNode‖
  avgChannelGain p c (dist3DFromHoriz z r) (elevationAngle z r)

lemma nodeSlotAvgGain_def (p : ChannelModelParams) (c : LoSModelCoeffs)
    (uNode xUav : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    nodeSlotAvgGain p c uNode xUav z =
      avgChannelGain p c (dist3DFromHoriz z ‖xUav - uNode‖)
        (elevationAngle z ‖xUav - uNode‖) := by
  have _ := p.los
  have _ := c.a
  dsimp [nodeSlotAvgGain]

/-- Slot throughput upper bound `C_k^{up}(x, z)` at horizontal position `x` and altitude `z`. -/
noncomputable def nodeSlotThroughputUp (p : ChannelModelParams) (c : LoSModelCoeffs)
    (P noiseVar : ℝ) (uNode xUav : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  slotThroughputUp P noiseVar (nodeSlotAvgGain p c uNode xUav z)

lemma nodeSlotThroughputUp_def (p : ChannelModelParams) (c : LoSModelCoeffs)
    (P noiseVar : ℝ) (uNode xUav : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    nodeSlotThroughputUp p c P noiseVar uNode xUav z =
      slotThroughputUp P noiseVar (nodeSlotAvgGain p c uNode xUav z) := by
  have _ := p.los
  have _ := c.a
  dsimp [nodeSlotThroughputUp]

/-- Worst-case user throughput upper bound `min_k C_k^{up}` across `K` ground users (when `K > 0`).
-/
noncomputable def minUserThroughputUp {K Nc : ℕ} (hK : 0 < K) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : Fin K → Fin Nc → ℝ) (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) : ℝ :=
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    avgUserThroughputUp (Q k) (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z)

lemma minUserThroughputUp_def {K Nc : ℕ} (hK : 0 < K) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : Fin K → Fin Nc → ℝ) (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    minUserThroughputUp hK p c P noiseVar u Q X z =
      let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun k ↦
        avgUserThroughputUp (Q k)
          (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z) := by
  have _ := p.los
  dsimp [minUserThroughputUp]

lemma minUserThroughputUp_le_iff {K Nc : ℕ} (hK : 0 < K) (p : ChannelModelParams)
    (c : Fin K → LoSModelCoeffs) (P noiseVar : ℝ) (u : Fin K → EuclideanSpace ℝ (Fin 2))
    (Q : Fin K → Fin Nc → ℝ) (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z μ : ℝ) :
    μ ≤ minUserThroughputUp hK p c P noiseVar u Q X z ↔
      ∀ k : Fin K,
        μ ≤ avgUserThroughputUp (Q k)
          (fun n ↦ nodeSlotThroughputUp p (c k) P noiseVar (u k) (X n) z) := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [minUserThroughputUp_def]
  simp only [Finset.le_inf'_iff, Finset.mem_univ, forall_true_left]

/-- Auxiliary throughput function `c_k(f, w, l)` of eq. (33). -/
noncomputable def auxThroughput (p : ChannelModelParams) (P noiseVar z f w l : ℝ) : ℝ :=
  Real.logb 2 (1 + (1 / (w * (1 + f)) + p.betaRatio) *
    (P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2))))

lemma auxThroughput_def (p : ChannelModelParams) (P noiseVar z f w l : ℝ) :
    auxThroughput p P noiseVar z f w l =
      Real.logb 2 (1 + (1 / (w * (1 + f)) + p.betaRatio) *
        (P * p.los.beta / (noiseVar * (z ^ 2 + l) ^ (p.nlos.alpha / 2)))) := by
  have _ := p.los
  dsimp [auxThroughput]

/-- Feasibility predicate for the map-compressed relaxed joint problem eq. (29). -/
@[expose] def IsFeasibleRelaxedComm {K Nc : ℕ} (hNc : 0 < Nc) (hMin hMax rhoMax : ℝ)
    (Q : Fin K → Fin Nc → ℝ) (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) : Prop :=
  IsValidRelaxedSchedule Q ∧ IsValidCommTrajectory hNc hMin hMax rhoMax X z

lemma isFeasibleRelaxedComm_def {K Nc : ℕ} (hNc : 0 < Nc) (hMin hMax rhoMax : ℝ)
    (Q : Fin K → Fin Nc → ℝ) (X : Fin Nc → EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    IsFeasibleRelaxedComm hNc hMin hMax rhoMax Q X z =
      (IsValidRelaxedSchedule Q ∧ IsValidCommTrajectory hNc hMin hMax rhoMax X z) := by
  dsimp [IsFeasibleRelaxedComm]

end Papers.arxiv_1806_05165
