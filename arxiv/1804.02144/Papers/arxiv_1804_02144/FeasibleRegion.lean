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

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_1804_02144.SystemModel

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Convex Feasible Region, Theorem 1, and Algorithm 1

Formalizes Section III (Theorem 1, Algorithm 1 "The Convex Set Algorithm", Equations (5)–(10),
and Figures 2–3) of Hazim Shakhatreh and Abdallah Khreishah,
*Optimal Placement of a UAV to Maximize the Lifetime of Wireless Devices* (`arXiv:1804.02144v1`).

## Main declarations

- `Papers.arxiv_1804_02144.upperHalfBall3D`: 3D upper half-ball centered at a ground user
  `(x_i, y_i, 0)` of radius `r` (Figures 2–3), with convexity, closedness, and 2D horizontal slice
  characterizations (`convex_upperHalfBall3D`, `isClosed_upperHalfBall3D`,
  `horizontalSlice_upperHalfBall3D`, `convex_horizontalSlice`, `isClosed_horizontalSlice`).
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.powerRadius`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.durationRadius`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.userRadius`: radius bounds `d_1 = √(P_max / K)`,
  `d_{2,i} = √(E_i / (τ_th K))`, and `d_i = min {d_1, d_{2,i}}` (Equations (6)–(8), Algorithm 1
  steps 10–19).
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.constraint4a_iff_mem_upperHalfBall3D`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.constraint4bc_iff_mem_upperHalfBall3D`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.constraint4abc_iff_mem_upperHalfBall3D`:
  equivalence of constraints (4.a)–(4.c) with membership in the upper half-balls of radii `d_1`,
  `d_{2,i}`, and `d_i`.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.convexSetAlgorithm`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.feasibleRegion2D`: the convex intersection set `V`
  produced by Algorithm 1 (line 21) and its intersection with the 2D placement box (4.d)–(4.e).
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.theorem1_convex_convexSetAlgorithm`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.convex_feasibleRegion2D`: Theorem 1 establishing
  convexity, closedness, and compactness of `V` and of the 2D feasible region.
- `Papers.arxiv_1804_02144.UAVPlacementNetwork.mem_feasibleRegion2D_iff_exists_feasible3D`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.exists_feasible3D_iff_feasibleRegion2D_nonempty`,
  `Papers.arxiv_1804_02144.UAVPlacementNetwork.optimal_lifetime_equiv_reducedObjective`:
  exact equivalence between the 3D problem (4) and the reduced 2D problem (10).

## Source correspondence

- `bare_conf.tex` (`arXiv:1804.02144v1`): Section III (`L150-221`, Equations (5)–(10),
  Theorem 1, Algorithm 1, and Figures 2–3).
-/

public section

namespace Papers.arxiv_1804_02144

/-! ### 3D Upper Half-Balls and Horizontal Slices (Figures 2–3) -/

/-- Closed 3D upper half-ball `{(X_u, Y_u, Z_u) : Z_u ≥ 0 ∧ d_3D(u, (x_i, y_i)) ≤ r}` centered at
a ground user `center = (x_i, y_i, 0)` with radius `r` (Figures 2–3). -/
@[expose] noncomputable def upperHalfBall3D (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | 0 ≤ u 2 ∧ uavDistance3D u center ≤ r}

/-- Definitional unfolding of `upperHalfBall3D`. -/
theorem upperHalfBall3D_def (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    upperHalfBall3D center r = {u | 0 ≤ u 2 ∧ uavDistance3D u center ≤ r} := rfl

/-- Membership characterization for `upperHalfBall3D`. -/
@[simp] theorem mem_upperHalfBall3D_iff {center : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ upperHalfBall3D center r ↔ 0 ≤ u 2 ∧ uavDistance3D u center ≤ r := Iff.rfl

private theorem upperHalfBall3D_eq_halfSpace_inter_closedBall
    (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    upperHalfBall3D center r =
      {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ u 2} ∩
        Metric.closedBall (lift2DWithZ center 0) r := by
  ext u
  simp only [mem_upperHalfBall3D_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
    dist_eq_norm, uavDistance3D_eq_norm]

private theorem convex_upperHalfSpace3D :
    Convex ℝ {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ u 2} :=
  convex_halfSpace_ge (EuclideanSpace.projₗ (𝕜 := ℝ) (2 : Fin 3)).isLinear 0

private theorem isClosed_upperHalfSpace3D :
    IsClosed {u : EuclideanSpace ℝ (Fin 3) | 0 ≤ u 2} :=
  isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous

/-- Every 3D upper half-ball `upperHalfBall3D center r` is convex (Theorem 1). -/
theorem convex_upperHalfBall3D (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Convex ℝ (upperHalfBall3D center r) := by
  rw [upperHalfBall3D_eq_halfSpace_inter_closedBall]
  exact convex_upperHalfSpace3D.inter (convex_closedBall (lift2DWithZ center 0) r)

/-- Every 3D upper half-ball `upperHalfBall3D center r` is closed. -/
theorem isClosed_upperHalfBall3D (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsClosed (upperHalfBall3D center r) := by
  rw [upperHalfBall3D_eq_halfSpace_inter_closedBall]
  exact isClosed_upperHalfSpace3D.inter Metric.isClosed_closedBall

/-- Horizontal slice of `upperHalfBall3D center r` at altitude `z ≥ 0`. -/
theorem horizontalSlice_upperHalfBall3D (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    {z : ℝ} (hz : 0 ≤ z) :
    {xy : EuclideanSpace ℝ (Fin 2) | lift2DWithZ xy z ∈ upperHalfBall3D center r} =
      {xy | uavDistanceAtZ z xy center ≤ r} := by
  ext xy
  simp [hz]

private theorem horizontalSlice_eq_closedBall_of_sq_le {z r : ℝ} (hr : 0 ≤ r) (hzr : z ^ 2 ≤ r ^ 2)
    (center : EuclideanSpace ℝ (Fin 2)) :
    {xy : EuclideanSpace ℝ (Fin 2) | uavDistanceAtZ z xy center ≤ r} =
      Metric.closedBall center (Real.sqrt (r ^ 2 - z ^ 2)) := by
  ext xy
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  have hnonneg : 0 ≤ uavDistanceAtZ z xy center := uavDistanceAtZ_nonneg z xy center
  have hsub : 0 ≤ r ^ 2 - z ^ 2 := sub_nonneg.mpr hzr
  constructor
  · intro h
    have hsq : uavDistanceAtZ z xy center ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ hnonneg hr).mpr h
    rw [uavDistanceAtZ_sq_eq_norm_sq] at hsq
    have hnorm : ‖xy - center‖ ^ 2 ≤ r ^ 2 - z ^ 2 := by linarith
    exact Real.le_sqrt_of_sq_le hnorm
  · intro h
    have hnorm : ‖xy - center‖ ^ 2 ≤ r ^ 2 - z ^ 2 := by
      have h1 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr h
      rwa [Real.sq_sqrt hsub] at h1
    have hsq : uavDistanceAtZ z xy center ^ 2 ≤ r ^ 2 := by
      rw [uavDistanceAtZ_sq_eq_norm_sq]
      linarith
    exact (sq_le_sq₀ hnonneg hr).mp hsq

private theorem horizontalSlice_eq_empty_of_lt_zero {z r : ℝ} (hr : r < 0)
    (center : EuclideanSpace ℝ (Fin 2)) :
    {xy : EuclideanSpace ℝ (Fin 2) | uavDistanceAtZ z xy center ≤ r} = ∅ := by
  ext xy
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  have hd : 0 ≤ uavDistanceAtZ z xy center := uavDistanceAtZ_nonneg z xy center
  linarith

private theorem horizontalSlice_eq_empty_of_sq_lt {z r : ℝ} (hr : 0 ≤ r) (hzr : r ^ 2 < z ^ 2)
    (center : EuclideanSpace ℝ (Fin 2)) :
    {xy : EuclideanSpace ℝ (Fin 2) | uavDistanceAtZ z xy center ≤ r} = ∅ := by
  ext xy
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hle
  have hsq : uavDistanceAtZ z xy center ^ 2 ≤ r ^ 2 :=
    (sq_le_sq₀ (uavDistanceAtZ_nonneg z xy center) hr).mpr hle
  rw [uavDistanceAtZ_sq_eq_norm_sq] at hsq
  have hnorm : 0 ≤ ‖xy - center‖ ^ 2 := sq_nonneg _
  linarith

/-- Any horizontal slice `{xy | uavDistanceAtZ z xy center ≤ r}` is convex in `ℝ²`. -/
theorem convex_horizontalSlice (z : ℝ) (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Convex ℝ {xy : EuclideanSpace ℝ (Fin 2) | uavDistanceAtZ z xy center ≤ r} := by
  by_cases hr : r < 0
  · rw [horizontalSlice_eq_empty_of_lt_zero hr]
    exact convex_empty
  · push Not at hr
    by_cases hzr : z ^ 2 ≤ r ^ 2
    · rw [horizontalSlice_eq_closedBall_of_sq_le hr hzr]
      exact convex_closedBall center (Real.sqrt (r ^ 2 - z ^ 2))
    · push Not at hzr
      rw [horizontalSlice_eq_empty_of_sq_lt hr hzr]
      exact convex_empty

/-- Any horizontal slice `{xy | uavDistanceAtZ z xy center ≤ r}` is closed in `ℝ²`. -/
theorem isClosed_horizontalSlice (z : ℝ) (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsClosed {xy : EuclideanSpace ℝ (Fin 2) | uavDistanceAtZ z xy center ≤ r} := by
  by_cases hr : r < 0
  · rw [horizontalSlice_eq_empty_of_lt_zero hr]
    exact isClosed_empty
  · push Not at hr
    by_cases hzr : z ^ 2 ≤ r ^ 2
    · rw [horizontalSlice_eq_closedBall_of_sq_le hr hzr]
      exact Metric.isClosed_closedBall
    · push Not at hzr
      rw [horizontalSlice_eq_empty_of_sq_lt hr hzr]
      exact isClosed_empty

/-- Any horizontal slice `{xy | uavDistanceAtZ z xy center ≤ r}` is compact in `ℝ²`. -/
theorem isCompact_horizontalSlice (z : ℝ) (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsCompact {xy : EuclideanSpace ℝ (Fin 2) | uavDistanceAtZ z xy center ≤ r} := by
  by_cases hr : r < 0
  · rw [horizontalSlice_eq_empty_of_lt_zero hr]
    exact isCompact_empty
  · push Not at hr
    by_cases hzr : z ^ 2 ≤ r ^ 2
    · rw [horizontalSlice_eq_closedBall_of_sq_le hr hzr]
      exact isCompact_closedBall center (Real.sqrt (r ^ 2 - z ^ 2))
    · push Not at hzr
      rw [horizontalSlice_eq_empty_of_sq_lt hr hzr]
      exact isCompact_empty

namespace UAVPlacementNetwork

variable {I : Type*} [Fintype I]

/-! ### Half-Ball Radii and Constraint Equivalences (Equations (6)–(8), Algorithm 1) -/

/-- Maximum-power distance bound `d_1 = √(P_max / K)` (Equation (6), Algorithm 1 step 12). -/
@[expose] noncomputable def powerRadius (net : UAVPlacementNetwork I) : ℝ :=
  Real.sqrt (net.maxPower / net.pathLossFactor)

/-- Definitional unfolding of `powerRadius`. -/
theorem powerRadius_def (net : UAVPlacementNetwork I) :
    net.powerRadius = Real.sqrt (net.maxPower / net.pathLossFactor) := rfl

theorem powerRadius_nonneg (net : UAVPlacementNetwork I) : 0 ≤ net.powerRadius :=
  Real.sqrt_nonneg _

theorem powerRadius_sq {net : UAVPlacementNetwork I} (h : net.IsWellPosed) :
    net.powerRadius ^ 2 = net.maxPower / net.pathLossFactor := by
  rw [powerRadius_def, Real.sq_sqrt]
  exact div_nonneg h.maxPower_pos.le (net.pathLossFactor_pos h).le

/-- Minimum-duration energy distance bound `d_{2,i} = √(E_i / (τ_th K))` for user `i`
(Equation (7), Algorithm 1 step 15). -/
@[expose] noncomputable def durationRadius (net : UAVPlacementNetwork I) (i : I) : ℝ :=
  Real.sqrt (net.energy i / (net.minDuration * net.pathLossFactor))

/-- Definitional unfolding of `durationRadius`. -/
theorem durationRadius_def (net : UAVPlacementNetwork I) (i : I) :
    net.durationRadius i = Real.sqrt (net.energy i / (net.minDuration * net.pathLossFactor)) := rfl

theorem durationRadius_nonneg (net : UAVPlacementNetwork I) (i : I) :
    0 ≤ net.durationRadius i :=
  Real.sqrt_nonneg _

theorem durationRadius_sq {net : UAVPlacementNetwork I} (h : net.IsWellPosed) (i : I) :
    net.durationRadius i ^ 2 = net.energy i / (net.minDuration * net.pathLossFactor) := by
  rw [durationRadius_def, Real.sq_sqrt]
  exact div_nonneg (h.energy_pos i).le
    (mul_pos h.minDuration_pos (net.pathLossFactor_pos h)).le

/-- Combined user radius `d_i = min {d_1, d_{2,i}}` (Equation (8), Algorithm 1 step 19). -/
@[expose] noncomputable def userRadius (net : UAVPlacementNetwork I) (i : I) : ℝ :=
  min net.powerRadius (net.durationRadius i)

/-- Definitional unfolding of `userRadius`. -/
theorem userRadius_def (net : UAVPlacementNetwork I) (i : I) :
    net.userRadius i = min net.powerRadius (net.durationRadius i) := rfl

theorem userRadius_nonneg (net : UAVPlacementNetwork I) (i : I) : 0 ≤ net.userRadius i :=
  le_min (net.powerRadius_nonneg) (net.durationRadius_nonneg i)

private theorem dist_le_powerRadius_iff {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    {d : ℝ} (hd : 0 ≤ d) :
    net.pathLossFactor * d ^ 2 ≤ net.maxPower ↔ d ≤ net.powerRadius := by
  have hK : 0 < net.pathLossFactor := net.pathLossFactor_pos h
  have hdiv : 0 ≤ net.maxPower / net.pathLossFactor := div_nonneg h.maxPower_pos.le hK.le
  rw [mul_comm, ← le_div_iff₀ hK, powerRadius_def]
  constructor
  · exact Real.le_sqrt_of_sq_le
  · intro hle
    have h1 := (sq_le_sq₀ hd (Real.sqrt_nonneg _)).mpr hle
    rwa [Real.sq_sqrt hdiv] at h1

private theorem dist_le_durationRadius_iff {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    {d : ℝ} (hd : 0 ≤ d) (i : I) :
    net.minDuration * (net.pathLossFactor * d ^ 2) ≤ net.energy i ↔
      d ≤ net.durationRadius i := by
  have hK : 0 < net.pathLossFactor := net.pathLossFactor_pos h
  have hτK : 0 < net.minDuration * net.pathLossFactor := mul_pos h.minDuration_pos hK
  have hdiv : 0 ≤ net.energy i / (net.minDuration * net.pathLossFactor) :=
    div_nonneg (h.energy_pos i).le hτK.le
  have hassoc : net.minDuration * (net.pathLossFactor * d ^ 2) =
      d ^ 2 * (net.minDuration * net.pathLossFactor) := by ring
  rw [hassoc, ← le_div_iff₀ hτK, durationRadius_def]
  constructor
  · exact Real.le_sqrt_of_sq_le
  · intro hle
    have h1 := (sq_le_sq₀ hd (Real.sqrt_nonneg _)).mpr hle
    rwa [Real.sq_sqrt hdiv] at h1

/-- Equivalence of maximum transmit power constraint (4.a) for user `i` with membership in the 3D
upper half-ball of radius `d_1 = √(P_max / K)` (Equation (6), Figure 2). -/
theorem constraint4a_iff_mem_upperHalfBall3D {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {u : EuclideanSpace ℝ (Fin 3)} (hu : 0 ≤ u 2) (i : I) :
    net.requiredTransmitPower
        (freeSpacePathLoss net.frequency net.speedOfLight (uavDistance3D u (net.userPos i))) ≤
      net.maxPower ↔
      u ∈ upperHalfBall3D (net.userPos i) net.powerRadius := by
  rw [net.requiredTransmitPower_freeSpacePathLoss,
    dist_le_powerRadius_iff h (uavDistance3D_nonneg u (net.userPos i)), mem_upperHalfBall3D_iff]
  exact ⟨fun hd ↦ ⟨hu, hd⟩, fun hmem ↦ hmem.2⟩

/-- Equivalence of minimum uplink duration and battery energy constraints (4.b)–(4.c) for user `i`
with membership in the 3D upper half-ball of radius `d_{2,i} = √(E_i / (τ_th K))`
(Equation (7), Figure 3). -/
theorem constraint4bc_iff_mem_upperHalfBall3D {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {u : EuclideanSpace ℝ (Fin 3)} (hu : 0 ≤ u 2) (i : I) :
    (∃ τ_i : ℝ, net.minDuration ≤ τ_i ∧
      τ_i * net.requiredTransmitPower
        (freeSpacePathLoss net.frequency net.speedOfLight (uavDistance3D u (net.userPos i))) ≤
      net.energy i) ↔
      u ∈ upperHalfBall3D (net.userPos i) (net.durationRadius i) := by
  rw [mem_upperHalfBall3D_iff,
    ← dist_le_durationRadius_iff h (uavDistance3D_nonneg u (net.userPos i)) i]
  constructor
  · rintro ⟨τ_i, hτ, he⟩
    rw [net.requiredTransmitPower_freeSpacePathLoss] at he
    have hp_nonneg : 0 ≤ net.pathLossFactor * uavDistance3D u (net.userPos i) ^ 2 := by
      have := (net.pathLossFactor_pos h).le
      positivity
    exact ⟨hu, (mul_le_mul_of_nonneg_right hτ hp_nonneg).trans he⟩
  · rintro ⟨_, hd⟩
    refine ⟨net.minDuration, le_rfl, ?_⟩
    rw [net.requiredTransmitPower_freeSpacePathLoss]
    exact hd

/-- Combined equivalence of constraints (4.a)–(4.c) for user `i` with membership in the 3D upper
half-ball of radius `d_i = min {d_1, d_{2,i}}` (Equation (8)). -/
theorem constraint4abc_iff_mem_upperHalfBall3D {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {u : EuclideanSpace ℝ (Fin 3)} (hu : 0 ≤ u 2) (i : I) :
    (net.requiredTransmitPower
        (freeSpacePathLoss net.frequency net.speedOfLight (uavDistance3D u (net.userPos i))) ≤
      net.maxPower ∧
     ∃ τ_i : ℝ, net.minDuration ≤ τ_i ∧
      τ_i * net.requiredTransmitPower
        (freeSpacePathLoss net.frequency net.speedOfLight (uavDistance3D u (net.userPos i))) ≤
      net.energy i) ↔
      u ∈ upperHalfBall3D (net.userPos i) (net.userRadius i) := by
  rw [constraint4a_iff_mem_upperHalfBall3D h hu i, constraint4bc_iff_mem_upperHalfBall3D h hu i,
    mem_upperHalfBall3D_iff, mem_upperHalfBall3D_iff, mem_upperHalfBall3D_iff, userRadius_def,
    le_min_iff]
  tauto

/-! ### Algorithm 1 ("The Convex Set Algorithm") and Theorem 1 -/

/-- Convex set `V = ⋂_{i ∈ I} {(X_u, Y_u) ∈ ℝ² | √((X_u - x_i)^2 + (Y_u - y_i)^2 + z_min^2) ≤ d_i}`
computed by Algorithm 1 ("The Convex Set Algorithm", line 21). -/
@[expose] noncomputable def convexSetAlgorithm (net : UAVPlacementNetwork I) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋂ i : I, {xy | uavDistanceAtZ net.zMin xy (net.userPos i) ≤ net.userRadius i}

/-- Definitional unfolding of `convexSetAlgorithm`. -/
theorem convexSetAlgorithm_def (net : UAVPlacementNetwork I) :
    net.convexSetAlgorithm =
      ⋂ i : I, {xy | uavDistanceAtZ net.zMin xy (net.userPos i) ≤ net.userRadius i} := rfl

/-- Membership characterization for `convexSetAlgorithm`. -/
@[simp] theorem mem_convexSetAlgorithm_iff {net : UAVPlacementNetwork I}
    {xy : EuclideanSpace ℝ (Fin 2)} :
    xy ∈ net.convexSetAlgorithm ↔
      ∀ i : I, uavDistanceAtZ net.zMin xy (net.userPos i) ≤ net.userRadius i := by
  simp [convexSetAlgorithm_def]

/-- Full 2D feasible region of the reduced problem (10): the intersection of `V` from Algorithm 1
with the horizontal placement box `[x_min, x_max] × [y_min, y_max]` from (4.d)–(4.e). -/
@[expose] noncomputable def feasibleRegion2D (net : UAVPlacementNetwork I) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  net.convexSetAlgorithm ∩
    {xy | (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧ (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)}

/-- Definitional unfolding of `feasibleRegion2D`. -/
theorem feasibleRegion2D_def (net : UAVPlacementNetwork I) :
    net.feasibleRegion2D = net.convexSetAlgorithm ∩
      {xy | (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧ (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)} := rfl

/-- Membership characterization for `feasibleRegion2D`. -/
@[simp] theorem mem_feasibleRegion2D_iff {net : UAVPlacementNetwork I}
    {xy : EuclideanSpace ℝ (Fin 2)} :
    xy ∈ net.feasibleRegion2D ↔
      (∀ i : I, uavDistanceAtZ net.zMin xy (net.userPos i) ≤ net.userRadius i) ∧
      (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧
      (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax) := by
  simp [feasibleRegion2D_def]

/-- `net.convexSetAlgorithm` equals the horizontal slice at altitude `z_min` of the intersection of
the 3D upper half-balls `upperHalfBall3D (net.userPos i) (net.userRadius i)` (Theorem 1). -/
theorem convexSetAlgorithm_eq_horizontalSlice {net : UAVPlacementNetwork I} (hz : 0 ≤ net.zMin) :
    net.convexSetAlgorithm =
      {xy | lift2DWithZ xy net.zMin ∈
        ⋂ i : I, upperHalfBall3D (net.userPos i) (net.userRadius i)} := by
  ext xy
  simp [hz]

/-- **Theorem 1**: The set `V` returned by Algorithm 1 is a convex subset of `ℝ²`. -/
theorem theorem1_convex_convexSetAlgorithm (net : UAVPlacementNetwork I) :
    Convex ℝ net.convexSetAlgorithm :=
  convex_iInter fun i ↦ convex_horizontalSlice net.zMin (net.userPos i) (net.userRadius i)

/-- The set `V` returned by Algorithm 1 is closed in `ℝ²`. -/
theorem isClosed_convexSetAlgorithm (net : UAVPlacementNetwork I) :
    IsClosed net.convexSetAlgorithm :=
  isClosed_iInter fun i ↦ isClosed_horizontalSlice net.zMin (net.userPos i) (net.userRadius i)

/-- When at least one ground user is present (`Nonempty I`), `V` is compact in `ℝ²`. -/
theorem isCompact_convexSetAlgorithm (net : UAVPlacementNetwork I) [Nonempty I] :
    IsCompact net.convexSetAlgorithm := by
  let i₀ : I := Classical.arbitrary I
  refine IsCompact.of_isClosed_subset
    (isCompact_horizontalSlice net.zMin (net.userPos i₀) (net.userRadius i₀))
    (net.isClosed_convexSetAlgorithm) ?_
  intro xy hxy
  exact (mem_convexSetAlgorithm_iff.mp hxy) i₀

private theorem convex_placementBox2D (net : UAVPlacementNetwork I) :
    Convex ℝ {xy : EuclideanSpace ℝ (Fin 2) |
      (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧ (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)} := by
  have hlin0 := (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 2)).isLinear
  have hlin1 := (EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 2)).isLinear
  have hbox :
      {xy : EuclideanSpace ℝ (Fin 2) |
        (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧ (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)} =
      ({xy | net.xMin ≤ xy 0} ∩ {xy | xy 0 ≤ net.xMax}) ∩
        ({xy | net.yMin ≤ xy 1} ∩ {xy | xy 1 ≤ net.yMax}) := by
    ext xy
    simp
  rw [hbox]
  exact ((convex_halfSpace_ge hlin0 net.xMin).inter (convex_halfSpace_le hlin0 net.xMax)).inter
    ((convex_halfSpace_ge hlin1 net.yMin).inter (convex_halfSpace_le hlin1 net.yMax))

private theorem isClosed_placementBox2D (net : UAVPlacementNetwork I) :
    IsClosed {xy : EuclideanSpace ℝ (Fin 2) |
      (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧ (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)} := by
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hbox :
      {xy : EuclideanSpace ℝ (Fin 2) |
        (net.xMin ≤ xy 0 ∧ xy 0 ≤ net.xMax) ∧ (net.yMin ≤ xy 1 ∧ xy 1 ≤ net.yMax)} =
      ({xy | net.xMin ≤ xy 0} ∩ {xy | xy 0 ≤ net.xMax}) ∩
        ({xy | net.yMin ≤ xy 1} ∩ {xy | xy 1 ≤ net.yMax}) := by
    ext xy
    simp
  rw [hbox]
  exact ((isClosed_le continuous_const hc0).inter (isClosed_le hc0 continuous_const)).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const))

/-- The 2D feasible region `net.feasibleRegion2D` of problem (10) is convex (Theorem 1). -/
theorem convex_feasibleRegion2D (net : UAVPlacementNetwork I) :
    Convex ℝ net.feasibleRegion2D :=
  net.theorem1_convex_convexSetAlgorithm.inter (convex_placementBox2D net)

/-- The 2D feasible region `net.feasibleRegion2D` of problem (10) is closed. -/
theorem isClosed_feasibleRegion2D (net : UAVPlacementNetwork I) :
    IsClosed net.feasibleRegion2D :=
  net.isClosed_convexSetAlgorithm.inter (isClosed_placementBox2D net)

/-- The 2D feasible region `net.feasibleRegion2D` of problem (10) is compact. -/
theorem isCompact_feasibleRegion2D (net : UAVPlacementNetwork I) :
    IsCompact net.feasibleRegion2D := by
  let R := max |net.xMin| |net.xMax| + max |net.yMin| |net.yMax|
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    net.isClosed_feasibleRegion2D ?_
  intro xy hxy
  rcases mem_feasibleRegion2D_iff.mp hxy with ⟨_, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have habs0 : |xy 0| ≤ max |net.xMin| |net.xMax| := by
    rcases le_total 0 (xy 0) with h0 | h0
    · rw [abs_of_nonneg h0]
      exact hx2.trans ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_nonpos h0]
      exact (neg_le_neg hx1).trans ((neg_le_abs _).trans (le_max_left _ _))
  have habs1 : |xy 1| ≤ max |net.yMin| |net.yMax| := by
    rcases le_total 0 (xy 1) with h1 | h1
    · rw [abs_of_nonneg h1]
      exact hy2.trans ((le_abs_self _).trans (le_max_right _ _))
    · rw [abs_of_nonpos h1]
      exact (neg_le_neg hy1).trans ((neg_le_abs _).trans (le_max_left _ _))
  have hm0 : 0 ≤ max |net.xMin| |net.xMax| := le_trans (abs_nonneg _) habs0
  have hm1 : 0 ≤ max |net.yMin| |net.yMax| := le_trans (abs_nonneg _) habs1
  have hnorm_sq : ‖xy‖ ^ 2 ≤ R ^ 2 := by
    rw [norm_sq_fin2]
    have h0sq : (xy 0) ^ 2 ≤ (max |net.xMin| |net.xMax|) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hm0).mpr habs0
    have h1sq : (xy 1) ^ 2 ≤ (max |net.yMin| |net.yMax|) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hm1).mpr habs1
    nlinarith
  have hR : 0 ≤ R := add_nonneg hm0 hm1
  exact (sq_le_sq₀ (norm_nonneg _) hR).mp hnorm_sq

/-! ### Full Equivalence Between Problem (4) and Problem (10) -/

private theorem distAtZMin_le_userRadius_iff {net : UAVPlacementNetwork I} (h : net.IsWellPosed)
    (xy : EuclideanSpace ℝ (Fin 2)) (i : I) :
    uavDistanceAtZ net.zMin xy (net.userPos i) ≤ net.userRadius i ↔
      net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 ≤
        min net.maxPower (net.energy i / net.minDuration) := by
  have hd : 0 ≤ uavDistanceAtZ net.zMin xy (net.userPos i) := uavDistanceAtZ_nonneg _ _ _
  rw [userRadius_def, le_min_iff, le_min_iff, ← dist_le_powerRadius_iff h hd,
    ← dist_le_durationRadius_iff h hd i, le_div_iff₀' h.minDuration_pos]

private theorem isFeasible3D_lift2DWithZ_optimalDurations {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) {xy : EuclideanSpace ℝ (Fin 2)} (hxy : xy ∈ net.feasibleRegion2D) :
    net.IsFeasible3D (lift2DWithZ xy net.zMin)
      (fun i ↦ net.energy i /
        (net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2)) := by
  rcases mem_feasibleRegion2D_iff.mp hxy with ⟨hdist, hx, hy⟩
  have hK : 0 < net.pathLossFactor := net.pathLossFactor_pos h
  have hbound : ∀ i : I, net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 ≤
      min net.maxPower (net.energy i / net.minDuration) :=
    fun i ↦ (distAtZMin_le_userRadius_iff h xy i).mp (hdist i)
  refine ⟨?_, ?_, ?_, by simpa using hx, by simpa using hy, by simp [h.zMin_le_zMax]⟩
  · intro i
    rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss]
    exact (hbound i).trans (min_le_left _ _)
  · intro i
    have hd : 0 < uavDistanceAtZ net.zMin xy (net.userPos i) :=
      uavDistanceAtZ_pos_of_ne_zero h.zMin_pos.ne' _ _
    have hden : 0 < net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 :=
      mul_pos hK (sq_pos_of_pos hd)
    rw [le_div_iff₀' hden]
    exact (le_div_iff₀ h.minDuration_pos).mp ((hbound i).trans (min_le_right _ _))
  · intro i
    have hd : 0 < uavDistanceAtZ net.zMin xy (net.userPos i) :=
      uavDistanceAtZ_pos_of_ne_zero h.zMin_pos.ne' _ _
    have hden : 0 < net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2 :=
      mul_pos hK (sq_pos_of_pos hd)
    rw [uavDistance3D_lift2DWithZ, net.requiredTransmitPower_freeSpacePathLoss,
      div_mul_cancel₀ _ hden.ne']

/-- A 2D placement `xy` lies in `net.feasibleRegion2D` if and only if `(xy, z_min)` can be paired
with feasible uplink transmission durations `τ` in the 3D problem (4). -/
theorem mem_feasibleRegion2D_iff_exists_feasible3D {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) (xy : EuclideanSpace ℝ (Fin 2)) :
    xy ∈ net.feasibleRegion2D ↔ ∃ τ : I → ℝ, net.IsFeasible3D (lift2DWithZ xy net.zMin) τ := by
  rw [net.exists_feasible_durations_iff h xy, mem_feasibleRegion2D_iff]
  refine and_congr_left' ?_
  exact forall_congr' fun i ↦ distAtZMin_le_userRadius_iff h xy i

/-- The 3D optimization problem (4) has a feasible solution `(u, τ)` if and only if the 2D feasible
region `net.feasibleRegion2D` of problem (10) is nonempty. -/
theorem exists_feasible3D_iff_feasibleRegion2D_nonempty {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) :
    (∃ (u : EuclideanSpace ℝ (Fin 3)) (τ : I → ℝ), net.IsFeasible3D u τ) ↔
      net.feasibleRegion2D.Nonempty := by
  constructor
  · rintro ⟨u, τ, hfeas⟩
    refine ⟨proj3DTo2D u, (mem_feasibleRegion2D_iff_exists_feasible3D h _).mpr ?_⟩
    exact ⟨τ, net.isFeasible3D_reduce_to_zMin h hfeas⟩
  · rintro ⟨xy, hxy⟩
    rcases (mem_feasibleRegion2D_iff_exists_feasible3D h xy).mp hxy with ⟨τ, hfeas⟩
    exact ⟨lift2DWithZ xy net.zMin, τ, hfeas⟩

/-- **Equivalence of Problems (4) and (10)**: a 2D placement `xy* ∈ net.feasibleRegion2D` maximizes
the reduced objective `net.reducedObjective` over `net.feasibleRegion2D` if and only if lifting
`xy*` to altitude `z_min` with energy-exhausting durations
`τ*_i = E_i / (K d_i(xy*, z_min)^2)` yields a feasible solution of (4) that maximizes
`totalLifetime` over all feasible pairs `(u, τ)` of (4). -/
theorem optimal_lifetime_equiv_reducedObjective {net : UAVPlacementNetwork I}
    (h : net.IsWellPosed) (xy_star : EuclideanSpace ℝ (Fin 2)) :
    (xy_star ∈ net.feasibleRegion2D ∧
      ∀ xy ∈ net.feasibleRegion2D, net.reducedObjective xy ≤ net.reducedObjective xy_star) ↔
    (let u_star := lift2DWithZ xy_star net.zMin
     let τ_star := fun i : I ↦
       net.energy i / (net.pathLossFactor * uavDistanceAtZ net.zMin xy_star (net.userPos i) ^ 2)
     net.IsFeasible3D u_star τ_star ∧
     ∀ (u : EuclideanSpace ℝ (Fin 3)) (τ : I → ℝ),
       net.IsFeasible3D u τ → totalLifetime τ ≤ totalLifetime τ_star) := by
  dsimp only
  have hKinv : 0 < net.pathLossFactor⁻¹ := inv_pos.mpr (net.pathLossFactor_pos h)
  have hτ_eq : ∀ xy : EuclideanSpace ℝ (Fin 2),
      totalLifetime (fun i : I ↦
        net.energy i / (net.pathLossFactor * uavDistanceAtZ net.zMin xy (net.userPos i) ^ 2)) =
      net.lifetimeAtZMin xy := fun _ ↦ rfl
  constructor
  · rintro ⟨hxy, hmax⟩
    refine ⟨isFeasible3D_lift2DWithZ_optimalDurations h hxy, fun u τ hfeas ↦ ?_⟩
    have h1 : totalLifetime τ ≤ net.lifetimeAtZMin (proj3DTo2D u) :=
      net.totalLifetime_le_lifetimeAtZMin h hfeas
    have hproj_mem : proj3DTo2D u ∈ net.feasibleRegion2D :=
      (mem_feasibleRegion2D_iff_exists_feasible3D h _).mpr
        ⟨τ, net.isFeasible3D_reduce_to_zMin h hfeas⟩
    have h2 : net.reducedObjective (proj3DTo2D u) ≤ net.reducedObjective xy_star :=
      hmax (proj3DTo2D u) hproj_mem
    have h3 : net.lifetimeAtZMin (proj3DTo2D u) ≤ net.lifetimeAtZMin xy_star := by
      rw [net.lifetimeAtZMin_eq_inv_mul_reducedObjective,
        net.lifetimeAtZMin_eq_inv_mul_reducedObjective]
      exact mul_le_mul_of_nonneg_left h2 hKinv.le
    rw [hτ_eq]
    exact h1.trans h3
  · rintro ⟨hfeas_star, hmax3D⟩
    have hxy_star : xy_star ∈ net.feasibleRegion2D :=
      (mem_feasibleRegion2D_iff_exists_feasible3D h xy_star).mpr ⟨_, hfeas_star⟩
    refine ⟨hxy_star, fun xy hxy ↦ ?_⟩
    have hfeas_xy := isFeasible3D_lift2DWithZ_optimalDurations h hxy
    have h1 := hmax3D (lift2DWithZ xy net.zMin) _ hfeas_xy
    rw [hτ_eq, hτ_eq, net.lifetimeAtZMin_eq_inv_mul_reducedObjective,
      net.lifetimeAtZMin_eq_inv_mul_reducedObjective] at h1
    exact le_of_mul_le_mul_left h1 hKinv

end UAVPlacementNetwork

end Papers.arxiv_1804_02144
