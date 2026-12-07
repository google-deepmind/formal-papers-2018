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

public import Papers.arxiv_1806_05165.Defs
public import Papers.arxiv_1806_05165.ChannelAndWoodbury
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Quantized Control Alphabets and Forward Dynamic Programming for Learning Trajectory Design

Formalizes Section III-C (`eq. (17)–(19)` and `Fig. 1`) of Esrafilian, Gangula, and Gesbert
(`arXiv:1806.05165v2`): quantized UAV control alphabets, 3D path graph grid transitions,
conservative flight horizon `T_e` and slot count `N_l`, forward Bellman dynamic programming over
`WithTop ℝ`, Bellman optimality and optimal trajectory extraction, state-action-time step count
`𝒱 · Π · N_l`, and the Gram-augmented Markov DP bridge connecting `dpValue` / `terminalOptValue`
directly to `IsValidLearningTrajectory` and `totalLearningObjective` (`e_LoS[N_l] + κ e_NLoS[N_l]`,
eq. (13a)). Proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1806_05165.headingVal`, `headingAlphabet`, `elevationVal`, `elevationAlphabet`,
  `stepLengthVal`, `stepLengthAlphabet`: quantized control alphabets of eq. (17).
* `Papers.arxiv_1806_05165.DiscreteAction`, `DiscreteAction.toControl`,
  `DiscreteAction.toControl_admissible`: `240`-element discrete action space and admissibility.
* `Papers.arxiv_1806_05165.gridVertex`: 3D path graph vertices `(i a_h, j a_h, k a_v)` (Fig. 1).
* `Papers.arxiv_1806_05165.minEdgeTime`, `conservativeSlotCount`,
  `conservativeSlotCount_mul_minEdgeTime_le`: conservative duration `T_e` and slot count `N_l`.
* `Papers.arxiv_1806_05165.pathState`, `pathCost`, `dpValue`, `dpValue_le_pathCost`,
  `exists_optimal_path_of_ne_top`, `dpValue_isGLB_pathCost`, `terminalOptValue`, `dpEvalCount`:
  forward Bellman recursion eq. (18)–(19), optimality, policy extraction, and step count.
* `Papers.arxiv_1806_05165.LearningMarkovState`, `learningMarkovStep`, `learningMarkovStageCost`,
  `learningMarkovPath_isValidLearningTrajectory`, `learningMarkovCost_telescopes`: Gram-augmented
  Markov DP transition and telescoping connection to `segmentError` (eq. (13a)).
* `Papers.arxiv_1806_05165.reachableMarkovStates`, `ReachableMarkovState`,
  `learningDPTerminalOpt`, `learningDP_isGLB_objective`, `learningDP_exists_optimal_trajectory`,
  `learningDP_nonempty_witness`, `not_bellman_raw_vertex_gram`: finite reachable Markov DP
  instantiation connecting `dpValue` / `terminalOptValue` directly to `IsValidLearningTrajectory`
  and `totalLearningObjective`, plus counterexample to Bellman optimality on raw 3D positions.

## Source correspondence

Section III-C (eq. (17)–(19), Fig. 1) of Omid Esrafilian, Rajeev Gangula, and David Gesbert,
*"Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches"*
(`arXiv:1806.05165v2`, `TrajectoryDesign.tex`).
-/

public section

namespace Papers.arxiv_1806_05165

open scoped Real Matrix

/-! ### Quantized Control Alphabets (eq. (17)) -/

/-- Quantized heading angles `{0, π/4, π/2, 3π/4, π, 5π/4, 3π/2, 7π/4}` in eq. (17). -/
noncomputable def headingVal : Fin 8 → ℝ :=
  ![0, Real.pi / 4, Real.pi / 2, 3 * Real.pi / 4,
    Real.pi, 5 * Real.pi / 4, 3 * Real.pi / 2, 7 * Real.pi / 4]

lemma headingVal_strictMono : StrictMono headingVal := by
  intro i j hij; have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> dsimp [headingVal] <;> linarith

lemma headingVal_injective : Function.Injective headingVal := headingVal_strictMono.injective

lemma headingVal_bounds (i : Fin 8) : 0 ≤ headingVal i ∧ headingVal i < 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases i <;> dsimp [headingVal] <;> constructor <;> linarith

/-- Finite set of 8 quantized heading angles in eq. (17). -/
noncomputable def headingAlphabet : Finset ℝ := Finset.univ.image headingVal

@[simp] lemma card_headingAlphabet : headingAlphabet.card = 8 := by
  dsimp [headingAlphabet]
  rw [Finset.card_image_of_injective _ headingVal_injective, Finset.card_fin]

/-- Quantized elevation angles `{-π/2, -π/4, 0, π/4, π/2}` in eq. (17). -/
noncomputable def elevationVal : Fin 5 → ℝ :=
  ![-(Real.pi / 2), -(Real.pi / 4), 0, Real.pi / 4, Real.pi / 2]

lemma elevationVal_strictMono : StrictMono elevationVal := by
  intro i j hij; have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> dsimp [elevationVal] <;> linarith

lemma elevationVal_injective : Function.Injective elevationVal := elevationVal_strictMono.injective

lemma elevationVal_bounds (j : Fin 5) :
    -(Real.pi / 2) ≤ elevationVal j ∧ elevationVal j ≤ Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  fin_cases j <;> dsimp [elevationVal] <;> constructor <;> linarith

/-- Finite set of 5 quantized elevation angles in eq. (17). -/
noncomputable def elevationAlphabet : Finset ℝ := Finset.univ.image elevationVal

@[simp] lemma card_elevationAlphabet : elevationAlphabet.card = 5 := by
  dsimp [elevationAlphabet]
  rw [Finset.card_image_of_injective _ elevationVal_injective, Finset.card_fin]

/-- Longest edge length `√(2 a_h^2 + a_v^2)` between adjacent vertices in the 3D path graph. -/
noncomputable def maxGridStep (ah av : ℝ) : ℝ := Real.sqrt (2 * ah ^ 2 + av ^ 2)

lemma maxGridStep_nonneg (ah av : ℝ) : 0 ≤ maxGridStep ah av := Real.sqrt_nonneg _

lemma maxGridStep_pos {ah av : ℝ} (h : 0 < ah ∨ 0 < av) : 0 < maxGridStep ah av := by
  rcases h with hah | hav <;> exact Real.sqrt_pos.mpr (by positivity)

/-- Quantized step lengths `{0, a_h, a_v, a_h √2, √(a_h^2 + a_v^2), √(2 a_h^2 + a_v^2)}` in
eq. (17). -/
noncomputable def stepLengthVal (ah av : ℝ) : Fin 6 → ℝ :=
  ![0, ah, av, ah * Real.sqrt 2, Real.sqrt (ah ^ 2 + av ^ 2), Real.sqrt (2 * ah ^ 2 + av ^ 2)]

lemma stepLengthVal_bounds {ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av) (k : Fin 6) :
    0 ≤ stepLengthVal ah av k ∧ stepLengthVal ah av k ≤ maxGridStep ah av := by
  dsimp [maxGridStep]; fin_cases k <;> dsimp [stepLengthVal]
  · exact ⟨le_rfl, Real.sqrt_nonneg _⟩
  · refine ⟨hah, ?_⟩
    calc ah = Real.sqrt (ah ^ 2) := (Real.sqrt_sq hah).symm
      _ ≤ Real.sqrt (2 * ah ^ 2 + av ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ah, sq_nonneg av])
  · refine ⟨hav, ?_⟩
    calc av = Real.sqrt (av ^ 2) := (Real.sqrt_sq hav).symm
      _ ≤ Real.sqrt (2 * ah ^ 2 + av ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ah, sq_nonneg av])
  · refine ⟨mul_nonneg hah (Real.sqrt_nonneg 2), ?_⟩
    calc ah * Real.sqrt 2 = Real.sqrt (ah ^ 2) * Real.sqrt 2 := by rw [Real.sqrt_sq hah]
      _ = Real.sqrt (ah ^ 2 * 2) := (Real.sqrt_mul (sq_nonneg ah) 2).symm
      _ ≤ Real.sqrt (2 * ah ^ 2 + av ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg av])
  · exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ah])⟩
  · exact ⟨Real.sqrt_nonneg _, le_rfl⟩

/-- Finite set of quantized step lengths in eq. (17). -/
noncomputable def stepLengthAlphabet (ah av : ℝ) : Finset ℝ :=
  Finset.univ.image (stepLengthVal ah av)

lemma card_stepLengthAlphabet_le (ah av : ℝ) : (stepLengthAlphabet ah av).card ≤ 6 := by
  dsimp [stepLengthAlphabet]; exact le_trans Finset.card_image_le (by simp)

/-- Product discrete action index in `Fin 8 × Fin 5 × Fin 6` representing `Π` in eq. (17). -/
abbrev DiscreteAction := Fin 8 × Fin 5 × Fin 6

lemma card_discreteAction : Fintype.card DiscreteAction = 240 := by simp

/-- Decode a discrete action index `(i, j, k)` into a continuous `UavControlInput` via eq. (17). -/
noncomputable def DiscreteAction.toControl (ah av : ℝ) (a : DiscreteAction) : UavControlInput where
  phi := headingVal a.1; psi := elevationVal a.2.1; rho := stepLengthVal ah av a.2.2

lemma DiscreteAction.toControl_def (ah av : ℝ) (a : DiscreteAction) :
    a.toControl ah av =
      ⟨headingVal a.1, elevationVal a.2.1, stepLengthVal ah av a.2.2⟩ := by
  dsimp [DiscreteAction.toControl]
@[simp] lemma DiscreteAction.toControl_phi (ah av : ℝ) (a : DiscreteAction) :
    (a.toControl ah av).phi = headingVal a.1 := by rw [DiscreteAction.toControl_def]
@[simp] lemma DiscreteAction.toControl_psi (ah av : ℝ) (a : DiscreteAction) :
    (a.toControl ah av).psi = elevationVal a.2.1 := by rw [DiscreteAction.toControl_def]
@[simp] lemma DiscreteAction.toControl_rho (ah av : ℝ) (a : DiscreteAction) :
    (a.toControl ah av).rho = stepLengthVal ah av a.2.2 := by rw [DiscreteAction.toControl_def]

/-- Every discrete action in eq. (17) is admissible with `rhoMax = √(2 a_h^2 + a_v^2)`. -/
theorem DiscreteAction.toControl_admissible {ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av)
    (a : DiscreteAction) : IsAdmissibleUavControl (maxGridStep ah av) (a.toControl ah av) := by
  rw [isAdmissibleUavControl_def]
  have hphi := headingVal_bounds a.1; have hpsi := elevationVal_bounds a.2.1
  have hrho := stepLengthVal_bounds hah hav a.2.2
  exact ⟨hphi.1, hphi.2, hpsi.1, hpsi.2, hrho.1, hrho.2⟩

/-- Every discrete action moves the UAV by distance at most `√(2 a_h^2 + a_v^2)`. -/
theorem DiscreteAction.step_dist_le {ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av)
    (v : EuclideanSpace ℝ (Fin 3)) (a : DiscreteAction) :
    ‖uavNextPos v (a.toControl ah av) - v‖ ≤ maxGridStep ah av := by
  rw [dist_uavNextPos, DiscreteAction.toControl_rho]
  have hrho := stepLengthVal_bounds hah hav a.2.2
  rw [abs_of_nonneg hrho.1]; exact hrho.2

/-! ### 3D Path Graph Grid Vertices and Exact Edge Transitions (Fig. 1) -/

/-- Vertex `(i a_h, j a_h, k a_v)` of the discretized 3D path graph in Fig. 1. -/
noncomputable def gridVertex (ah av : ℝ) (i j k : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  pos3D ((i : ℝ) * ah) ((j : ℝ) * ah) ((k : ℝ) * av)

lemma gridVertex_def (ah av : ℝ) (i j k : ℤ) :
    gridVertex ah av i j k = pos3D ((i : ℝ) * ah) ((j : ℝ) * ah) ((k : ℝ) * av) := by
  dsimp [gridVertex]
@[simp] lemma gridVertex_apply_zero (ah av : ℝ) (i j k : ℤ) :
    gridVertex ah av i j k 0 = (i : ℝ) * ah := by simp [gridVertex_def]
@[simp] lemma gridVertex_apply_one (ah av : ℝ) (i j k : ℤ) :
    gridVertex ah av i j k 1 = (j : ℝ) * ah := by simp [gridVertex_def]
@[simp] lemma gridVertex_apply_two (ah av : ℝ) (i j k : ℤ) :
    gridVertex ah av i j k 2 = (k : ℝ) * av := by simp [gridVertex_def]

/-- Zero-length (`ρ = 0`), cardinal east (`φ = 0, ψ = 0, ρ = a_h`), diagonal northeast
(`φ = π/4, ψ = 0, ρ = a_h √2`), and vertical upward (`ψ = π/2, ρ = a_v`) discrete steps map grid
vertices to exact grid vertices in Fig. 1. -/
theorem uavNextPos_gridVertex_stay (ah av : ℝ) (i j k : ℤ) (hIdx : Fin 8) (eIdx : Fin 5) :
    uavNextPos (gridVertex ah av i j k)
      (DiscreteAction.toControl ah av (hIdx, eIdx, 0)) = gridVertex ah av i j k := by
  ext m; rw [uavNextPos_def]; fin_cases m <;> simp [stepLengthVal]

theorem uavNextPos_gridVertex_east (ah av : ℝ) (i j k : ℤ) :
    uavNextPos (gridVertex ah av i j k)
      (DiscreteAction.toControl ah av (0, 2, 1)) = gridVertex ah av (i + 1) j k := by
  ext m; rw [uavNextPos_def]
  fin_cases m <;> simp [headingVal, elevationVal, stepLengthVal, Int.cast_add]; ring

theorem uavNextPos_gridVertex_northeast (ah av : ℝ) (i j k : ℤ) :
    uavNextPos (gridVertex ah av i j k)
      (DiscreteAction.toControl ah av (1, 2, 3)) = gridVertex ah av (i + 1) (j + 1) k := by
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    calc Real.sqrt 2 * (Real.sqrt 2 / 2) = (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
      _ = 1 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  ext m; rw [uavNextPos_def]; fin_cases m <;>
    simp [headingVal, elevationVal, stepLengthVal, Real.cos_pi_div_four, Real.sin_pi_div_four,
      Int.cast_add]
  · linear_combination ah * hsq
  · linear_combination ah * hsq

theorem uavNextPos_gridVertex_up (ah av : ℝ) (i j k : ℤ) (hIdx : Fin 8) :
    uavNextPos (gridVertex ah av i j k)
      (DiscreteAction.toControl ah av (hIdx, 4, 2)) = gridVertex ah av i j (k + 1) := by
  ext m; rw [uavNextPos_def]
  fin_cases m <;> simp [elevationVal, stepLengthVal, Int.cast_add]; ring

/-! ### Conservative Flight Horizon `T_e` and Slot Count `N_l` -/

/-- Minimum required time `T_e = √(2 a_h^2 + a_v^2) / v_max` for traversing the longest edge in
the 3D path graph at maximum speed `v_max`. -/
noncomputable def minEdgeTime (ah av vMax : ℝ) : ℝ := maxGridStep ah av / vMax

lemma minEdgeTime_nonneg {ah av vMax : ℝ} (hv : 0 ≤ vMax) : 0 ≤ minEdgeTime ah av vMax :=
  div_nonneg (maxGridStep_nonneg ah av) hv

lemma minEdgeTime_pos {ah av vMax : ℝ} (h : 0 < ah ∨ 0 < av) (hv : 0 < vMax) :
    0 < minEdgeTime ah av vMax := div_pos (maxGridStep_pos h) hv

/-- Conservative number of discrete time slots `N_l = ⌊T_l / T_e⌋`. -/
noncomputable def conservativeSlotCount (Tl ah av vMax : ℝ) : ℕ :=
  Nat.floor (Tl / minEdgeTime ah av vMax)

/-- Total time `N_l · T_e` never exceeds the flight time budget `T_l`. -/
theorem conservativeSlotCount_mul_minEdgeTime_le {Tl ah av vMax : ℝ}
    (hTl : 0 ≤ Tl) (hv : 0 < vMax) :
    (conservativeSlotCount Tl ah av vMax : ℝ) * minEdgeTime ah av vMax ≤ Tl := by
  dsimp [conservativeSlotCount]
  have hTe : 0 ≤ minEdgeTime ah av vMax := minEdgeTime_nonneg hv.le
  rcases eq_or_lt_of_le hTe with h0 | hpos
  · rw [← h0, mul_zero]; exact hTl
  · calc (Nat.floor (Tl / minEdgeTime ah av vMax) : ℝ) * minEdgeTime ah av vMax
        ≤ (Tl / minEdgeTime ah av vMax) * minEdgeTime ah av vMax :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hTl hpos.le)) hpos.le
      _ = Tl := div_mul_cancel₀ Tl hpos.ne'

/-- Every discrete action step has displacement at most `v_max · T_e`. -/
theorem discrete_step_dist_le_vMax_mul_minEdgeTime {ah av vMax : ℝ}
    (hah : 0 ≤ ah) (hav : 0 ≤ av) (hv : 0 < vMax)
    (v : EuclideanSpace ℝ (Fin 3)) (a : DiscreteAction) :
    ‖uavNextPos v (a.toControl ah av) - v‖ ≤ vMax * minEdgeTime ah av vMax := by
  dsimp [minEdgeTime]; rw [mul_div_cancel₀ _ hv.ne']
  exact DiscreteAction.step_dist_le hah hav v a

/-- Any trajectory following discrete actions for `N ≤ N_l` slots has total Euclidean path length
at most `v_max · T_l`. -/
theorem discrete_trajectory_total_dist_le {N : ℕ} {Tl ah av vMax : ℝ}
    (hTl : 0 ≤ Tl) (hah : 0 ≤ ah) (hav : 0 ≤ av) (hv : 0 < vMax)
    (hNle : N ≤ conservativeSlotCount Tl ah av vMax)
    (v : Fin N → EuclideanSpace ℝ (Fin 3)) (act : Fin (N - 1) → DiscreteAction)
    (hStep : ∀ n : Fin (N - 1),
      v ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ =
        uavNextPos (v ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le N 1)⟩) ((act n).toControl ah av)) :
    ∑ n : Fin (N - 1), ‖v ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
      v ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le N 1)⟩‖ ≤ vMax * Tl := by
  have hEach : ∀ n : Fin (N - 1), ‖v ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
      v ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le N 1)⟩‖ ≤ vMax * minEdgeTime ah av vMax := by
    intro n; rw [hStep n]; exact discrete_step_dist_le_vMax_mul_minEdgeTime hah hav hv _ (act n)
  calc ∑ n : Fin (N - 1), ‖v ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩ -
          v ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le N 1)⟩‖
      ≤ ∑ _n : Fin (N - 1), (vMax * minEdgeTime ah av vMax) := Finset.sum_le_sum fun n _ ↦ hEach n
    _ = ((N - 1 : ℕ) : ℝ) * (vMax * minEdgeTime ah av vMax) := by simp
    _ ≤ (conservativeSlotCount Tl ah av vMax : ℝ) * (vMax * minEdgeTime ah av vMax) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_trans (Nat.sub_le N 1) hNle))
          (mul_nonneg hv.le (minEdgeTime_nonneg hv.le))
    _ = vMax * ((conservativeSlotCount Tl ah av vMax : ℝ) * minEdgeTime ah av vMax) := by ring
    _ ≤ vMax * Tl :=
        mul_le_mul_of_nonneg_left (conservativeSlotCount_mul_minEdgeTime_le hTl hv) hv.le

/-! ### Forward Bellman Dynamic Programming (eq. (18)–(19)) -/

/-- Trajectory state sequence `s_0, s_1, ..., s_n` generated from initial state `s₀` and `n`-step
action sequence `act : Fin n → Act`. -/
def pathState {State Act : Type*} (step : State → Act → State) (s₀ : State)
    {n : ℕ} (act : Fin n → Act) (k : Fin (n + 1)) : State :=
  Fin.induction s₀ (fun i s ↦ step s (act i)) k

@[simp] lemma pathState_zero {State Act : Type*} (step : State → Act → State) (s₀ : State)
    {n : ℕ} (act : Fin n → Act) : pathState step s₀ act 0 = s₀ := Fin.induction_zero _ _
@[simp] lemma pathState_succ {State Act : Type*} (step : State → Act → State) (s₀ : State)
    {n : ℕ} (act : Fin n → Act) (k : Fin n) :
    pathState step s₀ act k.succ = step (pathState step s₀ act k.castSucc) (act k) :=
  Fin.induction_succ _ _ k

lemma pathState_snoc_castSucc {State Act : Type*} (step : State → Act → State) (s₀ : State)
    {n : ℕ} (act : Fin n → Act) (a : Act) (k : Fin (n + 1)) :
    pathState step s₀ (Fin.snoc act a) k.castSucc = pathState step s₀ act k := by
  refine Fin.induction rfl (fun i ih ↦ ?_) k
  have h1 : (i.succ : Fin (n + 1)).castSucc = i.castSucc.succ := rfl
  rw [h1, pathState_succ, pathState_succ, ih, Fin.snoc_castSucc]

lemma pathState_init {State Act : Type*} (step : State → Act → State) (s₀ : State)
    {n : ℕ} (act : Fin (n + 1) → Act) (k : Fin (n + 1)) :
    pathState step s₀ (Fin.init act) k = pathState step s₀ act k.castSucc := by
  refine Fin.induction rfl (fun i ih ↦ ?_) k
  have h1 : (i.succ : Fin (n + 1)).castSucc = i.castSucc.succ := rfl
  rw [h1, pathState_succ, pathState_succ, ih]; rfl

lemma pathState_snoc_last {State Act : Type*} (step : State → Act → State) (s₀ : State)
    {n : ℕ} (act : Fin n → Act) (a : Act) :
    pathState step s₀ (Fin.snoc act a) (Fin.last (n + 1)) =
      step (pathState step s₀ act (Fin.last n)) a := by
  rw [← Fin.succ_last, pathState_succ, pathState_snoc_castSucc, Fin.snoc_last]

/-- Total accumulated performance index `J_n(s) = Ω(s_0) + ∑_{k < n} L(s_k, a_k)` in eq. (18). -/
def pathCost {State Act : Type*} (initCost : State → WithTop ℝ)
    (step : State → Act → State) (stageCost : State → Act → WithTop ℝ)
    (s₀ : State) {n : ℕ} (act : Fin n → Act) : WithTop ℝ :=
  initCost s₀ + ∑ k : Fin n, stageCost (pathState step s₀ act k.castSucc) (act k)

lemma pathCost_def {State Act : Type*} (initCost : State → WithTop ℝ)
    (step : State → Act → State) (stageCost : State → Act → WithTop ℝ)
    (s₀ : State) {n : ℕ} (act : Fin n → Act) :
    pathCost initCost step stageCost s₀ act =
      initCost s₀ + ∑ k : Fin n, stageCost (pathState step s₀ act k.castSucc) (act k) := by
  dsimp [pathCost]
@[simp] lemma pathCost_zero {State Act : Type*} (initCost : State → WithTop ℝ)
    (step : State → Act → State) (stageCost : State → Act → WithTop ℝ)
    (s₀ : State) (act : Fin 0 → Act) :
    pathCost initCost step stageCost s₀ act = initCost s₀ := by simp [pathCost_def]

lemma pathCost_snoc {State Act : Type*} (initCost : State → WithTop ℝ)
    (step : State → Act → State) (stageCost : State → Act → WithTop ℝ)
    (s₀ : State) {n : ℕ} (act : Fin n → Act) (a : Act) :
    pathCost initCost step stageCost s₀ (Fin.snoc act a) =
      pathCost initCost step stageCost s₀ act +
        stageCost (pathState step s₀ act (Fin.last n)) a := by
  rw [pathCost_def, pathCost_def, Fin.sum_univ_castSucc, ← add_assoc]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pathState_snoc_castSucc, Fin.snoc_castSucc]
  · rw [pathState_snoc_castSucc, Fin.snoc_last]

/-- Forward Bellman value function `J_n^*(s)` in eq. (19a)–(19b) over finite state and action
spaces. -/
noncomputable def dpValue {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) : ℕ → State → WithTop ℝ
  | 0, s' => initCost s'
  | n + 1, s' =>
    Finset.univ.inf' Finset.univ_nonempty fun p : State × Act ↦
      if step p.1 p.2 = s' then dpValue initCost step stageCost n p.1 + stageCost p.1 p.2 else ⊤

@[simp] lemma dpValue_zero {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) (s' : State) :
    dpValue initCost step stageCost 0 s' = initCost s' := by dsimp [dpValue]
lemma dpValue_succ {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) (n : ℕ) (s' : State) :
    dpValue initCost step stageCost (n + 1) s' =
      Finset.univ.inf' Finset.univ_nonempty fun p : State × Act ↦
        if step p.1 p.2 = s' then dpValue initCost step stageCost n p.1 + stageCost p.1 p.2
        else ⊤ := by dsimp [dpValue]

/-- Every `n`-step path ending at `s'` has cost at least `dpValue n s'`. -/
theorem dpValue_le_pathCost {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) :
    ∀ (n : ℕ) (s₀ : State) (act : Fin n → Act),
      dpValue initCost step stageCost n (pathState step s₀ act (Fin.last n)) ≤
        pathCost initCost step stageCost s₀ act
  | 0, s₀, act => by simp
  | n + 1, s₀, act => by
    let actInit : Fin n → Act := Fin.init act; let aLast : Act := act (Fin.last n)
    have hActEq : Fin.snoc actInit aLast = act := Fin.snoc_init_self act
    have hLastState : pathState step s₀ act (Fin.last (n + 1)) =
        step (pathState step s₀ actInit (Fin.last n)) aLast := by
      rw [← Fin.succ_last, pathState_succ, pathState_init]
    rw [dpValue_succ]
    refine le_trans (Finset.inf'_le _
      (Finset.mem_univ (pathState step s₀ actInit (Fin.last n), aLast))) ?_
    simp only [hLastState.symm, ↓reduceIte, ← hActEq, pathCost_snoc]
    exact add_le_add (dpValue_le_pathCost initCost step stageCost n s₀ actInit) le_rfl

/-- Policy extraction: whenever `dpValue n s' ≠ ⊤`, there exists an `n`-step trajectory
`(s₀, act)` ending at `s'` whose total cost attains `dpValue n s'`. -/
theorem exists_optimal_path_of_ne_top {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) :
    ∀ (n : ℕ) (s' : State), dpValue initCost step stageCost n s' ≠ ⊤ →
      ∃ (s₀ : State) (act : Fin n → Act), pathState step s₀ act (Fin.last n) = s' ∧
        pathCost initCost step stageCost s₀ act = dpValue initCost step stageCost n s'
  | 0, s', _ => ⟨s', Fin.elim0, rfl, by simp⟩
  | n + 1, s', hNeTop => by
    obtain ⟨⟨sMid, aLast⟩, _, hMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : State × Act ↦
        if step p.1 p.2 = s' then dpValue initCost step stageCost n p.1 + stageCost p.1 p.2 else ⊤)
    have hStep : step sMid aLast = s' := by
      by_contra hNot; apply hNeTop
      rw [dpValue_succ, hMin, ite_eq_right_iff.mpr (fun h ↦ False.elim (hNot h))]
    have hPrevNeTop : dpValue initCost step stageCost n sMid ≠ ⊤ := by
      intro hTop; apply hNeTop
      rw [dpValue_succ, hMin, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hStep)), hTop, top_add]
    obtain ⟨s₀, actInit, hEnd, hCost⟩ :=
      exists_optimal_path_of_ne_top initCost step stageCost n sMid hPrevNeTop
    refine ⟨s₀, Fin.snoc actInit aLast, by rw [pathState_snoc_last, hEnd, hStep], ?_⟩
    rw [pathCost_snoc, hEnd, hCost, dpValue_succ, hMin,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hStep))]

/-- Bellman Optimality Theorem (eq. (19)): `dpValue n s'` is the greatest lower bound of path
costs over all `n`-step trajectories ending at `s'`. -/
theorem dpValue_isGLB_pathCost {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) (n : ℕ) (s' : State) :
    IsGLB ({ c : WithTop ℝ | ∃ (s₀ : State) (act : Fin n → Act),
      pathState step s₀ act (Fin.last n) = s' ∧
      pathCost initCost step stageCost s₀ act = c } : Set (WithTop ℝ))
      (dpValue initCost step stageCost n s') := by
  refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hc with ⟨s₀, act, rfl, rfl⟩; exact dpValue_le_pathCost initCost step stageCost n s₀ act
  · by_cases hTop : dpValue initCost step stageCost n s' = ⊤
    · rw [hTop]; exact le_top
    · obtain ⟨s₀, act, hEnd, hCost⟩ :=
        exists_optimal_path_of_ne_top initCost step stageCost n s' hTop
      rw [← hCost]; exact hb ⟨s₀, act, hEnd, rfl⟩

/-- Minimum terminal objective over states satisfying `isTerminal` (e.g., `v[N_l] = x_t`). -/
noncomputable def terminalOptValue {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) (n : ℕ)
    (isTerminal : State → Prop) [DecidablePred isTerminal] : WithTop ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun s : State ↦
    if isTerminal s then dpValue initCost step stageCost n s else ⊤

/-- Optimal terminal trajectory extraction: whenever `terminalOptValue ≠ ⊤`, there exists a
trajectory ending in `isTerminal` that attains `terminalOptValue`. -/
theorem exists_optimal_terminal_path_of_ne_top {State Act : Type*}
    [Fintype State] [DecidableEq State] [Nonempty State] [Fintype Act] [Nonempty Act]
    (initCost : State → WithTop ℝ) (step : State → Act → State)
    (stageCost : State → Act → WithTop ℝ) (n : ℕ)
    (isTerminal : State → Prop) [DecidablePred isTerminal]
    (hNeTop : terminalOptValue initCost step stageCost n isTerminal ≠ ⊤) :
    ∃ (s₀ : State) (act : Fin n → Act), isTerminal (pathState step s₀ act (Fin.last n)) ∧
      pathCost initCost step stageCost s₀ act =
        terminalOptValue initCost step stageCost n isTerminal := by
  obtain ⟨sTerm, _, hMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : State ↦ if isTerminal s then dpValue initCost step stageCost n s else ⊤)
  have hTerm : isTerminal sTerm := by
    by_contra hNot; apply hNeTop
    rw [terminalOptValue, hMin, ite_eq_right_iff.mpr (fun h ↦ False.elim (hNot h))]
  have hValNeTop : dpValue initCost step stageCost n sTerm ≠ ⊤ := by
    intro hTop; apply hNeTop
    rw [terminalOptValue, hMin, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hTerm)), hTop]
  obtain ⟨s₀, act, hEnd, hCost⟩ :=
    exists_optimal_path_of_ne_top initCost step stageCost n sTerm hValNeTop
  refine ⟨s₀, act, by rw [hEnd]; exact hTerm, ?_⟩
  rw [hCost, terminalOptValue, hMin, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hTerm))]

/-- Forward Bellman state-action-time step count `(N - 1) · |V| · |Π|` and bound `≤ |V| · |Π| · N`
matching Section III-C. -/
def dpEvalCount (cardV cardPi N : ℕ) : ℕ := (N - 1) * cardV * cardPi

theorem dpEvalCount_le (cardV cardPi N : ℕ) : dpEvalCount cardV cardPi N ≤ cardV * cardPi * N := by
  dsimp [dpEvalCount]
  calc (N - 1) * cardV * cardPi = cardV * cardPi * (N - 1) := by ring
    _ ≤ cardV * cardPi * N := Nat.mul_le_mul_left _ (Nat.sub_le N 1)

/-! ### Gram-Augmented Markov State and Connection to `IsValidLearningTrajectory` -/

/-- Markov state `(v, G_LoS, G_NLoS)` augmenting 3D position `v` with accumulated `2 × 2` LoS and
NLoS Gram matrices `Ā_{s,n}^T Ā_{s,n}` so stage costs `L[n+1]` are Markovian. -/
@[ext]
structure LearningMarkovState : Type where
  /-- Current 3D UAV position `v_n ∈ ℝ³`. -/
  pos : EuclideanSpace ℝ (Fin 3)
  /-- Accumulated `2 × 2` LoS Fisher information / Gram matrix `Ā_{LoS,n}^T Ā_{LoS,n}`. -/
  gramLos : Matrix (Fin 2) (Fin 2) ℝ
  /-- Accumulated `2 × 2` NLoS Fisher information / Gram matrix `Ā_{NLoS,n}^T Ā_{NLoS,n}`. -/
  gramNlos : Matrix (Fin 2) (Fin 2) ℝ

/-- Single-slot Gram update `(m, A)` collected during a transition `v → vNext`. -/
abbrev SlotDesignBlock := Σ m : ℕ, Matrix (Fin m) (Fin 2) ℝ

/-- Markov transition updating position via `uavNextPos` and accumulating `A_s^T A_s` into both
segment Gram matrices. -/
noncomputable def learningMarkovStep (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s : LearningMarkovState) (a : DiscreteAction) : LearningMarkovState :=
  let vNext := uavNextPos s.pos (a.toControl ah av)
  let bLos := losBlock s.pos vNext; let bNlos := nlosBlock s.pos vNext
  { pos := vNext, gramLos := s.gramLos + bLos.2ᵀ * bLos.2,
    gramNlos := s.gramNlos + bNlos.2ᵀ * bNlos.2 }

lemma learningMarkovStep_pos (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s : LearningMarkovState) (a : DiscreteAction) :
    (learningMarkovStep ah av losBlock nlosBlock s a).pos =
      uavNextPos s.pos (a.toControl ah av) := by
  cases s
  dsimp [learningMarkovStep]

/-- Initial cost `Ω(s_0)` in eq. (18): `e_LoS[0] + κ e_NLoS[0]` when `s_0.pos = x_b` and `⊤`
otherwise. -/
noncomputable def learningMarkovInitCost (kappa : ℝ) (xb : EuclideanSpace ℝ (Fin 3))
    (s : LearningMarkovState) : WithTop ℝ := by
  classical
  exact if s.pos = xb then segmentError s.gramLos + (kappa : ℝ) * segmentError s.gramNlos else ⊤

/-- Stage cost `L[n+1] = -(r_LoS[n+1] + κ r_NLoS[n+1])` in eq. (16)–(19) on the Gram-augmented
Markov state. -/
noncomputable def learningMarkovStageCost (kappa ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s : LearningMarkovState) (a : DiscreteAction) : WithTop ℝ :=
  let vNext := uavNextPos s.pos (a.toControl ah av)
  ((-(slotErrorImprovement s.gramLos (losBlock s.pos vNext).2 +
      kappa * slotErrorImprovement s.gramNlos (nlosBlock s.pos vNext).2) : ℝ) : WithTop ℝ)

/-- Every feasible `LearningMarkovState` DP path satisfying boundary conditions `s_0.pos = x_b`,
`s_{N-1}.pos = x_t`, and altitude bounds `[h_min, h_max]` yields a valid continuous learning
trajectory `IsValidLearningTrajectory` with `rhoMax = √(2 a_h^2 + a_v^2)`. -/
theorem learningMarkovPath_isValidLearningTrajectory {N : ℕ} (hN : 0 < N)
    {hMin hMax ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av) (xb xt : EuclideanSpace ℝ (Fin 3))
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (act : Fin (N - 1) → DiscreteAction)
    (hStart : s₀.pos = xb)
    (hEnd : (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act
      (Fin.last (N - 1))).pos = xt)
    (hAlt : ∀ k : Fin N,
      let v := (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act
        ⟨k.1, by omega⟩).pos
      hMin ≤ v 2 ∧ v 2 ≤ hMax) :
    IsValidLearningTrajectory hN hMin hMax (maxGridStep ah av) xb xt
      (fun k : Fin N ↦
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act ⟨k.1, by omega⟩).pos)
      (fun n : Fin (N - 1) ↦ (act n).toControl ah av) := by
  rw [isValidLearningTrajectory_def]; refine ⟨?_, ?_, hAlt, ?_⟩
  · simpa [pathState_zero] using hStart
  · have hLastIdx : (⟨N - 1, by omega⟩ : Fin ((N - 1) + 1)) = Fin.last (N - 1) := by ext; rfl
    simpa [hLastIdx] using hEnd
  · intro n; refine ⟨DiscreteAction.toControl_admissible hah hav (act n), ?_⟩
    have hIdxSucc : (⟨n.1 + 1, by omega⟩ : Fin ((N - 1) + 1)) = n.succ := by ext; rfl
    have hIdxCast : (⟨n.1, by omega⟩ : Fin ((N - 1) + 1)) = n.castSucc := by ext; rfl
    rw [hIdxSucc, hIdxCast, pathState_succ, learningMarkovStep_pos]

private lemma learningMarkovStep_posDef {ah av : ℝ}
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    {s : LearningMarkovState} (hPdLos : s.gramLos.PosDef) (hPdNlos : s.gramNlos.PosDef)
    (a : DiscreteAction) :
    (learningMarkovStep ah av losBlock nlosBlock s a).gramLos.PosDef ∧
      (learningMarkovStep ah av losBlock nlosBlock s a).gramNlos.PosDef := by
  dsimp [learningMarkovStep]
  exact ⟨posDef_add_trans_mul_self hPdLos _, posDef_add_trans_mul_self hPdNlos _⟩

private lemma learningMarkovStep_telescopes {kappa ah av : ℝ}
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s : LearningMarkovState) (a : DiscreteAction)
    (hPdLos : s.gramLos.PosDef) (hPdNlos : s.gramNlos.PosDef) :
    (segmentError s.gramLos + (kappa : ℝ) * segmentError s.gramNlos) +
        learningMarkovStageCost kappa ah av losBlock nlosBlock s a =
      segmentError (learningMarkovStep ah av losBlock nlosBlock s a).gramLos +
        (kappa : ℝ) * segmentError (learningMarkovStep ah av losBlock nlosBlock s a).gramNlos := by
  obtain ⟨hPdNextLos, hPdNextNlos⟩ :=
    learningMarkovStep_posDef (ah := ah) (av := av) losBlock nlosBlock hPdLos hPdNlos a
  let vNext := uavNextPos s.pos (a.toControl ah av)
  have hLos := trace_inv_add_trans_mul_self hPdLos (losBlock s.pos vNext).2
  have hNlos := trace_inv_add_trans_mul_self hPdNlos (nlosBlock s.pos vNext).2
  simp only [segmentError_of_posDef hPdLos, segmentError_of_posDef hPdNlos,
    segmentError_of_posDef hPdNextLos, segmentError_of_posDef hPdNextNlos]
  dsimp [learningMarkovStageCost, learningMarkovStep, vNext] at hLos hNlos ⊢
  norm_cast
  linear_combination -hLos - kappa * hNlos

/-- Telescoping identity eq. (14)–(15) / (18): when `s_0.pos = x_b` and the initial Gram matrices
are positive definite (`G_LoS,0 > 0`, `G_NLoS,0 > 0`), positive definiteness propagates along every
discrete action sequence and the accumulated DP path cost equals `e_LoS[N-1] + κ e_NLoS[N-1]`. -/
theorem learningMarkovCost_telescopes {kappa ah av : ℝ}
    (xb : EuclideanSpace ℝ (Fin 3))
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (hStart : s₀.pos = xb)
    (hPdLos₀ : s₀.gramLos.PosDef) (hPdNlos₀ : s₀.gramNlos.PosDef) :
    ∀ (n : ℕ) (act : Fin n → DiscreteAction),
      (∀ k : Fin (n + 1),
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k).gramLos.PosDef ∧
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k).gramNlos.PosDef) ∧
      pathCost (learningMarkovInitCost kappa xb) (learningMarkovStep ah av losBlock nlosBlock)
        (learningMarkovStageCost kappa ah av losBlock nlosBlock) s₀ act =
        segmentError
          (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act (Fin.last n)).gramLos +
        (kappa : ℝ) * segmentError
          (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act (Fin.last n)).gramNlos
  | 0, act => by
    refine ⟨fun k ↦ ?_, by simp [pathCost_zero, learningMarkovInitCost, hStart]⟩
    fin_cases k; simpa [pathState_zero] using ⟨hPdLos₀, hPdNlos₀⟩
  | n + 1, act => by
    let stepFn := learningMarkovStep ah av losBlock nlosBlock
    let actInit : Fin n → DiscreteAction := Fin.init act
    let aLast : DiscreteAction := act (Fin.last n)
    have hActEq : Fin.snoc actInit aLast = act := Fin.snoc_init_self act
    obtain ⟨hPdIH, hCostIH⟩ := learningMarkovCost_telescopes (kappa := kappa) xb losBlock nlosBlock
      s₀ hStart hPdLos₀ hPdNlos₀ n actInit
    let sMid := pathState stepFn s₀ actInit (Fin.last n)
    obtain ⟨hPdMidLos, hPdMidNlos⟩ := hPdIH (Fin.last n)
    obtain ⟨hPdLastLos, hPdLastNlos⟩ :=
      learningMarkovStep_posDef (ah := ah) (av := av) losBlock nlosBlock hPdMidLos hPdMidNlos aLast
    refine ⟨fun k ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [← hActEq, pathState_snoc_last]; exact ⟨hPdLastLos, hPdLastNlos⟩
      · rw [← hActEq, pathState_snoc_castSucc]; exact hPdIH i
    · rw [← hActEq, pathCost_snoc, hCostIH, pathState_snoc_last]
      exact learningMarkovStep_telescopes losBlock nlosBlock sMid aLast hPdMidLos hPdMidNlos

/-! ### Finite Reachable Markov DP Bridge and Raw-Vertex Counterexample -/

private noncomputable def lmsDecEq : DecidableEq LearningMarkovState := Classical.decEq _

/-- Finite set of `LearningMarkovState`s reachable from `s₀` in at most `k` discrete actions. -/
noncomputable def reachableMarkovStates (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) : ℕ → Finset LearningMarkovState
  | 0 => {s₀}
  | k + 1 =>
    let _ := lmsDecEq
    let prev := reachableMarkovStates ah av losBlock nlosBlock s₀ k
    prev ∪ prev.biUnion fun s ↦
      Finset.univ.image (learningMarkovStep ah av losBlock nlosBlock s)

lemma mem_reachableMarkovStates_self (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) :
    ∀ k : ℕ, s₀ ∈ reachableMarkovStates ah av losBlock nlosBlock s₀ k
  | 0 => by simp [reachableMarkovStates]
  | k + 1 => by
    let _ := lmsDecEq
    dsimp [reachableMarkovStates]
    exact Finset.mem_union_left _ (mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ k)

lemma reachableMarkovStates_mono (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) {m n : ℕ} (hmn : m ≤ n) :
    reachableMarkovStates ah av losBlock nlosBlock s₀ m ⊆
      reachableMarkovStates ah av losBlock nlosBlock s₀ n := by
  induction hmn with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih =>
    let _ := lmsDecEq
    exact ih.trans (by dsimp [reachableMarkovStates]; exact Finset.subset_union_left)

lemma learningMarkovStep_mem_reachableMarkovStates (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) {k : ℕ} {s : LearningMarkovState}
    (hs : s ∈ reachableMarkovStates ah av losBlock nlosBlock s₀ k) (a : DiscreteAction) :
    learningMarkovStep ah av losBlock nlosBlock s a ∈
      reachableMarkovStates ah av losBlock nlosBlock s₀ (k + 1) := by
  let _ := lmsDecEq
  dsimp [reachableMarkovStates]
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)

lemma pathState_learningMarkovStep_mem (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) {n M : ℕ} (hnM : n ≤ M) (act : Fin n → DiscreteAction) :
    ∀ k : Fin (n + 1),
      pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k ∈
        reachableMarkovStates ah av losBlock nlosBlock s₀ M := by
  have hStep : ∀ k : Fin (n + 1),
      pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k ∈
        reachableMarkovStates ah av losBlock nlosBlock s₀ k.1 := by
    refine Fin.induction ?_ ?_
    · simpa [pathState_zero] using mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ 0
    · intro i hi
      rw [pathState_succ]
      exact learningMarkovStep_mem_reachableMarkovStates ah av losBlock nlosBlock s₀ hi (act i)
  intro k
  exact reachableMarkovStates_mono ah av losBlock nlosBlock s₀ (by omega) (hStep k)

/-- Finite subtype of `LearningMarkovState`s reachable from `s₀` within `M` discrete steps,
serving as the finite Markov state space `V` in Section III-C. -/
abbrev ReachableMarkovState (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (M : ℕ) : Type :=
  ↥(reachableMarkovStates ah av losBlock nlosBlock s₀ M)

/-- Transition function on `ReachableMarkovState` agreeing with `learningMarkovStep` whenever the
successor state remains inside the `M`-step reachable set. -/
noncomputable def reachableMarkovStep (ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (M : ℕ)
    (s : ReachableMarkovState ah av losBlock nlosBlock s₀ M) (a : DiscreteAction) :
    ReachableMarkovState ah av losBlock nlosBlock s₀ M := by
  classical
  let sNext := learningMarkovStep ah av losBlock nlosBlock s.1 a
  exact if h : sNext ∈ reachableMarkovStates ah av losBlock nlosBlock s₀ M then ⟨sNext, h⟩ else s

/-- Initial DP cost `Ω(s)` on `ReachableMarkovState` enforcing `s = s₀` and altitude bounds
`hMin ≤ s.pos 2 ≤ hMax`. -/
noncomputable def reachableMarkovInitCost (kappa hMin hMax ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (M : ℕ)
    (s : ReachableMarkovState ah av losBlock nlosBlock s₀ M) : WithTop ℝ := by
  classical
  exact if s.1 = s₀ ∧ hMin ≤ s.1.pos 2 ∧ s.1.pos 2 ≤ hMax then
    totalLearningObjective kappa s.1.gramLos s.1.gramNlos
  else ⊤

/-- Stage DP cost `L(s, a)` on `ReachableMarkovState` enforcing altitude bounds
`hMin ≤ vNext 2 ≤ hMax` and `M`-step reachability of the successor state. -/
noncomputable def reachableMarkovStageCost (kappa hMin hMax ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (M : ℕ)
    (s : ReachableMarkovState ah av losBlock nlosBlock s₀ M) (a : DiscreteAction) : WithTop ℝ := by
  classical
  let sNext := learningMarkovStep ah av losBlock nlosBlock s.1 a
  exact if hMin ≤ sNext.pos 2 ∧ sNext.pos 2 ≤ hMax ∧
      sNext ∈ reachableMarkovStates ah av losBlock nlosBlock s₀ M then
    learningMarkovStageCost kappa ah av losBlock nlosBlock s.1 a
  else ⊤

/-- Forward Bellman terminal optimum `terminalOptValue` instantiated directly on the finite
reachable Markov state space `ReachableMarkovState ... s₀ (N - 1)` with terminal condition
`s.pos = xt` and altitude bounds `[hMin, hMax]`. -/
noncomputable def learningDPTerminalOpt (kappa hMin hMax ah av : ℝ)
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (N : ℕ) (xt : EuclideanSpace ℝ (Fin 3)) : WithTop ℝ :=
  let _ : DecidableEq (ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1)) :=
    Classical.decEq _
  let _ : Nonempty (ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1)) :=
    ⟨⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ (N - 1)⟩⟩
  let _ : DecidablePred (fun s : ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1) ↦
      s.1.pos = xt) := Classical.decPred _
  terminalOptValue
    (reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ (N - 1))
    (reachableMarkovStep ah av losBlock nlosBlock s₀ (N - 1))
    (reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ (N - 1))
    (N - 1)
    (fun s ↦ s.1.pos = xt)

private lemma reachableMarkovPath_val_eq {ah av : ℝ}
    {losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock}
    {s₀ : LearningMarkovState} {n M : ℕ} (hnM : n ≤ M) (act : Fin n → DiscreteAction) :
    let t₀ : ReachableMarkovState ah av losBlock nlosBlock s₀ M :=
      ⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ M⟩
    ∀ k : Fin (n + 1),
      (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act k).1 =
        pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k := by
  intro t₀
  refine Fin.induction ?_ ?_
  · simp [pathState_zero, t₀]
  · intro i hi
    have hMem := pathState_learningMarkovStep_mem ah av losBlock nlosBlock s₀ hnM act i.succ
    rw [pathState_succ] at hMem
    rw [pathState_succ, pathState_succ]
    dsimp [reachableMarkovStep]; classical
    rw [hi]; simp [hMem]

private lemma reachableMarkovPathCost_eq {kappa hMin hMax ah av : ℝ}
    {losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock}
    {s₀ : LearningMarkovState} {n M : ℕ} (hnM : n ≤ M) (act : Fin n → DiscreteAction)
    (hAlt : ∀ k : Fin (n + 1),
      let v := (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k).pos
      hMin ≤ v 2 ∧ v 2 ≤ hMax) :
    let t₀ : ReachableMarkovState ah av losBlock nlosBlock s₀ M :=
      ⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ M⟩
    pathCost (reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ M)
      (reachableMarkovStep ah av losBlock nlosBlock s₀ M)
      (reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ M) t₀ act =
      pathCost (learningMarkovInitCost kappa s₀.pos)
        (learningMarkovStep ah av losBlock nlosBlock)
        (learningMarkovStageCost kappa ah av losBlock nlosBlock) s₀ act := by
  intro t₀
  have hVal := reachableMarkovPath_val_eq (ah := ah) (av := av)
    (losBlock := losBlock) (nlosBlock := nlosBlock) (s₀ := s₀) hnM act
  have h0 := hAlt 0; rw [pathState_zero] at h0
  rw [pathCost_def, pathCost_def]
  have hInit : reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ M t₀ =
      learningMarkovInitCost kappa s₀.pos s₀ := by
    dsimp [reachableMarkovInitCost, learningMarkovInitCost, t₀]
    classical
    simp [h0.1, h0.2, totalLearningObjective_def]
  rw [hInit]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hValI := hVal i.castSucc
  have hMemSucc := pathState_learningMarkovStep_mem ah av losBlock nlosBlock s₀ hnM act i.succ
  have hAltSucc := hAlt i.succ
  rw [pathState_succ] at hMemSucc hAltSucc
  dsimp [reachableMarkovStageCost]; classical
  rw [hValI]
  simp [hAltSucc.1, hAltSucc.2, hMemSucc]

private lemma reachableMarkovPathCost_ne_top_elim {kappa hMin hMax ah av : ℝ}
    {losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock}
    {s₀ : LearningMarkovState} {n M : ℕ}
    {t₀ : ReachableMarkovState ah av losBlock nlosBlock s₀ M} {act : Fin n → DiscreteAction}
    (hNeTop : pathCost (reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ M)
      (reachableMarkovStep ah av losBlock nlosBlock s₀ M)
      (reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ M) t₀ act ≠ ⊤) :
    t₀.1 = s₀ ∧
      (∀ k : Fin (n + 1),
        (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act k).1 =
          pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k) ∧
      (∀ k : Fin (n + 1),
        let v := (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k).pos
        hMin ≤ v 2 ∧ v 2 ≤ hMax) := by
  rw [pathCost_def] at hNeTop
  have hInitNeTop : reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ M t₀ ≠ ⊤ :=
    fun hTop ↦ hNeTop (by rw [hTop, top_add])
  have hStageNeTop : ∀ i : Fin n,
      reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ M
        (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act i.castSucc)
        (act i) ≠ ⊤ := by
    intro i hTop
    apply hNeTop
    have hSumTop : (∑ k : Fin n,
        reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ M
          (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act k.castSucc)
          (act k)) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hTop, top_add]
    rw [hSumTop, add_top]
  have ht0 : t₀.1 = s₀ ∧ hMin ≤ t₀.1.pos 2 ∧ t₀.1.pos 2 ≤ hMax := by
    by_contra hNot
    apply hInitNeTop
    dsimp [reachableMarkovInitCost]; classical
    simp [hNot]
  have hPath : ∀ k : Fin (n + 1),
      (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act k).1 =
        pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k ∧
      (let v := (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k).pos
       hMin ≤ v 2 ∧ v 2 ≤ hMax) := by
    refine Fin.induction ?_ ?_
    · rw [pathState_zero, pathState_zero]; exact ⟨ht0.1, by rw [← ht0.1]; exact ht0.2⟩
    · intro i hi
      have hStageI := hStageNeTop i
      have hCond : hMin ≤ (learningMarkovStep ah av losBlock nlosBlock
          (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act i.castSucc).1
          (act i)).pos 2 ∧
          (learningMarkovStep ah av losBlock nlosBlock
            (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act i.castSucc).1
            (act i)).pos 2 ≤ hMax ∧
          learningMarkovStep ah av losBlock nlosBlock
            (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act i.castSucc).1
            (act i) ∈ reachableMarkovStates ah av losBlock nlosBlock s₀ M := by
        by_contra hNot
        apply hStageI
        dsimp [reachableMarkovStageCost]; classical
        simp [hNot]
      rw [pathState_succ, pathState_succ]
      refine ⟨?_, ?_⟩
      · dsimp [reachableMarkovStep]
        classical
        have hMemI : learningMarkovStep ah av losBlock nlosBlock
            (pathState (reachableMarkovStep ah av losBlock nlosBlock s₀ M) t₀ act i.castSucc).1
            (act i) ∈ reachableMarkovStates ah av losBlock nlosBlock s₀ M := hCond.2.2
        rw [hi.1] at hMemI
        simp [hi.1, hMemI]
      · dsimp only; rw [← hi.1]; exact ⟨hCond.1, hCond.2.1⟩
  exact ⟨ht0.1, fun k ↦ (hPath k).1, fun k ↦ (hPath k).2⟩

/-- **Instantiated Bellman Optimality Theorem for Learning Trajectory Design (Section III-C,
eq. (18)–(19))**: on the finite reachable Markov state space `ReachableMarkovState ... s₀ (N - 1)`
with positive-definite initial Gram matrices (`s₀.gramLos.PosDef`, `s₀.gramNlos.PosDef`),
`learningDPTerminalOpt` (computed by `terminalOptValue` / `dpValue`) is the exact greatest lower
bound of `totalLearningObjective` (`e_LoS[N-1] + κ e_NLoS[N-1]`) over all discrete action sequences
inducing valid learning trajectories (`IsValidLearningTrajectory`). -/
theorem learningDP_isGLB_objective {N : ℕ} (hN : 0 < N)
    {kappa hMin hMax ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av)
    (xb xt : EuclideanSpace ℝ (Fin 3))
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (hStart : s₀.pos = xb)
    (hPdLos₀ : s₀.gramLos.PosDef) (hPdNlos₀ : s₀.gramNlos.PosDef) :
    IsGLB ({ c : WithTop ℝ | ∃ act : Fin (N - 1) → DiscreteAction,
      IsValidLearningTrajectory hN hMin hMax (maxGridStep ah av) xb xt
        (fun k : Fin N ↦
          (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act ⟨k.1, by omega⟩).pos)
        (fun n : Fin (N - 1) ↦ (act n).toControl ah av) ∧
      totalLearningObjective kappa
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act (Fin.last (N - 1))).gramLos
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act (Fin.last (N - 1))).gramNlos
        = c } : Set (WithTop ℝ))
      (learningDPTerminalOpt kappa hMin hMax ah av losBlock nlosBlock s₀ N xt) := by
  let _ : DecidableEq (ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1)) :=
    Classical.decEq _
  let _ : Nonempty (ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1)) :=
    ⟨⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ (N - 1)⟩⟩
  let _ : DecidablePred (fun s : ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1) ↦
      s.1.pos = xt) := Classical.decPred _
  let stepR := reachableMarkovStep ah av losBlock nlosBlock s₀ (N - 1)
  let initR := reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ (N - 1)
  let stageR := reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ (N - 1)
  let t₀ : ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1) :=
    ⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ (N - 1)⟩
  refine ⟨fun c hc ↦ ?_, fun b hb ↦ ?_⟩
  · rcases hc with ⟨act, hValid, rfl⟩
    have hAlt : ∀ k : Fin ((N - 1) + 1),
        let v := (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act k).pos
        hMin ≤ v 2 ∧ v 2 ≤ hMax := by
      intro k
      have hk : k.1 < N := by omega
      exact hValid.2.2.1 ⟨k.1, hk⟩
    have hEnd : (pathState stepR t₀ act (Fin.last (N - 1))).1.pos = xt := by
      rw [reachableMarkovPath_val_eq (le_refl (N - 1)) act (Fin.last (N - 1))]
      simpa only [Fin.last] using hValid.2.1
    have hCostEq := reachableMarkovPathCost_eq (kappa := kappa) (le_refl (N - 1)) act hAlt
    have hTel := (learningMarkovCost_telescopes (kappa := kappa) (ah := ah) (av := av)
      s₀.pos losBlock nlosBlock s₀ rfl hPdLos₀ hPdNlos₀ (N - 1) act).2
    have hLeDp : terminalOptValue initR stepR stageR (N - 1) (fun s ↦ s.1.pos = xt) ≤
        dpValue initR stepR stageR (N - 1) (pathState stepR t₀ act (Fin.last (N - 1))) := by
      rw [terminalOptValue]
      refine le_trans (Finset.inf'_le _
        (Finset.mem_univ (pathState stepR t₀ act (Fin.last (N - 1))))) ?_
      simp [hEnd]
    have hDpLePath := dpValue_le_pathCost initR stepR stageR (N - 1) t₀ act
    change terminalOptValue initR stepR stageR (N - 1) (fun s ↦ s.1.pos = xt) ≤ _
    rw [totalLearningObjective_def, ← hTel, ← hCostEq]
    exact hLeDp.trans hDpLePath
  · by_cases hTop : learningDPTerminalOpt kappa hMin hMax ah av losBlock nlosBlock s₀ N xt = ⊤
    · rw [hTop]; exact le_top
    · obtain ⟨t₁, act, hTerm, hCost⟩ :=
        exists_optimal_terminal_path_of_ne_top initR stepR stageR (N - 1) (fun s ↦ s.1.pos = xt)
          hTop
      have hNeTopPath : pathCost initR stepR stageR t₁ act ≠ ⊤ := by rw [hCost]; exact hTop
      obtain ⟨ht1, hVal, hAlt⟩ := reachableMarkovPathCost_ne_top_elim hNeTopPath
      have hEnd : (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act
          (Fin.last (N - 1))).pos = xt := by
        rw [← hVal (Fin.last (N - 1))]; exact hTerm
      have hValid := learningMarkovPath_isValidLearningTrajectory hN hah hav xb xt
        losBlock nlosBlock s₀ act hStart hEnd fun k ↦ hAlt ⟨k.1, by omega⟩
      have hCostEq := reachableMarkovPathCost_eq (kappa := kappa) (le_refl (N - 1)) act hAlt
      have hTel := (learningMarkovCost_telescopes (kappa := kappa) (ah := ah) (av := av)
        s₀.pos losBlock nlosBlock s₀ rfl hPdLos₀ hPdNlos₀ (N - 1) act).2
      have ht1Eq : t₁ = t₀ := Subtype.ext ht1
      rw [ht1Eq, hCostEq, hTel, ← totalLearningObjective_def] at hCost
      exact (hb ⟨act, hValid, rfl⟩).trans_eq hCost

/-- **Optimal Learning Trajectory Extraction (Section III-C, eq. (18)–(19))**: whenever at least
one discrete action sequence yields a valid learning trajectory from `s₀` to `xt` within
`[hMin, hMax]` (equivalently `learningDPTerminalOpt ≠ ⊤`), forward Bellman dynamic programming
extracts an optimal action sequence `act*` whose trajectory satisfies `IsValidLearningTrajectory`
and attains `learningDPTerminalOpt`. -/
theorem learningDP_exists_optimal_trajectory {N : ℕ} (hN : 0 < N)
    {kappa hMin hMax ah av : ℝ} (hah : 0 ≤ ah) (hav : 0 ≤ av)
    (xb xt : EuclideanSpace ℝ (Fin 3))
    (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
    (s₀ : LearningMarkovState) (hStart : s₀.pos = xb)
    (hPdLos₀ : s₀.gramLos.PosDef) (hPdNlos₀ : s₀.gramNlos.PosDef)
    (hFeas : ∃ act₀ : Fin (N - 1) → DiscreteAction,
      IsValidLearningTrajectory hN hMin hMax (maxGridStep ah av) xb xt
        (fun k : Fin N ↦
          (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act₀ ⟨k.1, by omega⟩).pos)
        (fun n : Fin (N - 1) ↦ (act₀ n).toControl ah av)) :
    ∃ actStar : Fin (N - 1) → DiscreteAction,
      IsValidLearningTrajectory hN hMin hMax (maxGridStep ah av) xb xt
        (fun k : Fin N ↦
          (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ actStar ⟨k.1, by omega⟩).pos)
        (fun n : Fin (N - 1) ↦ (actStar n).toControl ah av) ∧
      totalLearningObjective kappa
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ actStar
          (Fin.last (N - 1))).gramLos
        (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ actStar
          (Fin.last (N - 1))).gramNlos =
        learningDPTerminalOpt kappa hMin hMax ah av losBlock nlosBlock s₀ N xt := by
  let _ : DecidableEq (ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1)) :=
    Classical.decEq _
  let _ : Nonempty (ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1)) :=
    ⟨⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ (N - 1)⟩⟩
  let _ : DecidablePred (fun s : ReachableMarkovState ah av losBlock nlosBlock s₀ (N - 1) ↦
      s.1.pos = xt) := Classical.decPred _
  obtain ⟨act₀, hValid₀⟩ := hFeas
  have hGLB := learningDP_isGLB_objective hN (kappa := kappa) (hMin := hMin) (hMax := hMax)
    hah hav xb xt losBlock nlosBlock s₀ hStart hPdLos₀ hPdNlos₀
  have hPdEnd := (learningMarkovCost_telescopes (kappa := kappa) (ah := ah) (av := av)
    s₀.pos losBlock nlosBlock s₀ rfl hPdLos₀ hPdNlos₀ (N - 1) act₀).1 (Fin.last (N - 1))
  have hFinVal : totalLearningObjective kappa
      (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act₀ (Fin.last (N - 1))).gramLos
      (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ act₀
        (Fin.last (N - 1))).gramNlos ≠ ⊤ := by
    rw [totalLearningObjective_def, segmentError_of_posDef hPdEnd.1,
      segmentError_of_posDef hPdEnd.2]
    norm_cast
    exact WithTop.coe_ne_top
  have hNeTop : learningDPTerminalOpt kappa hMin hMax ah av losBlock nlosBlock s₀ N xt ≠ ⊤ := by
    intro hTop
    have hLe := hGLB.1 ⟨act₀, hValid₀, rfl⟩
    rw [hTop] at hLe
    exact hFinVal (top_le_iff.mp hLe)
  let stepR := reachableMarkovStep ah av losBlock nlosBlock s₀ (N - 1)
  let initR := reachableMarkovInitCost kappa hMin hMax ah av losBlock nlosBlock s₀ (N - 1)
  let stageR := reachableMarkovStageCost kappa hMin hMax ah av losBlock nlosBlock s₀ (N - 1)
  obtain ⟨t₁, actStar, hTerm, hCost⟩ :=
    exists_optimal_terminal_path_of_ne_top initR stepR stageR (N - 1) (fun s ↦ s.1.pos = xt) hNeTop
  have hNeTopPath : pathCost initR stepR stageR t₁ actStar ≠ ⊤ := by rw [hCost]; exact hNeTop
  obtain ⟨ht1, hVal, hAlt⟩ := reachableMarkovPathCost_ne_top_elim hNeTopPath
  have hEnd : (pathState (learningMarkovStep ah av losBlock nlosBlock) s₀ actStar
      (Fin.last (N - 1))).pos = xt := by
    rw [← hVal (Fin.last (N - 1))]; exact hTerm
  have hValidStar := learningMarkovPath_isValidLearningTrajectory hN hah hav xb xt
    losBlock nlosBlock s₀ actStar hStart hEnd fun k ↦ hAlt ⟨k.1, by omega⟩
  have hCostEq := reachableMarkovPathCost_eq (kappa := kappa) (le_refl (N - 1)) actStar hAlt
  have hTel := (learningMarkovCost_telescopes (kappa := kappa) (ah := ah) (av := av)
    s₀.pos losBlock nlosBlock s₀ rfl hPdLos₀ hPdNlos₀ (N - 1) actStar).2
  have ht1Eq : t₁ = ⟨s₀, mem_reachableMarkovStates_self ah av losBlock nlosBlock s₀ (N - 1)⟩ :=
    Subtype.ext ht1
  refine ⟨actStar, hValidStar, ?_⟩
  rw [totalLearningObjective_def, ← hTel, ← hCostEq, ← ht1Eq, hCost]
  rfl

private lemma posDef_diag2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [star_trivial, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, mul_zero, add_zero, zero_add]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Finsupp.ext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1
    · have h0p : 0 < v 0 * a * v 0 := by nlinarith [sq_pos_of_ne_zero h0]
      have h1nn : 0 ≤ v 1 * b * v 1 := by nlinarith [sq_nonneg (v 1)]
      linarith
    · have h0nn : 0 ≤ v 0 * a * v 0 := by nlinarith [sq_nonneg (v 0)]
      have h1p : 0 < v 1 * b * v 1 := by nlinarith [sq_pos_of_ne_zero h1]
      linarith

private lemma inv_diag2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![a⁻¹, 0; 0, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

/-- **Non-vacuity witness for the instantiated learning DP
(`learningDP_exists_optimal_trajectory`)**: exhibits a non-degenerate `N = 2` instance
(`x_b = (0, 0, 1) ≠ (1, 0, 1) = x_t`, `h_min = 1 < 3`, `G_LoS,0 = G_NLoS,0 = I`) satisfying every
hypothesis of `learningDP_exists_optimal_trajectory` with a finite optimal objective. -/
theorem learningDP_nonempty_witness :
    ∃ (xb xt : EuclideanSpace ℝ (Fin 3))
      (losBlock nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock)
      (s₀ : LearningMarkovState) (actStar : Fin 1 → DiscreteAction),
      xb ≠ xt ∧
      s₀.pos = xb ∧
      s₀.gramLos.PosDef ∧
      s₀.gramNlos.PosDef ∧
      IsValidLearningTrajectory (by norm_num : 0 < 2) 1 3 (maxGridStep 1 1) xb xt
        (fun k : Fin 2 ↦
          (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ actStar ⟨k.1, by omega⟩).pos)
        (fun n : Fin 1 ↦ (actStar n).toControl 1 1) ∧
      totalLearningObjective 2
        (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ actStar (Fin.last 1)).gramLos
        (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ actStar (Fin.last 1)).gramNlos =
        learningDPTerminalOpt 2 1 3 1 1 losBlock nlosBlock s₀ 2 xt := by
  let xb := pos3D 0 0 1
  let xt := pos3D 1 0 1
  let losBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock :=
    fun _ _ ↦ ⟨1, !![1, 0]⟩
  let nlosBlock : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → SlotDesignBlock :=
    fun _ _ ↦ ⟨1, !![0, 1]⟩
  let G₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
  have hG₀ : G₀.PosDef := posDef_diag2 zero_lt_one zero_lt_one
  let s₀ : LearningMarkovState := ⟨xb, G₀, G₀⟩
  let act₀ : Fin 1 → DiscreteAction := fun _ ↦ (0, 2, 1)
  have hStep₀ : (learningMarkovStep 1 1 losBlock nlosBlock s₀ (0, 2, 1)).pos = xt := by
    rw [learningMarkovStep_pos]
    ext i; fin_cases i <;>
      simp [uavNextPos_def, s₀, xb, xt, headingVal, elevationVal, stepLengthVal]
  have hPath₁ : (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ act₀ 1).pos = xt := by
    rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, pathState_succ, Fin.castSucc_zero,
      pathState_zero]
    simpa [act₀] using hStep₀
  have hValid₀ : IsValidLearningTrajectory (by norm_num : 0 < 2) 1 3 (maxGridStep 1 1) xb xt
      (fun k : Fin 2 ↦
        (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ act₀ ⟨k.1, by omega⟩).pos)
      (fun n : Fin 1 ↦ (act₀ n).toControl 1 1) := by
    refine learningMarkovPath_isValidLearningTrajectory (by norm_num : 0 < 2) zero_le_one
      zero_le_one xb xt losBlock nlosBlock s₀ act₀ rfl ?_ ?_
    · simpa [Fin.last] using hPath₁
    · intro k; fin_cases k
      · simp [pathState_zero, s₀, xb]
      · simp only [Fin.isValue]
        change 1 ≤ (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ act₀ 1).pos 2 ∧
          (pathState (learningMarkovStep 1 1 losBlock nlosBlock) s₀ act₀ 1).pos 2 ≤ 3
        rw [hPath₁]
        simp [xt]
  obtain ⟨actStar, hValidStar, hOpt⟩ :=
    learningDP_exists_optimal_trajectory (by norm_num : 0 < 2) (kappa := 2) zero_le_one
      zero_le_one xb xt losBlock nlosBlock s₀ rfl hG₀ hG₀ ⟨act₀, hValid₀⟩
  refine ⟨xb, xt, losBlock, nlosBlock, s₀, actStar, ?_, rfl, hG₀, hG₀, hValidStar, hOpt⟩
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp [xb, xt] at h0

/-- **Counterexample to raw-vertex Markovianity (Section III-C)**: without augmenting the 3D
path-graph vertex `v[n]` with cumulative Gram matrices, Bellman's principle of optimality fails:
`G₁ = diag(1, 100)` has strictly worse initial `segmentError` than `G₂ = diag(2, 2)`
(`101/100 > 1`), yet after the exact same rank-1 measurement update `A = [10, 0]`, `G₁ + Aᵀ A`
has strictly better `segmentError` than `G₂ + Aᵀ A` (`201/10100 < 26/51`). -/
theorem not_bellman_raw_vertex_gram :
    ∃ (G₁ G₂ : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ),
      G₁.PosDef ∧ G₂.PosDef ∧
      segmentError G₂ < segmentError G₁ ∧
      segmentError (G₁ + Aᵀ * A) < segmentError (G₂ + Aᵀ * A) := by
  let G₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 100]
  let G₂ : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 2]
  let A : Matrix (Fin 1) (Fin 2) ℝ := !![10, 0]
  have hG₁ : G₁.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hG₂ : G₂.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hU₁ : G₁ + Aᵀ * A = !![101, 0; 0, 100] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₁, A, Matrix.mul_apply]; norm_num
  have hU₂ : G₂ + Aᵀ * A = !![102, 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₂, A, Matrix.mul_apply]; norm_num
  have hPosU₁ : (G₁ + Aᵀ * A).PosDef := by rw [hU₁]; exact posDef_diag2 (by norm_num) (by norm_num)
  have hPosU₂ : (G₂ + Aᵀ * A).PosDef := by rw [hU₂]; exact posDef_diag2 (by norm_num) (by norm_num)
  refine ⟨G₁, G₂, A, hG₁, hG₂, ?_, ?_⟩
  · rw [segmentError_of_posDef hG₁, segmentError_of_posDef hG₂]
    dsimp [G₁, G₂]
    rw [inv_diag2 (by norm_num) (by norm_num), inv_diag2 (by norm_num) (by norm_num)]
    norm_cast
    simp [Matrix.trace_fin_two]; norm_num
  · rw [segmentError_of_posDef hPosU₁, segmentError_of_posDef hPosU₂, hU₁, hU₂,
      inv_diag2 (by norm_num) (by norm_num), inv_diag2 (by norm_num) (by norm_num)]
    norm_cast
    simp [Matrix.trace_fin_two]; norm_num

end Papers.arxiv_1806_05165
