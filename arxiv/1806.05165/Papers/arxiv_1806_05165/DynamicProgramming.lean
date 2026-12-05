module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Esrafilian, Rajeev Gangula, David
   Gesbert, "Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches",
   arXiv:1806.05165 (v1), https://arxiv.org/abs/1806.05165. Original paper copyright (c) 2018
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

Formalizes Section III-C (`subsec:DiscreteApproxAndDP`, eq. (17)–(19), and Fig. 1 `fig:Path_Graph`)
of Esrafilian, Gangula, and Gesbert (`arXiv:1806.05165v1`): quantized UAV control alphabets, 3D
path graph grid transitions, conservative flight horizon `T_e` and slot count `N_l`, forward
Bellman dynamic programming over `WithTop ℝ`, Bellman optimality and optimal trajectory extraction,
state-action-time step count `𝒱 · Π · N_l`, and the Gram-augmented Markov DP connection to
`IsValidLearningTrajectory` and `segmentError` (eq. (13a)). Proved under standard Lean axioms.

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

## Source correspondence

Section III-C (eq. (17)–(19), Fig. 1) of Omid Esrafilian, Rajeev Gangula, and David Gesbert,
*"Learning to Communicate in UAV-aided Wireless Networks: Map-based Approaches"*
(`arXiv:1806.05165v1`, `TrajectoryDesign.tex`).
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

/-! ### 3D Path Graph Grid Vertices and Exact Edge Transitions (`fig:Path_Graph`) -/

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
      uavNextPos s.pos (a.toControl ah av) := by dsimp [learningMarkovStep]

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

end Papers.arxiv_1806_05165
