module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Felberbauer, Walter Gutjahr, Karl
   Doerner, "Stochastic project management: Multiple projects with multi-skilled human
   resources", arXiv:1812.00664, https://arxiv.org/abs/1812.00664, DOI:
   https://doi.org/10.1007/s10951-018-0592-y. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00664.MatheuristicOperators
public import Papers.arxiv_1812_00664.FrankWolfeConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matheuristic Local Search, Perturbation, `MH` Loop, Aitken Extrapolation, and SAA/EV Metrics

This module formalizes `FirstImprovement()`, equal-duration project-swap `Perturbation()`, the
GLS-VND acceptance rule, adaptive Frank--Wolfe iteration budget, Aitken `Δ²` exponential
upper-bound extrapolation, composite Algorithm 3 (`MH`) loop operators, and the matheuristic
comparison formulas in Sections 3.4.2, 4.4, and 4.5.2 of Felberbauer, Gutjahr, and Doerner
(`arXiv:1812.00664v1`):

1. **`FirstImprovement()` local search and `Perturbation()` multi-swap operator**:
   first-improvement neighborhood scan `firstImprovement`
   (`isFeasibleScheduleMatrix_firstImprovement`, `firstImprovement_spec`), equal-duration project
   swap `swapProjectRows` / `perturbSwapSchedule`, swap count `perturbationSwapCount`
   (`⌊π · |P|⌋`), and iterated multi-swap `perturbMultiSwap`
   (`isFeasibleScheduleMatrix_perturbMultiSwap`).
2. **GLS-VND neighborhood change, adaptive Frank--Wolfe budget, and Aitken extrapolation**:
   deterministic transition step `neighborhoodChangeStep` (`neighborhoodChangeS()`), adaptive
   Frank--Wolfe iteration budget `adaptiveFWIterations` (`i_{max} = i_{min} * n_r^{0.5}`), and
   Aitken `Δ²` exponential upper-bound extrapolation `aitkenExtrapolate` (`\tilde{\Theta}_z^*`),
   including exact limit recovery at `0.5 i_{max}, 0.75 i_{max}, i_{max}`
   (`aitkenExtrapolate_quarter_steps`) and concrete modified Frank--Wolfe wiring
   `aitkenFWObjective`.
3. **Composite Algorithm 3 (`MH`) GLS-VND and outer search trajectories**:
   single inner VND step `glsVndStep` driven directly by `(μ, demand)` via stochastic bottleneck
   profiles, `repeat ... until k > k_{max}` loop `glsVndLoop`, single outer `while`-step
   `mhOuterStep` combining `glsVndLoop` with `Perturbation(Z, ⌊π · |P|⌋)`, and iterated trajectory
   `mhOuterIter` initialized at `(Z₀, Z₀, 0)` with universal schedule feasibility invariance
   `isFeasibleScheduleMatrix_mhOuterIter`.
4. **Matheuristic comparison metrics (Sections 4.4 & 4.5.2)**:
   normalized SAA-vs-MH difference `saaVsMhRelativeDiff` (Equation (24)) and empirical
   matheuristic cost savings `mhEmpiricalVSS` / `mhEmpiricalRelVSS` (Equations (27)–(28)), proving
   that `mhEmpiricalVSS` is a sound lower bound on `valueOfStochasticSolution` for every feasible
   MH solution.

## Main declarations

* `Papers.arxiv_1812_00664.firstImprovement`,
  `Papers.arxiv_1812_00664.isFeasibleScheduleMatrix_firstImprovement`,
  `Papers.arxiv_1812_00664.firstImprovement_spec`,
  `Papers.arxiv_1812_00664.swapProjectRows`,
  `Papers.arxiv_1812_00664.perturbSwapSchedule`,
  `Papers.arxiv_1812_00664.perturbationSwapCount`,
  `Papers.arxiv_1812_00664.perturbMultiSwap`,
  `Papers.arxiv_1812_00664.isFeasibleScheduleMatrix_perturbMultiSwap`: `FirstImprovement()` local
  search and `Perturbation()` multi-swap operator.
* `Papers.arxiv_1812_00664.neighborhoodChangeStep`,
  `Papers.arxiv_1812_00664.isFeasibleScheduleMatrix_neighborhoodChangeStep`,
  `Papers.arxiv_1812_00664.adaptiveFWIterations`,
  `Papers.arxiv_1812_00664.aitkenExtrapolate`,
  `Papers.arxiv_1812_00664.aitkenExtrapolate_eq_limit`,
  `Papers.arxiv_1812_00664.aitkenExtrapolate_quarter_steps`,
  `Papers.arxiv_1812_00664.aitkenFWObjective`: GLS-VND acceptance step, adaptive Frank--Wolfe
  budget, and Aitken `Δ²` extrapolation.
* `Papers.arxiv_1812_00664.glsVndStep`,
  `Papers.arxiv_1812_00664.glsVndLoop`,
  `Papers.arxiv_1812_00664.mhOuterStep`,
  `Papers.arxiv_1812_00664.mhOuterIter`,
  `Papers.arxiv_1812_00664.isFeasibleScheduleMatrix_mhOuterIter`: full Algorithm 3 (`MH`) loop
  and schedule feasibility invariance.
* `Papers.arxiv_1812_00664.saaVsMhRelativeDiff`,
  `Papers.arxiv_1812_00664.mhEmpiricalVSS`,
  `Papers.arxiv_1812_00664.mhEmpiricalRelVSS`,
  `Papers.arxiv_1812_00664.mhEmpiricalVSS_le_valueOfStochasticSolution`: SAA-vs-MH and
  EV-vs-MH comparison formulas.

## Source correspondence

* Section 3.4.2 & Algorithm 3 (`MH`): `firstImprovement`, `swapProjectRows`,
  `perturbSwapSchedule`, `perturbationSwapCount`, `perturbMultiSwap`, `neighborhoodChangeStep`,
  `adaptiveFWIterations`, `glsVndStep`, `glsVndLoop`, `mhOuterStep`, `mhOuterIter`,
  `isFeasibleScheduleMatrix_mhOuterIter`.
* Section 3.4.2 Remark: `adaptiveFWIterations`, `aitkenExtrapolate`,
  `aitkenExtrapolate_quarter_steps`, `aitkenFWObjective`.
* Sections 4.4 & 4.5.2 (Equations (24), (27)–(28)): `saaVsMhRelativeDiff`, `mhEmpiricalVSS`,
  `mhEmpiricalRelVSS`, `mhEmpiricalVSS_le_valueOfStochasticSolution`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_1812_00664

/-! ### `FirstImprovement()` local search and `Perturbation()` multi-swap operator -/

section FirstImprovementAndPerturbation

/-- List-scanning helper for `FirstImprovement()`, returning the first neighbor `Z''` that strictly
improves either the current solution `Z` (`eval Z'' < eval Z`) or the incumbent `ZStar`
(`eval Z'' < eval ZStar`), and returning `Z` if no improving neighbor exists. -/
noncomputable def firstImprovementFrom (inst : ProjectSchedulingInstance)
    (eval : ScheduleMatrix inst → ℝ) (Z ZStar : ScheduleMatrix inst) :
    List (ScheduleMatrix inst) → ScheduleMatrix inst
  | [] => Z
  | Z'' :: rest =>
    if eval Z'' < eval Z ∨ eval Z'' < eval ZStar then Z''
    else firstImprovementFrom inst eval Z ZStar rest

private lemma firstImprovementFrom_mem_or_eq (inst : ProjectSchedulingInstance)
    (eval : ScheduleMatrix inst → ℝ) (Z ZStar : ScheduleMatrix inst)
    (nbrs : List (ScheduleMatrix inst)) :
    firstImprovementFrom inst eval Z ZStar nbrs = Z ∨
      firstImprovementFrom inst eval Z ZStar nbrs ∈ nbrs := by
  induction nbrs with
  | nil => exact Or.inl rfl
  | cons Z'' rest ih =>
    dsimp only [firstImprovementFrom]
    split_ifs
    · exact Or.inr List.mem_cons_self
    · exact ih.imp_right (List.mem_cons_of_mem Z'')

private lemma firstImprovementFrom_spec (inst : ProjectSchedulingInstance)
    (eval : ScheduleMatrix inst → ℝ) (Z ZStar : ScheduleMatrix inst)
    (nbrs : List (ScheduleMatrix inst)) :
    let Z' := firstImprovementFrom inst eval Z ZStar nbrs
    (Z' ∈ nbrs ∧ (eval Z' < eval Z ∨ eval Z' < eval ZStar)) ∨
      (Z' = Z ∧ ∀ Z'' ∈ nbrs, eval Z ≤ eval Z'' ∧ eval ZStar ≤ eval Z'') := by
  induction nbrs with
  | nil => exact Or.inr ⟨rfl, fun _ hmem ↦ absurd hmem List.not_mem_nil⟩
  | cons Z'' rest ih =>
    dsimp only [firstImprovementFrom]
    split_ifs with himp
    · exact Or.inl ⟨List.mem_cons_self, himp⟩
    · push Not at himp
      rcases ih with ⟨hmem, hlt⟩ | ⟨heq, hall⟩
      · exact Or.inl ⟨List.mem_cons_of_mem Z'' hmem, hlt⟩
      · refine Or.inr ⟨heq, fun W hW ↦ ?_⟩
        rcases List.mem_cons.mp hW with rfl | hrest
        · exact himp
        · exact hall W hrest

/-- First-improvement local search operator `FirstImprovement()` scanning `kNeighborhood` under
schedule objective `eval` and halting at the first neighbor strictly improving `Z` or `ZStar`. -/
noncomputable def firstImprovement {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (eval : ScheduleMatrix inst → ℝ)
    (Z ZStar : ScheduleMatrix inst) (k : ℕ) : ScheduleMatrix inst :=
  firstImprovementFrom inst eval Z ZStar (kNeighborhood inst μ demand Z x hT k)

lemma firstImprovement_def {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (eval : ScheduleMatrix inst → ℝ)
    (Z ZStar : ScheduleMatrix inst) (k : ℕ) :
    firstImprovement inst μ demand x hT eval Z ZStar k =
      firstImprovementFrom inst eval Z ZStar (kNeighborhood inst μ demand Z x hT k) := rfl

/-- `firstImprovement` preserves `IsFeasibleScheduleMatrix` whenever `Z` is feasible on a
well-formed instance. -/
theorem isFeasibleScheduleMatrix_firstImprovement {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst) (x : StaffingVec inst)
    (hT : 0 < inst.horizon) (eval : ScheduleMatrix inst → ℝ)
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z)
    (ZStar : ScheduleMatrix inst) (k : ℕ) :
    inst.IsFeasibleScheduleMatrix (firstImprovement inst μ demand x hT eval Z ZStar k) := by
  rw [firstImprovement_def]
  rcases firstImprovementFrom_mem_or_eq inst eval Z ZStar
      (kNeighborhood inst μ demand Z x hT k) with heq | hmem
  · rwa [heq]
  · exact isFeasibleScheduleMatrix_of_mem_kNeighborhood h μ demand Z x hT k hmem

/-- Termination trichotomy of `firstImprovement`: either it returns a `k`-neighbor strictly
improving `Z` (case i) or `ZStar` (case ii), or `Z` is locally optimal with respect to both `Z`
and `ZStar` across the entire `kNeighborhood` (case iii). -/
theorem firstImprovement_spec {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : StaffingVec inst) (hT : 0 < inst.horizon) (eval : ScheduleMatrix inst → ℝ)
    (Z ZStar : ScheduleMatrix inst) (k : ℕ) :
    let Z' := firstImprovement inst μ demand x hT eval Z ZStar k
    (Z' ∈ kNeighborhood inst μ demand Z x hT k ∧ (eval Z' < eval Z ∨ eval Z' < eval ZStar)) ∨
      (Z' = Z ∧ ∀ Z'' ∈ kNeighborhood inst μ demand Z x hT k,
        eval Z ≤ eval Z'' ∧ eval ZStar ≤ eval Z'') :=
  firstImprovementFrom_spec inst eval Z ZStar (kNeighborhood inst μ demand Z x hT k)

/-- Direct swap of schedule rows `p₁` and `p₂` for two projects of equal duration
`hdur : inst.duration p₁ = inst.duration p₂`. -/
def swapProjectRows (inst : ProjectSchedulingInstance) (p₁ p₂ : Fin inst.numProjects)
    (hdur : inst.duration p₁ = inst.duration p₂) (Z : ScheduleMatrix inst) :
    ScheduleMatrix inst :=
  fun p q ↦
    if hp₁ : p = p₁ then
      Z p₂ (q.cast ((congrArg inst.duration hp₁).trans hdur))
    else if hp₂ : p = p₂ then
      Z p₁ (q.cast ((congrArg inst.duration hp₂).trans hdur.symm))
    else
      Z p q

lemma swapProjectRows_def (inst : ProjectSchedulingInstance) (p₁ p₂ : Fin inst.numProjects)
    (hdur : inst.duration p₁ = inst.duration p₂) (Z : ScheduleMatrix inst) :
    swapProjectRows inst p₁ p₂ hdur Z =
      fun p q ↦
        if hp₁ : p = p₁ then
          Z p₂ (q.cast ((congrArg inst.duration hp₁).trans hdur))
        else if hp₂ : p = p₂ then
          Z p₁ (q.cast ((congrArg inst.duration hp₂).trans hdur.symm))
        else
          Z p q := rfl

@[simp, grind =]
lemma swapProjectRows_apply_left (inst : ProjectSchedulingInstance)
    (p₁ p₂ : Fin inst.numProjects) (hdur : inst.duration p₁ = inst.duration p₂)
    (Z : ScheduleMatrix inst) (q : Fin (inst.duration p₁)) :
    swapProjectRows inst p₁ p₂ hdur Z p₁ q = Z p₂ (q.cast hdur) := by
  simp [swapProjectRows_def]

@[simp, grind =]
lemma swapProjectRows_apply_right (inst : ProjectSchedulingInstance)
    (p₁ p₂ : Fin inst.numProjects) (hdur : inst.duration p₁ = inst.duration p₂)
    (Z : ScheduleMatrix inst) (q : Fin (inst.duration p₂)) :
    swapProjectRows inst p₁ p₂ hdur Z p₂ q = Z p₁ (q.cast hdur.symm) := by
  rw [swapProjectRows_def]
  dsimp only
  split_ifs with hp₁ hp₂
  · subst hp₁; rfl
  · rfl
  · exact absurd rfl hp₂

lemma swapProjectRows_apply_of_ne {inst : ProjectSchedulingInstance}
    {p₁ p₂ p : Fin inst.numProjects} (hdur : inst.duration p₁ = inst.duration p₂)
    (Z : ScheduleMatrix inst) (hp₁ : p ≠ p₁) (hp₂ : p ≠ p₂) (q : Fin (inst.duration p)) :
    swapProjectRows inst p₁ p₂ hdur Z p q = Z p q := by
  rw [swapProjectRows_def]
  dsimp only
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hp₁, dite_eq_right_iff.mpr fun h ↦ absurd h hp₂]

/-- Swapping two equal-duration project rows is an involution. -/
@[simp]
theorem swapProjectRows_swapProjectRows (inst : ProjectSchedulingInstance)
    (p₁ p₂ : Fin inst.numProjects) (hdur : inst.duration p₁ = inst.duration p₂)
    (Z : ScheduleMatrix inst) :
    swapProjectRows inst p₁ p₂ hdur (swapProjectRows inst p₁ p₂ hdur Z) = Z := by
  ext p q
  by_cases hp₁ : p = p₁
  · subst hp₁; rw [swapProjectRows_apply_left, swapProjectRows_apply_right]; rfl
  · by_cases hp₂ : p = p₂
    · subst hp₂; rw [swapProjectRows_apply_right, swapProjectRows_apply_left]; rfl
    · rw [swapProjectRows_apply_of_ne hdur _ hp₁ hp₂, swapProjectRows_apply_of_ne hdur Z hp₁ hp₂]

/-- Swapping two equal-duration project rows preserves `IsFeasibleScheduleMatrix` directly
whenever the two projects have identical start windows `[ES_{p₁}, LS_{p₁}] = [ES_{p₂}, LS_{p₂}]`. -/
theorem isFeasibleScheduleMatrix_swapProjectRows_of_eq_windows
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) {p₁ p₂ : Fin inst.numProjects}
    (hdur : inst.duration p₁ = inst.duration p₂)
    (hwin : inst.earliestStart p₁ = inst.earliestStart p₂ ∧
      inst.latestStart p₁ = inst.latestStart p₂) :
    inst.IsFeasibleScheduleMatrix (swapProjectRows inst p₁ p₂ hdur Z) := by
  rw [isFeasibleScheduleMatrix_def]
  refine ⟨fun p q ↦ ?_, fun p q hq ↦ ?_⟩
  · by_cases hp₁ : p = p₁
    · subst hp₁
      rw [swapProjectRows_apply_left, inst.mem_activityWindow_iff,
        inst.earliestActivityStart_def, inst.latestActivityStart_def, hwin.1, hwin.2]
      have hw := (inst.mem_activityWindow_iff p₂ (q.cast hdur) (Z p₂ (q.cast hdur))).mp
        (hZ.mem_activityWindow p₂ (q.cast hdur))
      rwa [inst.earliestActivityStart_def, inst.latestActivityStart_def, Fin.val_cast] at hw
    · by_cases hp₂ : p = p₂
      · subst hp₂
        rw [swapProjectRows_apply_right, inst.mem_activityWindow_iff,
          inst.earliestActivityStart_def, inst.latestActivityStart_def, ← hwin.1, ← hwin.2]
        have hw := (inst.mem_activityWindow_iff p₁ (q.cast hdur.symm)
          (Z p₁ (q.cast hdur.symm))).mp (hZ.mem_activityWindow p₁ (q.cast hdur.symm))
        rwa [inst.earliestActivityStart_def, inst.latestActivityStart_def, Fin.val_cast] at hw
      · rw [swapProjectRows_apply_of_ne hdur Z hp₁ hp₂]
        exact hZ.mem_activityWindow p q
  · by_cases hp₁ : p = p₁
    · subst hp₁; rw [swapProjectRows_apply_left, swapProjectRows_apply_left]
      exact hZ.lt_succ p₂ q (hdur ▸ hq)
    · by_cases hp₂ : p = p₂
      · subst hp₂; rw [swapProjectRows_apply_right, swapProjectRows_apply_right]
        exact hZ.lt_succ p₁ q (hdur.symm ▸ hq)
      · rw [swapProjectRows_apply_of_ne hdur Z hp₁ hp₂,
          swapProjectRows_apply_of_ne hdur Z hp₁ hp₂]
        exact hZ.lt_succ p q hq

/-- Repaired project-row swap `Perturbation()` exchanging the schedules of two equal-duration
projects `p₁` and `p₂` and restoring feasibility via `repairSchedule`. -/
def perturbSwapSchedule (inst : ProjectSchedulingInstance) (p₁ p₂ : Fin inst.numProjects)
    (hdur : inst.duration p₁ = inst.duration p₂) (Z : ScheduleMatrix inst) :
    ScheduleMatrix inst :=
  repairSchedule inst (swapProjectRows inst p₁ p₂ hdur Z)

lemma perturbSwapSchedule_def (inst : ProjectSchedulingInstance) (p₁ p₂ : Fin inst.numProjects)
    (hdur : inst.duration p₁ = inst.duration p₂) (Z : ScheduleMatrix inst) :
    perturbSwapSchedule inst p₁ p₂ hdur Z =
      repairSchedule inst (swapProjectRows inst p₁ p₂ hdur Z) := rfl

@[simp, grind =]
lemma perturbSwapSchedule_apply (inst : ProjectSchedulingInstance) (p₁ p₂ : Fin inst.numProjects)
    (hdur : inst.duration p₁ = inst.duration p₂) (Z : ScheduleMatrix inst)
    (p : Fin inst.numProjects) (q : Fin (inst.duration p)) :
    perturbSwapSchedule inst p₁ p₂ hdur Z p q =
      repairProjectRow inst p (swapProjectRows inst p₁ p₂ hdur Z p) q := rfl

/-- Repaired project-row swap `perturbSwapSchedule` always yields a feasible schedule matrix
under `IsWellFormedInstance` for any two projects with equal duration. -/
theorem isFeasibleScheduleMatrix_perturbSwapSchedule
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (p₁ p₂ : Fin inst.numProjects) (hdur : inst.duration p₁ = inst.duration p₂)
    (Z : ScheduleMatrix inst) :
    inst.IsFeasibleScheduleMatrix (perturbSwapSchedule inst p₁ p₂ hdur Z) := by
  rw [perturbSwapSchedule_def]
  exact isFeasibleScheduleMatrix_repairSchedule h _

/-- When two equal-duration projects have identical start windows, `perturbSwapSchedule` agrees
with the direct swap `swapProjectRows` on any feasible schedule matrix `Z`. -/
theorem perturbSwapSchedule_eq_swapProjectRows_of_eq_windows
    {inst : ProjectSchedulingInstance} {Z : ScheduleMatrix inst}
    (hZ : inst.IsFeasibleScheduleMatrix Z) {p₁ p₂ : Fin inst.numProjects}
    (hdur : inst.duration p₁ = inst.duration p₂)
    (hwin : inst.earliestStart p₁ = inst.earliestStart p₂ ∧
      inst.latestStart p₁ = inst.latestStart p₂) :
    perturbSwapSchedule inst p₁ p₂ hdur Z = swapProjectRows inst p₁ p₂ hdur Z := by
  rw [perturbSwapSchedule_def]
  exact repairSchedule_eq_self
    (isFeasibleScheduleMatrix_swapProjectRows_of_eq_windows hZ hdur hwin)

/-- Number of random project swaps `⌊π · |P|⌋₊` executed by `Perturbation(Z, ⌊π · |P|⌋)` for
perturbation factor `piFactor`. -/
noncomputable def perturbationSwapCount (inst : ProjectSchedulingInstance) (piFactor : ℝ) : ℕ :=
  ⌊piFactor * (inst.numProjects : ℝ)⌋₊

lemma perturbationSwapCount_def (inst : ProjectSchedulingInstance) (piFactor : ℝ) :
    perturbationSwapCount inst piFactor = ⌊piFactor * (inst.numProjects : ℝ)⌋₊ := rfl

/-- Monotonicity of `perturbationSwapCount` in the perturbation factor `piFactor`. -/
theorem perturbationSwapCount_mono (inst : ProjectSchedulingInstance)
    {π₁ π₂ : ℝ} (hle : π₁ ≤ π₂) :
    perturbationSwapCount inst π₁ ≤ perturbationSwapCount inst π₂ := by
  rw [perturbationSwapCount_def, perturbationSwapCount_def]
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

/-- Specification of an equal-duration project pair `(p₁, p₂)` for `perturbMultiSwap`. -/
abbrev EqualDurationSwap (inst : ProjectSchedulingInstance) : Type :=
  (p₁ : Fin inst.numProjects) × (p₂ : Fin inst.numProjects) ×
    PLift (inst.duration p₁ = inst.duration p₂)

/-- Iterated multi-swap perturbation operator `Perturbation()` applying a sequence of equal-duration
repaired project swaps. -/
def perturbMultiSwap (inst : ProjectSchedulingInstance)
    (swaps : List (EqualDurationSwap inst)) (Z : ScheduleMatrix inst) : ScheduleMatrix inst :=
  swaps.foldl (fun Zacc sw ↦ perturbSwapSchedule inst sw.1 sw.2.1 sw.2.2.down Zacc) Z

lemma perturbMultiSwap_def (inst : ProjectSchedulingInstance)
    (swaps : List (EqualDurationSwap inst)) (Z : ScheduleMatrix inst) :
    perturbMultiSwap inst swaps Z =
      swaps.foldl (fun Zacc sw ↦ perturbSwapSchedule inst sw.1 sw.2.1 sw.2.2.down Zacc) Z := rfl

@[simp, grind =]
lemma perturbMultiSwap_nil (inst : ProjectSchedulingInstance) (Z : ScheduleMatrix inst) :
    perturbMultiSwap inst [] Z = Z := rfl

@[simp, grind =]
lemma perturbMultiSwap_cons (inst : ProjectSchedulingInstance)
    (sw : EqualDurationSwap inst) (rest : List (EqualDurationSwap inst))
    (Z : ScheduleMatrix inst) :
    perturbMultiSwap inst (sw :: rest) Z =
      perturbMultiSwap inst rest (perturbSwapSchedule inst sw.1 sw.2.1 sw.2.2.down Z) := rfl

/-- `perturbMultiSwap` preserves `IsFeasibleScheduleMatrix` for any swap sequence (including empty)
whenever the initial schedule `Z` is feasible on a well-formed instance. -/
theorem isFeasibleScheduleMatrix_perturbMultiSwap {inst : ProjectSchedulingInstance}
    (h : inst.IsWellFormedInstance) (swaps : List (EqualDurationSwap inst))
    {Z : ScheduleMatrix inst} (hZ : inst.IsFeasibleScheduleMatrix Z) :
    inst.IsFeasibleScheduleMatrix (perturbMultiSwap inst swaps Z) := by
  induction swaps generalizing Z with
  | nil => exact hZ
  | cons sw rest ih =>
    rw [perturbMultiSwap_cons]
    exact ih (isFeasibleScheduleMatrix_perturbSwapSchedule h sw.1 sw.2.1 sw.2.2.down Z)

end FirstImprovementAndPerturbation

/-! ### GLS-VND neighborhood change, adaptive FW budget, Aitken extrapolation, and `MH` loop -/

section NeighborhoodChangeAndExtrapolation

/-- Deterministic transition step for `neighborhoodChangeS(Z^*, Z', k, \tilde{i})`: if
`candCost < incCost`, accepts `candidate` and resets `k := 1`; otherwise increments `k + 1` and
updates the incumbent iff `acceptWorse = true`. -/
noncomputable def neighborhoodChangeStep (inst : ProjectSchedulingInstance)
    (incumbent candidate : ScheduleMatrix inst) (incCost candCost : ℝ)
    (k : ℕ) (acceptWorse : Bool) : ScheduleMatrix inst × ℕ :=
  if candCost < incCost then
    (candidate, 1)
  else if acceptWorse then
    (candidate, k + 1)
  else
    (incumbent, k + 1)

lemma neighborhoodChangeStep_def (inst : ProjectSchedulingInstance)
    (incumbent candidate : ScheduleMatrix inst) (incCost candCost : ℝ)
    (k : ℕ) (acceptWorse : Bool) :
    neighborhoodChangeStep inst incumbent candidate incCost candCost k acceptWorse =
      if candCost < incCost then
        (candidate, 1)
      else if acceptWorse then
        (candidate, k + 1)
      else
        (incumbent, k + 1) := rfl

lemma neighborhoodChangeStep_of_lt (inst : ProjectSchedulingInstance)
    (incumbent candidate : ScheduleMatrix inst) {incCost candCost : ℝ}
    (hlt : candCost < incCost) (k : ℕ) (acceptWorse : Bool) :
    neighborhoodChangeStep inst incumbent candidate incCost candCost k acceptWorse =
      (candidate, 1) :=
  ite_eq_left hlt

lemma neighborhoodChangeStep_of_le_of_accept (inst : ProjectSchedulingInstance)
    (incumbent candidate : ScheduleMatrix inst) {incCost candCost : ℝ}
    (hle : incCost ≤ candCost) (k : ℕ) :
    neighborhoodChangeStep inst incumbent candidate incCost candCost k true =
      (candidate, k + 1) := by
  rw [neighborhoodChangeStep_def, ite_eq_right (not_lt.mpr hle)]
  rfl

lemma neighborhoodChangeStep_of_le_of_reject (inst : ProjectSchedulingInstance)
    (incumbent candidate : ScheduleMatrix inst) {incCost candCost : ℝ}
    (hle : incCost ≤ candCost) (k : ℕ) :
    neighborhoodChangeStep inst incumbent candidate incCost candCost k false =
      (incumbent, k + 1) := by
  rw [neighborhoodChangeStep_def, ite_eq_right (not_lt.mpr hle)]
  rfl

/-- `neighborhoodChangeStep` preserves `IsFeasibleScheduleMatrix` whenever both the incumbent
and candidate schedules are feasible. -/
theorem isFeasibleScheduleMatrix_neighborhoodChangeStep
    {inst : ProjectSchedulingInstance}
    {incumbent candidate : ScheduleMatrix inst}
    (hinc : inst.IsFeasibleScheduleMatrix incumbent)
    (hcand : inst.IsFeasibleScheduleMatrix candidate)
    (incCost candCost : ℝ) (k : ℕ) (acceptWorse : Bool) :
    inst.IsFeasibleScheduleMatrix
      (neighborhoodChangeStep inst incumbent candidate incCost candCost k acceptWorse).1 := by
  rw [neighborhoodChangeStep_def]
  split_ifs <;> assumption

/-- `neighborhoodChangeStep` always returns a positive neighborhood index when `0 < k`. -/
theorem neighborhoodChangeStep_snd_pos (inst : ProjectSchedulingInstance)
    (incumbent candidate : ScheduleMatrix inst) (incCost candCost : ℝ)
    {k : ℕ} (hk : 0 < k) (acceptWorse : Bool) :
    0 < (neighborhoodChangeStep inst incumbent candidate incCost candCost k acceptWorse).2 := by
  rw [neighborhoodChangeStep_def]
  split_ifs <;> omega

/-- Adaptive Frank--Wolfe iteration budget `i_{max} = i_{min} * n_r^{0.5}` as a function of
the initial iteration count `iMin` and neighborhood search counter `nR`. -/
noncomputable def adaptiveFWIterations (iMin nR : ℕ) : ℝ :=
  (iMin : ℝ) * (nR : ℝ) ^ (1 / 2 : ℝ)

lemma adaptiveFWIterations_def (iMin nR : ℕ) :
    adaptiveFWIterations iMin nR = (iMin : ℝ) * (nR : ℝ) ^ (1 / 2 : ℝ) := rfl

/-- Nonnegativity of the adaptive Frank--Wolfe iteration budget `i_{max}`. -/
theorem adaptiveFWIterations_nonneg (iMin nR : ℕ) :
    0 ≤ adaptiveFWIterations iMin nR := by
  rw [adaptiveFWIterations_def]; positivity

/-- Monotonicity of the adaptive Frank--Wolfe iteration budget `i_{max}` in the search counter
`nR`. -/
theorem adaptiveFWIterations_mono (iMin : ℕ) {nR₁ nR₂ : ℕ} (hle : nR₁ ≤ nR₂) :
    adaptiveFWIterations iMin nR₁ ≤ adaptiveFWIterations iMin nR₂ := by
  rw [adaptiveFWIterations_def, adaptiveFWIterations_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg nR₁) (Nat.cast_le.mpr hle) (by norm_num))
    (Nat.cast_nonneg iMin)

/-- Square-root form of the adaptive Frank--Wolfe iteration budget. -/
theorem adaptiveFWIterations_eq_sqrt (iMin nR : ℕ) :
    adaptiveFWIterations iMin nR = (iMin : ℝ) * Real.sqrt (nR : ℝ) := by
  rw [adaptiveFWIterations_def, Real.sqrt_eq_rpow]

/-- Aitken `Δ²` exponential upper-bound extrapolation
`\tilde{\Theta}_z^* = (B_0 B_2 - B_1^2) / (B_0 - 2 B_1 + B_2)` from three equally spaced
Frank--Wolfe upper bounds `B_0, B_1, B_2`. -/
noncomputable def aitkenExtrapolate (B₀ B₁ B₂ : ℝ) : ℝ :=
  (B₀ * B₂ - B₁ ^ 2) / (B₀ - 2 * B₁ + B₂)

lemma aitkenExtrapolate_def (B₀ B₁ B₂ : ℝ) :
    aitkenExtrapolate B₀ B₁ B₂ = (B₀ * B₂ - B₁ ^ 2) / (B₀ - 2 * B₁ + B₂) := rfl

private lemma aitkenExtrapolate_denom_eq (a b r : ℝ) :
    (a + b * r ^ 0) - 2 * (a + b * r ^ 1) + (a + b * r ^ 2) = b * (r - 1) ^ 2 := by ring

/-- Nonvanishing of the Aitken `Δ²` denominator `B_0 - 2 B_1 + B_2 = b (r - 1)^2` whenever
`b ≠ 0` and `r ≠ 1`. -/
theorem aitkenExtrapolate_denom_ne_zero (a : ℝ) {b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 1) :
    (a + b * r ^ 0) - 2 * (a + b * r ^ 1) + (a + b * r ^ 2) ≠ 0 := by
  rw [aitkenExtrapolate_denom_eq]
  exact mul_ne_zero hb (pow_ne_zero 2 (sub_ne_zero.mpr hr))

/-- Exact recovery of the limit `a` by Aitken `Δ²` extrapolation on any geometric sequence
`B_k = a + b r^k` with `b ≠ 0` and `r ≠ 1`. -/
theorem aitkenExtrapolate_eq_limit (a : ℝ) {b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 1) :
    aitkenExtrapolate (a + b * r ^ 0) (a + b * r ^ 1) (a + b * r ^ 2) = a := by
  rw [aitkenExtrapolate_def]
  have hnum : (a + b * r ^ 0) * (a + b * r ^ 2) - (a + b * r ^ 1) ^ 2 =
      a * (b * (r - 1) ^ 2) := by ring
  have hden := aitkenExtrapolate_denom_eq a b r
  have hne : b * (r - 1) ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 (sub_ne_zero.mpr hr))
  rw [hnum, hden, mul_div_cancel_right₀ a hne]

/-- Exact recovery of the asymptotic limit `a` from three equally spaced observations
`i₀, i₀ + Δ, i₀ + 2 Δ` of the exponential upper-bound model `B(i) = a + b exp(-c i)` with
`b ≠ 0`, `c ≠ 0`, and `Δ ≠ 0`. -/
theorem aitkenExtrapolate_exp_eq_limit (a : ℝ) {b c i₀ Δ : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hΔ : Δ ≠ 0) :
    aitkenExtrapolate
      (a + b * Real.exp (-c * i₀))
      (a + b * Real.exp (-c * (i₀ + Δ)))
      (a + b * Real.exp (-c * (i₀ + 2 * Δ))) = a := by
  have hb' : b * Real.exp (-c * i₀) ≠ 0 := mul_ne_zero hb (Real.exp_ne_zero _)
  have hr : Real.exp (-c * Δ) ≠ 1 := by
    simpa using Real.exp_injective.ne (neg_ne_zero.mpr (mul_ne_zero hc hΔ))
  have h0 : a + b * Real.exp (-c * i₀) =
      a + (b * Real.exp (-c * i₀)) * (Real.exp (-c * Δ)) ^ 0 := by ring
  have h1 : a + b * Real.exp (-c * (i₀ + Δ)) =
      a + (b * Real.exp (-c * i₀)) * (Real.exp (-c * Δ)) ^ 1 := by
    rw [pow_one, mul_add, Real.exp_add]; ring
  have h2 : a + b * Real.exp (-c * (i₀ + 2 * Δ)) =
      a + (b * Real.exp (-c * i₀)) * (Real.exp (-c * Δ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hexp : -c * (i₀ + 2 * Δ) = -c * i₀ + ↑(2 : ℕ) * (-c * Δ) := by push_cast; ring
    rw [hexp, Real.exp_add]; ring
  rw [h0, h1, h2]
  exact aitkenExtrapolate_eq_limit a hb' hr

/-- Exact recovery of the asymptotic Frank--Wolfe optimal value `a` at the quarter-step
checkpoints `0.5 * iMax`, `0.75 * iMax`, and `iMax` whenever `b ≠ 0`, `c ≠ 0`, and `0 < iMax`. -/
theorem aitkenExtrapolate_quarter_steps (a : ℝ) {b c iMax : ℝ}
    (hb : b ≠ 0) (hc : c ≠ 0) (hiMax : 0 < iMax) :
    aitkenExtrapolate
      (a + b * Real.exp (-c * (0.5 * iMax)))
      (a + b * Real.exp (-c * (0.75 * iMax)))
      (a + b * Real.exp (-c * iMax)) = a := by
  have h1 : 0.75 * iMax = 0.5 * iMax + 0.25 * iMax := by ring
  have h2 : -c * iMax = -c * (0.5 * iMax + 2 * (0.25 * iMax)) := by ring
  rw [h1, h2]
  exact aitkenExtrapolate_exp_eq_limit a hb hc (by positivity)

/-- Aitken-extrapolated modified Frank--Wolfe schedule objective `\tilde{Θ}_z^*` evaluating
`modifiedFrankWolfeFS` at `⌊0.5 * iMax⌋₊`, `⌊0.75 * iMax⌋₊`, and `⌊iMax⌋₊` iterations. -/
noncomputable def aitkenFWObjective {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (hproj : 0 < inst.numProjects)
    (hskill : 0 < inst.numSkills) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (cols : List (TimeResourceIdx inst)) (u₀ : UtilizationVec inst)
    (iMax : ℝ) (Z : ScheduleMatrix inst) : ℝ :=
  let z := scheduleVecOfMatrix inst Z
  let traj := modifiedFrankWolfeFS inst hproj hskill μ demand z cols u₀
  aitkenExtrapolate
    (simplexStaffingObj inst μ demand z (traj ⌊0.5 * iMax⌋₊))
    (simplexStaffingObj inst μ demand z (traj ⌊0.75 * iMax⌋₊))
    (simplexStaffingObj inst μ demand z (traj ⌊iMax⌋₊))

/-- Single inner step of the GLS-VND loop on `(Z, Z^*, n_r)` and neighborhood index `k`:
increments `n_r' = n_r + 1`, computes `i_{max} = adaptiveFWIterations iMin n_r'`, runs
`firstImprovement` on the stochastic capacity profile under `(μ, demand)` and `eval i_{max}`,
applies `neighborhoodChangeStep` under `eval iTilde` and `acceptWorse n_r'`, and sets `Z ← Z^*`. -/
noncomputable def glsVndStep {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde : ℕ)
    (acceptWorse : ℕ → Bool)
    (st : ScheduleMatrix inst × ScheduleMatrix inst × ℕ) (k : ℕ) :
    (ScheduleMatrix inst × ScheduleMatrix inst × ℕ) × ℕ :=
  let Z := st.1
  let ZStar := st.2.1
  let nR' := st.2.2 + 1
  let iMax := adaptiveFWIterations iMin nR'
  let Z' := firstImprovement inst μ demand (x Z) hT (eval iMax) Z ZStar k
  let res := neighborhoodChangeStep inst ZStar Z'
    (eval (iTilde : ℝ) ZStar) (eval (iTilde : ℝ) Z') k (acceptWorse nR')
  ((res.1, res.1, nR'), res.2)

/-- `glsVndStep` preserves schedule feasibility of both `Z` and `Z^*` on a well-formed instance. -/
theorem isFeasibleScheduleMatrix_glsVndStep {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde : ℕ)
    (acceptWorse : ℕ → Bool)
    {st : ScheduleMatrix inst × ScheduleMatrix inst × ℕ}
    (hZ : inst.IsFeasibleScheduleMatrix st.1)
    (hZStar : inst.IsFeasibleScheduleMatrix st.2.1) (k : ℕ) :
    let out := (glsVndStep inst μ demand x hT eval iMin iTilde acceptWorse st k).1
    inst.IsFeasibleScheduleMatrix out.1 ∧ inst.IsFeasibleScheduleMatrix out.2.1 := by
  set iMax := adaptiveFWIterations iMin (st.2.2 + 1)
  set Z' := firstImprovement inst μ demand (x st.1) hT (eval iMax) st.1 st.2.1 k
  have hZ' : inst.IsFeasibleScheduleMatrix Z' :=
    isFeasibleScheduleMatrix_firstImprovement h μ demand (x st.1) hT (eval iMax) hZ st.2.1 k
  have hres := isFeasibleScheduleMatrix_neighborhoodChangeStep hZStar hZ'
    (eval (iTilde : ℝ) st.2.1) (eval (iTilde : ℝ) Z') k (acceptWorse (st.2.2 + 1))
  exact ⟨hres, hres⟩

/-- Auxiliary `repeat ... until k > kMax` recursion for `glsVndLoop` starting from an arbitrary
neighborhood index `k` and step bound `fuel`. -/
noncomputable def glsVndLoopFrom {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax : ℕ)
    (acceptWorse : ℕ → Bool) :
    ℕ → (ScheduleMatrix inst × ScheduleMatrix inst × ℕ) → ℕ →
      (ScheduleMatrix inst × ScheduleMatrix inst × ℕ) × ℕ
  | 0, st, k => (st, k)
  | fuel + 1, st, k =>
    let next := glsVndStep inst μ demand x hT eval iMin iTilde acceptWorse st k
    if kMax < next.2 then next
    else glsVndLoopFrom inst μ demand x hT eval iMin iTilde kMax acceptWorse fuel next.1 next.2

/-- Variable-neighborhood-descent (`GLS-VND`) `repeat ... until k > kMax` loop starting from
`k = 1`, halting as soon as `kMax < k` (with bound `vndFuel` on inner neighborhood steps). -/
noncomputable def glsVndLoop {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax vndFuel : ℕ)
    (acceptWorse : ℕ → Bool)
    (st : ScheduleMatrix inst × ScheduleMatrix inst × ℕ) :
    (ScheduleMatrix inst × ScheduleMatrix inst × ℕ) × ℕ :=
  glsVndLoopFrom inst μ demand x hT eval iMin iTilde kMax acceptWorse vndFuel st 1

/-- `glsVndLoop` preserves schedule feasibility of both `Z` and `Z^*` on a well-formed instance. -/
theorem isFeasibleScheduleMatrix_glsVndLoop {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax vndFuel : ℕ)
    (acceptWorse : ℕ → Bool)
    {st : ScheduleMatrix inst × ScheduleMatrix inst × ℕ}
    (hZ : inst.IsFeasibleScheduleMatrix st.1)
    (hZStar : inst.IsFeasibleScheduleMatrix st.2.1) :
    let out := (glsVndLoop inst μ demand x hT eval iMin iTilde kMax vndFuel acceptWorse st).1
    inst.IsFeasibleScheduleMatrix out.1 ∧ inst.IsFeasibleScheduleMatrix out.2.1 := by
  suffices ∀ (fuel : ℕ) (s : ScheduleMatrix inst × ScheduleMatrix inst × ℕ) (k : ℕ),
      inst.IsFeasibleScheduleMatrix s.1 → inst.IsFeasibleScheduleMatrix s.2.1 →
      let out := (glsVndLoopFrom inst μ demand x hT eval iMin iTilde kMax acceptWorse fuel s k).1
      inst.IsFeasibleScheduleMatrix out.1 ∧ inst.IsFeasibleScheduleMatrix out.2.1 from
    this vndFuel st 1 hZ hZStar
  intro fuel
  induction fuel with
  | zero => intro s _ hs1 hs2; exact ⟨hs1, hs2⟩
  | succ fuel ih =>
    intro s k hs1 hs2
    dsimp only [glsVndLoopFrom]
    have hnext := isFeasibleScheduleMatrix_glsVndStep h μ demand x hT eval iMin iTilde acceptWorse
      hs1 hs2 k
    split_ifs
    · exact hnext
    · exact ih _ _ hnext.1 hnext.2

/-- Single outer `while`-loop iteration of the matheuristic search (`MH`), executing `glsVndLoop`
followed by `Perturbation(Z, ⌊π · |P|⌋)` via `perturbMultiSwap` on
`(swaps stepIdx).take (perturbationSwapCount inst piFactor)` while retaining incumbent `Z^*`. -/
noncomputable def mhOuterStep {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax vndFuel : ℕ)
    (piFactor : ℝ) (acceptWorse : ℕ → Bool)
    (swaps : ℕ → List (EqualDurationSwap inst))
    (stepIdx : ℕ) (st : ScheduleMatrix inst × ScheduleMatrix inst × ℕ) :
    ScheduleMatrix inst × ScheduleMatrix inst × ℕ :=
  let vndOut := (glsVndLoop inst μ demand x hT eval iMin iTilde kMax vndFuel acceptWorse st).1
  let ZPert := perturbMultiSwap inst
    ((swaps stepIdx).take (perturbationSwapCount inst piFactor)) vndOut.1
  (ZPert, vndOut.2.1, vndOut.2.2)

/-- `mhOuterStep` preserves schedule feasibility of both `Z` and `Z^*` on a well-formed instance.
-/
theorem isFeasibleScheduleMatrix_mhOuterStep {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax vndFuel : ℕ)
    (piFactor : ℝ) (acceptWorse : ℕ → Bool)
    (swaps : ℕ → List (EqualDurationSwap inst)) (stepIdx : ℕ)
    {st : ScheduleMatrix inst × ScheduleMatrix inst × ℕ}
    (hZ : inst.IsFeasibleScheduleMatrix st.1)
    (hZStar : inst.IsFeasibleScheduleMatrix st.2.1) :
    let out := mhOuterStep inst μ demand x hT eval iMin iTilde kMax vndFuel piFactor acceptWorse
      swaps stepIdx st
    inst.IsFeasibleScheduleMatrix out.1 ∧ inst.IsFeasibleScheduleMatrix out.2.1 := by
  have hvnd := isFeasibleScheduleMatrix_glsVndLoop h μ demand x hT eval iMin iTilde kMax vndFuel
    acceptWorse hZ hZStar
  exact ⟨isFeasibleScheduleMatrix_perturbMultiSwap h _ hvnd.1, hvnd.2⟩

/-- Full matheuristic search trajectory (`MH`) initialized at `(Z₀, Z₀, 0)` (`n_r = 0`,
`Z = Z^* = Z₀`), where `(mhOuterIter ... Z₀ N).2.1` is the returned incumbent schedule `Z^*`
after `N` outer iterations. -/
noncomputable def mhOuterIter {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax vndFuel : ℕ)
    (piFactor : ℝ) (acceptWorse : ℕ → Bool)
    (swaps : ℕ → List (EqualDurationSwap inst))
    (Z₀ : ScheduleMatrix inst) : ℕ → ScheduleMatrix inst × ScheduleMatrix inst × ℕ
  | 0 => (Z₀, Z₀, 0)
  | n + 1 =>
    mhOuterStep inst μ demand x hT eval iMin iTilde kMax vndFuel piFactor acceptWorse swaps n
      (mhOuterIter inst μ demand x hT eval iMin iTilde kMax vndFuel piFactor acceptWorse swaps Z₀ n)

/-- Schedule feasibility invariance of both the current schedule `Z` and returned incumbent `Z^*`
along `mhOuterIter` on any well-formed instance. -/
theorem isFeasibleScheduleMatrix_mhOuterIter {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (x : ScheduleMatrix inst → StaffingVec inst) (hT : 0 < inst.horizon)
    (eval : ℝ → ScheduleMatrix inst → ℝ) (iMin iTilde kMax vndFuel : ℕ)
    (piFactor : ℝ) (acceptWorse : ℕ → Bool)
    (swaps : ℕ → List (EqualDurationSwap inst))
    {Z₀ : ScheduleMatrix inst} (hZ₀ : inst.IsFeasibleScheduleMatrix Z₀) (N : ℕ) :
    let out := mhOuterIter inst μ demand x hT eval iMin iTilde kMax vndFuel piFactor acceptWorse
      swaps Z₀ N
    inst.IsFeasibleScheduleMatrix out.1 ∧ inst.IsFeasibleScheduleMatrix out.2.1 := by
  induction N with
  | zero => exact ⟨hZ₀, hZ₀⟩
  | succ n ih =>
    exact isFeasibleScheduleMatrix_mhOuterStep h μ demand x hT eval iMin iTilde kMax vndFuel
      piFactor acceptWorse swaps n ih.1 ih.2

end NeighborhoodChangeAndExtrapolation

/-! ### Matheuristic vs. SAA and EV comparison metrics (Sections 4.4 & 4.5.2) -/

section MatheuristicComparisonMetrics

/-- Normalized expected-cost difference `(E[G(z_SAA, x_SAA, ξ)] - E[G(z_MH, x_MH, ξ)]) /
E[G(z_SAA, x_SAA, ξ)]` comparing SAA and MH solutions. -/
noncomputable def saaVsMhRelativeDiff {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zSAA zMH : ScheduleVec inst) (xSAA xMH : StaffingVec inst) : ℝ :=
  (expectedExternalCost inst μ demand zSAA xSAA -
    expectedExternalCost inst μ demand zMH xMH) / expectedExternalCost inst μ demand zSAA xSAA

@[simp, grind =]
lemma saaVsMhRelativeDiff_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zSAA zMH : ScheduleVec inst) (xSAA xMH : StaffingVec inst) :
    saaVsMhRelativeDiff inst μ demand zSAA zMH xSAA xMH =
      (expectedExternalCost inst μ demand zSAA xSAA -
        expectedExternalCost inst μ demand zMH xMH) /
        expectedExternalCost inst μ demand zSAA xSAA := rfl

/-- Because `expectedExternalCost` is nonnegative on well-formed instances, the normalized
SAA-vs-MH difference `saaVsMhRelativeDiff` is bounded above by `1` whenever the SAA expected
external cost is strictly positive. -/
theorem saaVsMhRelativeDiff_le_one {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zSAA zMH : ScheduleVec inst) (xSAA xMH : StaffingVec inst)
    (hPos : 0 < expectedExternalCost inst μ demand zSAA xSAA) :
    saaVsMhRelativeDiff inst μ demand zSAA zMH xSAA xMH ≤ 1 := by
  rw [saaVsMhRelativeDiff_apply, div_le_one hPos]
  linarith [expectedExternalCost_nonneg h μ demand zMH xMH]

/-- Matheuristic empirical Value of the Stochastic Solution
`E[G(z_EV, x_EV, ξ)] - E[G(z_MH, x_MH, ξ)]` evaluated at `(zMH, xMH)`. -/
noncomputable def mhEmpiricalVSS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV zMH : ScheduleVec inst) (xEV xMH : StaffingVec inst) : ℝ :=
  expectedExternalCost inst μ demand zEV xEV - expectedExternalCost inst μ demand zMH xMH

@[simp, grind =]
lemma mhEmpiricalVSS_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV zMH : ScheduleVec inst) (xEV xMH : StaffingVec inst) :
    mhEmpiricalVSS inst μ demand zEV zMH xEV xMH =
      expectedExternalCost inst μ demand zEV xEV -
        expectedExternalCost inst μ demand zMH xMH := rfl

/-- Matheuristic relative Value of the Stochastic Solution
`(E[G(z_EV, x_EV, ξ)] - E[G(z_MH, x_MH, ξ)]) / E[G(z_EV, x_EV, ξ)]`. -/
noncomputable def mhEmpiricalRelVSS {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV zMH : ScheduleVec inst) (xEV xMH : StaffingVec inst) : ℝ :=
  mhEmpiricalVSS inst μ demand zEV zMH xEV xMH / expectedExternalCost inst μ demand zEV xEV

@[simp, grind =]
lemma mhEmpiricalRelVSS_apply {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV zMH : ScheduleVec inst) (xEV xMH : StaffingVec inst) :
    mhEmpiricalRelVSS inst μ demand zEV zMH xEV xMH =
      mhEmpiricalVSS inst μ demand zEV zMH xEV xMH /
        expectedExternalCost inst μ demand zEV xEV := rfl

/-- For every feasible matheuristic solution `(zMH, xMH)`, the empirical matheuristic cost savings
`mhEmpiricalVSS` is a conservative lower bound on `valueOfStochasticSolution`. -/
theorem mhEmpiricalVSS_le_valueOfStochasticSolution {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst)
    {zMH : ScheduleVec inst} {xMH : StaffingVec inst} (hMH : inst.IsFeasibleSolution zMH xMH) :
    mhEmpiricalVSS inst μ demand zEV zMH xEV xMH ≤
      valueOfStochasticSolution inst μ demand zEV xEV := by
  rw [mhEmpiricalVSS_apply, valueOfStochasticSolution_apply]
  linarith [stochasticOptimalValue_le h μ demand hMH]

/-- `mhEmpiricalVSS` coincides with the exact `valueOfStochasticSolution` if and only if
`(zMH, xMH)` attains the true recourse optimal value `stochasticOptimalValue`. -/
theorem mhEmpiricalVSS_eq_valueOfStochasticSolution_iff {Ω : Type*} [MeasurableSpace Ω]
    (inst : ProjectSchedulingInstance) (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV zMH : ScheduleVec inst) (xEV xMH : StaffingVec inst) :
    mhEmpiricalVSS inst μ demand zEV zMH xEV xMH =
        valueOfStochasticSolution inst μ demand zEV xEV ↔
      expectedExternalCost inst μ demand zMH xMH = stochasticOptimalValue inst μ demand := by
  rw [mhEmpiricalVSS_apply, valueOfStochasticSolution_apply]
  constructor <;> intro heq <;> linarith

/-- Under strictly positive EV expected external cost, `mhEmpiricalRelVSS` is bounded above by
`relValueOfStochasticSolution` and by `1`. -/
theorem mhEmpiricalRelVSS_le_relValueOfStochasticSolution {Ω : Type*} [MeasurableSpace Ω]
    {inst : ProjectSchedulingInstance} (h : inst.IsWellFormedInstance)
    (μ : Measure Ω) (demand : Ω → DemandArray inst)
    (zEV : ScheduleVec inst) (xEV : StaffingVec inst)
    {zMH : ScheduleVec inst} {xMH : StaffingVec inst} (hMH : inst.IsFeasibleSolution zMH xMH)
    (hPos : 0 < expectedExternalCost inst μ demand zEV xEV) :
    mhEmpiricalRelVSS inst μ demand zEV zMH xEV xMH ≤
        relValueOfStochasticSolution inst μ demand zEV xEV ∧
      mhEmpiricalRelVSS inst μ demand zEV zMH xEV xMH ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [mhEmpiricalRelVSS_apply, relValueOfStochasticSolution_apply]
    exact div_le_div_of_nonneg_right
      (mhEmpiricalVSS_le_valueOfStochasticSolution h μ demand zEV xEV hMH) hPos.le
  · rw [mhEmpiricalRelVSS_apply, mhEmpiricalVSS_apply, div_le_one hPos]
    linarith [expectedExternalCost_nonneg h μ demand zMH xMH]

end MatheuristicComparisonMetrics

/-! ### Benchmark verification on `workedScheduleExampleInstance`, `exampleSchedulingInstance`, and
`equalDurationExampleInstance` -/

section BenchmarkExamples

/-- Unconditional verification on `workedScheduleExampleInstance` (`ES_0 = 1, LS_0 = 3, d_0 = 3,
LF_0 = 5`) that feasible staffing plans with capacity shortfalls at period `5` (for
`Z = ![3, 4, 5]`) and period `3` (for `Z = ![2, 3, 5]`) select bottleneck periods `5` and `3`
respectively, and backward `1`-moves (`δ = -1`) repair colliding predecessors to produce
`![2, 3, 4]` and `![1, 2, 5]`. -/
theorem example_workedSchedule_backward_kMove :
    let inst := workedScheduleExampleInstance
    let d : DemandArray inst := fun _ _ _ ↦ 10
    let μ := Measure.dirac d
    let Z₁ : ScheduleMatrix inst := fun _ ↦ ![3, 4, 5]
    let Z₂ : ScheduleMatrix inst := fun _ ↦ ![2, 3, 5]
    let x₁ : StaffingVec inst := fun _ t _ _ ↦ if t ∈ Finset.Icc 1 4 then 10 else 0
    let x₂ : StaffingVec inst := fun _ t _ _ ↦ if t ∈ ({1, 2, 4, 5} : Finset ℕ) then 10 else 0
    inst.IsFeasibleStaffing x₁ ∧
      inst.IsFeasibleStaffing x₂ ∧
      bottleneckPeriod inst μ id (scheduleVecOfMatrix inst Z₁) x₁ (by decide) = 5 ∧
      bottleneckPeriod inst μ id (scheduleVecOfMatrix inst Z₂) x₂ (by decide) = 3 ∧
      applyKMove inst μ id Z₁ x₁ (by decide) 1 (-1) = (fun _ ↦ ![2, 3, 4]) ∧
      applyKMove inst μ id Z₂ x₂ (by decide) 1 (-1) = (fun _ ↦ ![1, 2, 5]) := by
  intro inst d μ Z₁ Z₂ x₁ x₂
  have hZ₁ : inst.IsFeasibleScheduleMatrix Z₁ := workedScheduleExample_spec.2.2.2.2.2.2.1
  have hZ₂ : inst.IsFeasibleScheduleMatrix Z₂ := workedScheduleExample_spec.2.2.2.2.2.1
  have huniv_p : (Finset.univ : Finset (Fin inst.numProjects)) = {⟨0, by decide⟩} := by
    ext p; fin_cases p; simp
  have huniv_s : (Finset.univ : Finset (Fin inst.numSkills)) = {⟨0, by decide⟩} := by
    ext s; fin_cases s; simp
  have hcap : inst.capableResources ⟨0, by decide⟩ = {⟨0, by decide⟩} := by
    ext k; rw [inst.mem_capableResources_iff]; fin_cases k; rfl
  have hskill0 : inst.skillSet ⟨0, by decide⟩ = {⟨0, by decide⟩} := rfl
  have heff0 : inst.efficiency ⟨0, by decide⟩ ⟨0, by decide⟩ = 1.25 := rfl
  have hcap0 : ∀ t, inst.capacity ⟨0, by decide⟩ t = 20 := fun _ ↦ rfl
  have hx₁ : inst.IsFeasibleStaffing x₁ := by
    refine ⟨fun _ t _ _ ↦ by dsimp [x₁]; split_ifs <;> norm_num, fun p t s k hnot ↦ ?_,
      fun k t _ ↦ ?_⟩
    · fin_cases p; fin_cases s; fin_cases k
      rcases hnot with ht | hk
      · have htnot : t ∉ Finset.Icc 1 4 := by
          intro hm; apply ht
          change t ∈ Finset.Icc 1 5
          rw [Finset.mem_Icc] at hm ⊢; omega
        exact ite_eq_right htnot
      · rw [hcap] at hk; exact absurd (Finset.mem_singleton_self _) hk
    · fin_cases k
      rw [huniv_p, Finset.sum_singleton, hskill0, Finset.sum_singleton, heff0, hcap0]
      dsimp [x₁]
      split_ifs <;> norm_num
  have hx₂ : inst.IsFeasibleStaffing x₂ := by
    refine ⟨fun _ t _ _ ↦ by dsimp [x₂]; split_ifs <;> norm_num, fun p t s k hnot ↦ ?_,
      fun k t _ ↦ ?_⟩
    · fin_cases p; fin_cases s; fin_cases k
      rcases hnot with ht | hk
      · have htnot : t ∉ ({1, 2, 4, 5} : Finset ℕ) := by
          intro hm; apply ht
          change t ∈ Finset.Icc 1 5
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rw [Finset.mem_Icc]; omega
        exact ite_eq_right htnot
      · rw [hcap] at hk; exact absurd (Finset.mem_singleton_self _) hk
    · fin_cases k
      rw [huniv_p, Finset.sum_singleton, hskill0, Finset.sum_singleton, heff0, hcap0]
      dsimp [x₂]
      split_ifs <;> norm_num
  let p₀ : Fin inst.numProjects := ⟨0, by decide⟩
  have heval₁ : ∀ t : ℕ,
      expectedPeriodExternalCost inst μ id (scheduleVecOfMatrix inst Z₁) x₁ t =
        ∑ q : Fin (inst.duration p₀), activityPeriodExternalCost inst d Z₁ x₁ p₀ q t := by
    intro t
    rw [expectedPeriodExternalCost_dirac,
      ← sum_activityPeriodExternalCost_eq_periodExternalCost hZ₁ hx₁ d t,
      huniv_p, Finset.sum_singleton]
  have heval₂ : ∀ t : ℕ,
      expectedPeriodExternalCost inst μ id (scheduleVecOfMatrix inst Z₂) x₂ t =
        ∑ q : Fin (inst.duration p₀), activityPeriodExternalCost inst d Z₂ x₂ p₀ q t := by
    intro t
    rw [expectedPeriodExternalCost_dirac,
      ← sum_activityPeriodExternalCost_eq_periodExternalCost hZ₂ hx₂ d t,
      huniv_p, Finset.sum_singleton]
  have hact₁ : ∀ (q : Fin (inst.duration p₀)) (t : ℕ),
      activityPeriodExternalCost inst d Z₁ x₁ p₀ q t =
        if Z₁ p₀ q = t then
          800 * max (10 - x₁ p₀ t ⟨0, by decide⟩ ⟨0, by decide⟩) 0
        else 0 := by
    intro q t
    rw [activityPeriodExternalCost_def, huniv_s, Finset.sum_singleton, hcap, Finset.sum_singleton,
      ProbabilityTheory.callPayoff_apply]
    rfl
  have hact₂ : ∀ (q : Fin (inst.duration p₀)) (t : ℕ),
      activityPeriodExternalCost inst d Z₂ x₂ p₀ q t =
        if Z₂ p₀ q = t then
          800 * max (10 - x₂ p₀ t ⟨0, by decide⟩ ⟨0, by decide⟩) 0
        else 0 := by
    intro q t
    rw [activityPeriodExternalCost_def, huniv_s, Finset.sum_singleton, hcap, Finset.sum_singleton,
      ProbabilityTheory.callPayoff_apply]
    rfl
  have hsum_q : ∀ f : Fin (inst.duration p₀) → ℝ,
      (∑ q, f q) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
    fun f ↦ Fin.sum_univ_three f
  have hZ₁0 : Z₁ p₀ ⟨0, by decide⟩ = 3 := rfl
  have hZ₁1 : Z₁ p₀ ⟨1, by decide⟩ = 4 := rfl
  have hZ₁2 : Z₁ p₀ ⟨2, by decide⟩ = 5 := rfl
  have hZ₂0 : Z₂ p₀ ⟨0, by decide⟩ = 2 := rfl
  have hZ₂1 : Z₂ p₀ ⟨1, by decide⟩ = 3 := rfl
  have hZ₂2 : Z₂ p₀ ⟨2, by decide⟩ = 5 := rfl
  have hb₁ : bottleneckPeriod inst μ id (scheduleVecOfMatrix inst Z₁) x₁ (by decide) = 5 := by
    refine bottleneckPeriod_eq_of_strict_max inst μ id _ x₁ (by decide) (by decide) ?_
    intro t ht hne
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by
      rw [Finset.mem_Icc] at ht; change 1 ≤ t ∧ t ≤ 5 at ht; omega
    have h5 : expectedPeriodExternalCost inst μ id (scheduleVecOfMatrix inst Z₁) x₁ 5 = 8000 := by
      rw [heval₁ 5, hsum_q, hact₁, hact₁, hact₁, hZ₁0, hZ₁1, hZ₁2]
      norm_num [x₁]
    rcases ht_cases with rfl | rfl | rfl | rfl <;> {
      rw [h5, heval₁, hsum_q, hact₁, hact₁, hact₁, hZ₁0, hZ₁1, hZ₁2]
      norm_num [x₁]
    }
  have hb₂ : bottleneckPeriod inst μ id (scheduleVecOfMatrix inst Z₂) x₂ (by decide) = 3 := by
    refine bottleneckPeriod_eq_of_strict_max inst μ id _ x₂ (by decide) (by decide) ?_
    intro t ht hne
    have ht_cases : t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 := by
      rw [Finset.mem_Icc] at ht; change 1 ≤ t ∧ t ≤ 5 at ht; omega
    have h3 : expectedPeriodExternalCost inst μ id (scheduleVecOfMatrix inst Z₂) x₂ 3 = 8000 := by
      rw [heval₂ 3, hsum_q, hact₂, hact₂, hact₂, hZ₂0, hZ₂1, hZ₂2]
      norm_num [x₂]
    rcases ht_cases with rfl | rfl | rfl | rfl <;> {
      rw [h3, heval₂, hsum_q, hact₂, hact₂, hact₂, hZ₂0, hZ₂1, hZ₂2]
      norm_num [x₂]
    }
  have hm := workedScheduleExample_backward_move μ id x₁ x₂ hb₁ hb₂
  exact ⟨hx₁, hx₂, hb₁, hb₂, hm.1, hm.2⟩

/-- Repairing an infeasible schedule matrix on `exampleSchedulingInstance` restores
`IsFeasibleScheduleMatrix` under both forward and backward repair. -/
theorem example_repairSchedule_feasible :
    let ZBad : ScheduleMatrix exampleSchedulingInstance := fun p q ↦
      match p.val, q.val with
      | 0, _ => 1
      | 1, 0 => 4
      | _, _ => 2
    exampleSchedulingInstance.IsFeasibleScheduleMatrix
        (repairSchedule exampleSchedulingInstance ZBad) ∧
      exampleSchedulingInstance.IsFeasibleScheduleMatrix
        (repairScheduleBackward exampleSchedulingInstance ZBad) :=
  ⟨isFeasibleScheduleMatrix_repairSchedule isWellFormed_exampleSchedulingInstance _,
    isFeasibleScheduleMatrix_repairScheduleBackward isWellFormed_exampleSchedulingInstance _⟩

/-- Two-project equal-duration instance with distinct start windows `[2, 3]` and `[1, 2]`
verifying `perturbSwapSchedule` and `mhOuterIter` across distinct projects `p₁ = 0 ≠ p₂ = 1`. -/
def equalDurationExampleInstance : ProjectSchedulingInstance where
  numProjects := 2
  numSkills := 1
  numResources := 1
  horizon := 5
  duration := ![3, 3]
  earliestStart := ![2, 1]
  latestStart := ![3, 2]
  skillSet := ![({0} : Finset (Fin 1))]
  efficiency := fun _ _ ↦ 1
  capacity := fun _ _ ↦ 20
  externalCost := ![800]

/-- Verification that `equalDurationExampleInstance` satisfies `IsWellFormedInstance`. -/
theorem isWellFormed_equalDurationExampleInstance :
    equalDurationExampleInstance.IsWellFormedInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro p; fin_cases p <;> decide
  · intro s k _; fin_cases s; fin_cases k; dsimp [equalDurationExampleInstance]; norm_num
  · intro s k hsk; fin_cases s; fin_cases k; exact absurd (by decide) hsk
  · intro k t _; dsimp [equalDurationExampleInstance]; norm_num
  · intro s; fin_cases s; dsimp [equalDurationExampleInstance]; norm_num

/-- Applying `perturbSwapSchedule` to the two distinct equal-duration projects `p₁ = 0` and
`p₂ = 1` of `equalDurationExampleInstance` yields a feasible schedule matrix. -/
theorem example_perturbSwapSchedule_feasible :
    let Z : ScheduleMatrix equalDurationExampleInstance := fun p q ↦
      match p.val, q.val with
      | 0, 0 => 2
      | 0, 1 => 4
      | 0, _ => 5
      | 1, 0 => 1
      | 1, 1 => 2
      | _, _ => 3
    equalDurationExampleInstance.IsFeasibleScheduleMatrix
      (perturbSwapSchedule equalDurationExampleInstance
        ⟨0, by decide⟩ ⟨1, by decide⟩ rfl Z) :=
  isFeasibleScheduleMatrix_perturbSwapSchedule isWellFormed_equalDurationExampleInstance
    ⟨0, by decide⟩ ⟨1, by decide⟩ rfl _

/-- End-to-end instantiation of `mhOuterIter` wired with `aitkenFWObjective` (`modifiedFrankWolfeFS`
and `aitkenExtrapolate`, `iMin = 50`, `iTilde = 1000`, `kMax = 3`, `piFactor = 0.15`) on
`equalDurationExampleInstance` under mutually independent symmetric triangular work-package demands
(`Measure.pi` of `symmetricTriangularDemandMeasure 10 0.7 1.3`). -/
theorem example_mhOuterIter_feasible (N : ℕ) :
    let inst := equalDurationExampleInstance
    let μ₀ := symmetricTriangularDemandMeasure 10 0.7 1.3
    let μ : Measure (WorkPackageIdx inst → ℝ) := Measure.pi fun _ ↦ μ₀
    let demand : (WorkPackageIdx inst → ℝ) → DemandArray inst := fun ω p s q ↦ ω ⟨p, (s, q)⟩
    let u₀ : UtilizationVec inst :=
      fun _ν ↦ Pi.single (⟨0, by decide⟩, ⟨0, by decide⟩) (1 : ℝ)
    let eval := aitkenFWObjective inst (by decide) (by decide) μ demand Finset.univ.toList u₀
    let Z₀ := repairSchedule inst (fun p q ↦ inst.earliestStart p + q.val)
    let swaps : ℕ → List (EqualDurationSwap inst) :=
      fun _ ↦ [⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨rfl⟩⟩]
    let out := mhOuterIter inst μ demand
      (fun Z ↦ staffingFromUtilization inst
        (modifiedFrankWolfeFS inst (by decide) (by decide) μ demand
          (scheduleVecOfMatrix inst Z) Finset.univ.toList u₀ 50))
      (by decide) eval 50 1000 3 6 0.15 (fun _ ↦ false) swaps Z₀ N
    ProbabilityTheory.iIndepFun (fun (i : WorkPackageIdx inst) ω ↦ demand ω i.1 i.2.1 i.2.2) μ ∧
      inst.IsFeasibleScheduleMatrix out.1 ∧ inst.IsFeasibleScheduleMatrix out.2.1 := by
  intro inst μ₀ μ demand u₀ eval Z₀ swaps out
  have hprob₀ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_symmetricTriangularDemandMeasure (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id),
    isFeasibleScheduleMatrix_mhOuterIter isWellFormed_equalDurationExampleInstance
      μ demand _ (by decide) eval 50 1000 3 6 0.15 _ swaps
      (isFeasibleScheduleMatrix_repairSchedule isWellFormed_equalDurationExampleInstance _) N⟩

end BenchmarkExamples

end Papers.arxiv_1812_00664

end
