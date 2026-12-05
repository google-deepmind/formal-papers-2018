module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soonho Kong, Armando Solar-Lezama, Sicun
   Gao, "Delta-Decision Procedures for Exists-Forall Problems over the Reals", arXiv:1807.08137,
   https://arxiv.org/abs/1807.08137. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Interval.Basic
public import Papers.arxiv_1807_08137.Box
public import Papers.arxiv_1807_08137.BranchAndPrune
public import Papers.arxiv_1807_08137.Language
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# `∀`-Clause Pruning (`Algorithm 2`), Double-Sided Error Control, Lemma 1, and Theorem 1

This module formalizes Sections 3 and 4 of Soonho Kong, Armando Solar-Lezama, and Sicun Gao,
*"Delta-Decision Procedures for Exists-Forall Problems over the Reals"* (`arXiv:1807.08137`):

* **Double-sided error control** (Section 3.2, `main.tex:361-440`): `IsDeltaCompleteCESolver`,
  `double_sided_sat_case` (`δ' < ε`), `double_sided_unsat_case` (`ε < δ`), and the construction
  `ceSolverOfGroundWitness` building a `δ'`-complete counterexample solver from Algorithm 1 on
  `B_x × B_y`.
* **Algorithm 2 (`algo:generic`, `main.tex:323-347`)**: `forallPruneStep` and `forallPruneLoop`
  (with the corrected fixed-point termination condition `B_next = B_x`, fixing the typographical
  inversion `B_x ≠ B_x^{prev}` on `main.tex:343`).
* **Lemma 1 (`lem:welldefined-forall-pruning`, `main.tex:541-555`)**:
  - Reductiveness (`forallPruneLoop_le`) and solution preservation (`forallPruneLoop_sound`).
  - Sharp fixed-`δ` repair (`forallPruneLoop_isDeltaWellDefined`): under `ContinuousRealStructure`,
    uniformly well-defined base pruning operators, and `0 < δ' < ε < δ`, Algorithm 2 satisfies
    `IsDeltaWellDefinedPruningOp` on any compact initial box `B_x0`.
  - Adaptive-parameter scale-free repair (`adaptiveForallPrune_faithful_posWidth`): for
    `L`-Lipschitz constraints, scaling `ε(B)` and `δ'(B)` proportionally to `‖B‖` recovers
    scale-free Definition 5(3) on all positive-width boxes.
* **Theorem 1 (`δ`-Completeness, `main.tex:557-561`)**:
  - `theorem_delta_completeness` and `theorem_delta_completeness_of_xyBasePruners`:
    combining Algorithm 2 with Algorithm 1 yields a terminating `δ`-complete decision procedure
    for arbitrary `CNF^∀` formulas in `L_{ℝ_F}`.
  - `theorem_delta_completeness_lipschitz_endToEnd`: a fully self-contained end-to-end
    instantiation constructing both the base pruning operators and the inner counterexample
    solver via `lipschitzPrune` and Algorithm 1.
-/

public section

namespace Papers.arxiv_1807_08137

universe u v

open FirstOrder

/-! ### Section 3.2 (`main.tex:361-440`): Double-Sided Error Control -/

/-- Specification of a `δ'`-complete ground counterexample solver for the `ε`-strengthened
negation `ψ^{+ε}(x, y) := ⋀_{c ∈ cl.lits} (c.eval x y ≤ -ε)` of a `∀`-clause `cl` on `B_x × B_y`
(Algorithm 2 Line 6, `main.tex:332`, and Section 3.2, `main.tex:418-440`). -/
structure IsDeltaCompleteCESolver {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (ε δ' : ℚ) (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ)) : Prop where
  /-- `unsat` case (`b = ∅`): no `(x, y) ∈ B_x × B_y` satisfies `⋀_i f_i(x, y) ≤ -ε`, so for
  every `(x, y) ∈ B_x × B_y` some literal satisfies `f_i(x, y) > -ε`. -/
  unsat_spec : ∀ B_x, ceSolve B_x = none →
    ∀ x ∈ B_x, ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.eval x y > -(ε : ℝ)
  /-- `δ'`-sat case (`some b`): `b ∈ B_y` and there exists `a ∈ B_x` such that every literal
  satisfies `f_i(a, b) ≤ -(ε - δ')`. -/
  sat_spec : ∀ B_x b, ceSolve B_x = some b →
    b ∈ B_y ∧ ∃ a ∈ B_x, ∀ c ∈ cl.lits, c.eval a b ≤ -((ε - δ' : ℚ) : ℝ)

/-- Double-sided error control, `δ'`-sat case (`main.tex:419-428`): whenever `δ' < ε`, any
counterexample `b` returned by `ceSolve B_x` is genuine (non-spurious), witnessing
`∀ c ∈ cl.lits, c.eval a b < 0` for some `a ∈ B_x`. -/
theorem double_sided_sat_case {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} {cl : ForallClause L nx ny} {B_y : Interval (Fin ny → ℝ)}
    {ε δ' : ℚ} {ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ)}
    (hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve)
    (hlt : δ' < ε) {B_x : Interval (Fin nx → ℝ)} {b : Fin ny → ℝ}
    (hsat : ceSolve B_x = some b) :
    b ∈ B_y ∧ ∃ a ∈ B_x, ∀ c ∈ cl.lits, c.eval a b < 0 := by
  obtain ⟨hb, a, ha, hle⟩ := hce.sat_spec B_x b hsat
  refine ⟨hb, a, ha, fun c hc ↦ ?_⟩
  have hpos : (0 : ℝ) < ((ε - δ' : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hlt)
  linarith [hle c hc]

/-- Double-sided error control, `unsat` case (`main.tex:429-440`): whenever `ε < δ` (or `ε ≤ δ`)
and `ceSolve B_x = none`, every `x ∈ B_x` satisfies both `cl^{-ε}(x)` and `cl^{-δ}(x)` on `B_y`. -/
theorem double_sided_unsat_case {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} {cl : ForallClause L nx ny} {B_y : Interval (Fin ny → ℝ)}
    {ε δ' δ : ℚ} {ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ)}
    (hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve)
    (hle : ε ≤ δ) {B_x : Interval (Fin nx → ℝ)} (hnone : ceSolve B_x = none) :
    ∀ x ∈ B_x, cl.HoldsWeakeningOn B_y ε x ∧ cl.HoldsWeakeningOn B_y δ x := by
  intro x hx
  have hε : cl.HoldsWeakeningOn B_y ε x := by
    rw [ForallClause.holdsWeakeningOn_iff]
    intro y hy
    obtain ⟨c, hc, hgt⟩ := hce.unsat_spec B_x hnone x hx y hy
    exact ⟨c, hc, (c.holdsWeakening_iff ε x y).mpr (le_of_lt hgt)⟩
  exact ⟨hε, cl.holdsWeakeningOn_mono hle hε⟩

/-- Build a counterexample solver `B_x ↦ Option (Fin ny → ℝ)` from a box-witnessing ground
solver (such as Algorithm 1 `branchAndPruneWitness`) on `boxProd B_x B_y`. -/
noncomputable def ceSolverOfGroundWitness {nx ny : ℕ}
    (groundWitness : Interval (Fin nx → ℝ) → Option (Interval (Fin (nx + ny) → ℝ)))
    (B_x : Interval (Fin nx → ℝ)) : Option (Fin ny → ℝ) :=
  match groundWitness B_x with
  | none => none
  | some W => W.recBotCoe none fun s ↦ some (vecProjY (boxMid s))

/-- A `δ'`-complete witness-returning Algorithm 1 solver for the strengthened negation
`ψ^{+ε}(x, y) := ⋀_c (-c.eval x y - ε ≥ 0)` on `B_x × B_y` yields a genuine
`IsDeltaCompleteCESolver`. -/
theorem isDeltaCompleteCESolver_of_groundPrune {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (ε δ' : ℚ) (hδ' : 0 < δ')
    (negPrune : AtomicConstraint L nx ny →
      Interval (Fin (nx + ny) → ℝ) → Interval (Fin (nx + ny) → ℝ))
    (hwd : ∀ c ∈ cl.lits,
      IsWellDefinedPruningOp
        (fun z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ 0)
        (fun r z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ -r)
        (negPrune c)) :
    ∃ (η_ce : ℚ) (hη_ce : 0 < η_ce),
      IsDeltaCompleteCESolver cl B_y ε δ'
        (ceSolverOfGroundWitness fun B_x ↦
          branchAndPruneWitness (pruneList (cl.lits.map negPrune))
            η_ce hη_ce (boxProd B_x B_y)) := by
  cases cl with
  | mk lits =>
    have hex : ∃ η_faith : ℚ, 0 < η_faith ∧
        ∀ B : Interval (Fin (nx + ny) → ℝ),
          boxNorm B < (η_faith : ℝ) → pruneList (lits.map negPrune) B ≠ ⊥ →
          ∀ z ∈ pruneList (lits.map negPrune) B,
            ∀ c ∈ lits, -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ -(δ' : ℝ) := by
      induction lits with
      | nil =>
        refine ⟨1, one_pos, fun _ _ _ _ _ c hc ↦ absurd hc List.not_mem_nil⟩
      | cons hd tl ih =>
        have hhd := hwd hd List.mem_cons_self
        obtain ⟨c₁, hc₁, hfaith₁⟩ := hhd.faithful
        obtain ⟨η₂, hη₂, hfaith₂⟩ := ih (fun c hc ↦ hwd c (List.mem_cons_of_mem hd hc))
        refine ⟨min (δ' / c₁) η₂, lt_min (div_pos hδ' hc₁) hη₂, ?_⟩
        intro B hnorm hne z hz c hc
        simp only [List.map_cons, pruneList_cons] at hne hz
        set B₁ := boxInter B (negPrune hd B)
        have hB₁le : B₁ ≤ B := boxInter_le_left B (negPrune hd B)
        have hleB₁ : pruneList (tl.map negPrune) B₁ ≤ B₁ := pruneList_le _ B₁
        rcases List.mem_cons.mp hc with rfl | hctl
        · have hnorm₁ : boxNorm (negPrune c B) < ((δ' / c₁ : ℚ) : ℝ) :=
            lt_of_le_of_lt (boxNorm_mono (hhd.reductive B))
              (lt_of_lt_of_le hnorm (Rat.cast_le.mpr (min_le_left _ _)))
          have hzB₁ : z ∈ B₁ := Interval.coe_subset_coe.mpr hleB₁ hz
          have hzop : z ∈ negPrune c B := (mem_boxInter.mp hzB₁).2
          have hopne : negPrune c B ≠ ⊥ := by
            intro hbot; rw [hbot] at hzop; exact not_mem_bot_interval z hzop
          have hres := hfaith₁ B (δ' / c₁) (div_pos hδ' hc₁) hopne hnorm₁ z hzop
          have hmul : (c₁ * (δ' / c₁) : ℚ) = δ' := mul_div_cancel₀ δ' (ne_of_gt hc₁)
          rwa [hmul] at hres
        · have hnorm₂ : boxNorm B₁ < (η₂ : ℝ) :=
            lt_of_le_of_lt (boxNorm_mono hB₁le)
              (lt_of_lt_of_le hnorm (Rat.cast_le.mpr (min_le_right _ _)))
          exact hfaith₂ B₁ hnorm₂ hne z hz c hctl
    have hconj : ∀ B₀ : Interval (Fin (nx + ny) → ℝ),
        IsDeltaWellDefinedPruningOp B₀
          (fun z ↦ ∀ c ∈ lits, -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ 0)
          (fun z ↦ ∀ c ∈ lits, -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ -(δ' : ℝ))
          (pruneList (lits.map negPrune)) := by
      intro B₀
      exact pruneList_isDeltaWellDefined B₀ lits _ _ negPrune
        (fun c hc ↦ (hwd c hc).toDeltaWellDefined B₀ hδ')
    obtain ⟨η_faith, hη_faith, hfaith⟩ := hex
    refine ⟨η_faith / 2, half_pos hη_faith, ?_⟩
    refine ⟨?_, ?_⟩
    · intro B_x hnone x hx y hy
      have hgw : branchAndPruneWitness (pruneList (lits.map negPrune))
          (η_faith / 2) (half_pos hη_faith) (boxProd B_x B_y) = none := by
        unfold ceSolverOfGroundWitness at hnone
        dsimp only at hnone
        cases hres : branchAndPruneWitness (pruneList (lits.map negPrune))
            (η_faith / 2) (half_pos hη_faith) (boxProd B_x B_y) with
        | none => rfl
        | some W =>
          rw [hres] at hnone
          obtain ⟨_, hWne, _, _⟩ := branchAndPruneWitness_sat
            (B₀ := boxProd B_x B_y) (fun B _ ↦ hfaith B) (half_pos hη_faith)
            (half_lt_self hη_faith) hres
          cases W with
          | bot => exact absurd rfl hWne
          | coe s =>
            change some (vecProjY (boxMid s)) = none at hnone
            exact absurd hnone (by simp)
      have hunsat := branchAndPruneWitness_unsat
        (B₀ := boxProd B_x B_y) (hconj (boxProd B_x B_y)).sound (half_pos hη_faith) hgw
        (Fin.append x y) (mem_boxProd_append.mpr ⟨hx, hy⟩)
      push Not at hunsat
      obtain ⟨c, hc, hlt⟩ := hunsat
      simp only [vecProjX_append, vecProjY_append] at hlt
      exact ⟨c, hc, by linarith⟩
    · intro B_x b hsome
      unfold ceSolverOfGroundWitness at hsome
      dsimp only at hsome
      cases hres : branchAndPruneWitness (pruneList (lits.map negPrune))
          (η_faith / 2) (half_pos hη_faith) (boxProd B_x B_y) with
      | none => rw [hres] at hsome; exact absurd hsome (by simp)
      | some W =>
        rw [hres] at hsome
        obtain ⟨hWle, hWne, _, hWweak⟩ := branchAndPruneWitness_sat
          (B₀ := boxProd B_x B_y) (fun B _ ↦ hfaith B) (half_pos hη_faith)
          (half_lt_self hη_faith) hres
        cases W with
        | bot => exact absurd rfl hWne
        | coe s =>
          have hb : vecProjY (boxMid s) = b := by
            change some (vecProjY (boxMid s)) = some b at hsome
            exact Option.some.inj hsome
          have hmidW : boxMid s ∈ (s : Interval (Fin (nx + ny) → ℝ)) := boxMid_mem s
          have hmidProd : boxMid s ∈ boxProd B_x B_y := Interval.coe_subset_coe.mpr hWle hmidW
          have hmem := mem_boxProd.mp hmidProd
          refine ⟨hb ▸ hmem.2, vecProjX (boxMid s), hmem.1, ?_⟩
          intro c hc
          have hw := hWweak (boxMid s) hmidW c hc
          rw [← hb]
          have hcast : ((ε - δ' : ℚ) : ℝ) = (ε : ℝ) - (δ' : ℝ) := Rat.cast_sub ε δ'
          rw [hcast]
          linarith

/-! ### Algorithm 2 (`algo:generic`, `main.tex:323-347`): `∀`-Clause Pruning -/

/-- One iteration of Algorithm 2 (`∀`-Clause Pruning, `main.tex:327-345`): query for a
counterexample `b`; if none, return `B_x`; otherwise prune `B_x` against each literal
`f_i(x, b) ≥ 0` and take the box-hull `⨆_i B_i`. -/
noncomputable def forallPruneStep {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (B_x : Interval (Fin nx → ℝ)) : Interval (Fin nx → ℝ) :=
  match ceSolve B_x with
  | none => B_x
  | some b => (lits.map fun c ↦ boxInter B_x (basePrune c b B_x)).foldr (· ⊔ ·) ⊥

/-- Algorithm 2 (`∀`-Clause Pruning, `main.tex:323-347`) iterating `forallPruneStep` up to
`maxSteps` iterations and stopping early as soon as a fixed point `B_next = B_x` is reached
(correcting the typographical `\Until{B_x ≠ B_x^{prev}}` on `main.tex:343`). -/
noncomputable def forallPruneLoop {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ)) :
    ℕ → Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ)
  | 0, B_x => B_x
  | k + 1, B_x => by
    classical
    let B_next := forallPruneStep lits basePrune ceSolve B_x
    exact if B_next = B_x then B_x else forallPruneLoop lits basePrune ceSolve k B_next

theorem forallPruneStep_of_none {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    {B_x : Interval (Fin nx → ℝ)} (hnone : ceSolve B_x = none) :
    forallPruneStep lits basePrune ceSolve B_x = B_x := by
  unfold forallPruneStep
  rw [hnone]

theorem forallPruneStep_of_some {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    {B_x : Interval (Fin nx → ℝ)} {b : Fin ny → ℝ} (hsome : ceSolve B_x = some b) :
    forallPruneStep lits basePrune ceSolve B_x =
      (lits.map fun c ↦ boxInter B_x (basePrune c b B_x)).foldr (· ⊔ ·) ⊥ := by
  unfold forallPruneStep
  rw [hsome]

theorem forallPruneLoop_eq_self_of_step_eq {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (k : ℕ) {B_x : Interval (Fin nx → ℝ)}
    (hfp : forallPruneStep lits basePrune ceSolve B_x = B_x) :
    forallPruneLoop lits basePrune ceSolve (k + 1) B_x = B_x := by
  classical
  unfold forallPruneLoop
  dsimp only
  rw [ite_eq_left hfp]

/-! ### Lemma 1, Conditions 1 and 2 (`main.tex:549-552`): Reductiveness and Soundness -/

/-- Lemma 1, Condition 1 (single step): `forallPruneStep B_x ⊆ B_x`. -/
theorem forallPruneStep_le {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (B_x : Interval (Fin nx → ℝ)) :
    forallPruneStep lits basePrune ceSolve B_x ≤ B_x := by
  unfold forallPruneStep
  cases ceSolve B_x with
  | none => exact le_rfl
  | some b =>
    rw [foldr_sup_le_iff]
    intro B hB
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hB
    exact boxInter_le_left B_x (basePrune c b B_x)

/-- Lemma 1, Condition 1 (fixed-point loop): `forallPruneLoop ... k B_x ⊆ B_x`. -/
theorem forallPruneLoop_le {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (k : ℕ) (B_x : Interval (Fin nx → ℝ)) :
    forallPruneLoop lits basePrune ceSolve k B_x ≤ B_x := by
  induction k generalizing B_x with
  | zero => exact le_rfl
  | succ k ih =>
    classical
    unfold forallPruneLoop
    dsimp only
    split_ifs
    · exact le_rfl
    · exact le_trans (ih _) (forallPruneStep_le lits basePrune ceSolve B_x)

/-- Lemma 1, Condition 2 (single step, `main.tex:552`): any solution `a ∈ B_x` of the `∀`-clause
`cl` on `B_y` is preserved by `forallPruneStep`. -/
theorem forallPruneStep_sound {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}
    (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbaseSound : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B a, a ∈ B → c.eval a b ≥ 0 → a ∈ basePrune c b B)
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hceMem : ∀ B b, ceSolve B = some b → b ∈ B_y)
    (B_x : Interval (Fin nx → ℝ)) (a : Fin nx → ℝ) (ha : a ∈ B_x)
    (hholds : cl.HoldsOn B_y a) :
    a ∈ forallPruneStep cl.lits basePrune ceSolve B_x := by
  unfold forallPruneStep
  cases hce : ceSolve B_x with
  | none => exact ha
  | some b =>
    have hb : b ∈ B_y := hceMem B_x b hce
    obtain ⟨c, hc, hcholds⟩ := (cl.holdsOn_iff B_y a).mp hholds b hb
    have haInter : a ∈ boxInter B_x (basePrune c b B_x) :=
      mem_boxInter.mpr ⟨ha, hbaseSound c hc b hb B_x a ha (c.holds_imp_eval_nonneg hcholds)⟩
    have hmemList : boxInter B_x (basePrune c b B_x) ∈
        cl.lits.map (fun c ↦ boxInter B_x (basePrune c b B_x)) :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    exact Interval.coe_subset_coe.mpr (le_foldr_sup hmemList) haInter

/-- Lemma 1, Condition 2 (fixed-point loop): `forallPruneLoop` preserves all solutions of `cl`
in `B_x`. -/
theorem forallPruneLoop_sound {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}
    (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbaseSound : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B a, a ∈ B → c.eval a b ≥ 0 → a ∈ basePrune c b B)
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hceMem : ∀ B b, ceSolve B = some b → b ∈ B_y)
    (k : ℕ) (B_x : Interval (Fin nx → ℝ)) (a : Fin nx → ℝ) (ha : a ∈ B_x)
    (hholds : cl.HoldsOn B_y a) :
    a ∈ forallPruneLoop cl.lits basePrune ceSolve k B_x := by
  induction k generalizing B_x with
  | zero => exact ha
  | succ k ih =>
    classical
    unfold forallPruneLoop
    dsimp only
    split_ifs
    · exact ha
    · exact ih _ (forallPruneStep_sound cl B_y basePrune hbaseSound ceSolve hceMem B_x a ha hholds)

/-! ### Uniform continuity modulus on compact boxes -/

/-- Every finite list of atomic constraints in a `ContinuousRealStructure` admits a common
positive rational modulus of uniform continuity in `x` across compact boxes `B_x0 × B_y`. -/
theorem exists_uniform_modulus_list {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    [ContinuousRealStructure L] {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ η₀ : ℚ, 0 < η₀ ∧
      ∀ c ∈ lits, ∀ x₁ ∈ B_x0, ∀ x₂ ∈ B_x0, ∀ y ∈ B_y,
        ‖x₁ - x₂‖ < (η₀ : ℝ) → |c.eval x₁ y - c.eval x₂ y| < γ := by
  induction lits with
  | nil =>
    exact ⟨1, one_pos, fun _ hc ↦ absurd hc List.not_mem_nil⟩
  | cons hd tl ih =>
    obtain ⟨η_tl, hη_tl, hmod_tl⟩ := ih
    have hcomp : IsCompact ((B_x0 : Set (Fin nx → ℝ)) ×ˢ (B_y : Set (Fin ny → ℝ))) :=
      (isCompact_box B_x0).prod (isCompact_box B_y)
    have huc : UniformContinuousOn (fun p : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ hd.eval p.1 p.2)
        ((B_x0 : Set (Fin nx → ℝ)) ×ˢ (B_y : Set (Fin ny → ℝ))) :=
      IsCompact.uniformContinuousOn_of_continuous hcomp hd.continuous_eval.continuousOn
    obtain ⟨δ_r, hδ_r, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc γ hγ
    obtain ⟨η_hd, hη_hd_pos, hη_hd_lt⟩ := exists_rat_btwn hδ_r
    have hη_hd_q : 0 < η_hd := Rat.cast_pos.mp (by simpa only [Rat.cast_zero] using hη_hd_pos)
    refine ⟨min η_hd η_tl, lt_min hη_hd_q hη_tl, ?_⟩
    intro c hc x₁ hx₁ x₂ hx₂ y hy hdist
    rcases List.mem_cons.mp hc with rfl | hctl
    · have hdist_lt : dist (x₁, y) (x₂, y) < δ_r := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        exact lt_trans (lt_of_lt_of_le hdist (Rat.cast_le.mpr (min_le_left _ _))) hη_hd_lt
      have hres := hδ_spec (x₁, y) ⟨hx₁, hy⟩ (x₂, y) ⟨hx₂, hy⟩ hdist_lt
      rwa [Real.dist_eq] at hres
    · exact hmod_tl c hctl x₁ hx₁ x₂ hx₂ y hy
        (lt_of_lt_of_le hdist (Rat.cast_le.mpr (min_le_right _ _)))

/-- Common upper bound on faithfulness constants across a finite list of uniformly well-defined
base pruning operators (note: `max`, correcting `c = min_i c_i` in `main.tex:554`). -/
theorem exists_common_base_constant {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny)) (B_y : Interval (Fin ny → ℝ))
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbase : ∀ c ∈ lits, IsUniformBasePruningOp c.eval B_y (basePrune c)) :
    ∃ C : ℚ, 0 < C ∧
      ∀ c ∈ lits, ∀ b ∈ B_y, ∀ B, ∀ ε : ℚ, 0 < ε →
        basePrune c b B ≠ ⊥ → boxNorm (basePrune c b B) < (ε : ℝ) →
        ∀ a ∈ basePrune c b B, c.eval a b ≥ -((C * ε : ℚ) : ℝ) := by
  induction lits with
  | nil =>
    exact ⟨1, one_pos, fun _ hc ↦ absurd hc List.not_mem_nil⟩
  | cons hd tl ih =>
    obtain ⟨c₁, hc₁, hfaith₁⟩ := (hbase hd List.mem_cons_self).faithful
    obtain ⟨C₂, hC₂, hfaith₂⟩ := ih (fun c hc ↦ hbase c (List.mem_cons_of_mem hd hc))
    refine ⟨max c₁ C₂, lt_of_lt_of_le hc₁ (le_max_left c₁ C₂), ?_⟩
    intro c hc b hb B ε hε hne hnorm a ha
    have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε
    rcases List.mem_cons.mp hc with rfl | hctl
    · have h1 := hfaith₁ b hb B ε hε hne hnorm a ha
      have hmul : ((c₁ * ε : ℚ) : ℝ) ≤ ((max c₁ C₂ * ε : ℚ) : ℝ) := by
        rw [Rat.cast_mul, Rat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (le_max_left c₁ C₂)) (le_of_lt hεR)
      linarith
    · have h2 := hfaith₂ c hctl b hb B ε hε hne hnorm a ha
      have hmul : ((C₂ * ε : ℚ) : ℝ) ≤ ((max c₁ C₂ * ε : ℚ) : ℝ) := by
        rw [Rat.cast_mul, Rat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (le_max_right c₁ C₂)) (le_of_lt hεR)
      linarith

/-! ### Lemma 1, Condition 3_δ (Sharp Repair of `lem:welldefined-forall-pruning`) -/

/-- Core small-box elimination lemma: on any subbox `B_x ≤ B_x0` smaller than the combined
continuity/faithfulness threshold `η`, finding any `δ'`-sat counterexample `b` forces every
literal's pruned box `B_i` to be empty, so `forallPruneStep` returns `⊥` in a single step. -/
theorem forallPruneStep_eq_bot_of_sat_small {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} {cl : ForallClause L nx ny}
    {B_x0 : Interval (Fin nx → ℝ)} {B_y : Interval (Fin ny → ℝ)}
    {ε δ' C η : ℚ}
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve)
    (hη : 0 < η)
    (hCη : (C * η : ℚ) ≤ (ε - δ') / 2)
    (hmod : ∀ c ∈ cl.lits, ∀ x₁ ∈ B_x0, ∀ x₂ ∈ B_x0, ∀ y ∈ B_y,
      ‖x₁ - x₂‖ < (η : ℝ) → |c.eval x₁ y - c.eval x₂ y| < ((ε - δ' : ℚ) : ℝ) / 2)
    (hfaith : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B, ∀ r : ℚ, 0 < r →
      basePrune c b B ≠ ⊥ → boxNorm (basePrune c b B) < (r : ℝ) →
      ∀ a ∈ basePrune c b B, c.eval a b ≥ -((C * r : ℚ) : ℝ))
    (hred : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B, basePrune c b B ≤ B)
    {B_x : Interval (Fin nx → ℝ)} (hBle : B_x ≤ B_x0) (hnorm : boxNorm B_x < (η : ℝ))
    {b : Fin ny → ℝ} (hsat : ceSolve B_x = some b) :
    forallPruneStep cl.lits basePrune ceSolve B_x = ⊥ := by
  obtain ⟨hb, a₀, ha₀B, hle⟩ := hce.sat_spec B_x b hsat
  unfold forallPruneStep
  rw [hsat, foldr_sup_eq_bot_iff]
  intro B hB
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
  by_contra hne
  obtain ⟨a₁, ha₁⟩ := (interval_ne_bot_iff_nonempty _).mp hne
  have ha₁B : a₁ ∈ B_x := (mem_boxInter.mp ha₁).1
  have ha₁P : a₁ ∈ basePrune c b B_x := (mem_boxInter.mp ha₁).2
  have hPne : basePrune c b B_x ≠ ⊥ := by
    intro hbot; rw [hbot] at ha₁P; exact not_mem_bot_interval a₁ ha₁P
  have hPnorm : boxNorm (basePrune c b B_x) < (η : ℝ) :=
    lt_of_le_of_lt (boxNorm_mono (hred c hc b hb B_x)) hnorm
  have hlow : c.eval a₁ b ≥ -((C * η : ℚ) : ℝ) :=
    hfaith c hc b hb B_x η hη hPne hPnorm a₁ ha₁P
  have hdist : ‖a₁ - a₀‖ < (η : ℝ) :=
    lt_of_le_of_lt (norm_sub_le_boxNorm ha₁B ha₀B) hnorm
  have hdiff : |c.eval a₁ b - c.eval a₀ b| < ((ε - δ' : ℚ) : ℝ) / 2 :=
    hmod c hc a₁ (Interval.coe_subset_coe.mpr hBle ha₁B)
      a₀ (Interval.coe_subset_coe.mpr hBle ha₀B) b hb hdist
  have hup : c.eval a₀ b ≤ -((ε - δ' : ℚ) : ℝ) := hle c hc
  have hCηR : ((C * η : ℚ) : ℝ) ≤ ((ε - δ' : ℚ) : ℝ) / 2 := by
    have hq : ((C * η : ℚ) : ℝ) ≤ (((ε - δ') / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hCη
    simpa only [Rat.cast_div, Rat.cast_ofNat] using hq
  have hdiff_up : c.eval a₁ b - c.eval a₀ b < ((ε - δ' : ℚ) : ℝ) / 2 :=
    lt_of_le_of_lt (le_abs_self _) hdiff
  linarith

/-- Sharp repair of Lemma 1 (`lem:welldefined-forall-pruning`, `main.tex:541-555`), single-step
dichotomy: there exists `η ∈ ℚ⁺` such that on every subbox `B_x ≤ B_x0` with `‖B_x‖ < η`,
`forallPruneStep` either prunes `B_x` to `⊥` or leaves `B_x` unchanged (an exact fixed point
reached in 1 step) with `cl^{-ε}` and `cl^{-δ}` holding on all of `B_x`. -/
theorem forallPruneStep_small_dichotomy {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    [ContinuousRealStructure L] {nx ny : ℕ}
    (cl : ForallClause L nx ny) (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {δ' ε δ : ℚ} (hδ'ε : δ' < ε) (hεδ : ε ≤ δ)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbase : ∀ c ∈ cl.lits, IsUniformBasePruningOp c.eval B_y (basePrune c))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve) :
    ∃ η : ℚ, 0 < η ∧
      ∀ B_x, B_x ≤ B_x0 → boxNorm B_x < (η : ℝ) →
        forallPruneStep cl.lits basePrune ceSolve B_x = ⊥ ∨
          (forallPruneStep cl.lits basePrune ceSolve B_x = B_x ∧
            ∀ a ∈ B_x, cl.HoldsWeakeningOn B_y ε a ∧ cl.HoldsWeakeningOn B_y δ a) := by
  have hγpos : (0 : ℝ) < ((ε - δ' : ℚ) : ℝ) / 2 := by
    have h : (0 : ℝ) < ((ε - δ' : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hδ'ε)
    linarith
  obtain ⟨η₀, hη₀, hmod₀⟩ := exists_uniform_modulus_list cl.lits B_x0 B_y hγpos
  obtain ⟨C, hC, hfaithC⟩ := exists_common_base_constant cl.lits B_y basePrune hbase
  let η : ℚ := min η₀ (((ε - δ') / 2) / C)
  have hηpos : 0 < η := lt_min hη₀ (div_pos (half_pos (sub_pos.mpr hδ'ε)) hC)
  have hCη : C * η ≤ (ε - δ') / 2 := by
    have hle : η ≤ ((ε - δ') / 2) / C := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hC)
    rwa [mul_div_cancel₀ _ (ne_of_gt hC)] at hmul
  have hmod : ∀ c ∈ cl.lits, ∀ x₁ ∈ B_x0, ∀ x₂ ∈ B_x0, ∀ y ∈ B_y,
      ‖x₁ - x₂‖ < (η : ℝ) → |c.eval x₁ y - c.eval x₂ y| < ((ε - δ' : ℚ) : ℝ) / 2 := by
    intro c hc x₁ hx₁ x₂ hx₂ y hy hdist
    exact hmod₀ c hc x₁ hx₁ x₂ hx₂ y hy
      (lt_of_lt_of_le hdist (Rat.cast_le.mpr (min_le_left _ _)))
  refine ⟨η, hηpos, ?_⟩
  intro B_x hBle hnorm
  cases hres : ceSolve B_x with
  | none =>
    right
    refine ⟨by unfold forallPruneStep; rw [hres], double_sided_unsat_case hce hεδ hres⟩
  | some b =>
    left
    exact forallPruneStep_eq_bot_of_sat_small basePrune ceSolve hce hηpos hCη hmod hfaithC
      (fun c hc ↦ (hbase c hc).reductive) hBle hnorm hres

/-- Sharp repair of Lemma 1 (`lem:welldefined-forall-pruning`, `main.tex:541-555`), fixed-point
version: any nonempty fixed point `B' = forallPruneStep B'` with `B' ≤ B_x0` and `‖B'‖ < η`
satisfies `cl^{-ε}` and `cl^{-δ}` on all of `B'`. -/
theorem forallPruneStep_fixedPoint_faithful {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    [ContinuousRealStructure L] {nx ny : ℕ}
    (cl : ForallClause L nx ny) (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {δ' ε δ : ℚ} (hδ'ε : δ' < ε) (hεδ : ε ≤ δ)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbase : ∀ c ∈ cl.lits, IsUniformBasePruningOp c.eval B_y (basePrune c))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve) :
    ∃ η : ℚ, 0 < η ∧
      ∀ B', B' ≤ B_x0 → B' ≠ ⊥ → boxNorm B' < (η : ℝ) →
        forallPruneStep cl.lits basePrune ceSolve B' = B' →
        ∀ a ∈ B', cl.HoldsWeakeningOn B_y ε a ∧ cl.HoldsWeakeningOn B_y δ a := by
  obtain ⟨η, hη, hdich⟩ :=
    forallPruneStep_small_dichotomy cl B_x0 B_y hδ'ε hεδ basePrune hbase ceSolve hce
  refine ⟨η, hη, ?_⟩
  intro B' hBle hne hnorm hfp
  rcases hdich B' hBle hnorm with hbot | ⟨_, hweak⟩
  · rw [hfp] at hbot; exact absurd hbot hne
  · exact hweak

/-- Sharp repair of Lemma 1 (`lem:welldefined-forall-pruning`, `main.tex:541-555`): for any
step bound `k + 1 ≥ 1`, `forallPruneLoop` (Algorithm 2 with fixed parameters `0 < δ' < ε < δ`)
is a `δ`-well-defined pruning operator (`IsDeltaWellDefinedPruningOp`) for `cl` on `B_x0`. -/
theorem forallPruneLoop_isDeltaWellDefined {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    [ContinuousRealStructure L] {nx ny : ℕ}
    (cl : ForallClause L nx ny) (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {δ' ε δ : ℚ} (hδ'ε : δ' < ε) (hεδ : ε ≤ δ)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbase : ∀ c ∈ cl.lits, IsUniformBasePruningOp c.eval B_y (basePrune c))
    (ceSolve : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve)
    (k : ℕ) :
    IsDeltaWellDefinedPruningOp B_x0 (cl.HoldsOn B_y) (cl.HoldsWeakeningOn B_y δ)
      (forallPruneLoop cl.lits basePrune ceSolve (k + 1)) := by
  obtain ⟨η, hη, hdich⟩ :=
    forallPruneStep_small_dichotomy cl B_x0 B_y hδ'ε hεδ basePrune hbase ceSolve hce
  refine ⟨fun B _ ↦ forallPruneLoop_le cl.lits basePrune ceSolve (k + 1) B, ?_, ?_⟩
  · intro B _ a ha hholds
    exact forallPruneLoop_sound cl B_y basePrune
      (fun c hc ↦ (hbase c hc).sound) ceSolve
      (fun B b hs ↦ (hce.sat_spec B b hs).1) (k + 1) B a ha hholds
  · refine ⟨η, hη, ?_⟩
    intro B hBle hnorm hne a ha
    classical
    rcases hdich B hBle hnorm with hbot | ⟨hfp, hweak⟩
    · have hloop_bot : forallPruneLoop cl.lits basePrune ceSolve (k + 1) B = ⊥ := by
        unfold forallPruneLoop
        dsimp only
        split_ifs with hEq
        · exact hEq.symm.trans hbot
        · rw [hbot]
          exact le_bot_iff.mp (forallPruneLoop_le cl.lits basePrune ceSolve k ⊥)
      exact absurd hloop_bot hne
    · have hloop_eq : forallPruneLoop cl.lits basePrune ceSolve (k + 1) B = B := by
        unfold forallPruneLoop
        dsimp only
        rw [ite_eq_left hfp]
      rw [hloop_eq] at ha
      exact (hweak a ha).2

/-! ### Adaptive-Parameter Scale-Free Repair of Lemma 1 (for Lipschitz Constraints) -/

/-- Adaptive-parameter single-step `∀`-clause pruning: on any box `B_x` with positive width
`0 < boxNorm B_x`, chooses a rational width envelope `q` with `boxNorm B_x < q < 2 * boxNorm B_x`
and queries `ceSolve` with scale-adaptive `ε(B_x) = c₀ * q` and `δ'(B_x) = (c₀ / 2) * q`. -/
noncomputable def adaptiveForallPrune {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (lits : List (AtomicConstraint L nx ny))
    (c₀ : ℚ)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : ℚ → ℚ → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (B_x : Interval (Fin nx → ℝ)) : Interval (Fin nx → ℝ) := by
  classical
  exact if hpos : 0 < boxNorm B_x then
    let q := (exists_rat_btwn (show boxNorm B_x < 2 * boxNorm B_x by linarith)).choose
    forallPruneStep lits basePrune (ceSolve (c₀ * q) (c₀ / 2 * q)) B_x
  else
    B_x

/-- Adaptive-parameter scale-free repair of Lemma 1 (`lem:welldefined-forall-pruning`): for
`L`-Lipschitz literals (in `x` uniformly over `y ∈ B_y`) and uniformly well-defined base
pruners with constant `C`, choosing `c₀ > 2 * (L + C)` yields a `∀`-pruning operator that is
reductive, solution-preserving, and satisfies **scale-free** Definition 5(3) with constant
`c = 2 * c₀` on every positive-width box `B_x`. -/
theorem adaptiveForallPrune_scaleFree {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}
    (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    {Lip C c₀ : ℚ} (hLip : 0 < Lip) (hC : 0 < C) (hc₀ : 2 * (Lip + C) < c₀)
    (hlip : ∀ c ∈ cl.lits, ∀ x₁ x₂ : Fin nx → ℝ, ∀ y ∈ B_y,
      |c.eval x₁ y - c.eval x₂ y| ≤ (Lip : ℝ) * ‖x₁ - x₂‖)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hred : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B, basePrune c b B ≤ B)
    (hsound : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B a, a ∈ B → c.eval a b ≥ 0 → a ∈ basePrune c b B)
    (hfaith : ∀ c ∈ cl.lits, ∀ b ∈ B_y, ∀ B, ∀ r : ℚ, 0 < r →
      basePrune c b B ≠ ⊥ → boxNorm (basePrune c b B) < (r : ℝ) →
      ∀ a ∈ basePrune c b B, c.eval a b ≥ -((C * r : ℚ) : ℝ))
    (ceSolve : ℚ → ℚ → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : ∀ ε δ' : ℚ, 0 < δ' → δ' < ε → IsDeltaCompleteCESolver cl B_y ε δ' (ceSolve ε δ')) :
    (∀ B_x, adaptiveForallPrune cl.lits c₀ basePrune ceSolve B_x ≤ B_x) ∧
    (∀ B_x a, a ∈ B_x → cl.HoldsOn B_y a →
      a ∈ adaptiveForallPrune cl.lits c₀ basePrune ceSolve B_x) ∧
    (0 < 2 * c₀ ∧ ∀ B_x, 0 < boxNorm B_x → ∀ r : ℚ, 0 < r →
      adaptiveForallPrune cl.lits c₀ basePrune ceSolve B_x ≠ ⊥ →
      boxNorm (adaptiveForallPrune cl.lits c₀ basePrune ceSolve B_x) < (r : ℝ) →
      ∀ a ∈ adaptiveForallPrune cl.lits c₀ basePrune ceSolve B_x,
        cl.HoldsWeakeningOn B_y (2 * c₀ * r) a) := by
  have hc₀_pos : 0 < c₀ := by linarith
  refine ⟨?_, ?_, lt_trans hc₀_pos (by linarith), ?_⟩
  · intro B_x
    classical
    unfold adaptiveForallPrune
    split_ifs with hpos
    · exact forallPruneStep_le _ _ _ B_x
    · exact le_rfl
  · intro B_x a ha hholds
    classical
    unfold adaptiveForallPrune
    split_ifs with hpos
    · set q := (exists_rat_btwn (show boxNorm B_x < 2 * boxNorm B_x by linarith)).choose
      have hqspec := (exists_rat_btwn (show boxNorm B_x < 2 * boxNorm B_x by linarith)).choose_spec
      have hqpos : 0 < q := Rat.cast_pos.mp (lt_trans hpos hqspec.1)
      have hce_q := hce (c₀ * q) (c₀ / 2 * q) (mul_pos (half_pos hc₀_pos) hqpos)
        (mul_lt_mul_of_pos_right (half_lt_self hc₀_pos) hqpos)
      exact forallPruneStep_sound cl B_y basePrune hsound _
        (fun B b hs ↦ (hce_q.sat_spec B b hs).1) B_x a ha hholds
    · exact ha
  · intro B_x hpos r hr hne hnorm a ha
    classical
    set q := (exists_rat_btwn (show boxNorm B_x < 2 * boxNorm B_x by linarith)).choose
    have hqspec := (exists_rat_btwn (show boxNorm B_x < 2 * boxNorm B_x by linarith)).choose_spec
    have hqpos : 0 < q := Rat.cast_pos.mp (lt_trans hpos hqspec.1)
    have hEq : adaptiveForallPrune cl.lits c₀ basePrune ceSolve B_x =
        forallPruneStep cl.lits basePrune (ceSolve (c₀ * q) (c₀ / 2 * q)) B_x := by
      unfold adaptiveForallPrune
      rw [dite_eq_left hpos]
    rw [hEq] at hne hnorm ha
    have hce_q := hce (c₀ * q) (c₀ / 2 * q) (mul_pos (half_pos hc₀_pos) hqpos)
      (mul_lt_mul_of_pos_right (half_lt_self hc₀_pos) hqpos)
    cases hres : ceSolve (c₀ * q) (c₀ / 2 * q) B_x with
    | none =>
      have hstep : forallPruneStep cl.lits basePrune (ceSolve (c₀ * q) (c₀ / 2 * q)) B_x = B_x := by
        unfold forallPruneStep; rw [hres]
      rw [hstep] at hnorm ha
      have hqlt : (q : ℝ) < 2 * (r : ℝ) := lt_trans hqspec.2 (by linarith)
      have hle_q : c₀ * q ≤ 2 * c₀ * r := by
        have hqR : (q : ℝ) ≤ (2 * r : ℚ) := by
          have : ((2 * r : ℚ) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
          linarith
        have hqQ : q ≤ 2 * r := Rat.cast_le.mp hqR
        have hmul := mul_le_mul_of_nonneg_left hqQ (le_of_lt hc₀_pos)
        linarith
      exact (double_sided_unsat_case hce_q hle_q hres a ha).2
    | some b =>
      exfalso
      apply hne
      obtain ⟨hb, a₀, ha₀B, hle⟩ := hce_q.sat_spec B_x b hres
      unfold forallPruneStep
      rw [hres, foldr_sup_eq_bot_iff]
      intro B hB
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hB
      by_contra hBne
      obtain ⟨a₁, ha₁⟩ := (interval_ne_bot_iff_nonempty _).mp hBne
      have ha₁B : a₁ ∈ B_x := (mem_boxInter.mp ha₁).1
      have ha₁P : a₁ ∈ basePrune c b B_x := (mem_boxInter.mp ha₁).2
      have hPne : basePrune c b B_x ≠ ⊥ := by
        intro hbot; rw [hbot] at ha₁P; exact not_mem_bot_interval a₁ ha₁P
      have hPnorm : boxNorm (basePrune c b B_x) < (q : ℝ) :=
        lt_of_le_of_lt (boxNorm_mono (hred c hc b hb B_x)) hqspec.1
      have hlow : c.eval a₁ b ≥ -((C * q : ℚ) : ℝ) :=
        hfaith c hc b hb B_x q hqpos hPne hPnorm a₁ ha₁P
      have hdist : ‖a₁ - a₀‖ < (q : ℝ) :=
        lt_of_le_of_lt (norm_sub_le_boxNorm ha₁B ha₀B) hqspec.1
      have hLipR : (0 : ℝ) < (Lip : ℝ) := Rat.cast_pos.mpr hLip
      have hdiff : c.eval a₁ b - c.eval a₀ b < (Lip : ℝ) * (q : ℝ) :=
        lt_of_le_of_lt (le_trans (le_abs_self _) (hlip c hc a₁ a₀ b hb))
          (mul_lt_mul_of_pos_left hdist hLipR)
      have hup : c.eval a₀ b ≤ -((c₀ * q - c₀ / 2 * q : ℚ) : ℝ) := hle c hc
      have hgap : (Lip + C) * q < c₀ * q - c₀ / 2 * q := by
        have h1 : Lip + C < c₀ / 2 := by linarith
        have h2 : (Lip + C) * q < (c₀ / 2) * q := mul_lt_mul_of_pos_right h1 hqpos
        linarith
      have hgapR : ((Lip : ℝ) + (C : ℝ)) * (q : ℝ) < ((c₀ * q - c₀ / 2 * q : ℚ) : ℝ) := by
        have := Rat.cast_lt (K := ℝ).mpr hgap
        simpa only [Rat.cast_mul, Rat.cast_add] using this
      have hCq : ((C * q : ℚ) : ℝ) = (C : ℝ) * (q : ℝ) := Rat.cast_mul C q
      linarith

/-! ### Theorem 1 (`δ`-Completeness, `main.tex:557-561`) -/

/-- Combined pruning operator for a `CNF^∀` formula `φ`, applying Algorithm 2 (`forallPruneLoop`)
sequentially to each `∀`-clause of `φ`. -/
noncomputable def cnfForallPrune {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (φ : CNFForall L nx ny)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (maxSteps : ℕ) :
    Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ) :=
  pruneList (φ.clauses.map fun cl ↦ forallPruneLoop cl.lits basePrune (ceSolve cl) maxSteps)

/-- Full `∃∀` Branch-and-Prune decision procedure combining Algorithm 1 (`branchAndPrune`)
with Algorithm 2 (`cnfForallPrune`). -/
noncomputable def existsForallSolve {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (φ : CNFForall L nx ny)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (maxSteps : ℕ) (η : ℚ) (hη : 0 < η) (B_x0 : Interval (Fin nx → ℝ)) :
    DecisionResult :=
  branchAndPrune (cnfForallPrune φ basePrune ceSolve maxSteps) η hη B_x0

theorem cnfForallPrune_singleton {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (cl : ForallClause L nx ny)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (maxSteps : ℕ) (B_x : Interval (Fin nx → ℝ)) :
    cnfForallPrune ⟨[cl]⟩ basePrune ceSolve maxSteps B_x =
      boxInter B_x (forallPruneLoop cl.lits basePrune (ceSolve cl) maxSteps B_x) := by
  unfold cnfForallPrune
  simp only [List.map_cons, List.map_nil, pruneList_cons, pruneList_nil]

theorem existsForallSolve_eq_deltaSat_of_fixedPoint {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (φ : CNFForall L nx ny)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (maxSteps : ℕ) {η : ℚ} (hη : 0 < η) {B_x0 : Interval (Fin nx → ℝ)}
    (hne : B_x0 ≠ ⊥)
    (hfp : cnfForallPrune φ basePrune ceSolve maxSteps B_x0 = B_x0)
    (hle : boxNorm B_x0 ≤ (η : ℝ)) :
    existsForallSolve φ basePrune ceSolve maxSteps η hη B_x0 = .deltaSat :=
  branchAndPrune_eq_deltaSat_of_fixedPoint hη hne hfp hle

/-- Theorem 1 (`δ`-Completeness, `main.tex:557-561`): for any `δ ∈ ℚ⁺`, any `CNF^∀` formula `φ`
in a continuous `L_{ℝ_F}` structure, compact boxes `B_x0, B_y`, double-sided parameters
`0 < δ' < ε < δ`, uniformly well-defined base pruning operators, and `δ'`-complete
counterexample solvers, there exists a branching threshold `η ∈ ℚ⁺` such that Algorithm 1 using
Algorithm 2's `∀`-clause pruning operators is `δ`-complete for `φ` on `B_x0`. -/
theorem theorem_delta_completeness {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    [ContinuousRealStructure L] {nx ny : ℕ}
    (φ : CNFForall L nx ny) (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {δ' ε δ : ℚ} (hδ'ε : δ' < ε) (hεδ : ε < δ)
    (basePrune : AtomicConstraint L nx ny → (Fin ny → ℝ) →
      Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ))
    (hbase : ∀ cl ∈ φ.clauses, ∀ c ∈ cl.lits, IsUniformBasePruningOp c.eval B_y (basePrune c))
    (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : ∀ cl ∈ φ.clauses, IsDeltaCompleteCESolver cl B_y ε δ' (ceSolve cl))
    (k : ℕ) :
    ∃ (η : ℚ) (hη : 0 < η),
      IsDeltaCompleteFor (φ.HoldsOn B_y) (φ.HoldsWeakeningOn B_y δ) B_x0
        (existsForallSolve φ basePrune ceSolve (k + 1) η hη B_x0) := by
  have hwdClauses : ∀ cl ∈ φ.clauses,
      IsDeltaWellDefinedPruningOp B_x0 (cl.HoldsOn B_y) (cl.HoldsWeakeningOn B_y δ)
        (forallPruneLoop cl.lits basePrune (ceSolve cl) (k + 1)) := by
    intro cl hcl
    exact forallPruneLoop_isDeltaWellDefined cl B_x0 B_y hδ'ε (le_of_lt hεδ)
      basePrune (hbase cl hcl) (ceSolve cl) (hce cl hcl) k
  have hwdAll := pruneList_isDeltaWellDefined B_x0 φ.clauses
    (fun cl x ↦ cl.HoldsOn B_y x) (fun cl x ↦ cl.HoldsWeakeningOn B_y δ x)
    (fun cl ↦ forallPruneLoop cl.lits basePrune (ceSolve cl) (k + 1)) hwdClauses
  have hwdPhi : IsDeltaWellDefinedPruningOp B_x0 (φ.HoldsOn B_y) (φ.HoldsWeakeningOn B_y δ)
      (cnfForallPrune φ basePrune ceSolve (k + 1)) := by
    refine ⟨hwdAll.reductive, ?_, ?_⟩
    · intro B hB a ha hholds
      exact hwdAll.sound B hB a ha ((φ.holdsOn_iff B_y a).mp hholds)
    · obtain ⟨η, hη, hfaith⟩ := hwdAll.faithful
      exact ⟨η, hη, fun B hB hnorm hne a ha ↦
        (φ.holdsWeakeningOn_iff B_y δ a).mpr (hfaith B hB hnorm hne a ha)⟩
  exact exists_branchAndPrune_deltaComplete hwdPhi

/-- Corollary of Theorem 1 taking literal Definition 5 `(x, y)`-box pruning operators directly
for every atomic base function `f_{ij}(x, y) ≥ 0` (`main.tex:557-558`). -/
theorem theorem_delta_completeness_of_xyBasePruners {L : FirstOrder.Language.{u, v}}
    [L.Structure ℝ] [ContinuousRealStructure L] {nx ny : ℕ}
    (φ : CNFForall L nx ny) (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {δ' ε δ : ℚ} (hδ'ε : δ' < ε) (hεδ : ε < δ)
    (basePruneXY : AtomicConstraint L nx ny →
      Interval (Fin (nx + ny) → ℝ) → Interval (Fin (nx + ny) → ℝ))
    (hbaseXY : ∀ cl ∈ φ.clauses, ∀ c ∈ cl.lits,
      IsWellDefinedPruningOp
        (fun z ↦ c.eval (vecProjX z) (vecProjY z) ≥ 0)
        (fun r z ↦ c.eval (vecProjX z) (vecProjY z) ≥ -r)
        (basePruneXY c))
    (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
    (hce : ∀ cl ∈ φ.clauses, IsDeltaCompleteCESolver cl B_y ε δ' (ceSolve cl))
    (k : ℕ) :
    ∃ (η : ℚ) (hη : 0 < η),
      IsDeltaCompleteFor (φ.HoldsOn B_y) (φ.HoldsWeakeningOn B_y δ) B_x0
        (existsForallSolve φ (fun c ↦ slicePruneXY (basePruneXY c)) ceSolve (k + 1) η hη B_x0) :=
  theorem_delta_completeness φ B_x0 B_y hδ'ε hεδ
    (fun c ↦ slicePruneXY (basePruneXY c))
    (fun cl hcl c hc ↦ isUniformBasePruningOp_of_xy (hbaseXY cl hcl c hc) B_y)
    ceSolve hce k

/-- End-to-end, fully self-contained `δ`-completeness theorem for any Lipschitz `CNF^∀` formula:
both the base pruning operators and the recursive `δ'`-complete counterexample solvers are
explicitly constructed from `lipschitzPrune` and Algorithm 1 (`branchAndPruneWitness`),
eliminating all abstract solver and pruning-operator hypotheses. -/
theorem theorem_delta_completeness_lipschitz_endToEnd {L : FirstOrder.Language.{u, v}}
    [L.Structure ℝ] [ContinuousRealStructure L] {nx ny : ℕ}
    (φ : CNFForall L nx ny) (B_x0 : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    {δ : ℚ} (hδ : 0 < δ)
    (Lip : AtomicConstraint L nx ny → ℚ)
    (hLipPos : ∀ cl ∈ φ.clauses, ∀ c ∈ cl.lits, 0 < Lip c)
    (hLip : ∀ cl ∈ φ.clauses, ∀ c ∈ cl.lits,
      ∀ z₁ z₂ : Fin (nx + ny) → ℝ,
        |c.eval (vecProjX z₁) (vecProjY z₁) - c.eval (vecProjX z₂) (vecProjY z₂)| ≤
          (Lip c : ℝ) * ‖z₁ - z₂‖)
    (k : ℕ) :
    ∃ (ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ))
      (η : ℚ) (hη : 0 < η),
      IsDeltaCompleteFor (φ.HoldsOn B_y) (φ.HoldsWeakeningOn B_y δ) B_x0
        (existsForallSolve φ
          (fun c ↦ slicePruneXY
            (lipschitzPrune (fun z ↦ c.eval (vecProjX z) (vecProjY z)) (Lip c)))
          ceSolve (k + 1) η hη B_x0) := by
  classical
  -- Choose canonical double-sided parameters `δ' = δ / 4 < ε = δ / 2 < δ`.
  let ε : ℚ := δ / 2
  let δ' : ℚ := δ / 4
  have hδ'pos : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'ε : δ' < ε := by dsimp only [δ', ε]; linarith
  have hεδ : ε < δ := by dsimp only [ε]; linarith
  have hbaseXY : ∀ cl ∈ φ.clauses, ∀ c ∈ cl.lits,
      IsWellDefinedPruningOp
        (fun z ↦ c.eval (vecProjX z) (vecProjY z) ≥ 0)
        (fun r z ↦ c.eval (vecProjX z) (vecProjY z) ≥ -r)
        (lipschitzPrune (fun z ↦ c.eval (vecProjX z) (vecProjY z)) (Lip c)) :=
    fun cl hcl c hc ↦
      lipschitzPrune_isWellDefined (fun z ↦ c.eval (vecProjX z) (vecProjY z))
        (hLipPos cl hcl c hc) (hLip cl hcl c hc)
  have hceExists : ∀ cl : ForallClause L nx ny, cl ∈ φ.clauses →
      ∃ s : Interval (Fin nx → ℝ) → Option (Fin ny → ℝ),
        IsDeltaCompleteCESolver cl B_y ε δ' s := by
    intro cl hcl
    let negPrune : AtomicConstraint L nx ny →
        Interval (Fin (nx + ny) → ℝ) → Interval (Fin (nx + ny) → ℝ) :=
      fun c ↦ lipschitzPrune (fun z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ)) (Lip c)
    have hnegWd : ∀ c ∈ cl.lits,
        IsWellDefinedPruningOp
          (fun z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ 0)
          (fun r z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ -r)
          (negPrune c) := by
      intro c hc
      refine lipschitzPrune_isWellDefined _ (hLipPos cl hcl c hc) fun z₁ z₂ ↦ ?_
      have hEq : (-c.eval (vecProjX z₁) (vecProjY z₁) - (ε : ℝ)) -
          (-c.eval (vecProjX z₂) (vecProjY z₂) - (ε : ℝ)) =
          -(c.eval (vecProjX z₁) (vecProjY z₁) - c.eval (vecProjX z₂) (vecProjY z₂)) := by ring
      rw [hEq, abs_neg]
      exact hLip cl hcl c hc z₁ z₂
    obtain ⟨η_ce, hη_ce, hsolver⟩ :=
      isDeltaCompleteCESolver_of_groundPrune cl B_y ε δ' hδ'pos negPrune hnegWd
    exact ⟨_, hsolver⟩
  let ceSolve : ForallClause L nx ny → Interval (Fin nx → ℝ) → Option (Fin ny → ℝ) :=
    fun cl ↦ if hcl : cl ∈ φ.clauses then (hceExists cl hcl).choose else fun _ ↦ none
  have hce : ∀ cl ∈ φ.clauses, IsDeltaCompleteCESolver cl B_y ε δ' (ceSolve cl) := by
    intro cl hcl
    simp only [ceSolve, dite_eq_left hcl]
    exact (hceExists cl hcl).choose_spec
  obtain ⟨η, hη, hcomp⟩ := theorem_delta_completeness_of_xyBasePruners
    φ B_x0 B_y hδ'ε hεδ
    (fun c ↦ lipschitzPrune (fun z ↦ c.eval (vecProjX z) (vecProjY z)) (Lip c))
    hbaseXY ceSolve hce k
  exact ⟨ceSolve, η, hη, hcomp⟩

end Papers.arxiv_1807_08137
