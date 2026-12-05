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
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_1807_08137.Box
public import Papers.arxiv_1807_08137.Language
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Well-Defined Pruning Operators and Branch-and-Prune (`Algorithm 1`)

This module formalizes:
* Definition 5 (`welldefined`, `main.tex:532-539`): scale-free well-defined pruning operators
  `IsWellDefinedPruningOp`, together with fixed-`δ` threshold-faithful pruning operators
  `IsDeltaWellDefinedPruningOp` and uniform base pruning operator families
  `IsUniformBasePruningOp`.
* Algorithm 1 (`algo:icp`, `main.tex:262-282`): the stack-based Branch-and-Prune procedure
  `branchAndPrune` (and its box-witnessing version `branchAndPruneWitness`), proved to terminate
  unconditionally via the exact measure `stackMeasure`.
* Theorem 4.2 of Gao–Avigad–Clarke (2012) (invoked at `main.tex:299-302, 559-561`): proved here
  directly under standard Lean axioms without any external axiom or megatheorem.
* `lipschitzPrune`: a constructive, scale-free well-defined base pruning operator for any
  Lipschitz real constraint `g(x) ≥ 0`.

## Main definitions

* `Papers.arxiv_1807_08137.IsWellDefinedPruningOp`: literal scale-free Definition 5.
* `Papers.arxiv_1807_08137.IsDeltaWellDefinedPruningOp`: fixed-`δ` threshold-faithful pruning.
* `Papers.arxiv_1807_08137.IsUniformBasePruningOp` and `slicePruneXY`: uniform base pruner
  family and canonical projection from an `(x, y)`-box pruner.
* `Papers.arxiv_1807_08137.branchAndPruneWitness` and `branchAndPrune`: Algorithm 1.
* `Papers.arxiv_1807_08137.lipschitzPrune`: constructive Lipschitz midpoint pruning operator.

## Main results

* `Papers.arxiv_1807_08137.IsWellDefinedPruningOp.toDeltaWellDefined`: scale-free
  well-definedness implies fixed-`δ` well-definedness for every `δ ∈ ℚ⁺`.
* `Papers.arxiv_1807_08137.isUniformBasePruningOp_of_xy`: any well-defined `(x, y)`-box
  pruner for `f(x, y) ≥ 0` induces a uniform base pruner family with the same constant `c`.
* `Papers.arxiv_1807_08137.branchAndPrune_deltaComplete`: Algorithm 1 is `δ`-complete for any
  `δ`-well-defined pruning operator (and hence for any scale-free well-defined operator).
* `Papers.arxiv_1807_08137.lipschitzPrune_isWellDefined`: `lipschitzPrune` satisfies literal
  scale-free Definition 5.
-/

public section

namespace Papers.arxiv_1807_08137

/-! ### Definition 5 (`welldefined`, `main.tex:532-539`): Well-Defined Pruning Operators -/

/-- Literal scale-free well-defined pruning operator (Definition 5, `welldefined`,
`main.tex:532-539`) for a constraint `holds` with relaxation family `holdsWeak r`. -/
structure IsWellDefinedPruningOp {n : ℕ}
    (holds : (Fin n → ℝ) → Prop)
    (holdsWeak : ℝ → (Fin n → ℝ) → Prop)
    (prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)) : Prop where
  /-- Condition 1: `prune B ⊆ B`. -/
  reductive : ∀ B, prune B ≤ B
  /-- Condition 2: `B ∩ {a | holds a} ⊆ prune B`. -/
  sound : ∀ B a, a ∈ B → holds a → a ∈ prune B
  /-- Condition 3: `∃ c ∈ ℚ⁺` such that whenever `B' = prune B ≠ ∅` and `‖B'‖ < ε`,
  every `a ∈ B'` satisfies `holdsWeak (c * ε) a`. -/
  faithful : ∃ c : ℚ, 0 < c ∧
    ∀ B, ∀ ε : ℚ, 0 < ε → prune B ≠ ⊥ → boxNorm (prune B) < (ε : ℝ) →
      ∀ a ∈ prune B, holdsWeak ((c * ε : ℚ) : ℝ) a

/-- Fixed-`δ` well-defined pruning operator on subboxes of an initial compact box `B₀`:
conditions (1) and (2) match Definition 5, while condition (3) guarantees faithfulness to
`holdsWeak` once the box width drops below a positive rational threshold `η`. -/
structure IsDeltaWellDefinedPruningOp {n : ℕ}
    (B₀ : Interval (Fin n → ℝ))
    (holds holdsWeak : (Fin n → ℝ) → Prop)
    (prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)) : Prop where
  /-- Condition 1: `prune B ⊆ B` for all subboxes `B ≤ B₀`. -/
  reductive : ∀ B, B ≤ B₀ → prune B ≤ B
  /-- Condition 2: `B ∩ {a | holds a} ⊆ prune B` for all subboxes `B ≤ B₀`. -/
  sound : ∀ B, B ≤ B₀ → ∀ a ∈ B, holds a → a ∈ prune B
  /-- Condition 3_δ: there exists a threshold `η ∈ ℚ⁺` such that whenever `B ≤ B₀` has
  `‖B‖ < η` and `prune B ≠ ⊥`, every `a ∈ prune B` satisfies `holdsWeak a`. -/
  faithful : ∃ η : ℚ, 0 < η ∧
    ∀ B, B ≤ B₀ → boxNorm B < (η : ℝ) → prune B ≠ ⊥ →
      ∀ a ∈ prune B, holdsWeak a

/-- Every scale-free well-defined pruning operator (Definition 5) is `δ`-well-defined on any
initial box `B₀` for every `δ ∈ ℚ⁺`, with threshold `η = δ / c`. -/
theorem IsWellDefinedPruningOp.toDeltaWellDefined {n : ℕ}
    {holds : (Fin n → ℝ) → Prop} {holdsWeak : ℝ → (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    (hwd : IsWellDefinedPruningOp holds holdsWeak prune)
    (B₀ : Interval (Fin n → ℝ)) {δ : ℚ} (hδ : 0 < δ) :
    IsDeltaWellDefinedPruningOp B₀ holds (holdsWeak (δ : ℝ)) prune := by
  obtain ⟨c, hc, hfaith⟩ := hwd.faithful
  refine ⟨fun B _ ↦ hwd.reductive B, fun B _ a ha hh ↦ hwd.sound B a ha hh, ?_⟩
  refine ⟨δ / c, div_pos hδ hc, ?_⟩
  intro B _ hlt hne a ha
  have hlt' : boxNorm (prune B) < ((δ / c : ℚ) : ℝ) :=
    lt_of_le_of_lt (boxNorm_mono (hwd.reductive B)) hlt
  have hres := hfaith B (δ / c) (div_pos hδ hc) hne hlt' a ha
  have hmul : (c * (δ / c) : ℚ) = δ := mul_div_cancel₀ δ (ne_of_gt hc)
  rwa [hmul] at hres

/-- A uniformly well-defined family of base pruning operators for `f(x, y) ≥ 0` parameterized
by counterexample values `b ∈ B_y` (used in Line 11 of Algorithm 2, `main.tex:339`). -/
structure IsUniformBasePruningOp {nx ny : ℕ}
    (f : (Fin nx → ℝ) → (Fin ny → ℝ) → ℝ)
    (B_y : Interval (Fin ny → ℝ))
    (prune : (Fin ny → ℝ) → Interval (Fin nx → ℝ) → Interval (Fin nx → ℝ)) : Prop where
  /-- Condition 1: `prune b B ⊆ B` for every `b ∈ B_y`. -/
  reductive : ∀ b ∈ B_y, ∀ B, prune b B ≤ B
  /-- Condition 2: `B ∩ {a | f a b ≥ 0} ⊆ prune b B` for every `b ∈ B_y`. -/
  sound : ∀ b ∈ B_y, ∀ B a, a ∈ B → f a b ≥ 0 → a ∈ prune b B
  /-- Condition 3: a uniform constant `c ∈ ℚ⁺` guarantees `f a b ≥ -cε` on nonempty pruned
  boxes of width `< ε` for every `b ∈ B_y`. -/
  faithful : ∃ c : ℚ, 0 < c ∧
    ∀ b ∈ B_y, ∀ B, ∀ ε : ℚ, 0 < ε → prune b B ≠ ⊥ → boxNorm (prune b B) < (ε : ℝ) →
      ∀ a ∈ prune b B, f a b ≥ -((c * ε : ℚ) : ℝ)

/-- Restrict an `(x, y)`-box pruning operator `pruneXY` to the slice `B_x × {b}` and project
back onto the `x`-coordinates. -/
def slicePruneXY {nx ny : ℕ}
    (pruneXY : Interval (Fin (nx + ny) → ℝ) → Interval (Fin (nx + ny) → ℝ))
    (b : Fin ny → ℝ) (B_x : Interval (Fin nx → ℝ)) : Interval (Fin nx → ℝ) :=
  boxProjX (pruneXY (boxProd B_x (Interval.pure b)))

/-- Bridge lemma: any scale-free well-defined `(x, y)`-box pruning operator for `f(x, y) ≥ 0`
induces a uniformly well-defined base pruning operator family `slicePruneXY` with the exact
same faithfulness constant `c`. -/
theorem isUniformBasePruningOp_of_xy {nx ny : ℕ}
    {f : (Fin nx → ℝ) → (Fin ny → ℝ) → ℝ}
    {pruneXY : Interval (Fin (nx + ny) → ℝ) → Interval (Fin (nx + ny) → ℝ)}
    (hwd : IsWellDefinedPruningOp
      (fun z ↦ f (vecProjX z) (vecProjY z) ≥ 0)
      (fun r z ↦ f (vecProjX z) (vecProjY z) ≥ -r)
      pruneXY)
    (B_y : Interval (Fin ny → ℝ)) :
    IsUniformBasePruningOp f B_y (slicePruneXY pruneXY) := by
  obtain ⟨c, hc, hfaith⟩ := hwd.faithful
  refine ⟨?_, ?_, ⟨c, hc, ?_⟩⟩
  · intro b _ B_x
    have hle : pruneXY (boxProd B_x (Interval.pure b)) ≤ boxProd B_x (Interval.pure b) :=
      hwd.reductive _
    simpa only [slicePruneXY, boxProjX_boxProd_pure] using boxProjX_mono hle
  · intro b _ B_x a ha hge
    have hab : Fin.append a b ∈ boxProd B_x (Interval.pure b) :=
      mem_boxProd_append.mpr ⟨ha, Interval.mem_pure_self b⟩
    have hf : f (vecProjX (Fin.append a b)) (vecProjY (Fin.append a b)) ≥ 0 := by
      simpa only [vecProjX_append, vecProjY_append] using hge
    have hmem : Fin.append a b ∈ pruneXY (boxProd B_x (Interval.pure b)) :=
      hwd.sound _ _ hab hf
    simpa only [slicePruneXY, vecProjX_append] using vecProjX_mem_boxProjX hmem
  · intro b _ B_x ε hε hne hnorm a ha
    set P := pruneXY (boxProd B_x (Interval.pure b))
    have hPle : P ≤ boxProd B_x (Interval.pure b) := hwd.reductive _
    have hPeq : P = boxProd (boxProjX P) (Interval.pure b) := eq_boxProd_pure_of_le hPle
    have hPne : P ≠ ⊥ := by
      intro hbot
      apply hne
      simp only [slicePruneXY, P] at hbot ⊢
      rw [hbot, boxProjX_bot]
    have hPnorm : boxNorm P < (ε : ℝ) := by
      rw [hPeq, boxNorm_boxProd_pure]
      exact hnorm
    have hab : Fin.append a b ∈ P := by
      rw [hPeq, mem_boxProd_append]
      exact ⟨ha, Interval.mem_pure_self b⟩
    have hres := hfaith (boxProd B_x (Interval.pure b)) ε hε hPne hPnorm (Fin.append a b) hab
    simpa only [vecProjX_append, vecProjY_append] using hres

/-! ### Sequential composition of pruning operators over a conjunction of constraints -/

/-- Apply a list of pruning operators sequentially, intersecting with the current box at each
step (matching `B ∩ Prune(B, c_i)` across all clauses of a conjunction). -/
noncomputable def pruneList {n : ℕ}
    (ops : List (Interval (Fin n → ℝ) → Interval (Fin n → ℝ)))
    (B : Interval (Fin n → ℝ)) : Interval (Fin n → ℝ) :=
  ops.foldl (fun acc p ↦ boxInter acc (p acc)) B

@[simp]
theorem pruneList_nil {n : ℕ} (B : Interval (Fin n → ℝ)) :
    pruneList [] B = B := by
  rfl

@[simp]
theorem pruneList_cons {n : ℕ}
    (p : Interval (Fin n → ℝ) → Interval (Fin n → ℝ))
    (ps : List (Interval (Fin n → ℝ) → Interval (Fin n → ℝ)))
    (B : Interval (Fin n → ℝ)) :
    pruneList (p :: ps) B = pruneList ps (boxInter B (p B)) := by
  rfl

theorem pruneList_le {n : ℕ}
    (ops : List (Interval (Fin n → ℝ) → Interval (Fin n → ℝ)))
    (B : Interval (Fin n → ℝ)) :
    pruneList ops B ≤ B := by
  induction ops generalizing B with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [pruneList, List.foldl_cons]
    exact le_trans (ih _) (boxInter_le_left B (p B))

theorem pruneList_bot {n : ℕ}
    (ops : List (Interval (Fin n → ℝ) → Interval (Fin n → ℝ))) :
    pruneList ops ⊥ = ⊥ :=
  le_bot_iff.mp (pruneList_le ops ⊥)

/-- Sequential pruning over a finite list of `δ`-well-defined operators is `δ`-well-defined
for the conjunction of their constraints. -/
theorem pruneList_isDeltaWellDefined {n : ℕ} {ι : Type*}
    (B₀ : Interval (Fin n → ℝ))
    (items : List ι)
    (holds holdsWeak : ι → (Fin n → ℝ) → Prop)
    (op : ι → Interval (Fin n → ℝ) → Interval (Fin n → ℝ))
    (hwd : ∀ i ∈ items, IsDeltaWellDefinedPruningOp B₀ (holds i) (holdsWeak i) (op i)) :
    IsDeltaWellDefinedPruningOp B₀
      (fun x ↦ ∀ i ∈ items, holds i x)
      (fun x ↦ ∀ i ∈ items, holdsWeak i x)
      (pruneList (items.map op)) := by
  induction items with
  | nil =>
    refine ⟨fun B _ ↦ le_rfl, fun B _ a ha _ ↦ ha, ⟨1, one_pos, ?_⟩⟩
    intro B _ _ _ a _ i hi
    exact absurd hi (List.not_mem_nil)
  | cons hd tl ih =>
    have hhd := hwd hd List.mem_cons_self
    have htl := ih (fun i hi ↦ hwd i (List.mem_cons_of_mem hd hi))
    obtain ⟨η₁, hη₁, hfaith₁⟩ := hhd.faithful
    obtain ⟨η₂, hη₂, hfaith₂⟩ := htl.faithful
    refine ⟨fun B _ ↦ pruneList_le _ B, ?_, ?_⟩
    · intro B hB a ha hholds
      simp only [pruneList, List.map_cons, List.foldl_cons]
      have ha₁ : a ∈ boxInter B (op hd B) :=
        mem_boxInter.mpr ⟨ha, hhd.sound B hB a ha (hholds hd List.mem_cons_self)⟩
      have hB₁ : boxInter B (op hd B) ≤ B₀ := le_trans (boxInter_le_left B (op hd B)) hB
      exact htl.sound (boxInter B (op hd B)) hB₁ a ha₁
        (fun i hi ↦ hholds i (List.mem_cons_of_mem hd hi))
    · refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
      intro B hB hnorm hne a ha i hi
      simp only [pruneList, List.map_cons, List.foldl_cons] at hne ha
      set B₁ := boxInter B (op hd B)
      have hB₁le : B₁ ≤ B := boxInter_le_left B (op hd B)
      have hB₁B₀ : B₁ ≤ B₀ := le_trans hB₁le hB
      have hleB₁ : pruneList (tl.map op) B₁ ≤ B₁ := pruneList_le _ B₁
      have hmin₁ : (min η₁ η₂ : ℚ) ≤ η₁ := min_le_left η₁ η₂
      have hmin₂ : (min η₁ η₂ : ℚ) ≤ η₂ := min_le_right η₁ η₂
      rcases List.mem_cons.mp hi with rfl | hitl
      · have hnorm₁ : boxNorm B < (η₁ : ℝ) :=
          lt_of_lt_of_le hnorm (Rat.cast_le.mpr hmin₁)
        have haB₁ : a ∈ B₁ := Interval.coe_subset_coe.mpr hleB₁ ha
        have haop : a ∈ op i B := (mem_boxInter.mp haB₁).2
        have hopne : op i B ≠ ⊥ := by
          intro hbot
          rw [hbot] at haop
          exact not_mem_bot_interval a haop
        exact hfaith₁ B hB hnorm₁ hopne a haop
      · have hnorm₂ : boxNorm B₁ < (η₂ : ℝ) :=
          lt_of_le_of_lt (boxNorm_mono hB₁le) (lt_of_lt_of_le hnorm (Rat.cast_le.mpr hmin₂))
        exact hfaith₂ B₁ hB₁B₀ hnorm₂ hne a ha i hitl

/-! ### Algorithm 1 (`algo:icp`, `main.tex:262-282`): Branch-and-Prune -/

/-- Exact stack-based worklist loop of Algorithm 1 (`Branch-and-Prune`, `main.tex:262-282`),
returning `none` for `unsat` or `some B'` for a nonempty small witnessing box `B'` with
`boxNorm B' ≤ η`. Terminates unconditionally via `stackMeasure`. -/
noncomputable def branchAndPruneWitnessLoop {n : ℕ}
    (prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ))
    (η : ℚ) (hη : 0 < η) :
    List (Interval (Fin n → ℝ)) → Option (Interval (Fin n → ℝ))
  | [] => none
  | B :: S => by
    classical
    let B₁ := boxInter B (prune B)
    if B₁ = ⊥ then
      exact branchAndPruneWitnessLoop prune η hη S
    else if hgt : (η : ℝ) < boxNorm B₁ then
      let p := branchBox B₁ (η : ℝ)
      exact branchAndPruneWitnessLoop prune η hη (p.1 :: p.2 :: S)
    else
      let B₂ := boxInter B₁ (prune B₁)
      if B₂ = ⊥ then
        exact branchAndPruneWitnessLoop prune η hη S
      else
        exact some B₂
termination_by S => stackMeasure (η : ℝ) S
decreasing_by
  · exact stackMeasure_tail_lt (η : ℝ) B S
  · exact stackMeasure_branch_lt (Rat.cast_pos.mpr hη) (boxInter_le_left B (prune B)) hgt S
  · exact stackMeasure_tail_lt (η : ℝ) B S

/-- Witness-returning Branch-and-Prune (Algorithm 1) starting from initial box `B₀`. -/
noncomputable def branchAndPruneWitness {n : ℕ}
    (prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ))
    (η : ℚ) (hη : 0 < η) (B₀ : Interval (Fin n → ℝ)) :
    Option (Interval (Fin n → ℝ)) :=
  branchAndPruneWitnessLoop prune η hη [B₀]

/-- Algorithm 1 (`Branch-and-Prune`, `main.tex:262-282`) returning `DecisionResult`. -/
noncomputable def branchAndPrune {n : ℕ}
    (prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ))
    (η : ℚ) (hη : 0 < η) (B₀ : Interval (Fin n → ℝ)) : DecisionResult :=
  match branchAndPruneWitness prune η hη B₀ with
  | none => .unsat
  | some _ => .deltaSat

/-- If `B₀ ≠ ⊥` is a fixed point of `prune` with `boxNorm B₀ ≤ η`, Algorithm 1 terminates
immediately on the initial box and returns `.deltaSat`. -/
theorem branchAndPrune_eq_deltaSat_of_fixedPoint {n : ℕ}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    {η : ℚ} (hη : 0 < η) {B₀ : Interval (Fin n → ℝ)}
    (hne : B₀ ≠ ⊥) (hfp : prune B₀ = B₀) (hle : boxNorm B₀ ≤ (η : ℝ)) :
    branchAndPrune prune η hη B₀ = .deltaSat := by
  classical
  unfold branchAndPrune branchAndPruneWitness
  have hnotgt : ¬ ((η : ℝ) < boxNorm B₀) := not_lt.mpr hle
  have hloop : branchAndPruneWitnessLoop prune η hη [B₀] = some B₀ := by
    rw [branchAndPruneWitnessLoop]
    dsimp only
    simp only [hfp, boxInter_eq_left_of_le le_rfl, dite_eq_right hne, dite_eq_right hnotgt]
  rw [hloop]

/-- Soundness of the `unsat` branch of Algorithm 1: if `branchAndPruneWitnessLoop` returns
`none`, then no point in any box on the stack satisfies `holds`. -/
theorem branchAndPruneWitnessLoop_unsat {n : ℕ}
    {B₀ : Interval (Fin n → ℝ)} {holds : (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    (hsound : ∀ B, B ≤ B₀ → ∀ a ∈ B, holds a → a ∈ prune B)
    (η : ℚ) (hη : 0 < η) :
    ∀ S : List (Interval (Fin n → ℝ)),
      (∀ B ∈ S, B ≤ B₀) →
      branchAndPruneWitnessLoop prune η hη S = none →
      ∀ B ∈ S, ∀ a ∈ B, ¬ holds a := by
  intro S
  induction hmeas : stackMeasure (η : ℝ) S using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hsub hres
    cases S with
    | nil =>
      intro B hB
      exact absurd hB List.not_mem_nil
    | cons B rest =>
      classical
      have hB : B ≤ B₀ := hsub B List.mem_cons_self
      have hrest : ∀ C ∈ rest, C ≤ B₀ := fun C hC ↦ hsub C (List.mem_cons_of_mem B hC)
      set B₁ := boxInter B (prune B)
      have hB₁le : B₁ ≤ B := boxInter_le_left B (prune B)
      have hB₁B₀ : B₁ ≤ B₀ := le_trans hB₁le hB
      rw [branchAndPruneWitnessLoop] at hres
      dsimp only at hres
      split_ifs at hres with h1 hgt h2
      · have htail := ih (stackMeasure (η : ℝ) rest)
          (hmeas ▸ stackMeasure_tail_lt (η : ℝ) B rest) rest rfl hrest hres
        intro C hC a ha hha
        rcases List.mem_cons.mp hC with hCB | hCrest
        · subst hCB
          have ha₁ : a ∈ boxInter C (prune C) := mem_boxInter.mpr ⟨ha, hsound C hB a ha hha⟩
          rw [h1] at ha₁
          exact not_mem_bot_interval a ha₁
        · exact htail C hCrest a ha hha
      · have hbr1 : (branchBox B₁ (η : ℝ)).1 ≤ B₀ :=
          le_trans (branchBox_fst_le B₁ (η : ℝ)) hB₁B₀
        have hbr2 : (branchBox B₁ (η : ℝ)).2 ≤ B₀ :=
          le_trans (branchBox_snd_le B₁ (η : ℝ)) hB₁B₀
        have hsub' : ∀ C ∈ (branchBox B₁ (η : ℝ)).1 :: (branchBox B₁ (η : ℝ)).2 :: rest,
            C ≤ B₀ := by
          intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · exact hbr1
          · rcases List.mem_cons.mp hC' with rfl | hCrest
            · exact hbr2
            · exact hrest C hCrest
        have hlt := stackMeasure_branch_lt (Rat.cast_pos.mpr hη) hB₁le hgt rest
        have hrec := ih _ (hmeas ▸ hlt) _ rfl hsub' hres
        intro C hC a ha hha
        rcases List.mem_cons.mp hC with hCB | hCrest
        · subst hCB
          have ha₁ : a ∈ B₁ := mem_boxInter.mpr ⟨ha, hsound C hB a ha hha⟩
          rcases mem_branchBox (η := (η : ℝ)) ha₁ with haL | haR
          · exact hrec _ List.mem_cons_self a haL hha
          · exact hrec _ (List.mem_cons_of_mem _ List.mem_cons_self) a haR hha
        · exact hrec C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hCrest)) a ha hha
      · have htail := ih (stackMeasure (η : ℝ) rest)
          (hmeas ▸ stackMeasure_tail_lt (η : ℝ) B rest) rest rfl hrest hres
        intro C hC a ha hha
        rcases List.mem_cons.mp hC with hCB | hCrest
        · subst hCB
          have ha₁ : a ∈ B₁ := mem_boxInter.mpr ⟨ha, hsound C hB a ha hha⟩
          have ha₂ : a ∈ boxInter B₁ (prune B₁) :=
            mem_boxInter.mpr ⟨ha₁, hsound B₁ hB₁B₀ a ha₁ hha⟩
          rw [h2] at ha₂
          exact not_mem_bot_interval a ha₂
        · exact htail C hCrest a ha hha

/-- Soundness of the `deltaSat` branch of Algorithm 1: if `branchAndPruneWitnessLoop` returns
`some W`, then `W ≤ B₀`, `W ≠ ⊥`, `boxNorm W ≤ η`, and every `a ∈ W` satisfies `holdsWeak`. -/
theorem branchAndPruneWitnessLoop_sat {n : ℕ}
    {B₀ : Interval (Fin n → ℝ)} {holdsWeak : (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    {η_faith : ℚ}
    (hfaith : ∀ B, B ≤ B₀ → boxNorm B < (η_faith : ℝ) → prune B ≠ ⊥ →
      ∀ a ∈ prune B, holdsWeak a)
    {η : ℚ} (hη : 0 < η) (hη_lt : η < η_faith) :
    ∀ S : List (Interval (Fin n → ℝ)),
      (∀ B ∈ S, B ≤ B₀) →
      ∀ W, branchAndPruneWitnessLoop prune η hη S = some W →
      W ≤ B₀ ∧ W ≠ ⊥ ∧ boxNorm W ≤ (η : ℝ) ∧ ∀ a ∈ W, holdsWeak a := by
  intro S
  induction hmeas : stackMeasure (η : ℝ) S using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hsub W hres
    cases S with
    | nil =>
      rw [branchAndPruneWitnessLoop] at hres
      exact absurd hres (by simp)
    | cons B rest =>
      classical
      have hB : B ≤ B₀ := hsub B List.mem_cons_self
      have hrest : ∀ C ∈ rest, C ≤ B₀ := fun C hC ↦ hsub C (List.mem_cons_of_mem B hC)
      set B₁ := boxInter B (prune B)
      have hB₁le : B₁ ≤ B := boxInter_le_left B (prune B)
      have hB₁B₀ : B₁ ≤ B₀ := le_trans hB₁le hB
      rw [branchAndPruneWitnessLoop] at hres
      dsimp only at hres
      split_ifs at hres with h1 hgt h2
      · exact ih (stackMeasure (η : ℝ) rest)
          (hmeas ▸ stackMeasure_tail_lt (η : ℝ) B rest) rest rfl hrest W hres
      · have hbr1 : (branchBox B₁ (η : ℝ)).1 ≤ B₀ :=
          le_trans (branchBox_fst_le B₁ (η : ℝ)) hB₁B₀
        have hbr2 : (branchBox B₁ (η : ℝ)).2 ≤ B₀ :=
          le_trans (branchBox_snd_le B₁ (η : ℝ)) hB₁B₀
        have hsub' : ∀ C ∈ (branchBox B₁ (η : ℝ)).1 :: (branchBox B₁ (η : ℝ)).2 :: rest,
            C ≤ B₀ := by
          intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · exact hbr1
          · rcases List.mem_cons.mp hC' with rfl | hCrest
            · exact hbr2
            · exact hrest C hCrest
        have hlt := stackMeasure_branch_lt (Rat.cast_pos.mpr hη) hB₁le hgt rest
        exact ih _ (hmeas ▸ hlt) _ rfl hsub' W hres
      · exact ih (stackMeasure (η : ℝ) rest)
          (hmeas ▸ stackMeasure_tail_lt (η : ℝ) B rest) rest rfl hrest W hres
      · injection hres with hW
        subst hW
        have hWleB₁ : boxInter B₁ (prune B₁) ≤ B₁ := boxInter_le_left B₁ (prune B₁)
        have hB₁norm : boxNorm B₁ ≤ (η : ℝ) := le_of_not_gt hgt
        have hB₁lt : boxNorm B₁ < (η_faith : ℝ) :=
          lt_of_le_of_lt hB₁norm (Rat.cast_lt.mpr hη_lt)
        have hpruneNe : prune B₁ ≠ ⊥ := by
          intro hbot
          apply h2
          rw [hbot, boxInter_bot_right]
        refine ⟨le_trans hWleB₁ hB₁B₀, h2, le_trans (boxNorm_mono hWleB₁) hB₁norm, ?_⟩
        intro a ha
        exact hfaith B₁ hB₁B₀ hB₁lt hpruneNe a (mem_boxInter.mp ha).2

/-- Soundness of `branchAndPruneWitness = none` (`unsat`). -/
theorem branchAndPruneWitness_unsat {n : ℕ}
    {B₀ : Interval (Fin n → ℝ)} {holds : (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    (hsound : ∀ B, B ≤ B₀ → ∀ a ∈ B, holds a → a ∈ prune B)
    {η : ℚ} (hη : 0 < η)
    (hnone : branchAndPruneWitness prune η hη B₀ = none) :
    ∀ a ∈ B₀, ¬ holds a :=
  branchAndPruneWitnessLoop_unsat hsound η hη [B₀]
    (fun B hB ↦ by simp only [List.mem_singleton] at hB; exact hB ▸ le_rfl) hnone
    B₀ List.mem_cons_self

/-- Soundness of `branchAndPruneWitness = some W` (`deltaSat`). -/
theorem branchAndPruneWitness_sat {n : ℕ}
    {B₀ : Interval (Fin n → ℝ)} {holdsWeak : (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    {η_faith : ℚ}
    (hfaith : ∀ B, B ≤ B₀ → boxNorm B < (η_faith : ℝ) → prune B ≠ ⊥ →
      ∀ a ∈ prune B, holdsWeak a)
    {η : ℚ} (hη : 0 < η) (hη_lt : η < η_faith)
    {W : Interval (Fin n → ℝ)} (hsome : branchAndPruneWitness prune η hη B₀ = some W) :
    W ≤ B₀ ∧ W ≠ ⊥ ∧ boxNorm W ≤ (η : ℝ) ∧ ∀ a ∈ W, holdsWeak a :=
  branchAndPruneWitnessLoop_sat hfaith hη hη_lt [B₀]
    (fun B hB ↦ by simp only [List.mem_singleton] at hB; exact hB ▸ le_rfl) W hsome

/-- Theorem 4.2 of Gao–Avigad–Clarke (2012) (fixed-`δ` form, proved unconditionally under
standard Lean axioms): Algorithm 1 (`branchAndPrune`) is `δ`-complete whenever its pruning
operator is `δ`-well-defined on `B₀` with faithfulness threshold `η_faith > η > 0`. -/
theorem branchAndPrune_deltaComplete {n : ℕ}
    {B₀ : Interval (Fin n → ℝ)} {holds holdsWeak : (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    (hsound : ∀ B, B ≤ B₀ → ∀ a ∈ B, holds a → a ∈ prune B)
    {η_faith : ℚ}
    (hfaith : ∀ B, B ≤ B₀ → boxNorm B < (η_faith : ℝ) → prune B ≠ ⊥ →
      ∀ a ∈ prune B, holdsWeak a)
    {η : ℚ} (hη : 0 < η) (hη_lt : η < η_faith) :
    IsDeltaCompleteFor holds holdsWeak B₀ (branchAndPrune prune η hη B₀) := by
  unfold branchAndPrune branchAndPruneWitness
  cases hres : branchAndPruneWitnessLoop prune η hη [B₀] with
  | none =>
    rw [isDeltaCompleteFor_unsat]
    have hunsat := branchAndPruneWitnessLoop_unsat hsound η hη [B₀]
      (fun B hB ↦ by simp only [List.mem_singleton] at hB; exact hB ▸ le_rfl) hres
    exact hunsat B₀ List.mem_cons_self
  | some W =>
    rw [isDeltaCompleteFor_deltaSat]
    obtain ⟨hWle, hWne, _, hWweak⟩ := branchAndPruneWitnessLoop_sat hfaith hη hη_lt [B₀]
      (fun B hB ↦ by simp only [List.mem_singleton] at hB; exact hB ▸ le_rfl) W hres
    obtain ⟨a, haW⟩ := (interval_ne_bot_iff_nonempty W).mp hWne
    exact ⟨a, Interval.coe_subset_coe.mpr hWle haW, hWweak a haW⟩

/-- Existential threshold form of `branchAndPrune_deltaComplete` directly from
`IsDeltaWellDefinedPruningOp`. -/
theorem exists_branchAndPrune_deltaComplete {n : ℕ}
    {B₀ : Interval (Fin n → ℝ)} {holds holdsWeak : (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    (hwd : IsDeltaWellDefinedPruningOp B₀ holds holdsWeak prune) :
    ∃ (η : ℚ) (hη : 0 < η),
      IsDeltaCompleteFor holds holdsWeak B₀ (branchAndPrune prune η hη B₀) := by
  obtain ⟨η_faith, hη_faith, hfaith⟩ := hwd.faithful
  refine ⟨η_faith / 2, half_pos hη_faith, ?_⟩
  exact branchAndPrune_deltaComplete hwd.sound hfaith (half_pos hη_faith) (half_lt_self hη_faith)

/-- Scale-free form of Gao–Avigad–Clarke (2012) Theorem 4.2: any pruning operator satisfying
literal Definition 5 (`IsWellDefinedPruningOp`) makes Algorithm 1 `δ`-complete for every
`δ ∈ ℚ⁺`. -/
theorem branchAndPrune_deltaComplete_of_wellDefined {n : ℕ}
    {holds : (Fin n → ℝ) → Prop} {holdsWeak : ℝ → (Fin n → ℝ) → Prop}
    {prune : Interval (Fin n → ℝ) → Interval (Fin n → ℝ)}
    (hwd : IsWellDefinedPruningOp holds holdsWeak prune)
    (B₀ : Interval (Fin n → ℝ)) {δ : ℚ} (hδ : 0 < δ) :
    ∃ (η : ℚ) (hη : 0 < η),
      IsDeltaCompleteFor holds (holdsWeak (δ : ℝ)) B₀ (branchAndPrune prune η hη B₀) :=
  exists_branchAndPrune_deltaComplete (hwd.toDeltaWellDefined B₀ hδ)

/-! ### Constructive Lipschitz interval-midpoint base pruning operator -/

/-- Constructive interval-midpoint pruning operator for a Lipschitz constraint `g(x) ≥ 0`:
discards a box `s` when `g(mid s) + L * (‖s‖ / 2) < 0`, and keeps `s` otherwise. -/
noncomputable def lipschitzPrune {n : ℕ} (g : (Fin n → ℝ) → ℝ) (L : ℚ)
    (B : Interval (Fin n → ℝ)) : Interval (Fin n → ℝ) := by
  classical
  exact B.recBotCoe ⊥ fun s ↦
    if g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0 then s else ⊥

/-- Explicit faithfulness bound with constant `L` for `lipschitzPrune g L`. -/
theorem lipschitzPrune_faithful_with {n : ℕ} (g : (Fin n → ℝ) → ℝ) {L : ℚ} (hL : 0 < L)
    (hlip : ∀ x y : Fin n → ℝ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖)
    (B : Interval (Fin n → ℝ)) {ε : ℚ}
    (hne : lipschitzPrune g L B ≠ ⊥) (hnorm : boxNorm (lipschitzPrune g L B) < (ε : ℝ))
    {a : Fin n → ℝ} (ha : a ∈ lipschitzPrune g L B) :
    g a ≥ -((L * ε : ℚ) : ℝ) := by
  classical
  have hLR : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL
  cases B with
  | bot => exact absurd rfl hne
  | coe s =>
    have hcond : g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0 := by
      by_contra hnc
      apply hne
      change (if g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0
        then (s : Interval (Fin n → ℝ)) else ⊥) = ⊥
      rw [ite_eq_right hnc]
    have hpeq : lipschitzPrune g L (s : Interval (Fin n → ℝ)) = (s : Interval (Fin n → ℝ)) := by
      change (if g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0
        then (s : Interval (Fin n → ℝ)) else ⊥) = (s : Interval (Fin n → ℝ))
      rw [ite_eq_left hcond]
    rw [hpeq] at hnorm ha
    have hdist : ‖boxMid s - a‖ ≤ boxNorm (s : Interval (Fin n → ℝ)) / 2 := by
      rw [norm_sub_rev]
      exact norm_sub_boxMid_le s ha
    have habs : |g (boxMid s) - g a| ≤ (L : ℝ) * ‖boxMid s - a‖ := hlip (boxMid s) a
    have hdiff : g (boxMid s) - g a ≤ (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) :=
      le_trans (le_abs_self _) (le_trans habs (mul_le_mul_of_nonneg_left hdist (le_of_lt hLR)))
    have hmul : (L : ℝ) * boxNorm (s : Interval (Fin n → ℝ)) ≤ (L : ℝ) * (ε : ℝ) :=
      mul_le_mul_of_nonneg_left (le_of_lt hnorm) (le_of_lt hLR)
    have hcast : ((L * ε : ℚ) : ℝ) = (L : ℝ) * (ε : ℝ) := Rat.cast_mul L ε
    rw [hcast]
    linarith

/-- For any `L`-Lipschitz function `g : (Fin n → ℝ) → ℝ` (`L ∈ ℚ⁺`), `lipschitzPrune g L`
satisfies literal scale-free Definition 5 (`IsWellDefinedPruningOp`) with constant `c = L`. -/
theorem lipschitzPrune_isWellDefined {n : ℕ} (g : (Fin n → ℝ) → ℝ) {L : ℚ} (hL : 0 < L)
    (hlip : ∀ x y : Fin n → ℝ, |g x - g y| ≤ (L : ℝ) * ‖x - y‖) :
    IsWellDefinedPruningOp (fun x ↦ g x ≥ 0) (fun r x ↦ g x ≥ -r) (lipschitzPrune g L) := by
  have hLR : (0 : ℝ) < (L : ℝ) := Rat.cast_pos.mpr hL
  refine ⟨?_, ?_, ⟨L, hL, fun B ε _ hne hnorm a ha ↦
    lipschitzPrune_faithful_with g hL hlip B hne hnorm ha⟩⟩
  · intro B
    classical
    cases B with
    | bot => exact le_rfl
    | coe s =>
      change (if g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0
        then (s : Interval (Fin n → ℝ)) else ⊥) ≤ (s : Interval (Fin n → ℝ))
      split_ifs
      · exact le_rfl
      · exact bot_le
  · intro B a ha hga
    classical
    cases B with
    | bot => exact absurd ha (not_mem_bot_interval a)
    | coe s =>
      have hdist : ‖a - boxMid s‖ ≤ boxNorm (s : Interval (Fin n → ℝ)) / 2 :=
        norm_sub_boxMid_le s ha
      have habs : |g a - g (boxMid s)| ≤ (L : ℝ) * ‖a - boxMid s‖ := hlip a (boxMid s)
      have hdiff : g a - g (boxMid s) ≤ (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) :=
        le_trans (le_abs_self _) (le_trans habs (mul_le_mul_of_nonneg_left hdist (le_of_lt hLR)))
      have hcond : g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0 := by
        linarith
      change a ∈ (if g (boxMid s) + (L : ℝ) * (boxNorm (s : Interval (Fin n → ℝ)) / 2) ≥ 0
        then (s : Interval (Fin n → ℝ)) else ⊥)
      rw [ite_eq_left hcond]
      exact ha

/-- Explicit faithfulness bound with constant `L` for `slicePruneXY (lipschitzPrune g L)`. -/
theorem slicePruneXY_lipschitzPrune_faithful_with {nx ny : ℕ}
    (f : (Fin nx → ℝ) → (Fin ny → ℝ) → ℝ) {L : ℚ} (hL : 0 < L)
    (hlip : ∀ z₁ z₂ : Fin (nx + ny) → ℝ,
      |f (vecProjX z₁) (vecProjY z₁) - f (vecProjX z₂) (vecProjY z₂)| ≤ (L : ℝ) * ‖z₁ - z₂‖)
    (b : Fin ny → ℝ) (B : Interval (Fin nx → ℝ)) {ε : ℚ}
    (hne : slicePruneXY (lipschitzPrune (fun z ↦ f (vecProjX z) (vecProjY z)) L) b B ≠ ⊥)
    (hnorm : boxNorm (slicePruneXY
      (lipschitzPrune (fun z ↦ f (vecProjX z) (vecProjY z)) L) b B) < (ε : ℝ))
    {a : Fin nx → ℝ}
    (ha : a ∈ slicePruneXY (lipschitzPrune (fun z ↦ f (vecProjX z) (vecProjY z)) L) b B) :
    f a b ≥ -((L * ε : ℚ) : ℝ) := by
  have hwd := lipschitzPrune_isWellDefined (fun z ↦ f (vecProjX z) (vecProjY z)) hL hlip
  set P := lipschitzPrune (fun z ↦ f (vecProjX z) (vecProjY z)) L (boxProd B (Interval.pure b))
  have hPle : P ≤ boxProd B (Interval.pure b) := hwd.reductive _
  have hPeq : P = boxProd (boxProjX P) (Interval.pure b) := eq_boxProd_pure_of_le hPle
  have hPne : P ≠ ⊥ := by
    intro hbot
    apply hne
    change boxProjX P = ⊥
    rw [hbot, boxProjX_bot]
  have hPnorm : boxNorm P < (ε : ℝ) := by
    rw [hPeq, boxNorm_boxProd_pure]
    exact hnorm
  have hab : Fin.append a b ∈ P := by
    rw [hPeq, mem_boxProd_append]
    exact ⟨ha, Interval.mem_pure_self b⟩
  have hres := lipschitzPrune_faithful_with (fun z ↦ f (vecProjX z) (vecProjY z)) hL hlip
    (boxProd B (Interval.pure b)) hPne hPnorm hab
  simpa only [vecProjX_append, vecProjY_append] using hres

/-- Bridge from Mathlib's `LipschitzWith` to `lipschitzPrune_isWellDefined`. -/
theorem lipschitzPrune_isWellDefined_of_lipschitzWith {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    {L : ℚ} (hL : 0 < L)
    (hlip : LipschitzWith ⟨(L : ℝ), le_of_lt (Rat.cast_pos.mpr hL)⟩ g) :
    IsWellDefinedPruningOp (fun x ↦ g x ≥ 0) (fun r x ↦ g x ≥ -r) (lipschitzPrune g L) := by
  refine lipschitzPrune_isWellDefined g hL fun x y ↦ ?_
  have hd := hlip.dist_le_mul x y
  rwa [Real.dist_eq, dist_eq_norm] at hd

end Papers.arxiv_1807_08137
