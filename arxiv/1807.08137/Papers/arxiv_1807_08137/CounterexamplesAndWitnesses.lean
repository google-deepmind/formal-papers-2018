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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Interval.Basic
public import Papers.arxiv_1807_08137.Box
public import Papers.arxiv_1807_08137.BranchAndPrune
public import Papers.arxiv_1807_08137.ForallPruning
public import Papers.arxiv_1807_08137.Language
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalization-Note Counterexamples and Non-Degenerate Joint-Hypothesis Witnesses

This module provides:
1. Concrete, unconditional counterexamples under standard Lean axioms substantiating the
   formalization notes in `Papers/arxiv_1807_08137/README.md`:
   * `counterexample_lemma1_scale_free`: for any fixed parameters `0 < δ' < ε < δ` and any step
     bound `k + 1`, Algorithm 2 fails literal scale-free Definition 5(3) (`IsWellDefinedPruningOp`),
     even on a constant function `f(x, y) = -(ε - δ') / 2` with the exact base pruner `⊥`, and
     even when Definition 5(3) is restricted to positive-width boxes (while still satisfying the
     repaired fixed-`δ` relaxation `cl^{-δ}`).
   * `counterexample_algo1_literal_delta_threshold`: on the smooth cubic polynomial
     `f(x, y) = (1 - y) * 10 x (x - 1) - 2 y` over `[0, 1] × [0, 1]` with the paper's parameter
     ratio `δ = 1`, `ε = 0.99`, `δ' = 0.98`, Algorithm 1 stopping at the literal box-width
     threshold `η = δ = 1` returns `deltaSat` for **every** reductive, sound base pruning operator
     even though `φ^{-δ}` is unsatisfiable everywhere on `[0, 1]`.
   * `counterexample_proof_min_constant`: concrete witness showing `c = min c₁ c₂` in the proof
     of Lemma 1 (`main.tex:554`) fails to bound the larger faithfulness constant `max c₁ c₂`.
2. Concrete, unconditional, non-degenerate joint-hypothesis witnesses (`realElemLang` with
   constants, arithmetic, and `Real.sin` on `ℝ² × ℝ²`) proving that all hypotheses of Lemma 1,
   its adaptive scale-free repair, and Theorem 1 are simultaneously satisfiable on nontrivial
   nonlinear `CNF^∀` formulas.
-/

public section

namespace Papers.arxiv_1807_08137

open FirstOrder

/-! ### Concrete Nonlinear Real Language (`realElemLang`) -/

/-- Unary function symbols of `realElemLang`: negation and sine. -/
inductive RealElemUnary where
  /-- Arithmetic negation `x ↦ -x`. -/
  | neg
  /-- Sine `x ↦ sin x`. -/
  | sin
  deriving DecidableEq, Repr

/-- Binary function symbols of `realElemLang`: addition, subtraction, and multiplication. -/
inductive RealElemBinary where
  /-- Addition `(x, y) ↦ x + y`. -/
  | add
  /-- Subtraction `(x, y) ↦ x - y`. -/
  | sub
  /-- Multiplication `(x, y) ↦ x * y`. -/
  | mul
  deriving DecidableEq, Repr

/-- Concrete first-order language `L_{ℝ_F}` equipped with real constants, unary negation and
`sin`, and binary `+`, `-`, `*`. -/
@[expose]
def realElemLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ℝ
    | 1 => RealElemUnary
    | 2 => RealElemBinary
    | _ + 3 => Empty
  Relations _ := Empty

/-- Standard real interpretation of `realElemLang`. -/
noncomputable instance instRealElemLangStructure : realElemLang.Structure ℝ where
  funMap {k} f v :=
    match k, f with
    | 0, r => r
    | 1, .neg => -(v 0)
    | 1, .sin => Real.sin (v 0)
    | 2, .add => v 0 + v 1
    | 2, .sub => v 0 - v 1
    | 2, .mul => v 0 * v 1
    | _ + 3, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

/-- `realElemLang` with its standard real interpretation is a `ContinuousRealStructure`. -/
instance instContinuousRealStructure_realElemLang :
    ContinuousRealStructure realElemLang := by
  refine ⟨fun {k} f ↦ ?_⟩
  match k, f with
  | 0, _ => exact continuous_const
  | 1, .neg => exact (continuous_apply 0).neg
  | 1, .sin => exact Real.continuous_sin.comp (continuous_apply 0)
  | 2, .add => exact (continuous_apply 0).add (continuous_apply 1)
  | 2, .sub => exact (continuous_apply 0).sub (continuous_apply 1)
  | 2, .mul => exact (continuous_apply 0).mul (continuous_apply 1)
  | _ + 3, f => exact Empty.elim f

/-- Constant term in `realElemLang`. -/
def tConst {n : ℕ} (r : ℝ) : realElemLang.Term (Fin n) :=
  FirstOrder.Language.Term.func (l := 0) r Fin.elim0

/-- Variable term in `realElemLang`. -/
def tVar {n : ℕ} (i : Fin n) : realElemLang.Term (Fin n) :=
  FirstOrder.Language.Term.var i

/-- Sine term in `realElemLang`. -/
def tSin {n : ℕ} (t : realElemLang.Term (Fin n)) : realElemLang.Term (Fin n) :=
  FirstOrder.Language.Term.func (l := 1) RealElemUnary.sin ![t]

/-- Addition term in `realElemLang`. -/
def tAdd {n : ℕ} (a b : realElemLang.Term (Fin n)) : realElemLang.Term (Fin n) :=
  FirstOrder.Language.Term.func (l := 2) RealElemBinary.add ![a, b]

/-- Subtraction term in `realElemLang`. -/
def tSub {n : ℕ} (a b : realElemLang.Term (Fin n)) : realElemLang.Term (Fin n) :=
  FirstOrder.Language.Term.func (l := 2) RealElemBinary.sub ![a, b]

/-- Multiplication term in `realElemLang`. -/
def tMul {n : ℕ} (a b : realElemLang.Term (Fin n)) : realElemLang.Term (Fin n) :=
  FirstOrder.Language.Term.func (l := 2) RealElemBinary.mul ![a, b]

/-! ### Counterexample 1: Fixed-Parameter Algorithm 2 Fails Scale-Free Definition 5(3) -/

/-- Counterexample to literal scale-free Lemma 1 (`lem:welldefined-forall-pruning`,
`main.tex:541-555`): for any fixed parameters `0 < δ' < ε < δ` and any step count `k + 1`,
the constant constraint `f(x, y) = -(ε - δ') / 2 ≥ 0` on `B_y = [0, 1]` has the well-defined
exact base pruner `⊥` and the valid `δ'`-complete counterexample solver `fun _ ↦ none`.
Algorithm 2 returns `B_x` unchanged (preserving `cl^{-δ}` on `B_x`), which refutes literal
scale-free Definition 5(3) (`IsWellDefinedPruningOp`), even when restricted to positive-width
boxes `0 < ‖B_x‖`. -/
theorem counterexample_lemma1_scale_free {δ' ε δ : ℚ} (hδ' : 0 < δ') (hδ'ε : δ' < ε)
    (hεδ : ε < δ) (k : ℕ) :
    let B_y : Interval (Fin 1 → ℝ) :=
      (⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩ : NonemptyInterval (Fin 1 → ℝ))
    let lit : AtomicConstraint constLang 1 1 :=
      ⟨FirstOrder.Language.Term.func (l := 0) (-((ε - δ' : ℚ) : ℝ) / 2) Fin.elim0, .ge⟩
    let cl : ForallClause constLang 1 1 := ⟨[lit]⟩
    let basePrune : AtomicConstraint constLang 1 1 → (Fin 1 → ℝ) →
        Interval (Fin 1 → ℝ) → Interval (Fin 1 → ℝ) :=
      fun _ _ _ ↦ ⊥
    let ceSolve : Interval (Fin 1 → ℝ) → Option (Fin 1 → ℝ) := fun _ ↦ none
    ContinuousRealStructure constLang ∧
    (∀ c ∈ cl.lits, IsUniformBasePruningOp c.eval B_y (basePrune c)) ∧
    IsDeltaCompleteCESolver cl B_y ε δ' ceSolve ∧
    (∀ B_x a, a ∈ forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x →
      cl.HoldsWeakeningOn B_y δ a) ∧
    (¬ IsWellDefinedPruningOp (cl.HoldsOn B_y)
      (fun r x ↦ ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.eval x y ≥ -r)
      (forallPruneLoop cl.lits basePrune ceSolve (k + 1))) ∧
    (∀ c : ℚ, 0 < c → ∃ (B_x : Interval (Fin 1 → ℝ)) (r : ℚ),
      0 < boxNorm B_x ∧ 0 < r ∧
      forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x ≠ ⊥ ∧
      boxNorm (forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x) < (r : ℝ) ∧
      ∃ a ∈ forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x,
        ¬ ∀ y ∈ B_y, ∃ lit' ∈ cl.lits, lit'.eval a y ≥ -((c * r : ℚ) : ℝ)) := by
  set sY : NonemptyInterval (Fin 1 → ℝ) :=
    ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩
  set B_y : Interval (Fin 1 → ℝ) := Interval.coe sY
  set lit : AtomicConstraint constLang 1 1 :=
    ⟨FirstOrder.Language.Term.func (l := 0) (-((ε - δ' : ℚ) : ℝ) / 2) Fin.elim0, .ge⟩
  set cl : ForallClause constLang 1 1 := ⟨[lit]⟩
  set basePrune : AtomicConstraint constLang 1 1 → (Fin 1 → ℝ) →
      Interval (Fin 1 → ℝ) → Interval (Fin 1 → ℝ) := fun _ _ _ ↦ ⊥
  set ceSolve : Interval (Fin 1 → ℝ) → Option (Fin 1 → ℝ) := fun _ ↦ none
  have hδ'R : (0 : ℝ) < (δ' : ℝ) := Rat.cast_pos.mpr hδ'
  have hεR : (δ' : ℝ) < (ε : ℝ) := Rat.cast_lt.mpr hδ'ε
  have hδR : (ε : ℝ) < (δ : ℝ) := Rat.cast_lt.mpr hεδ
  have hgap : (0 : ℝ) < ((ε - δ' : ℚ) : ℝ) := Rat.cast_pos.mpr (sub_pos.mpr hδ'ε)
  have heval : ∀ x y, lit.eval x y = -((ε - δ' : ℚ) : ℝ) / 2 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    exact constLangStructure_realize_const _ _
  have hloop_id : ∀ B : Interval (Fin 1 → ℝ),
      forallPruneLoop cl.lits basePrune ceSolve (k + 1) B = B := fun B ↦
    forallPruneLoop_eq_self_of_step_eq cl.lits basePrune ceSolve k
      (forallPruneStep_of_none cl.lits basePrune ceSolve rfl)
  have hce : IsDeltaCompleteCESolver cl B_y ε δ' ceSolve := by
    refine ⟨?_, fun _ _ h ↦ absurd h (by simp [ceSolve])⟩
    intro B_x _ x _ y _
    refine ⟨lit, List.mem_cons_self, ?_⟩
    rw [heval, Rat.cast_sub]
    linarith
  have hrefute_pos : ∀ c : ℚ, 0 < c → ∃ (B_x : Interval (Fin 1 → ℝ)) (r : ℚ),
      0 < boxNorm B_x ∧ 0 < r ∧
      forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x ≠ ⊥ ∧
      boxNorm (forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x) < (r : ℝ) ∧
      ∃ a ∈ forallPruneLoop cl.lits basePrune ceSolve (k + 1) B_x,
        ¬ ∀ y ∈ B_y, ∃ lit' ∈ cl.lits, lit'.eval a y ≥ -((c * r : ℚ) : ℝ) := by
    intro c hc
    let r : ℚ := ((ε - δ') / 4) / c
    have hr : 0 < r := div_pos (by linarith) hc
    have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
    let sB : NonemptyInterval (Fin 1 → ℝ) :=
      ⟨(fun _ ↦ 0, fun _ ↦ (r : ℝ) / 2), fun _ ↦ by linarith⟩
    let B_x : Interval (Fin 1 → ℝ) := sB
    have hnorm : boxNorm B_x = (r : ℝ) / 2 := by
      apply le_antisymm
      · rw [boxNorm_le_iff sB (by linarith)]
        intro i; change (r : ℝ) / 2 - 0 ≤ (r : ℝ) / 2; linarith
      · have h0 := coord_sub_le_boxNorm sB 0
        change (r : ℝ) / 2 - 0 ≤ boxNorm B_x at h0
        linarith
    refine ⟨B_x, r, ?_, hr, ?_, ?_, ?_⟩
    · rw [hnorm]; linarith
    · rw [hloop_id]; exact WithBot.coe_ne_bot
    · rw [hloop_id, hnorm]; linarith
    · refine ⟨fun _ ↦ 0, ?_, ?_⟩
      · rw [hloop_id]
        exact ⟨fun _ ↦ le_rfl, fun _ ↦ show (0 : ℝ) ≤ (r : ℝ) / 2 by linarith⟩
      · intro hall
        have h0y : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ B_y :=
          ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
        obtain ⟨lit', hlit', hge⟩ := hall (fun _ ↦ 0) h0y
        simp only [cl, List.mem_singleton] at hlit'
        subst hlit'
        rw [heval] at hge
        have hcr : (c * r : ℚ) = (ε - δ') / 4 := by
          dsimp only [r]
          exact mul_div_cancel₀ _ (ne_of_gt hc)
        rw [hcr] at hge
        have hcast : (((ε - δ') / 4 : ℚ) : ℝ) = ((ε - δ' : ℚ) : ℝ) / 4 := by
          push_cast; ring
        rw [hcast] at hge
        linarith
  refine ⟨instContinuousRealStructure_constLang, ?_, hce, ?_, ?_, hrefute_pos⟩
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨fun _ _ _ ↦ bot_le, ?_, ⟨1, one_pos, fun _ _ _ _ _ hne _ _ _ ↦ absurd rfl hne⟩⟩
    intro b _ B a _ hge
    rw [heval] at hge
    linarith
  · intro B_x a ha
    rw [hloop_id] at ha
    exact (double_sided_unsat_case hce (le_of_lt hεδ) rfl a ha).2
  · intro hwd
    obtain ⟨c, hc, hfaith⟩ := hwd.faithful
    obtain ⟨B_x, r, _, hr, hne, hnorm, a, ha, hnot⟩ := hrefute_pos c hc
    exact hnot (hfaith B_x r hr hne hnorm a ha)

/-! ### Counterexample 2: Literal Threshold `‖B'‖ ≤ δ` in Algorithm 1 Fails `δ`-Completeness -/

/-- Smooth cubic polynomial term `f(x, y) = (1 - y) * 10 * x * (x - 1) - 2 * y` in
`realElemLang` over `nx = 1, ny = 1`. -/
def cubicTerm : realElemLang.Term (Fin (1 + 1)) :=
  let x : realElemLang.Term (Fin 2) := tVar 0
  let y : realElemLang.Term (Fin 2) := tVar 1
  tSub (tMul (tMul (tSub (tConst 1) y) (tMul (tConst 10) x)) (tSub x (tConst 1)))
    (tMul (tConst 2) y)

/-- Counterexample showing Algorithm 1 cannot stop at the literal box-width threshold `η = δ`
(`main.tex:298, 392`) without scaling by the faithfulness threshold: on the smooth cubic
polynomial `f(x, y) = (1 - y) * 10 x (x - 1) - 2 y` over `[0, 1] × [0, 1]` with `δ = 1`,
`ε = 99 / 100`, `δ' = 98 / 100`, for **every** reductive, sound base pruning operator (including
the exact optimal box-hull pruner) and a valid `δ'`-complete counterexample solver returning the
exact counterexample `b = 0` on `[0, 1]`, `existsForallSolve` at literal threshold `η = 1 = δ`
returns `.deltaSat` even though `φ^{-1}` is unsatisfiable everywhere on `[0, 1]`. -/
theorem counterexample_algo1_literal_delta_threshold (k : ℕ) :
    let B₀ : Interval (Fin 1 → ℝ) :=
      (⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩ : NonemptyInterval (Fin 1 → ℝ))
    let lit : AtomicConstraint realElemLang 1 1 := ⟨cubicTerm, .ge⟩
    let cl : ForallClause realElemLang 1 1 := ⟨[lit]⟩
    let φ : CNFForall realElemLang 1 1 := ⟨[cl]⟩
    let δ : ℚ := 1
    let ε : ℚ := 99 / 100
    let δ' : ℚ := 98 / 100
    (0 < δ' ∧ δ' < ε ∧ ε < δ) ∧
    (¬ φ.IsDeltaSatOn B₀ B₀ δ) ∧
    ∃ (ceSolve : ForallClause realElemLang 1 1 → Interval (Fin 1 → ℝ) → Option (Fin 1 → ℝ)),
      IsDeltaCompleteCESolver cl B₀ ε δ' (ceSolve cl) ∧
      ∀ (basePrune : AtomicConstraint realElemLang 1 1 → (Fin 1 → ℝ) →
          Interval (Fin 1 → ℝ) → Interval (Fin 1 → ℝ)),
        (∀ b ∈ B₀, ∀ B, basePrune lit b B ≤ B) →
        (∀ b ∈ B₀, ∀ B a, a ∈ B → lit.eval a b ≥ 0 → a ∈ basePrune lit b B) →
        existsForallSolve φ basePrune ceSolve (k + 1) δ one_pos B₀ = .deltaSat ∧
        ¬ IsDeltaCompleteFor (φ.HoldsOn B₀) (φ.HoldsWeakeningOn B₀ δ) B₀
            (existsForallSolve φ basePrune ceSolve (k + 1) δ one_pos B₀) := by
  set s₀ : NonemptyInterval (Fin 1 → ℝ) :=
    ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩
  set B₀ : Interval (Fin 1 → ℝ) := Interval.coe s₀
  set lit : AtomicConstraint realElemLang 1 1 := ⟨cubicTerm, .ge⟩
  set cl : ForallClause realElemLang 1 1 := ⟨[lit]⟩
  set φ : CNFForall realElemLang 1 1 := ⟨[cl]⟩
  let δ : ℚ := 1
  let ε : ℚ := 99 / 100
  let δ' : ℚ := 98 / 100
  have heval : ∀ x y : Fin 1 → ℝ,
      lit.eval x y = (1 - y 0) * (10 * x 0) * (x 0 - 1) - 2 * y 0 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    change ((1 - Fin.append x y 1) * (10 * Fin.append x y 0)) * (Fin.append x y 0 - 1) -
      2 * Fin.append x y 1 = _
    have h0 : Fin.append x y (0 : Fin 2) = x 0 := Fin.append_left x y (0 : Fin 1)
    have h1 : Fin.append x y (1 : Fin 2) = y 0 := Fin.append_right x y (0 : Fin 1)
    rw [h0, h1]
  have h1y : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ B₀ := ⟨fun _ ↦ zero_le_one, fun _ ↦ le_rfl⟩
  have h0y : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ B₀ := ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩
  have hunsatDelta : ¬ φ.IsDeltaSatOn B₀ B₀ δ := by
    rw [CNFForall.isDeltaSatOn_iff]
    rintro ⟨x, _, hweak⟩
    have hcl := ((φ.holdsWeakeningOn_iff B₀ δ x).mp hweak cl List.mem_cons_self)
    obtain ⟨c', hc', hcweak⟩ := (cl.holdsWeakeningOn_iff B₀ δ x).mp hcl (fun _ ↦ 1) h1y
    simp only [cl, List.mem_singleton] at hc'
    subst hc'
    rw [AtomicConstraint.holdsWeakening_iff, heval] at hcweak
    norm_num [δ] at hcweak
  -- Construct a genuine `δ'`-complete counterexample solver returning `some 0` on `B₀`
  -- and `some 1` on any other nonempty box `B_x` (since `f(x, 1) = -2 ≤ -(ε - δ')` for ALL `x`!).
  classical
  let ceFn : Interval (Fin 1 → ℝ) → Option (Fin 1 → ℝ) := fun B_x ↦
    if B_x = ⊥ then none
    else if B_x = B₀ then some (fun _ ↦ 0)
    else some (fun _ ↦ 1)
  have hce : IsDeltaCompleteCESolver cl B₀ ε δ' ceFn := by
    refine ⟨?_, ?_⟩
    · intro B_x hnone x hx
      have hbot : B_x = ⊥ := by
        by_contra hne
        simp only [ceFn, ite_eq_right hne] at hnone
        split_ifs at hnone
      rw [hbot] at hx
      exact absurd hx (not_mem_bot_interval x)
    · intro B_x b hsome
      by_cases hbot : B_x = ⊥
      · simp only [ceFn, ite_eq_left hbot] at hsome
        exact absurd hsome (by simp)
      · simp only [ceFn, ite_eq_right hbot] at hsome
        split_ifs at hsome with hEq
        · injection hsome with hb
          subst hb hEq
          refine ⟨h0y, fun _ ↦ (1 : ℝ) / 2, ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, ?_⟩
          intro c hc
          simp only [cl, List.mem_singleton] at hc
          subst hc
          rw [heval]
          norm_num [ε, δ']
        · injection hsome with hb
          subst hb
          obtain ⟨a, ha⟩ := (interval_ne_bot_iff_nonempty B_x).mp hbot
          refine ⟨h1y, a, ha, ?_⟩
          intro c hc
          simp only [cl, List.mem_singleton] at hc
          subst hc
          rw [heval]
          norm_num [ε, δ']
  refine ⟨⟨by norm_num [δ'], by norm_num [δ', ε], by norm_num [ε, δ]⟩, hunsatDelta,
    fun _ ↦ ceFn, hce, ?_⟩
  intro basePrune hred hsound
  -- On `B₀`, since both `0` and `1` satisfy `f(x, 0) = 0 ≥ 0`, ANY sound reductive base pruner
  -- satisfies `basePrune lit 0 B₀ = B₀`.
  have hbase_eq : basePrune lit (fun _ ↦ 0) B₀ = B₀ := by
    apply le_antisymm (hred _ h0y B₀)
    have h0mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ basePrune lit (fun _ ↦ 0) B₀ :=
      hsound _ h0y B₀ _ h0y (by rw [heval]; norm_num)
    have h1mem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ basePrune lit (fun _ ↦ 0) B₀ :=
      hsound _ h0y B₀ _ h1y (by rw [heval]; norm_num)
    cases hP : basePrune lit (fun _ ↦ 0) B₀ with
    | bot => rw [hP] at h0mem; exact absurd h0mem (not_mem_bot_interval _)
    | coe sP =>
      rw [hP] at h0mem h1mem
      simp only [NonemptyInterval.mem_coe_interval, NonemptyInterval.mem_def,
        Pi.le_def] at h0mem h1mem
      exact Interval.coe_le_coe.mpr ⟨fun i ↦ h0mem.1 i, fun i ↦ h1mem.2 i⟩
  have hceB₀ : ceFn B₀ = some (fun _ ↦ 0) := by
    have hne : B₀ ≠ ⊥ := WithBot.coe_ne_bot
    simp only [ceFn, ite_eq_right hne, ite_true]
  have hstep : forallPruneStep cl.lits basePrune ceFn B₀ = B₀ := by
    rw [forallPruneStep_of_some cl.lits basePrune ceFn hceB₀]
    simp only [cl, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, sup_bot_eq,
      hbase_eq, boxInter_eq_left_of_le le_rfl]
  have hloop : forallPruneLoop cl.lits basePrune ceFn (k + 1) B₀ = B₀ :=
    forallPruneLoop_eq_self_of_step_eq cl.lits basePrune ceFn k hstep
  have hcnf : cnfForallPrune φ basePrune (fun _ ↦ ceFn) (k + 1) B₀ = B₀ := by
    rw [show φ = ⟨[cl]⟩ from rfl, cnfForallPrune_singleton, hloop,
      boxInter_eq_left_of_le le_rfl]
  have hnormB₀ : boxNorm B₀ = 1 := by
    apply le_antisymm
    · rw [boxNorm_le_iff s₀ zero_le_one]
      intro i; change (1 : ℝ) - 0 ≤ 1; norm_num
    · have h0 := coord_sub_le_boxNorm s₀ 0
      change (1 : ℝ) - 0 ≤ boxNorm B₀ at h0
      linarith
  have hres : existsForallSolve φ basePrune (fun _ ↦ ceFn) (k + 1) δ one_pos B₀ = .deltaSat :=
    existsForallSolve_eq_deltaSat_of_fixedPoint φ basePrune (fun _ ↦ ceFn) (k + 1) one_pos
      WithBot.coe_ne_bot hcnf (by rw [hnormB₀]; norm_num [δ])
  refine ⟨hres, ?_⟩
  rw [hres, isDeltaCompleteFor_deltaSat]
  exact (φ.isDeltaSatOn_iff B₀ B₀ δ).not.mp hunsatDelta

/-! ### Counterexample 3: `min_i c_i` vs `max_i c_i` in the Proof of Lemma 1 (`main.tex:554`) -/

/-- Witness illustrating the proof-step sign error at `main.tex:554`: taking `c = min c₁ c₂`
does not imply `v ≥ -cε` from `v ≥ -c₂ε` when `c₁ < c₂`, whereas `c = max c₁ c₂` does. -/
theorem counterexample_proof_min_constant :
    ∃ (c₁ c₂ ε : ℚ) (v : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε ∧
      v ≥ -((c₂ * ε : ℚ) : ℝ) ∧
      ¬ (v ≥ -((min c₁ c₂ * ε : ℚ) : ℝ)) ∧
      v ≥ -((max c₁ c₂ * ε : ℚ) : ℝ) := by
  refine ⟨1, 4, 1, -2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;> norm_num

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Nonlinear trigonometric 2-clause `CNF^∀` formula in `realElemLang` over `ℝ² × ℝ²`:
* Clause 1 (2 literals): `∀ (y₀, y₁) ∈ [0, 1]², (sin(x₀) + x₁ - y₀ ≥ 0) ∨ (y₀ - x₀ + y₁ ≥ 0)`
* Clause 2 (1 literal):  `∀ (y₀, y₁) ∈ [0, 1]², (x₀ + x₁ - sin(y₀) - y₁ ≥ 0)` -/
def trigWitnessFormula : CNFForall realElemLang 2 2 :=
  let x₀ : realElemLang.Term (Fin 4) := tVar 0
  let x₁ : realElemLang.Term (Fin 4) := tVar 1
  let y₀ : realElemLang.Term (Fin 4) := tVar 2
  let y₁ : realElemLang.Term (Fin 4) := tVar 3
  let lit1a : AtomicConstraint realElemLang 2 2 := ⟨tSub (tAdd (tSin x₀) x₁) y₀, .ge⟩
  let lit1b : AtomicConstraint realElemLang 2 2 := ⟨tAdd (tSub y₀ x₀) y₁, .ge⟩
  let lit2a : AtomicConstraint realElemLang 2 2 := ⟨tSub (tSub (tAdd x₀ x₁) (tSin y₀)) y₁, .ge⟩
  ⟨[⟨[lit1a, lit1b]⟩, ⟨[lit2a]⟩]⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 1
(`forallPruneLoop_isDeltaWellDefined`) and Theorem 1 (`theorem_delta_completeness`,
`theorem_delta_completeness_of_xyBasePruners`, `theorem_delta_completeness_lipschitz_endToEnd`)
on the 2D×2D nonlinear trigonometric formula `trigWitnessFormula` over `B_x0 = [0, 2]²`,
`B_y = [0, 1]²`, with `δ = 1 / 10`.
Proves simultaneously: (1) `trigWitnessFormula` has genuine solutions (`(2, 2)`) and genuine
non-solutions (`(0, 0)`) in `B_x0`, (2) all Lipschitz and well-definedness hypotheses hold
without unproved assumptions, and (3) the full end-to-end `existsForallSolve` procedure returns
a certified `δ`-complete result. -/
theorem witness_lemma1_and_theorem1_joint :
    let B_x0 : Interval (Fin 2 → ℝ) :=
      (⟨(fun _ ↦ 0, fun _ ↦ 2), fun _ ↦ by norm_num⟩ : NonemptyInterval (Fin 2 → ℝ))
    let B_y : Interval (Fin 2 → ℝ) :=
      (⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩ : NonemptyInterval (Fin 2 → ℝ))
    let δ : ℚ := 1 / 10
    ContinuousRealStructure realElemLang ∧
    (∃ x ∈ B_x0, trigWitnessFormula.HoldsOn B_y x) ∧
    (∃ x ∈ B_x0, ¬ trigWitnessFormula.HoldsOn B_y x) ∧
    ∃ (ceSolve : ForallClause realElemLang 2 2 → Interval (Fin 2 → ℝ) → Option (Fin 2 → ℝ))
      (η : ℚ) (hη : 0 < η),
      IsDeltaCompleteFor (trigWitnessFormula.HoldsOn B_y)
        (trigWitnessFormula.HoldsWeakeningOn B_y δ) B_x0
        (existsForallSolve trigWitnessFormula
          (fun c ↦ slicePruneXY
            (lipschitzPrune (fun z ↦ c.eval (vecProjX z) (vecProjY z)) 4))
          ceSolve 5 η hη B_x0) := by
  set sX0 : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨(fun _ ↦ 0, fun _ ↦ 2), fun _ ↦ by norm_num⟩
  set sY0 : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩
  set B_x0 : Interval (Fin 2 → ℝ) := Interval.coe sX0
  set B_y : Interval (Fin 2 → ℝ) := Interval.coe sY0
  let δ : ℚ := 1 / 10
  let x₀ : realElemLang.Term (Fin 4) := tVar 0
  let x₁ : realElemLang.Term (Fin 4) := tVar 1
  let y₀ : realElemLang.Term (Fin 4) := tVar 2
  let y₁ : realElemLang.Term (Fin 4) := tVar 3
  let lit1a : AtomicConstraint realElemLang 2 2 := ⟨tSub (tAdd (tSin x₀) x₁) y₀, .ge⟩
  let lit1b : AtomicConstraint realElemLang 2 2 := ⟨tAdd (tSub y₀ x₀) y₁, .ge⟩
  let lit2a : AtomicConstraint realElemLang 2 2 := ⟨tSub (tSub (tAdd x₀ x₁) (tSin y₀)) y₁, .ge⟩
  have hev1a : ∀ x y : Fin 2 → ℝ, lit1a.eval x y = Real.sin (x 0) + x 1 - y 0 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    change Real.sin (Fin.append x y 0) + Fin.append x y 1 - Fin.append x y 2 = _
    have h0 : Fin.append x y (0 : Fin 4) = x 0 := Fin.append_left x y 0
    have h1 : Fin.append x y (1 : Fin 4) = x 1 := Fin.append_left x y 1
    have h2 : Fin.append x y (2 : Fin 4) = y 0 := Fin.append_right x y 0
    rw [h0, h1, h2]
  have hev1b : ∀ x y : Fin 2 → ℝ, lit1b.eval x y = y 0 - x 0 + y 1 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    change Fin.append x y 2 - Fin.append x y 0 + Fin.append x y 3 = _
    have h0 : Fin.append x y (0 : Fin 4) = x 0 := Fin.append_left x y 0
    have h2 : Fin.append x y (2 : Fin 4) = y 0 := Fin.append_right x y 0
    have h3 : Fin.append x y (3 : Fin 4) = y 1 := Fin.append_right x y 1
    rw [h0, h2, h3]
  have hev2a : ∀ x y : Fin 2 → ℝ, lit2a.eval x y = x 0 + x 1 - Real.sin (y 0) - y 1 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    change Fin.append x y 0 + Fin.append x y 1 - Real.sin (Fin.append x y 2) -
      Fin.append x y 3 = _
    have h0 : Fin.append x y (0 : Fin 4) = x 0 := Fin.append_left x y 0
    have h1 : Fin.append x y (1 : Fin 4) = x 1 := Fin.append_left x y 1
    have h2 : Fin.append x y (2 : Fin 4) = y 0 := Fin.append_right x y 0
    have h3 : Fin.append x y (3 : Fin 4) = y 1 := Fin.append_right x y 1
    rw [h0, h1, h2, h3]
  have hsat : ∃ x ∈ B_x0, trigWitnessFormula.HoldsOn B_y x := by
    refine ⟨fun _ ↦ 2, ⟨fun _ ↦ by norm_num, fun _ ↦ le_rfl⟩, ?_⟩
    rw [CNFForall.holdsOn_iff]
    intro cl hcl
    rw [ForallClause.holdsOn_iff]
    intro y hy
    have hy0 : y 0 ≤ 1 := hy.2 0
    have hy1 : y 1 ≤ 1 := hy.2 1
    rcases List.mem_cons.mp hcl with rfl | hcl2
    · refine ⟨lit1a, List.mem_cons_self, ?_⟩
      rw [AtomicConstraint.holds_ge_iff, ← AtomicConstraint.eval_eq_realize (c := lit1a), hev1a]
      linarith [Real.neg_one_le_sin 2]
    · simp only [List.mem_singleton] at hcl2
      subst hcl2
      refine ⟨lit2a, List.mem_cons_self, ?_⟩
      rw [AtomicConstraint.holds_ge_iff, ← AtomicConstraint.eval_eq_realize (c := lit2a), hev2a]
      linarith [Real.sin_le_one (y 0)]
  have hnonsat : ∃ x ∈ B_x0, ¬ trigWitnessFormula.HoldsOn B_y x := by
    refine ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩, ?_⟩
    intro hholds
    have hcl2 := (trigWitnessFormula.holdsOn_iff B_y _).mp hholds ⟨[lit2a]⟩
      (List.mem_cons_of_mem _ List.mem_cons_self)
    have hy_mem : (![(0 : ℝ), (1 : ℝ)]) ∈ B_y := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> norm_num
    obtain ⟨c, hc, hch⟩ := (ForallClause.holdsOn_iff _ B_y _).mp hcl2 _ hy_mem
    simp only [List.mem_singleton] at hc
    subst hc
    have hge := AtomicConstraint.holds_imp_eval_nonneg hch
    rw [hev2a] at hge
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero] at hge
    norm_num at hge
  have hLip : ∀ cl ∈ trigWitnessFormula.clauses, ∀ c ∈ cl.lits,
      ∀ z₁ z₂ : Fin (2 + 2) → ℝ,
        |c.eval (vecProjX z₁) (vecProjY z₁) - c.eval (vecProjX z₂) (vecProjY z₂)| ≤
          ((4 : ℚ) : ℝ) * ‖z₁ - z₂‖ := by
    intro cl hcl c hc z₁ z₂
    have h0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (0 : Fin 4)
    have h1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (1 : Fin 4)
    have h2 : |z₁ 2 - z₂ 2| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (2 : Fin 4)
    have h3 : |z₁ 3 - z₂ 3| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (3 : Fin 4)
    have hnorm0 : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
    have hcast4 : ((4 : ℚ) : ℝ) = 4 := by norm_num
    rw [hcast4]
    rcases List.mem_cons.mp hcl with rfl | hcl2
    · rcases List.mem_cons.mp hc with rfl | hc2
      · rw [hev1a, hev1a, vecProjX_apply, vecProjX_apply, vecProjX_apply, vecProjX_apply,
          vecProjY_apply, vecProjY_apply]
        have hs : |Real.sin (z₁ 0) - Real.sin (z₂ 0)| ≤ |z₁ 0 - z₂ 0| :=
          Real.abs_sin_sub_sin_le _ _
        have hrew : (Real.sin (z₁ 0) + z₁ 1 - z₁ 2) - (Real.sin (z₂ 0) + z₂ 1 - z₂ 2) =
            ((Real.sin (z₁ 0) - Real.sin (z₂ 0)) + (z₁ 1 - z₂ 1)) + -(z₁ 2 - z₂ 2) := by ring
        have htri : |(Real.sin (z₁ 0) + z₁ 1 - z₁ 2) - (Real.sin (z₂ 0) + z₂ 1 - z₂ 2)| ≤
            |Real.sin (z₁ 0) - Real.sin (z₂ 0)| + |z₁ 1 - z₂ 1| + |z₁ 2 - z₂ 2| := by
          rw [hrew]
          exact le_trans (abs_add_le _ _) (by
            rw [abs_neg]
            linarith [abs_add_le (Real.sin (z₁ 0) - Real.sin (z₂ 0)) (z₁ 1 - z₂ 1)])
        change |(Real.sin (z₁ 0) + z₁ 1 - z₁ 2) - (Real.sin (z₂ 0) + z₂ 1 - z₂ 2)| ≤ _
        linarith
      · simp only [List.mem_singleton] at hc2
        subst hc2
        rw [hev1b, hev1b, vecProjX_apply, vecProjX_apply, vecProjY_apply, vecProjY_apply,
          vecProjY_apply, vecProjY_apply]
        change |(z₁ 2 - z₁ 0 + z₁ 3) - (z₂ 2 - z₂ 0 + z₂ 3)| ≤ _
        have hrew : (z₁ 2 - z₁ 0 + z₁ 3) - (z₂ 2 - z₂ 0 + z₂ 3) =
            ((z₁ 2 - z₂ 2) + -(z₁ 0 - z₂ 0)) + (z₁ 3 - z₂ 3) := by ring
        rw [hrew]
        have htri1 := abs_add_le ((z₁ 2 - z₂ 2) + -(z₁ 0 - z₂ 0)) (z₁ 3 - z₂ 3)
        have htri2 := abs_add_le (z₁ 2 - z₂ 2) (-(z₁ 0 - z₂ 0))
        rw [abs_neg] at htri2
        linarith
    · simp only [List.mem_singleton] at hcl2
      subst hcl2
      simp only [List.mem_singleton] at hc
      subst hc
      rw [hev2a, hev2a, vecProjX_apply, vecProjX_apply, vecProjX_apply, vecProjX_apply,
        vecProjY_apply, vecProjY_apply, vecProjY_apply, vecProjY_apply]
      change |(z₁ 0 + z₁ 1 - Real.sin (z₁ 2) - z₁ 3) -
        (z₂ 0 + z₂ 1 - Real.sin (z₂ 2) - z₂ 3)| ≤ _
      have hs : |Real.sin (z₁ 2) - Real.sin (z₂ 2)| ≤ |z₁ 2 - z₂ 2| :=
        Real.abs_sin_sub_sin_le _ _
      have hrew : (z₁ 0 + z₁ 1 - Real.sin (z₁ 2) - z₁ 3) -
          (z₂ 0 + z₂ 1 - Real.sin (z₂ 2) - z₂ 3) =
          (((z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1)) + -(Real.sin (z₁ 2) - Real.sin (z₂ 2))) +
            -(z₁ 3 - z₂ 3) := by ring
      rw [hrew]
      have htri1 := abs_add_le
        (((z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1)) + -(Real.sin (z₁ 2) - Real.sin (z₂ 2)))
        (-(z₁ 3 - z₂ 3))
      have htri2 := abs_add_le ((z₁ 0 - z₂ 0) + (z₁ 1 - z₂ 1))
        (-(Real.sin (z₁ 2) - Real.sin (z₂ 2)))
      have htri3 := abs_add_le (z₁ 0 - z₂ 0) (z₁ 1 - z₂ 1)
      rw [abs_neg] at htri1 htri2
      linarith
  have hmain := theorem_delta_completeness_lipschitz_endToEnd trigWitnessFormula B_x0 B_y
    (show (0 : ℚ) < δ by norm_num [δ]) (fun _ ↦ 4) (fun _ _ _ _ ↦ by norm_num) hLip 4
  exact ⟨instContinuousRealStructure_realElemLang, hsat, hnonsat, hmain⟩

/-- Unconditional non-degenerate joint-hypothesis witness for the adaptive-parameter scale-free
repair (`adaptiveForallPrune_scaleFree`) on Clause 1 of `trigWitnessFormula`. -/
theorem witness_adaptiveForallPrune_joint :
    let B_y : Interval (Fin 2 → ℝ) :=
      (⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩ : NonemptyInterval (Fin 2 → ℝ))
    let x₀ : realElemLang.Term (Fin 4) := tVar 0
    let x₁ : realElemLang.Term (Fin 4) := tVar 1
    let y₀ : realElemLang.Term (Fin 4) := tVar 2
    let y₁ : realElemLang.Term (Fin 4) := tVar 3
    let cl₁ : ForallClause realElemLang 2 2 :=
      ⟨[⟨tSub (tAdd (tSin x₀) x₁) y₀, .ge⟩, ⟨tAdd (tSub y₀ x₀) y₁, .ge⟩]⟩
    let basePrune : AtomicConstraint realElemLang 2 2 → (Fin 2 → ℝ) →
        Interval (Fin 2 → ℝ) → Interval (Fin 2 → ℝ) :=
      fun c ↦ slicePruneXY
        (lipschitzPrune (fun z ↦ c.eval (vecProjX z) (vecProjY z)) 4)
    ∃ ceSolve : ℚ → ℚ → Interval (Fin 2 → ℝ) → Option (Fin 2 → ℝ),
      (∀ B_x, adaptiveForallPrune cl₁.lits 17 basePrune ceSolve B_x ≤ B_x) ∧
      (∀ B_x a, a ∈ B_x → cl₁.HoldsOn B_y a →
        a ∈ adaptiveForallPrune cl₁.lits 17 basePrune ceSolve B_x) ∧
      (0 < (2 * 17 : ℚ) ∧ ∀ B_x, 0 < boxNorm B_x → ∀ r : ℚ, 0 < r →
        adaptiveForallPrune cl₁.lits 17 basePrune ceSolve B_x ≠ ⊥ →
        boxNorm (adaptiveForallPrune cl₁.lits 17 basePrune ceSolve B_x) < (r : ℝ) →
        ∀ a ∈ adaptiveForallPrune cl₁.lits 17 basePrune ceSolve B_x,
          cl₁.HoldsWeakeningOn B_y (2 * 17 * r) a) := by
  classical
  set sY1 : NonemptyInterval (Fin 2 → ℝ) :=
    ⟨(fun _ ↦ 0, fun _ ↦ 1), fun _ ↦ zero_le_one⟩
  set B_y : Interval (Fin 2 → ℝ) := Interval.coe sY1
  let x₀ : realElemLang.Term (Fin 4) := tVar 0
  let x₁ : realElemLang.Term (Fin 4) := tVar 1
  let y₀ : realElemLang.Term (Fin 4) := tVar 2
  let y₁ : realElemLang.Term (Fin 4) := tVar 3
  let lit1a : AtomicConstraint realElemLang 2 2 := ⟨tSub (tAdd (tSin x₀) x₁) y₀, .ge⟩
  let lit1b : AtomicConstraint realElemLang 2 2 := ⟨tAdd (tSub y₀ x₀) y₁, .ge⟩
  let cl₁ : ForallClause realElemLang 2 2 := ⟨[lit1a, lit1b]⟩
  have hev1a : ∀ x y : Fin 2 → ℝ, lit1a.eval x y = Real.sin (x 0) + x 1 - y 0 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    change Real.sin (Fin.append x y 0) + Fin.append x y 1 - Fin.append x y 2 = _
    have h0 : Fin.append x y (0 : Fin 4) = x 0 := Fin.append_left x y 0
    have h1 : Fin.append x y (1 : Fin 4) = x 1 := Fin.append_left x y 1
    have h2 : Fin.append x y (2 : Fin 4) = y 0 := Fin.append_right x y 0
    rw [h0, h1, h2]
  have hev1b : ∀ x y : Fin 2 → ℝ, lit1b.eval x y = y 0 - x 0 + y 1 := by
    intro x y
    rw [AtomicConstraint.eval_eq_realize]
    change Fin.append x y 2 - Fin.append x y 0 + Fin.append x y 3 = _
    have h0 : Fin.append x y (0 : Fin 4) = x 0 := Fin.append_left x y 0
    have h2 : Fin.append x y (2 : Fin 4) = y 0 := Fin.append_right x y 0
    have h3 : Fin.append x y (3 : Fin 4) = y 1 := Fin.append_right x y 1
    rw [h0, h2, h3]
  have hLipXY : ∀ c ∈ cl₁.lits, ∀ z₁ z₂ : Fin (2 + 2) → ℝ,
      |c.eval (vecProjX z₁) (vecProjY z₁) - c.eval (vecProjX z₂) (vecProjY z₂)| ≤
        ((4 : ℚ) : ℝ) * ‖z₁ - z₂‖ := by
    intro c hc z₁ z₂
    have h0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (0 : Fin 4)
    have h1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (1 : Fin 4)
    have h2 : |z₁ 2 - z₂ 2| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (2 : Fin 4)
    have h3 : |z₁ 3 - z₂ 3| ≤ ‖z₁ - z₂‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) (3 : Fin 4)
    have hnorm0 : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
    have hcast4 : ((4 : ℚ) : ℝ) = 4 := by norm_num
    rw [hcast4]
    rcases List.mem_cons.mp hc with rfl | hc2
    · rw [hev1a, hev1a, vecProjX_apply, vecProjX_apply, vecProjX_apply, vecProjX_apply,
        vecProjY_apply, vecProjY_apply]
      change |(Real.sin (z₁ 0) + z₁ 1 - z₁ 2) - (Real.sin (z₂ 0) + z₂ 1 - z₂ 2)| ≤ _
      have hs : |Real.sin (z₁ 0) - Real.sin (z₂ 0)| ≤ |z₁ 0 - z₂ 0| :=
        Real.abs_sin_sub_sin_le _ _
      have hrew : (Real.sin (z₁ 0) + z₁ 1 - z₁ 2) - (Real.sin (z₂ 0) + z₂ 1 - z₂ 2) =
          ((Real.sin (z₁ 0) - Real.sin (z₂ 0)) + (z₁ 1 - z₂ 1)) + -(z₁ 2 - z₂ 2) := by ring
      rw [hrew]
      have htri1 := abs_add_le ((Real.sin (z₁ 0) - Real.sin (z₂ 0)) + (z₁ 1 - z₂ 1))
        (-(z₁ 2 - z₂ 2))
      have htri2 := abs_add_le (Real.sin (z₁ 0) - Real.sin (z₂ 0)) (z₁ 1 - z₂ 1)
      rw [abs_neg] at htri1
      linarith
    · simp only [List.mem_singleton] at hc2
      subst hc2
      rw [hev1b, hev1b, vecProjX_apply, vecProjX_apply, vecProjY_apply, vecProjY_apply,
        vecProjY_apply, vecProjY_apply]
      change |(z₁ 2 - z₁ 0 + z₁ 3) - (z₂ 2 - z₂ 0 + z₂ 3)| ≤ _
      have hrew : (z₁ 2 - z₁ 0 + z₁ 3) - (z₂ 2 - z₂ 0 + z₂ 3) =
          ((z₁ 2 - z₂ 2) + -(z₁ 0 - z₂ 0)) + (z₁ 3 - z₂ 3) := by ring
      rw [hrew]
      have htri1 := abs_add_le ((z₁ 2 - z₂ 2) + -(z₁ 0 - z₂ 0)) (z₁ 3 - z₂ 3)
      have htri2 := abs_add_le (z₁ 2 - z₂ 2) (-(z₁ 0 - z₂ 0))
      rw [abs_neg] at htri2
      linarith
  have hLipX : ∀ c ∈ cl₁.lits, ∀ x₁ x₂ : Fin 2 → ℝ, ∀ y ∈ B_y,
      |c.eval x₁ y - c.eval x₂ y| ≤ ((4 : ℚ) : ℝ) * ‖x₁ - x₂‖ := by
    intro c hc x₁ x₂ y _
    have hxy := hLipXY c hc (Fin.append x₁ y) (Fin.append x₂ y)
    simp only [vecProjX_append, vecProjY_append] at hxy
    have hnormEq : ‖Fin.append x₁ y - Fin.append x₂ y‖ ≤ ‖x₁ - x₂‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      refine Fin.addCases ?_ ?_ i
      · intro j
        change ‖Fin.append x₁ y (Fin.castAdd 2 j) - Fin.append x₂ y (Fin.castAdd 2 j)‖ ≤ _
        rw [Fin.append_left, Fin.append_left]
        exact norm_le_pi_norm (x₁ - x₂) j
      · intro j
        change ‖Fin.append x₁ y (Fin.natAdd 2 j) - Fin.append x₂ y (Fin.natAdd 2 j)‖ ≤ _
        rw [Fin.append_right, Fin.append_right, sub_self, norm_zero]
        exact norm_nonneg _
    exact le_trans hxy (mul_le_mul_of_nonneg_left hnormEq (by norm_num))
  let basePrune : AtomicConstraint realElemLang 2 2 → (Fin 2 → ℝ) →
      Interval (Fin 2 → ℝ) → Interval (Fin 2 → ℝ) :=
    fun c ↦ slicePruneXY
      (lipschitzPrune (fun z ↦ c.eval (vecProjX z) (vecProjY z)) 4)
  have hbaseUnif : ∀ c ∈ cl₁.lits, IsUniformBasePruningOp c.eval B_y (basePrune c) := by
    intro c hc
    exact isUniformBasePruningOp_of_xy
      (lipschitzPrune_isWellDefined _ (by norm_num) (hLipXY c hc)) B_y
  have hbaseFaith : ∀ c ∈ cl₁.lits, ∀ b ∈ B_y, ∀ B, ∀ r : ℚ, 0 < r →
      basePrune c b B ≠ ⊥ → boxNorm (basePrune c b B) < (r : ℝ) →
      ∀ a ∈ basePrune c b B, c.eval a b ≥ -((4 * r : ℚ) : ℝ) := by
    intro c hc b _ B r _ hne hnorm a ha
    exact slicePruneXY_lipschitzPrune_faithful_with c.eval (by norm_num : (0 : ℚ) < 4)
      (hLipXY c hc) b B hne hnorm ha
  have hceExists : ∀ (ε δ' : ℚ), 0 < δ' → δ' < ε →
      ∃ s : Interval (Fin 2 → ℝ) → Option (Fin 2 → ℝ),
        IsDeltaCompleteCESolver cl₁ B_y ε δ' s := by
    intro ε δ' hδ' _
    let negPrune : AtomicConstraint realElemLang 2 2 →
        Interval (Fin (2 + 2) → ℝ) → Interval (Fin (2 + 2) → ℝ) :=
      fun c ↦ lipschitzPrune (fun z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ)) 4
    have hnegWd : ∀ c ∈ cl₁.lits,
        IsWellDefinedPruningOp
          (fun z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ 0)
          (fun r z ↦ -c.eval (vecProjX z) (vecProjY z) - (ε : ℝ) ≥ -r)
          (negPrune c) := by
      intro c hc
      refine lipschitzPrune_isWellDefined _ (by norm_num) fun z₁ z₂ ↦ ?_
      have hEq : (-c.eval (vecProjX z₁) (vecProjY z₁) - (ε : ℝ)) -
          (-c.eval (vecProjX z₂) (vecProjY z₂) - (ε : ℝ)) =
          -(c.eval (vecProjX z₁) (vecProjY z₁) - c.eval (vecProjX z₂) (vecProjY z₂)) := by ring
      rw [hEq, abs_neg]
      exact hLipXY c hc z₁ z₂
    obtain ⟨η_ce, hη_ce, hsolver⟩ :=
      isDeltaCompleteCESolver_of_groundPrune cl₁ B_y ε δ' hδ' negPrune hnegWd
    exact ⟨_, hsolver⟩
  let ceSolve : ℚ → ℚ → Interval (Fin 2 → ℝ) → Option (Fin 2 → ℝ) :=
    fun ε δ' ↦ if h : 0 < δ' ∧ δ' < ε then (hceExists ε δ' h.1 h.2).choose else fun _ ↦ none
  have hce : ∀ ε δ' : ℚ, 0 < δ' → δ' < ε →
      IsDeltaCompleteCESolver cl₁ B_y ε δ' (ceSolve ε δ') := by
    intro ε δ' hδ' hlt
    have hcond : 0 < δ' ∧ δ' < ε := ⟨hδ', hlt⟩
    simp only [ceSolve, dite_eq_left hcond]
    exact (hceExists ε δ' hδ' hlt).choose_spec
  refine ⟨ceSolve, adaptiveForallPrune_scaleFree cl₁ B_y
    (Lip := 4) (C := 4) (c₀ := 17) (by norm_num) (by norm_num) (by norm_num)
    hLipX basePrune (fun c hc ↦ (hbaseUnif c hc).reductive)
    (fun c hc ↦ (hbaseUnif c hc).sound) hbaseFaith ceSolve hce⟩

end Papers.arxiv_1807_08137
