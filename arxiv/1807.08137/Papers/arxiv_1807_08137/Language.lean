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
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Constructions

/-!
# The `L_{ℝ_F}` Language, `CNF^∀` Formulas, and `δ`-Completeness

This module formalizes Section 2.1 ("Delta-Decisions and `CNF^∀`-Formulas") of
Soonho Kong, Armando Solar-Lezama, and Sicun Gao,
*"Delta-Decision Procedures for Exists-Forall Problems over the Reals"* (`arXiv:1807.08137`).

## Main definitions

* `Papers.arxiv_1807_08137.ContinuousRealStructure`: standing continuity of all function-symbol
  interpretations in a real `FirstOrder.Language.Structure ℝ` (satisfied by Type-2 computable
  real functions).
* `Papers.arxiv_1807_08137.LRFFormula` and `LRFFormula.Realize`: the positive first-order
  language `L_{ℝ_F}` (`main.tex:191-197`, Definition `def:lrf_language`).
* `Papers.arxiv_1807_08137.AtomicConstraint`, `ForallClause`, and `CNFForall`: `CNF^∀` formulas
  (`main.tex:204-212`, Definition `def:cnf_forall_formula`) together with their `δ`-weakening
  and `δ`-strengthening (`main.tex:214-227`, Definition `def:delta_weakening`).
* `Papers.arxiv_1807_08137.DecisionResult`, `IsDeltaCompleteFor`, and
  `IsDeltaCompleteCNFForall`: `δ`-completeness (`main.tex:245-252`,
  Definition `def:delta-completeness`).

## Main results

* `Papers.arxiv_1807_08137.continuous_term_realize`: every `L_{ℝ_F}` term evaluates to a
  continuous real function.
* `Papers.arxiv_1807_08137.cnfForall_imp_weakening` and `not_weakening_imp_cnfForall`:
  Proposition (`main.tex:229-231`) showing `φ → φ^{-δ}` unconditionally, and not vice versa.
* `Papers.arxiv_1807_08137.example_eq_zero_iff_cnfForall` and
  `example_delta_weakening_iff_abs_le`: Example (`main.tex:233-243`,
  `example:delta-weakening`).
* `Papers.arxiv_1807_08137.isGlobalMinimizer_iff_existsForall`: the global optimization
  `∃∀` encoding (`main.tex:666-670`).
-/

public section

namespace Papers.arxiv_1807_08137

universe u v

open FirstOrder

/-! ### Continuous real function structures (`L_{ℝ_F}` function family `F`) -/

/-- A first-order structure on `ℝ` is continuous if every function symbol `f ∈ F` is interpreted
as a continuous map `(Fin k → ℝ) → ℝ`. Every Type-2 computable real function is continuous. -/
class ContinuousRealStructure (L : FirstOrder.Language.{u, v}) [L.Structure ℝ] : Prop where
  /-- Every `k`-ary function symbol in `L` interprets to a continuous function on `ℝ^k`. -/
  continuous_funMap :
    ∀ {k : ℕ} (f : L.Functions k),
      Continuous (FirstOrder.Language.Structure.funMap (M := ℝ) f)

/-- Every term in a continuous real structure evaluates to a continuous function on `ℝ^n`. -/
@[fun_prop]
theorem continuous_term_realize {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    [ContinuousRealStructure L] {n : ℕ} (t : L.Term (Fin n)) :
    Continuous (fun x : Fin n → ℝ ↦ t.realize x) := by
  induction t with
  | var i => exact continuous_apply i
  | func f ts ih =>
    simpa only [FirstOrder.Language.Term.realize, Function.comp_def] using
      (ContinuousRealStructure.continuous_funMap f).comp (continuous_pi ih)

/-! ### Definition 1 (`def:lrf_language`, `main.tex:191-197`): The `L_{ℝ_F}` Language -/

/-- Positive first-order formulas of `L_{ℝ_F}` with `n` free real variables (Definition 1,
`def:lrf_language`, `main.tex:191-197`). Terms are canonical `FirstOrder.Language.Term`. -/
inductive LRFFormula (L : FirstOrder.Language.{u, v}) : ℕ → Type u where
  /-- Strict atomic inequality `t(x) > 0`. -/
  | gtZero {n : ℕ} (t : L.Term (Fin n)) : LRFFormula L n
  /-- Nonstrict atomic inequality `t(x) ≥ 0`. -/
  | geZero {n : ℕ} (t : L.Term (Fin n)) : LRFFormula L n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : LRFFormula L n) : LRFFormula L n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : LRFFormula L n) : LRFFormula L n
  /-- Existential quantification `∃ x_n, φ`. -/
  | ex {n : ℕ} (φ : LRFFormula L (n + 1)) : LRFFormula L n
  /-- Universal quantification `∀ x_n, φ`. -/
  | all {n : ℕ} (φ : LRFFormula L (n + 1)) : LRFFormula L n

/-- Standard real semantics of an `L_{ℝ_F}` formula under an assignment `v : Fin n → ℝ`. -/
def LRFFormula.Realize {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] :
    ∀ {n : ℕ}, LRFFormula L n → (Fin n → ℝ) → Prop
  | _, .gtZero t, v => t.realize v > 0
  | _, .geZero t, v => t.realize v ≥ 0
  | _, .and φ ψ, v => φ.Realize v ∧ ψ.Realize v
  | _, .or φ ψ, v => φ.Realize v ∨ ψ.Realize v
  | _, .ex φ, v => ∃ r : ℝ, φ.Realize (Fin.snoc v r)
  | _, .all φ, v => ∀ r : ℝ, φ.Realize (Fin.snoc v r)

theorem LRFFormula.realize_gtZero {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (t : L.Term (Fin n)) (v : Fin n → ℝ) :
    (LRFFormula.gtZero t).Realize v ↔ t.realize v > 0 :=
  Iff.rfl

theorem LRFFormula.realize_geZero {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (t : L.Term (Fin n)) (v : Fin n → ℝ) :
    (LRFFormula.geZero t).Realize v ↔ t.realize v ≥ 0 :=
  Iff.rfl

theorem LRFFormula.realize_and {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (φ ψ : LRFFormula L n) (v : Fin n → ℝ) :
    (LRFFormula.and φ ψ).Realize v ↔ φ.Realize v ∧ ψ.Realize v :=
  Iff.rfl

theorem LRFFormula.realize_or {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (φ ψ : LRFFormula L n) (v : Fin n → ℝ) :
    (LRFFormula.or φ ψ).Realize v ↔ φ.Realize v ∨ ψ.Realize v :=
  Iff.rfl

theorem LRFFormula.realize_ex {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (φ : LRFFormula L (n + 1)) (v : Fin n → ℝ) :
    (LRFFormula.ex φ).Realize v ↔ ∃ r : ℝ, φ.Realize (Fin.snoc v r) :=
  Iff.rfl

theorem LRFFormula.realize_all {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (φ : LRFFormula L (n + 1)) (v : Fin n → ℝ) :
    (LRFFormula.all φ).Realize v ↔ ∀ r : ℝ, φ.Realize (Fin.snoc v r) :=
  Iff.rfl

/-! ### Remark (`main.tex:198-200`): Arithmetic encoding of negation and equality -/

/-- Negation of a strict real inequality `t > 0` is equivalent to `-t ≥ 0`
(Remark, `main.tex:198-200`). -/
theorem not_gt_zero_iff_neg_ge_zero (r : ℝ) : ¬ (r > 0) ↔ -r ≥ 0 := by
  constructor <;> intro h <;> linarith

/-- Negation of a nonstrict real inequality `t ≥ 0` is equivalent to `-t > 0`. -/
theorem not_ge_zero_iff_neg_gt_zero (r : ℝ) : ¬ (r ≥ 0) ↔ -r > 0 := by
  constructor <;> intro h <;> linarith

/-- Equality `t = 0` is equivalent to `t ≥ 0 ∧ -t ≥ 0` (Remark, `main.tex:198-200`). -/
theorem eq_zero_iff_ge_zero_and_neg_ge_zero (r : ℝ) : r = 0 ↔ r ≥ 0 ∧ -r ≥ 0 := by
  constructor
  · intro h; subst h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; linarith

/-- Syntactic version of the Remark (`main.tex:198-200`): if `negSym` interprets as unary
negation, then `¬ (t > 0)` is equivalent to `(-t) ≥ 0` in `L_{ℝ_F}`. -/
theorem realize_neg_geZero_iff_not_gtZero {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (negSym : L.Functions 1)
    (hneg : ∀ a : Fin 1 → ℝ, FirstOrder.Language.Structure.funMap (M := ℝ) negSym a = -(a 0))
    (t : L.Term (Fin n)) (v : Fin n → ℝ) :
    (LRFFormula.geZero (FirstOrder.Language.Term.func negSym ![t])).Realize v ↔
      ¬ (LRFFormula.gtZero t).Realize v := by
  simp only [LRFFormula.realize_geZero, LRFFormula.realize_gtZero,
    FirstOrder.Language.Term.realize, hneg, Matrix.cons_val_zero]
  exact (not_gt_zero_iff_neg_ge_zero (t.realize v)).symm

/-- Syntactic equality encoding (Remark, `main.tex:198-200`): `t = 0` is equivalent to
`(t ≥ 0) ∧ (-t ≥ 0)` in `L_{ℝ_F}`. -/
theorem realize_eqZero_iff_and_geZero {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {n : ℕ} (negSym : L.Functions 1)
    (hneg : ∀ a : Fin 1 → ℝ, FirstOrder.Language.Structure.funMap (M := ℝ) negSym a = -(a 0))
    (t : L.Term (Fin n)) (v : Fin n → ℝ) :
    t.realize v = 0 ↔
      (LRFFormula.and (.geZero t)
        (.geZero (FirstOrder.Language.Term.func negSym ![t]))).Realize v := by
  simp only [LRFFormula.realize_and, LRFFormula.realize_geZero,
    FirstOrder.Language.Term.realize, hneg, Matrix.cons_val_zero]
  exact eq_zero_iff_ge_zero_and_neg_ge_zero (t.realize v)

/-! ### Definitions 2 & 3 (`main.tex:204-227`): `CNF^∀`, `δ`-Weakening, and `δ`-Strengthening -/

/-- Comparison operator `∘ ∈ {>, ≥}` appearing in atomic constraints of `L_{ℝ_F}`. -/
inductive CompOp where
  /-- Strict inequality `> 0`. -/
  | gt
  /-- Nonstrict inequality `≥ 0`. -/
  | ge
  deriving DecidableEq, Repr

/-- An atomic constraint `f(x, y) ∘ 0` with `∘ ∈ {>, ≥}` over `nx` existential variables `x`
and `ny` universally quantified variables `y`. -/
@[ext]
structure AtomicConstraint (L : FirstOrder.Language.{u, v}) (nx ny : ℕ) where
  /-- The `L_{ℝ_F}` term `f(x, y)` on `nx + ny` variables. -/
  term : L.Term (Fin (nx + ny))
  /-- The comparison operator `>` or `≥`. -/
  op : CompOp

namespace AtomicConstraint

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}

/-- Real evaluation `f(x, y)` of an atomic constraint at `(x, y)`. -/
def eval (c : AtomicConstraint L nx ny) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : ℝ :=
  c.term.realize (Fin.append x y)

theorem eval_eq_realize (c : AtomicConstraint L nx ny) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    c.eval x y = c.term.realize (Fin.append x y) := by
  rfl

/-- Continuity of `c.eval` as a joint function of `(x, y)` under `ContinuousRealStructure`. -/
@[fun_prop]
theorem continuous_eval [ContinuousRealStructure L] (c : AtomicConstraint L nx ny) :
    Continuous (fun p : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ c.eval p.1 p.2) := by
  have happend : Continuous (fun p : (Fin nx → ℝ) × (Fin ny → ℝ) ↦ Fin.append p.1 p.2) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa only [Fin.append_left, Function.comp_def] using
        (continuous_apply j).comp continuous_fst
    · intro j
      simpa only [Fin.append_right, Function.comp_def] using
        (continuous_apply j).comp continuous_snd
  exact (continuous_term_realize c.term).comp happend

/-- Truth of the atomic constraint `f(x, y) ∘ 0`. -/
def Holds (c : AtomicConstraint L nx ny) (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  match c.op with
  | .gt => c.eval x y > 0
  | .ge => c.eval x y ≥ 0

/-- Truth of the `δ`-weakened atomic constraint `f(x, y) ≥ -δ` (Definition 3,
`def:delta_weakening`, `main.tex:214-227`). -/
def HoldsWeakening (c : AtomicConstraint L nx ny) (δ : ℚ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  c.eval x y ≥ -(δ : ℝ)

/-- Truth of the `δ`-strengthened atomic constraint `f(x, y) ≥ +δ` (Definition 3,
`def:delta_weakening`, `main.tex:214-227`). -/
def HoldsStrengthening (c : AtomicConstraint L nx ny) (δ : ℚ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) : Prop :=
  c.eval x y ≥ (δ : ℝ)

theorem holds_gt_iff (t : L.Term (Fin (nx + ny))) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    (AtomicConstraint.mk t .gt).Holds x y ↔ t.realize (Fin.append x y) > 0 :=
  Iff.rfl

theorem holds_ge_iff (t : L.Term (Fin (nx + ny))) (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    (AtomicConstraint.mk t .ge).Holds x y ↔ t.realize (Fin.append x y) ≥ 0 :=
  Iff.rfl

theorem holdsWeakening_iff (c : AtomicConstraint L nx ny) (δ : ℚ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    c.HoldsWeakening δ x y ↔ c.eval x y ≥ -(δ : ℝ) :=
  Iff.rfl

theorem holdsStrengthening_iff (c : AtomicConstraint L nx ny) (δ : ℚ)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    c.HoldsStrengthening δ x y ↔ c.eval x y ≥ (δ : ℝ) :=
  Iff.rfl

/-- Both strict (`> 0`) and nonstrict (`≥ 0`) satisfaction imply `c.eval x y ≥ 0`. -/
theorem holds_imp_eval_nonneg {c : AtomicConstraint L nx ny} {x : Fin nx → ℝ} {y : Fin ny → ℝ}
    (h : c.Holds x y) : c.eval x y ≥ 0 := by
  cases hop : c.op with
  | gt =>
    simp only [Holds, hop] at h
    exact le_of_lt h
  | ge =>
    simp only [Holds, hop] at h
    exact h

/-- If `δ > 0`, an atomic constraint implies its `δ`-weakening. -/
theorem holds_imp_weakening {c : AtomicConstraint L nx ny} {δ : ℚ} (hδ : 0 < δ)
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} (h : c.Holds x y) :
    c.HoldsWeakening δ x y := by
  have hge : c.eval x y ≥ 0 := c.holds_imp_eval_nonneg h
  have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  change c.eval x y ≥ -(δ : ℝ)
  linarith

/-- If `δ > 0`, the `δ`-strengthening implies the original atomic constraint. -/
theorem strengthening_imp_holds {c : AtomicConstraint L nx ny} {δ : ℚ} (hδ : 0 < δ)
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} (h : c.HoldsStrengthening δ x y) :
    c.Holds x y := by
  have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  change c.eval x y ≥ (δ : ℝ) at h
  cases hop : c.op with
  | gt =>
    simp only [Holds, hop]
    linarith
  | ge =>
    simp only [Holds, hop]
    linarith

/-- Monotonicity of `δ`-weakening in the relaxation parameter `δ`. -/
theorem holdsWeakening_mono {c : AtomicConstraint L nx ny} {δ₁ δ₂ : ℚ} (hle : δ₁ ≤ δ₂)
    {x : Fin nx → ℝ} {y : Fin ny → ℝ} (h : c.HoldsWeakening δ₁ x y) :
    c.HoldsWeakening δ₂ x y := by
  have hleR : (δ₁ : ℝ) ≤ (δ₂ : ℝ) := Rat.cast_le.mpr hle
  change c.eval x y ≥ -(δ₁ : ℝ) at h
  change c.eval x y ≥ -(δ₂ : ℝ)
  linarith

/-- Syntactic translation of an atomic constraint to an `LRFFormula` on `nx + ny` variables. -/
def toLRFFormula (c : AtomicConstraint L nx ny) : LRFFormula L (nx + ny) :=
  match c.op with
  | .gt => .gtZero c.term
  | .ge => .geZero c.term

theorem realize_toLRFFormula (c : AtomicConstraint L nx ny)
    (x : Fin nx → ℝ) (y : Fin ny → ℝ) :
    c.toLRFFormula.Realize (Fin.append x y) ↔ c.Holds x y := by
  cases hop : c.op <;>
    simp [toLRFFormula, Holds, eval, hop, LRFFormula.realize_gtZero, LRFFormula.realize_geZero]

end AtomicConstraint

/-- A `∀`-clause `∀ y, ⋁_j c_j(x, y)` (Definition 2, `def:cnf_forall_formula`,
`main.tex:204-212`). -/
@[ext]
structure ForallClause (L : FirstOrder.Language.{u, v}) (nx ny : ℕ) where
  /-- Disjunct atomic constraints in the `∀`-clause. -/
  lits : List (AtomicConstraint L nx ny)

namespace ForallClause

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}

/-- Unbounded truth `∀ y ∈ ℝ^{ny}, ⋁_{c ∈ lits} c(x, y)`. -/
def Holds (cl : ForallClause L nx ny) (x : Fin nx → ℝ) : Prop :=
  ∀ y : Fin ny → ℝ, ∃ c ∈ cl.lits, c.Holds x y

/-- Bounded-domain truth `∀ y ∈ B_y, ⋁_{c ∈ lits} c(x, y)`. -/
def HoldsOn (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ)) (x : Fin nx → ℝ) : Prop :=
  ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.Holds x y

/-- Unbounded `δ`-weakening `∀ y, ⋁_{c ∈ lits} c(x, y) ≥ -δ`. -/
def HoldsWeakening (cl : ForallClause L nx ny) (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ y : Fin ny → ℝ, ∃ c ∈ cl.lits, c.HoldsWeakening δ x y

/-- Bounded `δ`-weakening `∀ y ∈ B_y, ⋁_{c ∈ lits} c(x, y) ≥ -δ`. -/
def HoldsWeakeningOn (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.HoldsWeakening δ x y

/-- Unbounded `δ`-strengthening `∀ y, ⋁_{c ∈ lits} c(x, y) ≥ +δ`. -/
def HoldsStrengthening (cl : ForallClause L nx ny) (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ y : Fin ny → ℝ, ∃ c ∈ cl.lits, c.HoldsStrengthening δ x y

/-- Bounded `δ`-strengthening `∀ y ∈ B_y, ⋁_{c ∈ lits} c(x, y) ≥ +δ`. -/
def HoldsStrengtheningOn (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.HoldsStrengthening δ x y

theorem holdsOn_iff (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ)) (x : Fin nx → ℝ) :
    cl.HoldsOn B_y x ↔ ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.Holds x y :=
  Iff.rfl

theorem holdsWeakeningOn_iff (cl : ForallClause L nx ny) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (x : Fin nx → ℝ) :
    cl.HoldsWeakeningOn B_y δ x ↔ ∀ y ∈ B_y, ∃ c ∈ cl.lits, c.HoldsWeakening δ x y :=
  Iff.rfl

theorem holds_imp_weakening {cl : ForallClause L nx ny} {δ : ℚ} (hδ : 0 < δ)
    {x : Fin nx → ℝ} (h : cl.Holds x) : cl.HoldsWeakening δ x := by
  intro y
  obtain ⟨c, hc, hholds⟩ := h y
  exact ⟨c, hc, c.holds_imp_weakening hδ hholds⟩

theorem holdsOn_imp_weakeningOn {cl : ForallClause L nx ny} {B_y : Interval (Fin ny → ℝ)}
    {δ : ℚ} (hδ : 0 < δ) {x : Fin nx → ℝ} (h : cl.HoldsOn B_y x) :
    cl.HoldsWeakeningOn B_y δ x := by
  intro y hy
  obtain ⟨c, hc, hholds⟩ := h y hy
  exact ⟨c, hc, c.holds_imp_weakening hδ hholds⟩

theorem strengthening_imp_holds {cl : ForallClause L nx ny} {δ : ℚ} (hδ : 0 < δ)
    {x : Fin nx → ℝ} (h : cl.HoldsStrengthening δ x) : cl.Holds x := by
  intro y
  obtain ⟨c, hc, hstr⟩ := h y
  exact ⟨c, hc, c.strengthening_imp_holds hδ hstr⟩

theorem strengtheningOn_imp_holdsOn {cl : ForallClause L nx ny} {B_y : Interval (Fin ny → ℝ)}
    {δ : ℚ} (hδ : 0 < δ) {x : Fin nx → ℝ} (h : cl.HoldsStrengtheningOn B_y δ x) :
    cl.HoldsOn B_y x := by
  intro y hy
  obtain ⟨c, hc, hstr⟩ := h y hy
  exact ⟨c, hc, c.strengthening_imp_holds hδ hstr⟩

theorem holdsWeakeningOn_mono {cl : ForallClause L nx ny} {B_y : Interval (Fin ny → ℝ)}
    {δ₁ δ₂ : ℚ} (hle : δ₁ ≤ δ₂) {x : Fin nx → ℝ} (h : cl.HoldsWeakeningOn B_y δ₁ x) :
    cl.HoldsWeakeningOn B_y δ₂ x := by
  intro y hy
  obtain ⟨c, hc, hw⟩ := h y hy
  exact ⟨c, hc, c.holdsWeakening_mono hle hw⟩

end ForallClause

/-- A `CNF^∀` formula `⋀_i ∀ y, ⋁_j c_{ij}(x, y)` (Definition 2, `def:cnf_forall_formula`,
`main.tex:204-212`). -/
@[ext]
structure CNFForall (L : FirstOrder.Language.{u, v}) (nx ny : ℕ) where
  /-- Conjunct `∀`-clauses of the `CNF^∀` formula. -/
  clauses : List (ForallClause L nx ny)

namespace CNFForall

variable {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}

/-- A `CNF^∀` formula is a ground SMT formula when it has no universally quantified variables
(Definition 2, `main.tex:211`). -/
def IsGroundSMT (_φ : CNFForall L nx ny) : Prop :=
  ny = 0

/-- Unbounded truth `⋀_{cl ∈ clauses} cl.Holds x`. -/
def Holds (φ : CNFForall L nx ny) (x : Fin nx → ℝ) : Prop :=
  ∀ cl ∈ φ.clauses, cl.Holds x

/-- Bounded-domain truth `⋀_{cl ∈ clauses} cl.HoldsOn B_y x`. -/
def HoldsOn (φ : CNFForall L nx ny) (B_y : Interval (Fin ny → ℝ)) (x : Fin nx → ℝ) : Prop :=
  ∀ cl ∈ φ.clauses, cl.HoldsOn B_y x

/-- Unbounded `δ`-weakening `φ^{-δ}(x)` (Definition 3, `def:delta_weakening`, `main.tex:221`). -/
def HoldsWeakening (φ : CNFForall L nx ny) (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ cl ∈ φ.clauses, cl.HoldsWeakening δ x

/-- Bounded `δ`-weakening `φ^{-δ}(x)` over `y ∈ B_y`. -/
def HoldsWeakeningOn (φ : CNFForall L nx ny) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ cl ∈ φ.clauses, cl.HoldsWeakeningOn B_y δ x

/-- Unbounded `δ`-strengthening `φ^{+δ}(x)` (Definition 3, `def:delta_weakening`,
`main.tex:225`). -/
def HoldsStrengthening (φ : CNFForall L nx ny) (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ cl ∈ φ.clauses, cl.HoldsStrengthening δ x

/-- Bounded `δ`-strengthening `φ^{+δ}(x)` over `y ∈ B_y`. -/
def HoldsStrengtheningOn (φ : CNFForall L nx ny) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (x : Fin nx → ℝ) : Prop :=
  ∀ cl ∈ φ.clauses, cl.HoldsStrengtheningOn B_y δ x

/-- Unbounded satisfiability `∃ x, φ(x)`. -/
def IsSat (φ : CNFForall L nx ny) : Prop :=
  ∃ x : Fin nx → ℝ, φ.Holds x

/-- Bounded satisfiability `∃ x ∈ B_x, φ(x)` over `y ∈ B_y`. -/
def IsSatOn (φ : CNFForall L nx ny) (B_x : Interval (Fin nx → ℝ))
    (B_y : Interval (Fin ny → ℝ)) : Prop :=
  ∃ x ∈ B_x, φ.HoldsOn B_y x

/-- Unbounded `δ`-satisfiability `∃ x, φ^{-δ}(x)`. -/
def IsDeltaSat (φ : CNFForall L nx ny) (δ : ℚ) : Prop :=
  ∃ x : Fin nx → ℝ, φ.HoldsWeakening δ x

/-- Bounded `δ`-satisfiability `∃ x ∈ B_x, φ^{-δ}(x)` over `y ∈ B_y`. -/
def IsDeltaSatOn (φ : CNFForall L nx ny) (B_x : Interval (Fin nx → ℝ))
    (B_y : Interval (Fin ny → ℝ)) (δ : ℚ) : Prop :=
  ∃ x ∈ B_x, φ.HoldsWeakeningOn B_y δ x

theorem holdsOn_iff (φ : CNFForall L nx ny) (B_y : Interval (Fin ny → ℝ)) (x : Fin nx → ℝ) :
    φ.HoldsOn B_y x ↔ ∀ cl ∈ φ.clauses, cl.HoldsOn B_y x :=
  Iff.rfl

theorem holdsWeakeningOn_iff (φ : CNFForall L nx ny) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (x : Fin nx → ℝ) :
    φ.HoldsWeakeningOn B_y δ x ↔ ∀ cl ∈ φ.clauses, cl.HoldsWeakeningOn B_y δ x :=
  Iff.rfl

theorem isDeltaSatOn_iff (φ : CNFForall L nx ny) (B_x : Interval (Fin nx → ℝ))
    (B_y : Interval (Fin ny → ℝ)) (δ : ℚ) :
    φ.IsDeltaSatOn B_x B_y δ ↔ ∃ x ∈ B_x, φ.HoldsWeakeningOn B_y δ x :=
  Iff.rfl

/-- Universal quantification commutes with conjunction, justifying the `CNF^∀` normal form
(`main.tex:203`). -/
theorem forall_conj_iff_cnfForall (φ : CNFForall L nx ny) (x : Fin nx → ℝ) :
    (∀ y : Fin ny → ℝ, ∀ cl ∈ φ.clauses, ∃ c ∈ cl.lits, c.Holds x y) ↔ φ.Holds x := by
  constructor
  · intro h cl hcl y
    exact h y cl hcl
  · intro h y cl hcl
    exact h cl hcl y

/-- Bounded version of `forall_conj_iff_cnfForall`. -/
theorem forall_conj_on_iff_cnfForall (φ : CNFForall L nx ny)
    (B_y : Interval (Fin ny → ℝ)) (x : Fin nx → ℝ) :
    (∀ y ∈ B_y, ∀ cl ∈ φ.clauses, ∃ c ∈ cl.lits, c.Holds x y) ↔ φ.HoldsOn B_y x := by
  constructor
  · intro h cl hcl y hy
    exact h y hy cl hcl
  · intro h y hy cl hcl
    exact h cl hcl y hy

end CNFForall

/-! ### Syntactic embedding of nonempty `CNF^∀` formulas into `LRFFormula` -/

/-- Wrap an `LRFFormula` in `m` universal quantifiers. -/
def LRFFormula.wrapAll {L : FirstOrder.Language.{u, v}} :
    ∀ {n : ℕ} (m : ℕ), LRFFormula L (n + m) → LRFFormula L n
  | _, 0, φ => φ
  | n, m + 1, φ =>
    LRFFormula.wrapAll m (LRFFormula.all (n := n + m) φ)

theorem LRFFormula.realize_wrapAll {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] :
    ∀ {n m : ℕ} (φ : LRFFormula L (n + m)) (x : Fin n → ℝ),
      (LRFFormula.wrapAll m φ).Realize x ↔
        ∀ y : Fin m → ℝ, φ.Realize (Fin.append x y)
  | n, 0, φ, x => by
    have hfun : ∀ y : Fin 0 → ℝ, Fin.append x y = x := by
      intro y; ext i; exact Fin.append_left x y i
    simp [wrapAll, hfun]
  | n, m + 1, φ, x => by
    rw [wrapAll, realize_wrapAll]
    simp only [realize_all]
    constructor
    · intro h y
      have hsnoc : Fin.snoc (Fin.append x (Fin.init y)) (y (Fin.last m)) = Fin.append x y := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          have hlast : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := by
            ext; simp [Fin.val_last]
          rw [hlast, Fin.append_right]
        · intro j
          rw [Fin.snoc_castSucc]
          refine Fin.addCases ?_ ?_ j
          · intro k
            rw [Fin.append_left]
            have hcast : Fin.castSucc (Fin.castAdd m k) = Fin.castAdd (m + 1) k := by
              ext; simp
            rw [hcast, Fin.append_left]
          · intro k
            rw [Fin.append_right]
            have hcast : Fin.castSucc (Fin.natAdd n k) = Fin.natAdd n (Fin.castSucc k) := by
              ext; simp
            rw [hcast, Fin.append_right]
            rfl
      rw [← hsnoc]
      exact h (Fin.init y) (y (Fin.last m))
    · intro h y r
      have hsnoc : Fin.snoc (Fin.append x y) r = Fin.append x (Fin.snoc y r) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last]
          have hlast : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := by
            ext; simp [Fin.val_last]
          rw [hlast, Fin.append_right, Fin.snoc_last]
        · intro j
          rw [Fin.snoc_castSucc]
          refine Fin.addCases ?_ ?_ j
          · intro k
            rw [Fin.append_left]
            have hcast : Fin.castSucc (Fin.castAdd m k) = Fin.castAdd (m + 1) k := by
              ext; simp
            rw [hcast, Fin.append_left]
          · intro k
            rw [Fin.append_right]
            have hcast : Fin.castSucc (Fin.natAdd n k) = Fin.natAdd n (Fin.castSucc k) := by
              ext; simp
            rw [hcast, Fin.append_right, Fin.snoc_castSucc]
      rw [hsnoc]
      exact h (Fin.snoc y r)

/-- Disjunction of a nonempty list of `LRFFormula`s. -/
def LRFFormula.disj {L : FirstOrder.Language.{u, v}} {n : ℕ} :
    (l : List (LRFFormula L n)) → l ≠ [] → LRFFormula L n
  | [φ], _ => φ
  | φ :: ψ :: rest, _ => .or φ (LRFFormula.disj (ψ :: rest) (List.cons_ne_nil _ _))

theorem LRFFormula.realize_disj {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {n : ℕ} :
    ∀ (l : List (LRFFormula L n)) (hl : l ≠ []) (v : Fin n → ℝ),
      (LRFFormula.disj l hl).Realize v ↔ ∃ φ ∈ l, φ.Realize v
  | [φ], _, v => by simp [disj]
  | φ :: ψ :: rest, _, v => by
    simp only [disj, realize_or, realize_disj (ψ :: rest) (List.cons_ne_nil _ _) v]
    constructor
    · rintro (h | ⟨χ, hχ, hr⟩)
      · exact ⟨φ, List.mem_cons_self, h⟩
      · exact ⟨χ, List.mem_cons_of_mem _ hχ, hr⟩
    · rintro ⟨χ, hχ, hr⟩
      rcases List.mem_cons.mp hχ with rfl | htail
      · exact Or.inl hr
      · exact Or.inr ⟨χ, htail, hr⟩

/-- Conjunction of a nonempty list of `LRFFormula`s. -/
def LRFFormula.conj {L : FirstOrder.Language.{u, v}} {n : ℕ} :
    (l : List (LRFFormula L n)) → l ≠ [] → LRFFormula L n
  | [φ], _ => φ
  | φ :: ψ :: rest, _ => .and φ (LRFFormula.conj (ψ :: rest) (List.cons_ne_nil _ _))

theorem LRFFormula.realize_conj {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {n : ℕ} :
    ∀ (l : List (LRFFormula L n)) (hl : l ≠ []) (v : Fin n → ℝ),
      (LRFFormula.conj l hl).Realize v ↔ ∀ φ ∈ l, φ.Realize v
  | [φ], _, v => by simp [conj]
  | φ :: ψ :: rest, _, v => by
    simp only [conj, realize_and, realize_conj (ψ :: rest) (List.cons_ne_nil _ _) v]
    constructor
    · rintro ⟨h1, h2⟩ χ hχ
      rcases List.mem_cons.mp hχ with rfl | htail
      · exact h1
      · exact h2 χ htail
    · intro h
      exact ⟨h φ List.mem_cons_self, fun χ hχ ↦ h χ (List.mem_cons_of_mem _ hχ)⟩

/-- Syntactic embedding of a nonempty `ForallClause` into `LRFFormula`. -/
def ForallClause.toLRFFormula {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (cl : ForallClause L nx ny) (hne : cl.lits ≠ []) : LRFFormula L nx :=
  LRFFormula.wrapAll ny
    (LRFFormula.disj (cl.lits.map AtomicConstraint.toLRFFormula)
      (by simp [hne]))

/-- Exact semantic agreement between `ForallClause.toLRFFormula` and `ForallClause.Holds`. -/
theorem ForallClause.realize_toLRFFormula {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (cl : ForallClause L nx ny) (hne : cl.lits ≠ []) (x : Fin nx → ℝ) :
    (cl.toLRFFormula hne).Realize x ↔ cl.Holds x := by
  simp only [toLRFFormula, LRFFormula.realize_wrapAll, LRFFormula.realize_disj,
    List.mem_map, ForallClause.Holds]
  constructor
  · intro h y
    obtain ⟨_, ⟨c, hc, rfl⟩, hr⟩ := h y
    exact ⟨c, hc, (c.realize_toLRFFormula x y).mp hr⟩
  · intro h y
    obtain ⟨c, hc, hholds⟩ := h y
    exact ⟨c.toLRFFormula, ⟨c, hc, rfl⟩, (c.realize_toLRFFormula x y).mpr hholds⟩

/-- Syntactic embedding of a `CNFForall` formula with nonempty clauses and literals
(matching Definition 2's `i = 0..m`, `j = 0..k_i`) into `LRFFormula`. -/
def CNFForall.toLRFFormula {L : FirstOrder.Language.{u, v}} {nx ny : ℕ}
    (φ : CNFForall L nx ny) (hclauses : φ.clauses ≠ [])
    (hlits : ∀ cl ∈ φ.clauses, cl.lits ≠ []) : LRFFormula L nx :=
  LRFFormula.conj
    (φ.clauses.attach.map fun ⟨cl, hcl⟩ ↦ cl.toLRFFormula (hlits cl hcl))
    (by simp [hclauses])

/-- Exact semantic agreement between `CNFForall.toLRFFormula` and `CNFForall.Holds`. -/
theorem CNFForall.realize_toLRFFormula {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (φ : CNFForall L nx ny) (hclauses : φ.clauses ≠ [])
    (hlits : ∀ cl ∈ φ.clauses, cl.lits ≠ []) (x : Fin nx → ℝ) :
    (φ.toLRFFormula hclauses hlits).Realize x ↔ φ.Holds x := by
  simp only [toLRFFormula, LRFFormula.realize_conj, List.mem_map, CNFForall.Holds]
  constructor
  · intro h cl hcl
    have hres := h (cl.toLRFFormula (hlits cl hcl)) ⟨⟨cl, hcl⟩, List.mem_attach _ _, rfl⟩
    exact (cl.realize_toLRFFormula (hlits cl hcl) x).mp hres
  · rintro h _ ⟨⟨cl, hcl⟩, _, rfl⟩
    exact (cl.realize_toLRFFormula (hlits cl hcl) x).mpr (h cl hcl)

/-! ### Proposition (`main.tex:229-231`): `φ → φ^{-δ}`, and not vice versa -/

/-- Proposition (`main.tex:229-231`, forward direction): for any `CNF^∀` formula `φ` and
`δ ∈ ℚ⁺`, `φ(x) → φ^{-δ}(x)`. -/
theorem cnfForall_imp_weakening {L : FirstOrder.Language.{u, v}} [L.Structure ℝ] {nx ny : ℕ}
    (φ : CNFForall L nx ny) {δ : ℚ} (hδ : 0 < δ) (x : Fin nx → ℝ) :
    φ.Holds x → φ.HoldsWeakening δ x := by
  intro h cl hcl
  exact cl.holds_imp_weakening hδ (h cl hcl)

/-- Bounded-domain version of Proposition (`main.tex:229-231`): `φ(x) → φ^{-δ}(x)` on `B_y`. -/
theorem cnfForall_holdsOn_imp_weakeningOn {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (φ : CNFForall L nx ny) (B_y : Interval (Fin ny → ℝ))
    {δ : ℚ} (hδ : 0 < δ) (x : Fin nx → ℝ) :
    φ.HoldsOn B_y x → φ.HoldsWeakeningOn B_y δ x := by
  intro h cl hcl
  exact cl.holdsOn_imp_weakeningOn hδ (h cl hcl)

/-- Satisfiability implication of Proposition (`main.tex:229-231`): if `φ` is satisfiable then
`φ^{-δ}` is satisfiable. -/
theorem cnfForall_isSat_imp_deltaSat {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (φ : CNFForall L nx ny) {δ : ℚ} (hδ : 0 < δ) :
    φ.IsSat → φ.IsDeltaSat δ := by
  rintro ⟨x, hx⟩
  exact ⟨x, cnfForall_imp_weakening φ hδ x hx⟩

/-- Bounded satisfiability implication of Proposition (`main.tex:229-231`). -/
theorem cnfForall_isSatOn_imp_deltaSatOn {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (φ : CNFForall L nx ny) (B_x : Interval (Fin nx → ℝ))
    (B_y : Interval (Fin ny → ℝ)) {δ : ℚ} (hδ : 0 < δ) :
    φ.IsSatOn B_x B_y → φ.IsDeltaSatOn B_x B_y δ := by
  rintro ⟨x, hxB, hx⟩
  exact ⟨x, hxB, cnfForall_holdsOn_imp_weakeningOn φ B_y hδ x hx⟩

/-- Constant-symbol language for constructing elementary `L_{ℝ_F}` examples and witnesses. -/
@[expose]
def constLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => ℝ
    | _ + 1 => Empty
  Relations _ := Empty

/-- Standard continuous real structure on `constLang`, interpreting each 0-ary symbol `r : ℝ`
as the constant `r`. -/
instance instConstLangStructure : constLang.Structure ℝ where
  funMap {k} f _ :=
    match k, f with
    | 0, r => r
    | _ + 1, f => Empty.elim f
  RelMap {_} r _ := Empty.elim r

@[simp]
theorem constLangStructure_realize_const {n : ℕ} (r : ℝ) (v : Fin n → ℝ) :
    FirstOrder.Language.Term.realize (L := constLang) (M := ℝ) v
      (FirstOrder.Language.Term.func (l := 0) r Fin.elim0) = r := by
  rfl

instance instContinuousRealStructure_constLang : ContinuousRealStructure constLang := by
  refine ⟨fun {k} f ↦ ?_⟩
  cases k with
  | zero => exact continuous_const
  | succ k => exact Empty.elim f

/-- Proposition (`main.tex:229-231`, strictness / "not vice versa"): for every `δ ∈ ℚ⁺`, there
exists a continuous `L_{ℝ_F}` structure and a `CNF^∀` formula `φ` such that `φ^{-δ}` is
satisfiable (holds at `x`) whereas `φ` is unsatisfiable (fails at every `x`). -/
theorem not_weakening_imp_cnfForall {δ : ℚ} (hδ : 0 < δ) :
    ∃ (L : FirstOrder.Language.{0, 0}) (S : L.Structure ℝ),
      @ContinuousRealStructure L S ∧
      ∃ (φ : CNFForall L 1 1),
        @CNFForall.IsDeltaSat L S 1 1 φ δ ∧ ¬ @CNFForall.IsSat L S 1 1 φ := by
  refine ⟨constLang, instConstLangStructure, instContinuousRealStructure_constLang, ?_⟩
  let c : AtomicConstraint constLang 1 1 :=
    ⟨FirstOrder.Language.Term.func (l := 0) (-(δ : ℝ) / 2) Fin.elim0, .ge⟩
  let φ : CNFForall constLang 1 1 := ⟨[⟨[c]⟩]⟩
  have heval : ∀ x y, c.eval x y = -(δ : ℝ) / 2 := fun _ _ ↦ rfl
  refine ⟨φ, ?_, ?_⟩
  · refine ⟨fun _ ↦ 0, ?_⟩
    intro cl hcl y
    simp only [φ, List.mem_singleton] at hcl
    subst hcl
    refine ⟨c, List.mem_cons_self, ?_⟩
    rw [AtomicConstraint.holdsWeakening_iff, heval]
    have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
    linarith
  · rintro ⟨x, hx⟩
    have hcl := hx ⟨[c]⟩ List.mem_cons_self (fun _ ↦ 0)
    obtain ⟨c', hc', hholds⟩ := hcl
    simp only [List.mem_singleton] at hc'
    subst hc'
    have hge : c.eval x (fun _ ↦ 0) ≥ 0 := AtomicConstraint.holds_imp_eval_nonneg hholds
    rw [heval] at hge
    have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
    linarith

/-- Dual of Proposition (`main.tex:229-231`) for `δ`-strengthening: `φ^{+δ}(x) → φ(x)`. -/
theorem cnfForall_strengthening_imp_holds {L : FirstOrder.Language.{u, v}} [L.Structure ℝ]
    {nx ny : ℕ} (φ : CNFForall L nx ny) {δ : ℚ} (hδ : 0 < δ) (x : Fin nx → ℝ) :
    φ.HoldsStrengthening δ x → φ.Holds x := by
  intro h cl hcl
  exact cl.strengthening_imp_holds hδ (h cl hcl)

/-- Strictness of `δ`-strengthening: for every `δ ∈ ℚ⁺`, there exists a continuous `L_{ℝ_F}`
formula `φ` that is satisfiable while `φ^{+δ}` is unsatisfiable. -/
theorem not_cnfForall_imp_strengthening {δ : ℚ} (hδ : 0 < δ) :
    ∃ (L : FirstOrder.Language.{0, 0}) (S : L.Structure ℝ),
      @ContinuousRealStructure L S ∧
      ∃ (φ : CNFForall L 1 1),
        @CNFForall.IsSat L S 1 1 φ ∧
        ¬ ∃ x : Fin 1 → ℝ, @CNFForall.HoldsStrengthening L S 1 1 φ δ x := by
  refine ⟨constLang, instConstLangStructure, instContinuousRealStructure_constLang, ?_⟩
  let c : AtomicConstraint constLang 1 1 :=
    ⟨FirstOrder.Language.Term.func (l := 0) ((δ : ℝ) / 2) Fin.elim0, .ge⟩
  let φ : CNFForall constLang 1 1 := ⟨[⟨[c]⟩]⟩
  have heval : ∀ x y, c.eval x y = (δ : ℝ) / 2 := fun _ _ ↦ rfl
  refine ⟨φ, ?_, ?_⟩
  · refine ⟨fun _ ↦ 0, ?_⟩
    intro cl hcl y
    simp only [φ, List.mem_singleton] at hcl
    subst hcl
    refine ⟨c, List.mem_cons_self, ?_⟩
    have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
    rw [AtomicConstraint.holds_ge_iff]
    change (δ : ℝ) / 2 ≥ 0
    linarith
  · rintro ⟨x, hx⟩
    have hcl := hx ⟨[c]⟩ List.mem_cons_self (fun _ ↦ 0)
    obtain ⟨c', hc', hstr⟩ := hcl
    simp only [List.mem_singleton] at hc'
    subst hc'
    rw [AtomicConstraint.holdsStrengthening_iff, heval] at hstr
    have hδR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
    linarith

/-! ### Example (`example:delta-weakening`, `main.tex:233-243`) -/

/-- Example (`example:delta-weakening`, `main.tex:233-238`): `∀ y, f(x, y) = 0` is equivalent
to `(∀ y, -f(x, y) ≥ 0) ∧ (∀ y, f(x, y) ≥ 0)`. -/
theorem example_eq_zero_iff_cnfForall {X Y : Type*} (f : X → Y → ℝ) (x : X) :
    (∀ y, f x y = 0) ↔ (∀ y, -f x y ≥ 0) ∧ (∀ y, f x y ≥ 0) := by
  constructor
  · intro h
    exact ⟨fun y ↦ by rw [h y]; norm_num, fun y ↦ by rw [h y]⟩
  · rintro ⟨hneg, hpos⟩ y
    linarith [hneg y, hpos y]

/-- Example (`example:delta-weakening`, `main.tex:238-242`): the `δ`-weakening
`(∀ y, -f(x, y) ≥ -δ) ∧ (∀ y, f(x, y) ≥ -δ)` is logically equivalent to `∀ y, |f(x, y)| ≤ δ`. -/
theorem example_delta_weakening_iff_abs_le {X Y : Type*} (f : X → Y → ℝ) (x : X) (δ : ℚ) :
    ((∀ y, -f x y ≥ -(δ : ℝ)) ∧ (∀ y, f x y ≥ -(δ : ℝ))) ↔
      ∀ y, |f x y| ≤ (δ : ℝ) := by
  constructor
  · rintro ⟨hneg, hpos⟩ y
    rw [abs_le]
    exact ⟨hpos y, by linarith [hneg y]⟩
  · intro h
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · have hy := (abs_le.mp (h y)).2; linarith
    · exact (abs_le.mp (h y)).1

/-- Bounded-domain version of Example (`example:delta-weakening`, `main.tex:233-243`). -/
theorem example_delta_weakening_on_iff_abs_le {X Y : Type*} (S : Set Y)
    (f : X → Y → ℝ) (x : X) (δ : ℚ) :
    ((∀ y ∈ S, -f x y ≥ -(δ : ℝ)) ∧ (∀ y ∈ S, f x y ≥ -(δ : ℝ))) ↔
      ∀ y ∈ S, |f x y| ≤ (δ : ℝ) := by
  constructor
  · rintro ⟨hneg, hpos⟩ y hy
    rw [abs_le]
    exact ⟨hpos y hy, by linarith [hneg y hy]⟩
  · intro h
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have hy' := (abs_le.mp (h y hy)).2; linarith
    · exact (abs_le.mp (h y hy)).1

/-! ### Global Optimization `∃∀` Encoding (Section 5.1, `main.tex:666-670`) -/

/-- The constrained global optimization problem `min f(x) s.t. φ(x)` is equivalent to the `∃∀`
condition `φ(x) ∧ ∀ y, (φ(y) → f(x) ≤ f(y))`, or in disjunctive normal form
`φ(x) ∧ ∀ y, (¬ φ(y) ∨ f(y) - f(x) ≥ 0)` (`main.tex:666-670`). -/
theorem isGlobalMinimizer_iff_existsForall {X : Type*} (φ : X → Prop) (f : X → ℝ) (x : X) :
    (φ x ∧ ∀ y, φ y → f x ≤ f y) ↔ (φ x ∧ ∀ y, ¬ φ y ∨ f y - f x ≥ 0) := by
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, fun y ↦ ?_⟩
    by_cases hy : φ y
    · exact Or.inr (sub_nonneg.mpr (hmin y hy))
    · exact Or.inl hy
  · rintro ⟨hx, hdisj⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    rcases hdisj y with hny | hge
    · exact absurd hy hny
    · linarith

/-! ### Definition 4 (`def:delta-completeness`, `main.tex:245-252`): `δ`-Completeness -/

/-- Output of a `δ`-decision procedure: either `unsat` or `deltaSat`. -/
inductive DecisionResult where
  /-- The input formula is unsatisfiable. -/
  | unsat
  /-- The `δ`-weakening of the input formula is satisfiable. -/
  | deltaSat
  deriving DecidableEq, Repr

/-- `δ`-completeness of a decision result `res` for a predicate `P` with `δ`-weakening `P_weak`
on a domain box `B` (Definition 4, `def:delta-completeness`, `main.tex:245-252`). -/
def IsDeltaCompleteFor {n : ℕ} (P P_weak : (Fin n → ℝ) → Prop)
    (B : Interval (Fin n → ℝ)) (res : DecisionResult) : Prop :=
  match res with
  | .unsat => ∀ x ∈ B, ¬ P x
  | .deltaSat => ∃ x ∈ B, P_weak x

theorem isDeltaCompleteFor_unsat {n : ℕ} (P P_weak : (Fin n → ℝ) → Prop)
    (B : Interval (Fin n → ℝ)) :
    IsDeltaCompleteFor P P_weak B .unsat ↔ ∀ x ∈ B, ¬ P x :=
  Iff.rfl

theorem isDeltaCompleteFor_deltaSat {n : ℕ} (P P_weak : (Fin n → ℝ) → Prop)
    (B : Interval (Fin n → ℝ)) :
    IsDeltaCompleteFor P P_weak B .deltaSat ↔ ∃ x ∈ B, P_weak x :=
  Iff.rfl

/-- Overlap property (Definition 4, `main.tex:251`): when `P` is unsatisfiable on `B` and
`P_weak` is satisfiable on `B`, both `unsat` and `deltaSat` are valid `δ`-complete answers. -/
theorem isDeltaCompleteFor_overlap {n : ℕ} {P P_weak : (Fin n → ℝ) → Prop}
    {B : Interval (Fin n → ℝ)} (hunsat : ∀ x ∈ B, ¬ P x) (hsat : ∃ x ∈ B, P_weak x)
    (res : DecisionResult) :
    IsDeltaCompleteFor P P_weak B res := by
  cases res with
  | unsat => exact hunsat
  | deltaSat => exact hsat

/-- `δ`-completeness of a decision procedure `solver` for `CNF^∀` formulas on domain boxes
`B_x, B_y` (Definition 4, `def:delta-completeness`, `main.tex:245-252`). -/
def IsDeltaCompleteCNFForall (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    {nx ny : ℕ} (B_x : Interval (Fin nx → ℝ)) (B_y : Interval (Fin ny → ℝ))
    (δ : ℚ) (solver : CNFForall L nx ny → DecisionResult) : Prop :=
  ∀ φ : CNFForall L nx ny,
    IsDeltaCompleteFor (φ.HoldsOn B_y) (φ.HoldsWeakeningOn B_y δ) B_x (solver φ)

end Papers.arxiv_1807_08137
