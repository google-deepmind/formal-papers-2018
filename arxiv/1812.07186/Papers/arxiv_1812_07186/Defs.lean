module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Partial Integral Operator Parameters and Coupled State Spaces

Defines the canonical Hilbert space `ℝ^m × L₂^n[a, b]`, the kernel parameter bundle
`PIParams`, pointwise evaluation functions `piEvalFst` and `piEvalSnd`, and algebraic
operations on `PIParams`.

## Main declarations

- `StateVec`, `L2State`, `CoupledState`: canonical Euclidean, `L₂([a, b])`, and product Hilbert
  spaces `ℝ^m × L₂^n[a, b]`.
- `PIParams`: kernel parameters `(P, Q₁, Q₂, S, R₁, R₂)` with continuity on `[a, b]` and
  `[a, b] × [a, b]`.
- `piEvalFst`, `piEvalSnd`: pointwise finite-dimensional and spatial components of the PI
  operator.
- `PIParams.selfAdjoint`, `PIParams.id`, `PIParams.ofPolynomial`: canonical parameter constructors.

## Source correspondence

- Section 2.1: state space `X := ℝ^{n_o} × L_2^{n_p}[a, b]`.
- Definition 2 (Eq. (14)): operator `\mathcal{P}_{\{P, Q_1, Q_2, S, R_1, R_2\}}`.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped Matrix

public section

/-- Finite-dimensional Euclidean state space `ℝ^n`. -/
abbrev StateVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Spatial Hilbert space `L₂^n([a, b])` with respect to Lebesgue measure restricted to `[a, b]`. -/
abbrev L2State (a b : ℝ) (n : ℕ) : Type :=
  Lp (StateVec n) 2 (volume.restrict (Icc a b))

/-- Coupled ODE-PDE Hilbert state space `X = ℝ^m × L₂^n([a, b])`. -/
abbrev CoupledState (a b : ℝ) (m n : ℕ) : Type :=
  WithLp 2 (StateVec m × L2State a b n)

/-- Kernel parameters `(P, Q₁, Q₂, S, R₁, R₂)` defining a partial integral operator on
`ℝ^m × L₂^n([a, b])`. -/
@[ext]
structure PIParams (a b : ℝ) (m n : ℕ) : Type where
  /-- Finite-dimensional matrix block `P ∈ ℝ^{m × m}`. -/
  P : Matrix (Fin m) (Fin m) ℝ
  /-- Multiplier `Q₁ : [a, b] → ℝ^{m × n}` mapping spatial states to finite-dimensional states. -/
  Q1 : ℝ → Matrix (Fin m) (Fin n) ℝ
  /-- Multiplier `Q₂ : [a, b] → ℝ^{n × m}` mapping finite-dimensional states to spatial states. -/
  Q2 : ℝ → Matrix (Fin n) (Fin m) ℝ
  /-- Pointwise spatial multiplier `S : [a, b] → ℝ^{n × n}`. -/
  S : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Lower-triangular integral kernel `R₁ : [a, b] × [a, b] → ℝ^{n × n}` on `[a, s]`. -/
  R1 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Upper-triangular integral kernel `R₂ : [a, b] × [a, b] → ℝ^{n × n}` on `[s, b]`. -/
  R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- Continuity of `Q₁` on `[a, b]`. -/
  continuousOn_Q1 : ContinuousOn Q1 (Icc a b)
  /-- Continuity of `Q₂` on `[a, b]`. -/
  continuousOn_Q2 : ContinuousOn Q2 (Icc a b)
  /-- Continuity of `S` on `[a, b]`. -/
  continuousOn_S : ContinuousOn S (Icc a b)
  /-- Joint continuity of `R₁` on `[a, b] × [a, b]`. -/
  continuousOn_R1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b)
  /-- Joint continuity of `R₂` on `[a, b] × [a, b]`. -/
  continuousOn_R2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)

/-- Pointwise finite-dimensional component `P x + ∫_{a}^{b} Q₁(s) z(s) ds` of a PI operator. -/
noncomputable def piEvalFst (a b : ℝ) {m n : ℕ} (K : PIParams a b m n) (x : StateVec m)
    (z : ℝ → StateVec n) : StateVec m :=
  K.P.toEuclideanLin x + ∫ s in a..b, (K.Q1 s).toEuclideanLin (z s)

theorem piEvalFst_def (a b : ℝ) {m n : ℕ} (K : PIParams a b m n) (x : StateVec m)
    (z : ℝ → StateVec n) :
    piEvalFst a b K x z = K.P.toEuclideanLin x + ∫ s in a..b, (K.Q1 s).toEuclideanLin (z s) := by
  rfl

/-- Pointwise spatial component
`Q₂(s) x + S(s) z(s) + ∫_{a}^{s} R₁(s, η) z(η) dη + ∫_{s}^{b} R₂(s, η) z(η) dη`
of a PI operator. -/
noncomputable def piEvalSnd (a b : ℝ) {m n : ℕ} (K : PIParams a b m n) (x : StateVec m)
    (z : ℝ → StateVec n) (s : ℝ) : StateVec n :=
  (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
    (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) +
    (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η))

theorem piEvalSnd_def (a b : ℝ) {m n : ℕ} (K : PIParams a b m n) (x : StateVec m)
    (z : ℝ → StateVec n) (s : ℝ) :
    piEvalSnd a b K x z s =
      (K.Q2 s).toEuclideanLin x + (K.S s).toEuclideanLin (z s) +
        (∫ η in a..s, (K.R1 s η).toEuclideanLin (z η)) +
        (∫ η in s..b, (K.R2 s η).toEuclideanLin (z η)) := by
  rfl

/-- Construct symmetric/self-adjoint parameter tuple `(P, Q, Qᵀ, S, R₁, R₂)`. -/
def PIParams.selfAdjoint {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) : PIParams a b m n where
  P := P
  Q1 := Q
  Q2 := fun s ↦ (Q s)ᵀ
  S := S
  R1 := R1
  R2 := R2
  continuousOn_Q1 := hQ
  continuousOn_Q2 :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (continuous_apply_apply j i).comp_continuousOn hQ
  continuousOn_S := hS
  continuousOn_R1 := hR1
  continuousOn_R2 := hR2

/-- Construct PI parameters from polynomial-valued matrix functions, matching Definition 2. -/
def PIParams.ofPolynomial {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q1 : Matrix (Fin m) (Fin n) (Polynomial ℝ))
    (Q2 : Matrix (Fin n) (Fin m) (Polynomial ℝ))
    (S : Matrix (Fin n) (Fin n) (Polynomial ℝ))
    (R1 R2 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 2) ℝ)) : PIParams a b m n where
  P := P
  Q1 := fun s ↦ Q1.map (fun p ↦ p.eval s)
  Q2 := fun s ↦ Q2.map (fun p ↦ p.eval s)
  S := fun s ↦ S.map (fun p ↦ p.eval s)
  R1 := fun s η ↦ R1.map (fun p ↦ MvPolynomial.eval ![s, η] p)
  R2 := fun s η ↦ R2.map (fun p ↦ MvPolynomial.eval ![s, η] p)
  continuousOn_Q1 :=
    (continuous_matrix fun i j ↦ (Q1 i j).continuous).continuousOn
  continuousOn_Q2 :=
    (continuous_matrix fun i j ↦ (Q2 i j).continuous).continuousOn
  continuousOn_S :=
    (continuous_matrix fun i j ↦ (S i j).continuous).continuousOn
  continuousOn_R1 := by
    refine (continuous_matrix fun i j ↦ ?_).continuousOn
    refine (R1 i j).continuous_eval.comp ?_
    fun_prop
  continuousOn_R2 := by
    refine (continuous_matrix fun i j ↦ ?_).continuousOn
    refine (R2 i j).continuous_eval.comp ?_
    fun_prop

instance {a b : ℝ} {m n : ℕ} : Zero (PIParams a b m n) where
  zero :=
    { P := 0
      Q1 := 0
      Q2 := 0
      S := 0
      R1 := 0
      R2 := 0
      continuousOn_Q1 := continuousOn_const
      continuousOn_Q2 := continuousOn_const
      continuousOn_S := continuousOn_const
      continuousOn_R1 := continuousOn_const
      continuousOn_R2 := continuousOn_const }

instance {a b : ℝ} {m n : ℕ} : Add (PIParams a b m n) where
  add K₁ K₂ :=
    { P := K₁.P + K₂.P
      Q1 := K₁.Q1 + K₂.Q1
      Q2 := K₁.Q2 + K₂.Q2
      S := K₁.S + K₂.S
      R1 := K₁.R1 + K₂.R1
      R2 := K₁.R2 + K₂.R2
      continuousOn_Q1 := K₁.continuousOn_Q1.add K₂.continuousOn_Q1
      continuousOn_Q2 := K₁.continuousOn_Q2.add K₂.continuousOn_Q2
      continuousOn_S := K₁.continuousOn_S.add K₂.continuousOn_S
      continuousOn_R1 := K₁.continuousOn_R1.add K₂.continuousOn_R1
      continuousOn_R2 := K₁.continuousOn_R2.add K₂.continuousOn_R2 }

instance {a b : ℝ} {m n : ℕ} : Neg (PIParams a b m n) where
  neg K :=
    { P := -K.P
      Q1 := -K.Q1
      Q2 := -K.Q2
      S := -K.S
      R1 := -K.R1
      R2 := -K.R2
      continuousOn_Q1 := K.continuousOn_Q1.neg
      continuousOn_Q2 := K.continuousOn_Q2.neg
      continuousOn_S := K.continuousOn_S.neg
      continuousOn_R1 := K.continuousOn_R1.neg
      continuousOn_R2 := K.continuousOn_R2.neg }

instance {a b : ℝ} {m n : ℕ} : Sub (PIParams a b m n) where
  sub K₁ K₂ := K₁ + -K₂

instance {a b : ℝ} {m n : ℕ} : SMul ℝ (PIParams a b m n) where
  smul c K :=
    { P := c • K.P
      Q1 := c • K.Q1
      Q2 := c • K.Q2
      S := c • K.S
      R1 := c • K.R1
      R2 := c • K.R2
      continuousOn_Q1 := K.continuousOn_Q1.const_smul c
      continuousOn_Q2 := K.continuousOn_Q2.const_smul c
      continuousOn_S := K.continuousOn_S.const_smul c
      continuousOn_R1 := K.continuousOn_R1.const_smul c
      continuousOn_R2 := K.continuousOn_R2.const_smul c }

/-- Identity PI parameter tuple `(I, 0, 0, 0, 0, 0)` acting as `(x, z) ↦ (x, 0)`. -/
def PIParams.id (a b : ℝ) (m n : ℕ) : PIParams a b m n :=
  { (0 : PIParams a b m n) with P := 1 }

@[simp]
theorem PIParams.zero_P (a b : ℝ) (m n : ℕ) : (0 : PIParams a b m n).P = 0 := rfl

@[simp]
theorem PIParams.zero_Q1 (a b : ℝ) (m n : ℕ) (s : ℝ) : (0 : PIParams a b m n).Q1 s = 0 := rfl

@[simp]
theorem PIParams.zero_Q2 (a b : ℝ) (m n : ℕ) (s : ℝ) : (0 : PIParams a b m n).Q2 s = 0 := rfl

@[simp]
theorem PIParams.zero_S (a b : ℝ) (m n : ℕ) (s : ℝ) : (0 : PIParams a b m n).S s = 0 := rfl

@[simp]
theorem PIParams.zero_R1 (a b : ℝ) (m n : ℕ) (s η : ℝ) :
    (0 : PIParams a b m n).R1 s η = 0 := rfl

@[simp]
theorem PIParams.zero_R2 (a b : ℝ) (m n : ℕ) (s η : ℝ) :
    (0 : PIParams a b m n).R2 s η = 0 := rfl

@[simp]
theorem PIParams.add_P {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    (K₁ + K₂).P = K₁.P + K₂.P := rfl

@[simp]
theorem PIParams.add_Q1 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (K₁ + K₂).Q1 s = K₁.Q1 s + K₂.Q1 s := rfl

@[simp]
theorem PIParams.add_Q2 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (K₁ + K₂).Q2 s = K₁.Q2 s + K₂.Q2 s := rfl

@[simp]
theorem PIParams.add_S {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (K₁ + K₂).S s = K₁.S s + K₂.S s := rfl

@[simp]
theorem PIParams.add_R1 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s η : ℝ) :
    (K₁ + K₂).R1 s η = K₁.R1 s η + K₂.R1 s η := rfl

@[simp]
theorem PIParams.add_R2 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s η : ℝ) :
    (K₁ + K₂).R2 s η = K₁.R2 s η + K₂.R2 s η := rfl

@[simp]
theorem PIParams.neg_P {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) : (-K).P = -K.P := rfl

@[simp]
theorem PIParams.neg_Q1 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s : ℝ) :
    (-K).Q1 s = -K.Q1 s := rfl

@[simp]
theorem PIParams.neg_Q2 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s : ℝ) :
    (-K).Q2 s = -K.Q2 s := rfl

@[simp]
theorem PIParams.neg_S {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s : ℝ) :
    (-K).S s = -K.S s := rfl

@[simp]
theorem PIParams.neg_R1 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s η : ℝ) :
    (-K).R1 s η = -K.R1 s η := rfl

@[simp]
theorem PIParams.neg_R2 {a b : ℝ} {m n : ℕ} (K : PIParams a b m n) (s η : ℝ) :
    (-K).R2 s η = -K.R2 s η := rfl

@[simp]
theorem PIParams.sub_P {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    (K₁ - K₂).P = K₁.P - K₂.P :=
  (sub_eq_add_neg K₁.P K₂.P).symm

@[simp]
theorem PIParams.sub_Q1 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (K₁ - K₂).Q1 s = K₁.Q1 s - K₂.Q1 s :=
  (sub_eq_add_neg (K₁.Q1 s) (K₂.Q1 s)).symm

@[simp]
theorem PIParams.sub_Q2 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (K₁ - K₂).Q2 s = K₁.Q2 s - K₂.Q2 s :=
  (sub_eq_add_neg (K₁.Q2 s) (K₂.Q2 s)).symm

@[simp]
theorem PIParams.sub_S {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s : ℝ) :
    (K₁ - K₂).S s = K₁.S s - K₂.S s :=
  (sub_eq_add_neg (K₁.S s) (K₂.S s)).symm

@[simp]
theorem PIParams.sub_R1 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s η : ℝ) :
    (K₁ - K₂).R1 s η = K₁.R1 s η - K₂.R1 s η :=
  (sub_eq_add_neg (K₁.R1 s η) (K₂.R1 s η)).symm

@[simp]
theorem PIParams.sub_R2 {a b : ℝ} {m n : ℕ} (K₁ K₂ : PIParams a b m n) (s η : ℝ) :
    (K₁ - K₂).R2 s η = K₁.R2 s η - K₂.R2 s η :=
  (sub_eq_add_neg (K₁.R2 s η) (K₂.R2 s η)).symm

@[simp]
theorem PIParams.smul_P {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) :
    (c • K).P = c • K.P := rfl

@[simp]
theorem PIParams.smul_Q1 {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) (s : ℝ) :
    (c • K).Q1 s = c • K.Q1 s := rfl

@[simp]
theorem PIParams.smul_Q2 {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) (s : ℝ) :
    (c • K).Q2 s = c • K.Q2 s := rfl

@[simp]
theorem PIParams.smul_S {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) (s : ℝ) :
    (c • K).S s = c • K.S s := rfl

@[simp]
theorem PIParams.smul_R1 {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) (s η : ℝ) :
    (c • K).R1 s η = c • K.R1 s η := by rfl

@[simp]
theorem PIParams.smul_R2 {a b : ℝ} {m n : ℕ} (c : ℝ) (K : PIParams a b m n) (s η : ℝ) :
    (c • K).R2 s η = c • K.R2 s η := by rfl

@[simp]
theorem PIParams.selfAdjoint_P {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) :
    (PIParams.selfAdjoint P Q S R1 R2 hQ hS hR1 hR2).P = P := by rfl

@[simp]
theorem PIParams.selfAdjoint_Q1 {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) (s : ℝ) :
    (PIParams.selfAdjoint P Q S R1 R2 hQ hS hR1 hR2).Q1 s = Q s := by rfl

@[simp]
theorem PIParams.selfAdjoint_Q2 {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) (s : ℝ) :
    (PIParams.selfAdjoint P Q S R1 R2 hQ hS hR1 hR2).Q2 s = (Q s)ᵀ := by rfl

@[simp]
theorem PIParams.selfAdjoint_S {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) (s : ℝ) :
    (PIParams.selfAdjoint P Q S R1 R2 hQ hS hR1 hR2).S s = S s := by rfl

@[simp]
theorem PIParams.selfAdjoint_R1 {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) (s η : ℝ) :
    (PIParams.selfAdjoint P Q S R1 R2 hQ hS hR1 hR2).R1 s η = R1 s η := by rfl

@[simp]
theorem PIParams.selfAdjoint_R2 {a b : ℝ} {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (Q : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (R1 R2 : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ContinuousOn Q (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hR1 : ContinuousOn (Function.uncurry R1) (Icc a b ×ˢ Icc a b))
    (hR2 : ContinuousOn (Function.uncurry R2) (Icc a b ×ˢ Icc a b)) (s η : ℝ) :
    (PIParams.selfAdjoint P Q S R1 R2 hQ hS hR1 hR2).R2 s η = R2 s η := by rfl

@[simp]
theorem PIParams.id_P (a b : ℝ) (m n : ℕ) : (PIParams.id a b m n).P = 1 := by rfl

@[simp]
theorem PIParams.id_Q1 (a b : ℝ) (m n : ℕ) (s : ℝ) : (PIParams.id a b m n).Q1 s = 0 := by rfl

@[simp]
theorem PIParams.id_Q2 (a b : ℝ) (m n : ℕ) (s : ℝ) : (PIParams.id a b m n).Q2 s = 0 := by rfl

@[simp]
theorem PIParams.id_S (a b : ℝ) (m n : ℕ) (s : ℝ) : (PIParams.id a b m n).S s = 0 := by rfl

@[simp]
theorem PIParams.id_R1 (a b : ℝ) (m n : ℕ) (s η : ℝ) : (PIParams.id a b m n).R1 s η = 0 := by rfl

@[simp]
theorem PIParams.id_R2 (a b : ℝ) (m n : ℕ) (s η : ℝ) : (PIParams.id a b m n).R2 s η = 0 := by rfl

end

end Papers.arxiv_1812_07186
