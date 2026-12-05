module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengfeng Ji, Debbie Leung, Thomas Vidick,
   "A three-player coherent state embezzlement game", arXiv:1802.04926,
   https://arxiv.org/abs/1802.04926, DOI: https://doi.org/10.22331/q-2020-10-26-349. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04926.Defs
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import CslibFrontier.Foundations.Quantum.PauliCompression
import CslibFrontier.Foundations.Quantum.PauliTwirl
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The GHZ test (`thm:ghz`)

This module formalizes the three-player GHZ game and proves all four properties of Theorem 3
(`thm:ghz`, citing Proposition 4 of Miller and Shi 2012) unconditionally under standard Lean axioms,
using `Cslib.Quantum.exists_isometry_compress_intertwine_pauliFamily` for single-qubit extraction.

## Main definitions

* `GHZQuestion`: the binary question set `{x, y}`.
* `ghzGame`: the three-player GHZ test.
* `ghzOperator`: the GHZ game operator `G(X, Y)` from Eq. `eq:ghz-op`.
* `ghzTargetState`: the state `|GHZ⟩_{123} ⊗ |ψ'⟩` in player register order.

## Main results

* `ghzGame_marginal₁`, `ghzGame_marginal₂`, `ghzGame_marginal₃`: uniform marginals over `{x, y}`.
* `ghzGame_completeness`: completeness on any anti-commuting binary observables (item 3).
* `ghzGame_rigidity`: `O(√ε)` self-testing of `|GHZ⟩` and `σ_x, σ_y` (item 4).
* `thm_ghz`: combined statement of Theorem 3 (`thm:ghz`).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Definition of the GHZ game and game operator -/

/-- The question set `{x, y}` for each player in the GHZ test. -/
inductive GHZQuestion : Type
  | x
  | y
  deriving DecidableEq

instance : Nonempty GHZQuestion := ⟨.x⟩

instance : Fintype GHZQuestion where
  elems := {.x, .y}
  complete q := by cases q <;> simp

theorem card_ghzQuestion : Fintype.card GHZQuestion = 2 := by decide

/-- The four queries of the GHZ game: `(x,x,x), (y,y,x), (x,y,y), (y,x,y)`. -/
@[expose] def ghzQuery : Fin 4 → GHZQuestion × GHZQuestion × GHZQuestion
  | 0 => (.x, .x, .x)
  | 1 => (.y, .y, .x)
  | 2 => (.x, .y, .y)
  | 3 => (.y, .x, .y)

/-- Acceptance predicate of the GHZ game: product of `±1` answers is `+1` on `(x,x,x)` and `-1`
on the other three queries (in `Bool` parity: `xor (xor a₁ a₂) a₃ == decide (r ≠ 0)`). -/
@[expose] def ghzAccepts (r : Fin 4) (a₁ a₂ a₃ : Bool) : Bool :=
  (xor (xor a₁ a₂) a₃) == decide (r ≠ 0)

/-- The three-player GHZ game (`thm:ghz`). -/
@[expose] noncomputable def ghzGame :
    ThreePlayerGame (Fin 4) GHZQuestion GHZQuestion GHZQuestion Bool Bool Bool where
  seed := Cslib.Probability.PMF.uniformOfFintype (Fin 4)
  query := ghzQuery
  accepts := ghzAccepts

/-- The GHZ operator `G(X, Y)` from Eq. `eq:ghz-op`:
`¼ (X₁⊗X₂⊗X₃ - Y₁⊗Y₂⊗X₃ - X₁⊗Y₂⊗Y₃ - Y₁⊗X₂⊗Y₃)`. -/
@[expose] noncomputable def ghzOperator {ι₁ ι₂ ι₃ : Type*}
    (X₁ Y₁ : Matrix ι₁ ι₁ ℂ) (X₂ Y₂ : Matrix ι₂ ι₂ ℂ) (X₃ Y₃ : Matrix ι₃ ι₃ ℂ) :
    Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ :=
  (4⁻¹ : ℂ) • (tripleKron X₁ X₂ X₃ - tripleKron Y₁ Y₂ X₃ -
    tripleKron X₁ Y₂ Y₃ - tripleKron Y₁ X₂ Y₃)

/-- Regrouping equivalence between player order `((Q₁ × J₁) × (Q₂ × J₂)) × (Q₃ × J₃)` and
qubit-then-ancilla order `((Q₁ × Q₂) × Q₃) × ((J₁ × J₂) × J₃)`. -/
@[expose, simps] def tripleRegroupEquiv (Q₁ J₁ Q₂ J₂ Q₃ J₃ : Type*) :
    ((Q₁ × J₁) × (Q₂ × J₂)) × (Q₃ × J₃) ≃
      ((Q₁ × Q₂) × Q₃) × ((J₁ × J₂) × J₃) where
  toFun p := (((p.1.1.1, p.1.2.1), p.2.1), ((p.1.1.2, p.1.2.2), p.2.2))
  invFun q := (((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The target state `|GHZ⟩_{123} ⊗ |ψ'⟩` placed in player register order. -/
@[expose] noncomputable def ghzTargetState {J₁ J₂ J₃ : Type*}
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)) :=
  WithLp.toLp 2 (fun p => (prodState ghzState ψ').ofLp (tripleRegroupEquiv _ _ _ _ _ _ p))

theorem norm_ghzTargetState {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    ‖ghzTargetState ψ'‖ = ‖ψ'‖ := by
  rw [EuclideanSpace.norm_eq, ← one_mul ‖ψ'‖, ← norm_ghzState, ← norm_prodState,
    EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (tripleRegroupEquiv Bool J₁ Bool J₂ Bool J₃)
    (fun q => ‖(prodState ghzState ψ').ofLp q‖ ^ 2)

/-! ### Item 1: Uniform marginals -/

private theorem ghzGame_marginal_aux (proj : GHZQuestion × GHZQuestion × GHZQuestion → GHZQuestion)
    (h : ∀ q : GHZQuestion, (univ.filter fun r : Fin 4 => proj (ghzQuery r) = q).card = 2) :
    ghzGame.seed.map (fun r => proj (ghzQuery r)) =
      Cslib.Probability.PMF.uniformOfFintype GHZQuestion := by
  ext q
  rw [PMF.map_apply, tsum_fintype]
  simp only [ghzGame, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hsum : (∑ x : Fin 4, if q = proj (ghzQuery x) then
      ((Fintype.card (Fin 4) : ENNReal)⁻¹) else 0) =
      ((univ.filter fun r : Fin 4 => proj (ghzQuery r) = q).card : ENNReal) *
        ((Fintype.card (Fin 4) : ENNReal)⁻¹) := by
    have hswap : ∀ x : Fin 4,
        (if q = proj (ghzQuery x) then ((Fintype.card (Fin 4) : ENNReal)⁻¹) else 0) =
        (if proj (ghzQuery x) = q then ((Fintype.card (Fin 4) : ENNReal)⁻¹) else 0) := by
      intro x
      by_cases hx : proj (ghzQuery x) = q
      · simp [hx]
      · have hx' : q ≠ proj (ghzQuery x) := Ne.symm hx
        simp [hx, hx']
    simp_rw [hswap]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  convert hsum.trans ?_
  rw [h q, card_ghzQuestion]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
    (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_mul]

/-- Player 1's marginal question distribution in `ghzGame` is uniform over `{x, y}`. -/
theorem ghzGame_marginal₁ :
    ghzGame.seed.map (fun r => (ghzGame.query r).1) =
      Cslib.Probability.PMF.uniformOfFintype GHZQuestion :=
  ghzGame_marginal_aux (fun q => q.1) (fun q => by cases q <;> decide)

/-- Player 2's marginal question distribution in `ghzGame` is uniform over `{x, y}`. -/
theorem ghzGame_marginal₂ :
    ghzGame.seed.map (fun r => (ghzGame.query r).2.1) =
      Cslib.Probability.PMF.uniformOfFintype GHZQuestion :=
  ghzGame_marginal_aux (fun q => q.2.1) (fun q => by cases q <;> decide)

/-- Player 3's marginal question distribution in `ghzGame` is uniform over `{x, y}`. -/
theorem ghzGame_marginal₃ :
    ghzGame.seed.map (fun r => (ghzGame.query r).2.2) =
      Cslib.Probability.PMF.uniformOfFintype GHZQuestion :=
  ghzGame_marginal_aux (fun q => q.2.2) (fun q => by cases q <;> decide)

/-! ### Exact winning probability identity in terms of `ghzOperator` -/

private theorem sum_triple_parity_effect {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (M₁ : POVM Bool ι₁) (M₂ : POVM Bool ι₂) (M₃ : POVM Bool ι₃) (s : Bool) :
    (∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a₃ : Bool,
      if xor (xor a₁ a₂) a₃ = s then
        tripleKron (M₁.effect a₁) (M₂.effect a₂) (M₃.effect a₃)
      else 0) =
      (2⁻¹ : ℂ) • ((1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) +
        (signVal s : ℂ) • tripleKron M₁.observable M₂.observable M₃.observable) := by
  have h1 : (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) =
      tripleKron (M₁.effect false + M₁.effect true) (M₂.effect false + M₂.effect true)
        (M₃.effect false + M₃.effect true) := by
    have hs₁ : M₁.effect false + M₁.effect true = 1 := by
      simpa only [Fintype.sum_bool, add_comm] using M₁.sum_effect
    have hs₂ : M₂.effect false + M₂.effect true = 1 := by
      simpa only [Fintype.sum_bool, add_comm] using M₂.sum_effect
    have hs₃ : M₃.effect false + M₃.effect true = 1 := by
      simpa only [Fintype.sum_bool, add_comm] using M₃.sum_effect
    rw [hs₁, hs₂, hs₃, tripleKron, one_kronecker_one, one_kronecker_one]
  have hO₁ : M₁.observable = M₁.effect false - M₁.effect true := rfl
  have hO₂ : M₂.observable = M₂.effect false - M₂.effect true := rfl
  have hO₃ : M₃.observable = M₃.effect false - M₃.effect true := rfl
  ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
  rw [h1, hO₁, hO₂, hO₃]
  cases s <;>
    simp only [Fintype.sum_bool, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, tripleKron, kronecker_apply, signVal,
      Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
      ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true, smul_eq_mul,
      Complex.ofReal_one, Complex.ofReal_neg] <;> ring

/-- Winning probability of any strategy in `ghzGame` equals `(1 + Re ⟨ψ | G(X, Y) | ψ⟩) / 2`. -/
theorem ghzGame_winProb_eq {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy GHZQuestion GHZQuestion GHZQuestion Bool Bool Bool ι₁ ι₂ ι₃) :
    ghzGame.winProb S =
      (1 + (star S.state.ofLp ⬝ᵥ
        (ghzOperator (S.meas₁ .x).observable (S.meas₁ .y).observable
          (S.meas₂ .x).observable (S.meas₂ .y).observable
          (S.meas₃ .x).observable (S.meas₃ .y).observable *ᵥ S.state.ofLp)).re) / 2 := by
  rw [ghzGame.winProb_eq_sum]
  have hseed : ∀ r : Fin 4, (ghzGame.seed r).toReal = (4 : ℝ)⁻¹ := by
    intro r
    simp only [ghzGame, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  simp_rw [hseed, ← Finset.mul_sum]
  have hquery_prob : ∀ (q₁ q₂ q₃ : GHZQuestion) (s : Bool),
      (∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a₃ : Bool,
        if xor (xor a₁ a₂) a₃ = s then S.prob q₁ q₂ q₃ a₁ a₂ a₃ else 0) =
      (1 + signVal s * (star S.state.ofLp ⬝ᵥ
        (tripleKron (S.meas₁ q₁).observable (S.meas₂ q₂).observable
          (S.meas₃ q₃).observable *ᵥ S.state.ofLp)).re) / 2 := by
    intro q₁ q₂ q₃ s
    have hsum := sum_triple_parity_effect (S.meas₁ q₁) (S.meas₂ q₂) (S.meas₃ q₃) s
    have hval := congrArg (fun M => (star S.state.ofLp ⬝ᵥ (M *ᵥ S.state.ofLp)).re) hsum
    have hlhs : (star S.state.ofLp ⬝ᵥ
        ((∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a₃ : Bool,
          if xor (xor a₁ a₂) a₃ = s then
            tripleKron ((S.meas₁ q₁).effect a₁) ((S.meas₂ q₂).effect a₂)
              ((S.meas₃ q₃).effect a₃)
          else 0) *ᵥ S.state.ofLp)).re =
        ∑ a₁ : Bool, ∑ a₂ : Bool, ∑ a₃ : Bool,
          if xor (xor a₁ a₂) a₃ = s then S.prob q₁ q₂ q₃ a₁ a₂ a₃ else 0 := by
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun a₃ _ => ?_
      split_ifs
      · rw [ThreePlayerStrategy.prob_eq]
      · simp only [zero_mulVec, dotProduct_zero, Complex.zero_re]
    rw [hlhs] at hval
    rw [hval]
    have hnorm := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq S.state)
    simp only [S.norm_state, one_pow, Complex.ofReal_one, Complex.one_re] at hnorm
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add,
      smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.add_re, hnorm, Complex.re_ofReal_mul]
    ring
  rw [Fin.sum_univ_four]
  have hd0 : decide ((0 : Fin 4) ≠ 0) = false := by decide
  have hd1 : decide ((1 : Fin 4) ≠ 0) = true := by decide
  have hd2 : decide ((2 : Fin 4) ≠ 0) = true := by decide
  have hd3 : decide ((3 : Fin 4) ≠ 0) = true := by decide
  simp only [ghzGame, ghzQuery, ghzAccepts, beq_iff_eq, Fin.isValue, hd0, hd1, hd2, hd3,
    hquery_prob, signVal, ite_true, ite_false, Bool.false_eq_true]
  have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
  rw [ghzOperator, h4, smul_mulVec, sub_mulVec, sub_mulVec, sub_mulVec, dotProduct_smul,
    dotProduct_sub, dotProduct_sub, dotProduct_sub, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.sub_re, Complex.sub_re, Complex.sub_re]
  ring

/-! ### Item 3: Completeness for arbitrary anti-commuting binary observables -/

private theorem trace_eq_zero_of_anticomm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (h : IsAntiCommutingPair X Y) :
    X.trace = 0 ∧ Y.trace = 0 ∧ (X * Y).trace = 0 := by
  have hX : X.trace = 0 := by
    have h1 : (Y * X * Y).trace = X.trace := by
      rw [trace_mul_cycle, h.2.1.2, Matrix.one_mul]
    have h2 : Y * X * Y = -X := by
      have hYX : Y * X = -(X * Y) := by rw [h.2.2, neg_neg]
      rw [hYX, neg_mul, Matrix.mul_assoc, h.2.1.2, Matrix.mul_one]
    rw [h2, trace_neg] at h1
    have h3 : (2 : ℂ) * X.trace = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hY : Y.trace = 0 := by
    have h1 : (X * Y * X).trace = Y.trace := by
      rw [trace_mul_cycle, h.1.2, Matrix.one_mul]
    have h2 : X * Y * X = -Y := by
      rw [h.2.2, neg_mul, Matrix.mul_assoc, h.1.2, Matrix.mul_one]
    rw [h2, trace_neg] at h1
    have h3 : (2 : ℂ) * Y.trace = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hXY : (X * Y).trace = 0 := by
    have h1 : (X * Y).trace = (Y * X).trace := trace_mul_comm X Y
    have h2 : Y * X = -(X * Y) := by rw [h.2.2, neg_neg]
    rw [h2, trace_neg] at h1
    have h3 : (2 : ℂ) * (X * Y).trace = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  exact ⟨hX, hY, hXY⟩

/-- Any three anti-commuting pairs of binary observables on nonempty finite-dimensional spaces
admit a unit eigenvalue-1 eigenstate of `ghzOperator` and a strategy succeeding with probability 1
that measures `Xᵢ` on `.x` and `Yᵢ` on `.y` (`thm:ghz`, item 3). -/
theorem ghzGame_completeness {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
    {X₁ Y₁ : Matrix ι₁ ι₁ ℂ} {X₂ Y₂ : Matrix ι₂ ι₂ ℂ} {X₃ Y₃ : Matrix ι₃ ι₃ ℂ}
    (h₁ : IsAntiCommutingPair X₁ Y₁) (h₂ : IsAntiCommutingPair X₂ Y₂)
    (h₃ : IsAntiCommutingPair X₃ Y₃) :
    ∃ (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (hψ : ‖ψ‖ = 1),
      ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ *ᵥ ψ.ofLp = ψ.ofLp ∧
      let S : ThreePlayerStrategy GHZQuestion GHZQuestion GHZQuestion Bool Bool Bool ι₁ ι₂ ι₃ :=
        { state := ψ
          norm_state := hψ
          meas₁ := fun q => match q with
            | .x => POVM.ofObservable X₁ h₁.1.1 h₁.1.2
            | .y => POVM.ofObservable Y₁ h₁.2.1.1 h₁.2.1.2
          meas₂ := fun q => match q with
            | .x => POVM.ofObservable X₂ h₂.1.1 h₂.1.2
            | .y => POVM.ofObservable Y₂ h₂.2.1.1 h₂.2.1.2
          meas₃ := fun q => match q with
            | .x => POVM.ofObservable X₃ h₃.1.1 h₃.1.2
            | .y => POVM.ofObservable Y₃ h₃.2.1.1 h₃.2.1.2 }
      ghzGame.winProb S = 1 := by
  let A := tripleKron X₁ X₂ X₃
  let B := -tripleKron Y₁ Y₂ X₃
  let C := -tripleKron X₁ Y₂ Y₃
  let D := -tripleKron Y₁ X₂ Y₃
  have hYX₁ : Y₁ * X₁ = -(X₁ * Y₁) := by rw [h₁.2.2, neg_neg]
  have hYX₂ : Y₂ * X₂ = -(X₂ * Y₂) := by rw [h₂.2.2, neg_neg]
  have hYX₃ : Y₃ * X₃ = -(X₃ * Y₃) := by rw [h₃.2.2, neg_neg]
  have hA2 : A * A = 1 := by
    rw [show A * A = tripleKron (X₁ * X₁) (X₂ * X₂) (X₃ * X₃) from tripleKron_mul_tripleKron ..,
      h₁.1.2, h₂.1.2, h₃.1.2, tripleKron, one_kronecker_one, one_kronecker_one]
  have hB2 : B * B = 1 := by
    rw [show B * B = tripleKron (Y₁ * Y₁) (Y₂ * Y₂) (X₃ * X₃) by
      simp only [B, neg_mul_neg, tripleKron_mul_tripleKron],
      h₁.2.1.2, h₂.2.1.2, h₃.1.2, tripleKron, one_kronecker_one, one_kronecker_one]
  have hC2 : C * C = 1 := by
    rw [show C * C = tripleKron (X₁ * X₁) (Y₂ * Y₂) (Y₃ * Y₃) by
      simp only [C, neg_mul_neg, tripleKron_mul_tripleKron],
      h₁.1.2, h₂.2.1.2, h₃.2.1.2, tripleKron, one_kronecker_one, one_kronecker_one]
  have hAB : A * B = B * A := by
    simp only [A, B, mul_neg, neg_mul, tripleKron_mul_tripleKron, hYX₁, hYX₂]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [tripleKron]
  have hAC : A * C = C * A := by
    simp only [A, C, mul_neg, neg_mul, tripleKron_mul_tripleKron, hYX₂, hYX₃]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [tripleKron]
  have hBC : B * C = C * B := by
    simp only [B, C, neg_mul_neg, tripleKron_mul_tripleKron, hYX₁, hYX₃]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [tripleKron]
  have hABC : A * B * C = D := by
    have hx1 : X₁ * Y₁ * X₁ = -Y₁ := by
      rw [h₁.2.2, neg_mul, Matrix.mul_assoc, h₁.1.2, Matrix.mul_one]
    have hx2 : X₂ * Y₂ * Y₂ = X₂ := by rw [Matrix.mul_assoc, h₂.2.1.2, Matrix.mul_one]
    have hx3 : X₃ * X₃ * Y₃ = Y₃ := by rw [h₃.1.2, Matrix.one_mul]
    simp only [A, B, C, mul_neg, neg_mul, neg_neg, tripleKron_mul_tripleKron, hx1, hx2, hx3]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩; simp [D, tripleKron]
  let P := (8⁻¹ : ℂ) • ((1 + A) * (1 + B) * (1 + C))
  have hAP : A * P = P := by
    simp only [P, Matrix.mul_smul, ← Matrix.mul_assoc,
      show A * (1 + A) = 1 + A by rw [mul_add, Matrix.mul_one, hA2, add_comm]]
  have hBP : B * P = P := by
    have hB1A : B * (1 + A) = (1 + A) * B := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hAB]
    simp only [P, Matrix.mul_smul, ← Matrix.mul_assoc, hB1A]
    rw [Matrix.mul_assoc (1 + A) B, show B * (1 + B) =
      1 + B by rw [mul_add, Matrix.mul_one, hB2, add_comm]]
  have hCP : C * P = P := by
    have hC1A : C * (1 + A) = (1 + A) * C := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hAC]
    have hC1B : C * (1 + B) = (1 + B) * C := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hBC]
    simp only [P, Matrix.mul_smul]; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC1A, Matrix.mul_assoc (1 + A) C, hC1B,
      Matrix.mul_assoc, Matrix.mul_assoc, show C * (1 + C) =
        1 + C by rw [mul_add, Matrix.mul_one, hC2, add_comm],
      ← Matrix.mul_assoc]
  have hDP : D * P = P := by rw [← hABC, Matrix.mul_assoc, Matrix.mul_assoc, hCP, hBP, hAP]
  have hGP : ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ * P = P := by
    rw [show ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ = (4⁻¹ : ℂ) • (A + B + C + D) by
      simp only [ghzOperator, A, B, C, D, sub_eq_add_neg],
      Matrix.smul_mul, add_mul, add_mul, add_mul, hAP, hBP, hCP, hDP,
      show P + P + P + P = (4 : ℂ) • P by module, smul_smul]; norm_num
  have hP_ne : P ≠ 0 := by
    intro hP0
    have ht0 : P.trace = 0 := by rw [hP0, trace_zero]
    have htr1 := trace_eq_zero_of_anticomm h₁
    have htr2 := trace_eq_zero_of_anticomm h₂
    have hexp : (1 + A) * (1 + B) * (1 + C) = 1 + A + B + C + A * B + A * C + B * C + D := by
      rw [← hABC]; simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    have htr_tk : ∀ (M₁ : Matrix ι₁ ι₁ ℂ) (M₂ : Matrix ι₂ ι₂ ℂ) (M₃ : Matrix ι₃ ι₃ ℂ),
        (tripleKron M₁ M₂ M₃).trace = M₁.trace * M₂.trace * M₃.trace :=
      fun _ _ _ => by simp only [tripleKron, trace_kronecker]
    have htrP : P.trace = (8⁻¹ : ℂ) * (Fintype.card ((ι₁ × ι₂) × ι₃) : ℂ) := by
      simp only [P, hexp, trace_smul, trace_add, trace_one, smul_eq_mul,
        show A.trace = 0 by simp [A, htr_tk, htr1.1],
        show B.trace = 0 by simp [B, htr_tk, htr1.2.1],
        show C.trace = 0 by simp [C, htr_tk, htr1.1],
        show D.trace = 0 by simp [D, htr_tk, htr1.2.1],
        show (A * B).trace = 0 by simp [A, B, tripleKron_mul_tripleKron, htr_tk, htr1.2.2],
        show (A * C).trace = 0 by simp [A, C, tripleKron_mul_tripleKron, htr_tk, htr2.2.2],
        show (B * C).trace = 0 by simp [B, C, tripleKron_mul_tripleKron, htr_tk, hYX₁, htr1.2.2],
        add_zero]
    rw [htrP] at ht0
    have hcard_ne : (Fintype.card ((ι₁ × ι₂) × ι₃) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact absurd (mul_eq_zero.mp ht0) (by push Not; exact ⟨by norm_num, hcard_ne⟩)
  have hex : ∃ p, P *ᵥ Pi.single p (1 : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hP_ne
    ext i j
    have hj := congrFun (hall j) i
    simpa [mulVec_single, Matrix.col_apply] using hj
  obtain ⟨p₀, hp₀⟩ := hex
  let v : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := WithLp.toLp 2 (P *ᵥ Pi.single p₀ (1 : ℂ))
  have hv_ne : ‖v‖ ≠ 0 := by
    intro h0
    apply hp₀
    have hv0 := norm_eq_zero.mp h0
    ext q
    exact congrArg (fun x : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) => x.ofLp q) hv0
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv_ne)
  let ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
      inv_mul_cancel₀ hv_pos.ne']
  have hψ_eig : ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ *ᵥ ψ.ofLp = ψ.ofLp := by
    change ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ *ᵥ ((((‖v‖⁻¹ : ℝ) : ℂ)) • (P *ᵥ Pi.single p₀ 1)) =
      (((‖v‖⁻¹ : ℝ) : ℂ)) • (P *ᵥ Pi.single p₀ 1)
    rw [mulVec_smul, mulVec_mulVec, hGP]
  refine ⟨ψ, hψ_norm, hψ_eig, ?_⟩
  dsimp only
  rw [ghzGame_winProb_eq]
  simp only [POVM.observable_ofObservable, hψ_eig]
  have hnorm := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq ψ)
  simp only [hψ_norm, one_pow, Complex.ofReal_one, Complex.one_re] at hnorm
  rw [hnorm]
  norm_num

/-! ### Item 4: Self-testing / rigidity of the GHZ game -/

/-- The single-qubit rotation `R_x(-π/2) = (I + i σ_x) / √2` mapping `σ_x ↦ σ_x` and `σ_z ↦ σ_y`. -/
private noncomputable def rxNegHalfPi : Matrix Bool Bool ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • ((1 : Matrix Bool Bool ℂ) + Complex.I • sigmaX)

private theorem ofReal_sqrt2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  norm_cast
  exact Real.sq_sqrt zero_le_two

private theorem rxNegHalfPi_mem_unitaryGroup : rxNegHalfPi ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
  cases b <;> cases c <;>
    simp [rxNegHalfPi, conjTranspose_apply, sigmaX_apply] <;> ring_nf <;>
    simp [ofReal_sqrt2_sq] <;> norm_num

private theorem conjTranspose_rxNegHalfPi_mul : rxNegHalfPiᴴ * rxNegHalfPi = 1 := by
  have := mem_unitaryGroup_iff'.mp rxNegHalfPi_mem_unitaryGroup
  simpa [Matrix.star_eq_conjTranspose] using this

private theorem rxNegHalfPi_mul_sigmaX : rxNegHalfPi * sigmaX = sigmaX * rxNegHalfPi := by
  ext b c
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]
  cases b <;> cases c <;> simp [rxNegHalfPi, sigmaX_apply]

private theorem rxNegHalfPi_conj_sigmaZ :
    rxNegHalfPi * sigmaZ * rxNegHalfPiᴴ = sigmaY := by
  ext b c
  simp only [Matrix.mul_apply, Fintype.sum_bool, rxNegHalfPi, conjTranspose_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, sigmaX_apply, sigmaZ_apply,
    sigmaY_apply, smul_eq_mul]
  cases b <;> cases c <;> simp <;> ring_nf <;> simp [ofReal_sqrt2_sq, Complex.I_sq] <;> ring

/-- Rank-1 GHZ projector written as `(1 + A₀)(1 + B₀)(1 + C₀) / 8`. -/
private theorem pureState_ghzState_eq_stabilizer_proj :
    let A₀ := tripleKron sigmaX sigmaX sigmaX
    let B₀ := -tripleKron sigmaY sigmaY sigmaX
    let C₀ := -tripleKron sigmaX sigmaY sigmaY
    pureState ghzState = (8⁻¹ : ℂ) • ((1 + A₀) * (1 + B₀) * (1 + C₀)) := by
  intro A₀ B₀ C₀
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← sq, ofReal_sqrt2_sq]; norm_num
  have hAB : A₀ * B₀ = tripleKron sigmaZ sigmaZ sigmaI := by
    rw [show A₀ * B₀ = -tripleKron (sigmaX * sigmaY) (sigmaX * sigmaY) (sigmaX * sigmaX) by
      simp only [A₀, B₀, mul_neg, tripleKron_mul_tripleKron],
      sigmaX_mul_sigmaY, show sigmaX * sigmaX = 1 from pauliX_mul_self]
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [Matrix.neg_apply, tripleKron, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
      sigmaI_apply, Matrix.one_apply]
    split_ifs
    · ring_nf; simp [Complex.I_sq]
    · simp
  have hAC : A₀ * C₀ = tripleKron sigmaI sigmaZ sigmaZ := by
    rw [show A₀ * C₀ = -tripleKron (sigmaX * sigmaX) (sigmaX * sigmaY) (sigmaX * sigmaY) by
      simp only [A₀, C₀, mul_neg, tripleKron_mul_tripleKron],
      sigmaX_mul_sigmaY, show sigmaX * sigmaX = 1 from pauliX_mul_self]
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [Matrix.neg_apply, tripleKron, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
      sigmaI_apply, Matrix.one_apply]
    split_ifs
    · ring_nf; simp [Complex.I_sq]
    · simp
  have hBC : B₀ * C₀ = tripleKron sigmaZ sigmaI sigmaZ := by
    rw [show B₀ * C₀ = tripleKron (sigmaY * sigmaX) (sigmaY * sigmaY) (sigmaX * sigmaY) by
      simp only [B₀, C₀, neg_mul_neg, tripleKron_mul_tripleKron],
      sigmaY_mul_sigmaX, sigmaY_mul_self, sigmaX_mul_sigmaY]
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [Matrix.neg_apply, tripleKron, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
      sigmaI_apply, Matrix.one_apply]
    split_ifs
    · ring_nf; simp [Complex.I_sq]
    · simp
  have hABC : A₀ * B₀ * C₀ = -tripleKron sigmaY sigmaX sigmaY := by
    rw [hAB, show tripleKron sigmaZ sigmaZ sigmaI * C₀ =
      -tripleKron (sigmaZ * sigmaX) (sigmaZ * sigmaY) (sigmaI * sigmaY) by
      simp only [C₀, mul_neg, tripleKron_mul_tripleKron],
      sigmaZ_mul_sigmaX, sigmaZ_mul_sigmaY, show sigmaI * sigmaY = sigmaY from Matrix.one_mul _]
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [Matrix.neg_apply, tripleKron, kronecker_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  have hexp : (1 + A₀) * (1 + B₀) * (1 + C₀) =
      1 + A₀ + B₀ + C₀ + A₀ * B₀ + A₀ * C₀ + B₀ * C₀ + A₀ * B₀ * C₀ := by
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [hexp, hABC, hAB, hAC, hBC]
  ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
  simp only [A₀, B₀, C₀, pureState_apply, ghzState_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.one_apply, tripleKron, kronecker_apply, sigmaI_apply, sigmaX_apply,
    sigmaZ_apply, sigmaY_apply, smul_eq_mul]
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp [hsq] <;> norm_num

private theorem reindex_pauliXPow_unit :
    Matrix.reindex (Equiv.funUnique Unit Bool) (Equiv.funUnique Unit Bool)
      (pauliXPow (fun _ : Unit => true)) = sigmaX := by
  ext b c
  simp only [reindex_apply, submatrix_apply, pauliXPow_apply, sigmaX_apply]
  cases b <;> cases c <;> simp [Equiv.funUnique, funext_iff]

private theorem reindex_pauliZPow_unit :
    Matrix.reindex (Equiv.funUnique Unit Bool) (Equiv.funUnique Unit Bool)
      (pauliZPow (fun _ : Unit => true)) = sigmaZ := by
  ext b c
  simp only [reindex_apply, submatrix_apply, pauliZPow_apply, sigmaZ_apply]
  cases b <;> cases c <;> simp [Equiv.funUnique, funext_iff, signVal, Bool.mul_eq_and]

/-- Single-qubit extraction from two Hermitian involutions `X, Y` on `ℂ^κ` via `PauliCompression`
and `rxNegHalfPi`. -/
private theorem exists_singleQubit_isometry.{u} {κ : Type u} [Fintype κ] [DecidableEq κ]
    {X Y : Matrix κ κ ℂ} (hX : IsBinaryObs X) (hY : IsBinaryObs Y) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (W : Matrix (Bool × J) κ ℂ),
      IsMatrixIsometry W ∧
      W * Y = (sigmaY ⊗ₖ (1 : Matrix J J ℂ)) * W ∧
      ∀ (φ : AlgState (Matrix κ κ ℂ)),
        let D := W * X - (sigmaX ⊗ₖ (1 : Matrix J J ℂ)) * W
        (φ (Dᴴ * D)).re = (1 / 2 : ℝ) * φ.norm (Y * X + X * Y) ^ 2 := by
  let Xf : (Unit → Bool) → Matrix κ κ ℂ := fun a => if a () then X else 1
  let Zf : (Unit → Bool) → Matrix κ κ ℂ := fun b => if b () then Y else 1
  have hXf_u : ∀ a, (Xf a)ᴴ * Xf a = 1 := by
    intro a; dsimp only [Xf]; split_ifs
    · rw [hX.1.eq, hX.2]
    · simp
  have hZf_u : ∀ b, (Zf b)ᴴ * Zf b = 1 := by
    intro b; dsimp only [Zf]; split_ifs
    · rw [hY.1.eq, hY.2]
    · simp
  have hXf_mul : ∀ a a', Xf a * Xf a' = Xf (a + a') := by
    intro a a'; dsimp only [Xf, Pi.add_apply]
    rcases Bool.eq_false_or_eq_true (a ()) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (a' ()) with h2 | h2 <;>
      simp [h1, h2, hX.2, Bool.add_eq_xor]
  have hZf_mul : ∀ b b', Zf b * Zf b' = Zf (b + b') := by
    intro b b'; dsimp only [Zf, Pi.add_apply]
    rcases Bool.eq_false_or_eq_true (b ()) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (b' ()) with h2 | h2 <;>
      simp [h1, h2, hY.2, Bool.add_eq_xor]
  obtain ⟨J, _, _, W₀, hW₀_iso, hW₀_Z, _, hW₀_X⟩ :=
    exists_isometry_compress_intertwine_pauliFamily Xf Zf hXf_u hZf_u hXf_mul hZf_mul
  let e : (Unit → Bool) × J ≃ Bool × J := Equiv.prodCongr (Equiv.funUnique Unit Bool) (Equiv.refl J)
  let R : Matrix (Bool × J) ((Unit → Bool) × J) ℂ :=
    Matrix.reindex e (Equiv.refl _) (1 : Matrix ((Unit → Bool) × J) ((Unit → Bool) × J) ℂ)
  have hR_iso : IsMatrixIsometry R := by
    ext p q
    simp only [R, Matrix.mul_apply, conjTranspose_apply, reindex_apply,
      submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e p)]
    · by_cases h : p = q <;> simp [h]
    · intro x _ hx; have hne : e.symm x ≠ p := fun h => hx (by rw [← h, e.apply_symm_apply])
      simp [hne]
    · simp
  have hR_mul_kron : ∀ M : Matrix (Unit → Bool) (Unit → Bool) ℂ,
      R * (M ⊗ₖ (1 : Matrix J J ℂ)) =
        (Matrix.reindex (Equiv.funUnique Unit Bool) (Equiv.funUnique Unit Bool) M ⊗ₖ
          (1 : Matrix J J ℂ)) * R := by
    intro M
    ext ⟨b, j⟩ ⟨f, j'⟩
    simp only [R, Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm (b, j))
      (fun x _ hx => by
        have hne : e.symm (b, j) ≠ x := Ne.symm hx
        simp [hne]) (by simp)]
    rw [Finset.sum_eq_single (e (f, j'))
      (fun x _ hx => by
        have hne : e.symm x ≠ (f, j') := fun h => hx (by rw [← h, e.apply_symm_apply])
        simp [hne]) (by simp)]
    simp only [ite_true, one_mul, mul_one, e.symm_apply_apply]
    have hf : (Equiv.funUnique Unit Bool).symm (f ()) = f :=
      (Equiv.funUnique Unit Bool).symm_apply_apply f
    change M ((Equiv.funUnique Unit Bool).symm b) f * (1 : Matrix J J ℂ) j j' =
      M ((Equiv.funUnique Unit Bool).symm b) ((Equiv.funUnique Unit Bool).symm (f ())) *
        (1 : Matrix J J ℂ) j j'
    rw [hf]
  let U : Matrix (Bool × J) (Bool × J) ℂ := rxNegHalfPi ⊗ₖ (1 : Matrix J J ℂ)
  have hU_iso : IsMatrixIsometry U :=
    (IsMatrixIsometry.of_mem_unitaryGroup rxNegHalfPi_mem_unitaryGroup).kronecker
      IsMatrixIsometry.one
  let W : Matrix (Bool × J) κ ℂ := U * (R * W₀)
  have hW_iso : IsMatrixIsometry W := hU_iso.comp (hR_iso.comp hW₀_iso)
  have hWY : W * Y = (sigmaY ⊗ₖ (1 : Matrix J J ℂ)) * W := by
    have hZ1 := hW₀_Z (fun _ => true)
    dsimp only [Zf] at hZ1
    simp only [ite_true] at hZ1
    calc W * Y = U * (R * (W₀ * Y)) := by simp only [W, Matrix.mul_assoc]
      _ = U * (R * ((pauliZPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀)) := by
          rw [hZ1]
      _ = U * ((sigmaZ ⊗ₖ (1 : Matrix J J ℂ)) * (R * W₀)) := by
          rw [← Matrix.mul_assoc R, hR_mul_kron, reindex_pauliZPow_unit, Matrix.mul_assoc]
      _ = ((rxNegHalfPi * sigmaZ) ⊗ₖ (1 : Matrix J J ℂ)) * (R * W₀) := by
          simp only [U, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
      _ = ((sigmaY * rxNegHalfPi) ⊗ₖ (1 : Matrix J J ℂ)) * (R * W₀) := by
          have h1 : rxNegHalfPi * sigmaZ = sigmaY * rxNegHalfPi := by
            rw [← rxNegHalfPi_conj_sigmaZ, Matrix.mul_assoc, conjTranspose_rxNegHalfPi_mul,
              Matrix.mul_one]
          rw [h1]
      _ = (sigmaY ⊗ₖ (1 : Matrix J J ℂ)) * W := by
          simp only [W, U, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one]
  refine ⟨J, inferInstance, inferInstance, W, hW_iso, hWY, ?_⟩
  intro φ D
  have hD_eq : D =
    U * R * (W₀ * X - (pauliXPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
    have hUX : U * (sigmaX ⊗ₖ (1 : Matrix J J ℂ)) = (sigmaX ⊗ₖ (1 : Matrix J J ℂ)) * U := by
      simp only [U, ← mul_kronecker_mul, Matrix.mul_one, rxNegHalfPi_mul_sigmaX]
    have hRW : R * ((pauliXPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀) =
        (sigmaX ⊗ₖ (1 : Matrix J J ℂ)) * (R * W₀) := by
      rw [← Matrix.mul_assoc R, hR_mul_kron, reindex_pauliXPow_unit, Matrix.mul_assoc]
    calc D = U * (R * (W₀ * X)) - ((sigmaX ⊗ₖ (1 : Matrix J J ℂ)) * U) * (R * W₀) := by
          simp only [D, W, Matrix.mul_assoc]
      _ = U * (R * (W₀ * X)) - U * ((sigmaX ⊗ₖ (1 : Matrix J J ℂ)) * (R * W₀)) := by
          rw [← hUX]; simp only [Matrix.mul_assoc]
      _ = U * (R * (W₀ * X)) -
        U * (R * ((pauliXPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀)) := by
          rw [← hRW]
      _ = U * R * (W₀ * X - (pauliXPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
          rw [Matrix.mul_sub, Matrix.mul_assoc U R, Matrix.mul_assoc U R]
  have hDD : Dᴴ * D =
      (W₀ * X - (pauliXPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀)ᴴ *
      (W₀ * X - (pauliXPow (fun _ : Unit => true) ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
    rw [hD_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (U * R)ᴴ (U * R),
      hU_iso.comp hR_iso, Matrix.one_mul]
  have hX1 := hW₀_X (fun _ => true)
  dsimp only [Xf, Zf] at hX1
  simp only [ite_true] at hX1
  rw [hDD, hX1]
  have hexp_unit : (𝔼 b : Unit → Bool,
      let B := (if b () then Y else 1) * X -
        (signVal ((fun _ : Unit => true) ⬝ᵥ b) : ℂ) • (X * (if b () then Y else 1))
      Bᴴ * B) = ((2 : ℂ)⁻¹) • ((Y * X + X * Y)ᴴ * (Y * X + X * Y)) := by
    simp only [Finset.expect]
    have hcard : (univ : Finset (Unit → Bool)).card = 2 := by decide
    have huniv : (univ : Finset (Unit → Bool)) = {fun _ => false, fun _ => true} := by
      ext f; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases h : f ()
      · left; funext ⟨⟩; exact h
      · right; funext ⟨⟩; exact h
    have hne : (fun _ : Unit => false) ≠ (fun _ : Unit => true) := by
      intro h; exact Bool.false_ne_true (congrFun h ())
    rw [hcard, huniv, Finset.sum_pair hne]
    have h0 : (if false then Y else 1) * X -
        (signVal ((fun _ : Unit => true) ⬝ᵥ (fun _ : Unit => false)) : ℂ) •
          (X * (if false then Y else 1)) = 0 := by simp [signVal, Bool.mul_eq_and]
    have h1 : (if true then Y else 1) * X -
        (signVal ((fun _ : Unit => true) ⬝ᵥ (fun _ : Unit => true)) : ℂ) •
          (X * (if true then Y else 1)) = Y * X + X * Y := by
      simp [signVal, Bool.mul_eq_and, sub_eq_add_neg]
    dsimp only
    rw [h0, h1, conjTranspose_zero, Matrix.zero_mul, zero_add, ← NNRat.cast_smul_eq_nnqsmul ℂ]
    norm_num
  have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
  rw [hexp_unit, h2, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← Matrix.star_eq_conjTranspose, ← φ.norm_sq]
  ring

private theorem ghz_anticomm_aux {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : AlgState (Matrix κ κ ℂ)) {δ : ℝ}
    {U₁ V₁ U₂ V₂ U₃ V₃ : Matrix κ κ ℂ}
    (hU₁ : IsBinaryObs U₁) (hV₁ : IsBinaryObs V₁) (hU₂ : IsBinaryObs U₂) (hV₂ : IsBinaryObs V₂)
    (hU₃ : IsBinaryObs U₃)
    (c₁₂' : Commute U₁ V₂) (c₁₃ : Commute U₁ U₃)
    (c₁₂b : Commute V₁ U₂) (c₁₃b : Commute V₁ U₃)
    (c₂₃ : Commute U₂ U₃) (c₂₃b : Commute V₂ U₃)
    (heA : φ.norm (U₁ * U₂ * U₃ - 1) ≤ δ) (heB : φ.norm (-V₁ * V₂ * U₃ - 1) ≤ δ)
    (heC : φ.norm (-U₁ * V₂ * V₃ - 1) ≤ δ) (heD : φ.norm (-V₁ * U₂ * V₃ - 1) ≤ δ) :
    φ.norm (V₁ * U₁ + U₁ * V₁) ≤ 4 * δ := by
  have hstar_prod : ∀ {A B : Matrix κ κ ℂ}, IsBinaryObs A → IsBinaryObs B →
      star (A * B) * (A * B) ≤ 1 := by
    intro A B hA hB
    rw [star_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, hA.1.eq, hB.1.eq,
      Matrix.mul_assoc B, ← Matrix.mul_assoc A A, hA.2, Matrix.one_mul, hB.2]
  have hstar_neg_prod : ∀ {A B : Matrix κ κ ℂ}, IsBinaryObs A → IsBinaryObs B →
      star (-A * B) * (-A * B) ≤ 1 := by
    intro A B hA hB
    rw [neg_mul, star_neg, neg_mul_neg]
    exact hstar_prod hA hB
  have h1 : φ.norm (U₁ * V₁ - U₃ * V₃) ≤ 2 * δ := by
    have hid1 : U₁ * V₁ - (-V₂ * U₃ * U₁) = (U₁ * V₁) * (1 - (-V₁ * V₂ * U₃)) := by
      rw [mul_sub, Matrix.mul_one]
      have hprod : U₁ * V₁ * (-V₁ * V₂ * U₃) = -(V₂ * U₃ * U₁) := by
        simp only [neg_mul, mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc V₁ V₁, hV₁.2,
          Matrix.one_mul]
        rw [← Matrix.mul_assoc U₁ V₂, c₁₂'.eq, Matrix.mul_assoc V₂, c₁₃.eq, ← Matrix.mul_assoc]
      rw [hprod, neg_mul, neg_mul]
    have hid2 : (-V₂ * U₃ * U₁) - U₃ * V₃ = (-V₂ * U₃) * (U₁ + V₂ * V₃) := by
      rw [mul_add]
      have hprod : (-V₂ * U₃) * (V₂ * V₃) = -(U₃ * V₃) := by
        simp only [neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₃ V₂, ← c₂₃b.eq]
        rw [← Matrix.mul_assoc V₂ V₂, hV₂.2, Matrix.one_mul]
      rw [hprod, sub_eq_add_neg]
    have hterm1 : φ.norm (U₁ * V₁ - (-V₂ * U₃ * U₁)) ≤ δ := by
      rw [hid1]
      exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ (hstar_prod hU₁ hV₁) _).trans
        ((φ.norm_sub_comm _ _).le.trans heB)
    have hterm2 : φ.norm ((-V₂ * U₃ * U₁) - U₃ * V₃) ≤ δ := by
      rw [hid2]
      have hCfac : (-U₁) * (-U₁ * V₂ * V₃ - 1) = U₁ + V₂ * V₃ := by
        rw [mul_sub, Matrix.mul_one, neg_mul, neg_mul, neg_mul, mul_neg, neg_neg, sub_neg_eq_add,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₁.2, Matrix.one_mul, add_comm]
      have hU1_bin : star (-U₁) * (-U₁) ≤ 1 := by
        rw [star_neg, Matrix.star_eq_conjTranspose, hU₁.1.eq, neg_mul_neg, hU₁.2]
      exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ (hstar_neg_prod hV₂ hU₃) _).trans <|
        hCfac ▸ (AlgState.norm_mul_le_of_star_mul_self_le_one φ hU1_bin _).trans heC
    have := φ.norm_add_le (U₁ * V₁ - (-V₂ * U₃ * U₁)) ((-V₂ * U₃ * U₁) - U₃ * V₃)
    rw [show (U₁ * V₁ - (-V₂ * U₃ * U₁)) + ((-V₂ * U₃ * U₁) - U₃ * V₃) =
      U₁ * V₁ - U₃ * V₃ by abel] at this
    linarith
  have h2 : φ.norm (V₁ * U₁ + U₃ * V₃) ≤ 2 * δ := by
    have hid1 : V₁ * U₁ - (U₂ * U₃ * V₁) = (V₁ * U₁) * (1 - U₁ * U₂ * U₃) := by
      rw [mul_sub, Matrix.mul_one]
      have hprod : V₁ * U₁ * (U₁ * U₂ * U₃) = U₂ * U₃ * V₁ := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₁ U₁, hU₁.2, Matrix.one_mul]
        rw [← Matrix.mul_assoc V₁ U₂, c₁₂b.eq, Matrix.mul_assoc U₂, c₁₃b.eq, ← Matrix.mul_assoc]
      rw [hprod]
    have hid2 : (U₂ * U₃ * V₁) + U₃ * V₃ = (U₂ * U₃) * (V₁ + U₂ * V₃) := by
      rw [mul_add]
      have hprod : (U₂ * U₃) * (U₂ * V₃) = U₃ * V₃ := by
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₃ U₂, ← c₂₃.eq]
        rw [← Matrix.mul_assoc U₂ U₂, hU₂.2, Matrix.one_mul]
      rw [hprod]
    have hterm1 : φ.norm (V₁ * U₁ - (U₂ * U₃ * V₁)) ≤ δ := by
      rw [hid1]
      exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ (hstar_prod hV₁ hU₁) _).trans
        ((φ.norm_sub_comm _ _).le.trans heA)
    have hterm2 : φ.norm ((U₂ * U₃ * V₁) + U₃ * V₃) ≤ δ := by
      rw [hid2]
      have hDfac : (-V₁) * (-V₁ * U₂ * V₃ - 1) = V₁ + U₂ * V₃ := by
        rw [mul_sub, Matrix.mul_one, neg_mul, neg_mul, neg_mul, mul_neg, neg_neg, sub_neg_eq_add,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV₁.2, Matrix.one_mul, add_comm]
      have hV1_bin : star (-V₁) * (-V₁) ≤ 1 := by
        rw [star_neg, Matrix.star_eq_conjTranspose, hV₁.1.eq, neg_mul_neg, hV₁.2]
      exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ (hstar_prod hU₂ hU₃) _).trans <|
        hDfac ▸ (AlgState.norm_mul_le_of_star_mul_self_le_one φ hV1_bin _).trans heD
    have := φ.norm_add_le (V₁ * U₁ - (U₂ * U₃ * V₁)) ((U₂ * U₃ * V₁) + U₃ * V₃)
    rw [show (V₁ * U₁ - (U₂ * U₃ * V₁)) + ((U₂ * U₃ * V₁) + U₃ * V₃) =
      V₁ * U₁ + U₃ * V₃ by abel] at this
    linarith
  have := φ.norm_add_le (V₁ * U₁ + U₃ * V₃) (U₁ * V₁ - U₃ * V₃)
  rw [show (V₁ * U₁ + U₃ * V₃) + (U₁ * V₁ - U₃ * V₃) = V₁ * U₁ + U₁ * V₁ by abel] at this
  linarith

private theorem exists_ancilla_of_ghz_stabilizer_errors {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ_ext : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))
    (hψ_ext : ‖ψ_ext‖ = 1) {δA δB δC : ℝ}
    (hA : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (sigmaX ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
        (sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) - 1) ≤ δA)
    (hB : (AlgState.vector ψ_ext hψ_ext).norm
      (-tripleKron (sigmaY ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
        (sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) - 1) ≤ δB)
    (hC : (AlgState.vector ψ_ext hψ_ext).norm
      (-tripleKron (sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
        (sigmaY ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) - 1) ≤ δC) :
    ∃ ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃), ‖ψ'‖ = 1 ∧
      ‖ghzTargetState ψ' - ψ_ext‖ ≤ δA + δB + δC := by
  let SX₁ := sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)
  let SY₁ := sigmaY ⊗ₖ (1 : Matrix J₁ J₁ ℂ)
  let SX₂ := sigmaX ⊗ₖ (1 : Matrix J₂ J₂ ℂ)
  let SY₂ := sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ)
  let SX₃ := sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)
  let SY₃ := sigmaY ⊗ₖ (1 : Matrix J₃ J₃ ℂ)
  let A_ext := tripleKron SX₁ SX₂ SX₃
  let B_ext := -tripleKron SY₁ SY₂ SX₃
  let C_ext := -tripleKron SX₁ SY₂ SY₃
  let φ_ext := AlgState.vector ψ_ext hψ_ext
  let PA := (2⁻¹ : ℂ) • (1 + A_ext)
  let PB := (2⁻¹ : ℂ) • (1 + B_ext)
  let PC := (2⁻¹ : ℂ) • (1 + C_ext)
  have hSX₁ : IsBinaryObs SX₁ := isBinaryObs_sigmaX.kronecker isBinaryObs_one
  have hSY₁ : IsBinaryObs SY₁ := isBinaryObs_sigmaY.kronecker isBinaryObs_one
  have hSX₂ : IsBinaryObs SX₂ := isBinaryObs_sigmaX.kronecker isBinaryObs_one
  have hSY₂ : IsBinaryObs SY₂ := isBinaryObs_sigmaY.kronecker isBinaryObs_one
  have hSX₃ : IsBinaryObs SX₃ := isBinaryObs_sigmaX.kronecker isBinaryObs_one
  have hPA_c : star PA * PA ≤ 1 := signProj_false_contr ((hSX₁.kronecker hSX₂).kronecker hSX₃)
  have hPB_c : star PB * PB ≤ 1 :=
    signProj_false_contr ⟨((hSY₁.kronecker hSY₂).kronecker hSX₃).1.neg,
      by simpa only [B_ext, neg_mul_neg, tripleKron] using ((hSY₁.kronecker hSY₂).kronecker hSX₃).2⟩
  have hhalf : ∀ M, φ_ext.norm ((2⁻¹ : ℂ) • (1 + M) - 1) = (1 / 2 : ℝ) * φ_ext.norm (M - 1) := by
    intro M
    rw [show (2⁻¹ : ℂ) • (1 + M) - 1 =
      (2⁻¹ : ℂ) • (M - 1) by simp only [smul_add, smul_sub]; module,
      AlgState.norm_smul]
    norm_num
  have hP_err : φ_ext.norm (PA * PB * PC - 1) ≤ (δA + δB + δC) / 2 := by
    have hPA : φ_ext.norm (PA - 1) ≤ δA / 2 := by
      have := hhalf A_ext; change φ_ext.norm (PA - 1) = _ at this; linarith
    have hPB : φ_ext.norm (PB - 1) ≤ δB / 2 := by
      have := hhalf B_ext; change φ_ext.norm (PB - 1) = _ at this; linarith
    have hPC : φ_ext.norm (PC - 1) ≤ δC / 2 := by
      have := hhalf C_ext; change φ_ext.norm (PC - 1) = _ at this; linarith
    have hsplit : PA * PB * PC - 1 = PA * (PB * (PC - 1)) + PA * (PB - 1) + (PA - 1) := by
      simp only [mul_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
    have h1 : φ_ext.norm (PA * (PB * (PC - 1))) ≤ φ_ext.norm (PC - 1) :=
      (AlgState.norm_mul_le_of_star_mul_self_le_one φ_ext hPA_c _).trans
        (AlgState.norm_mul_le_of_star_mul_self_le_one φ_ext hPB_c _)
    have h2 : φ_ext.norm (PA * (PB - 1)) ≤ φ_ext.norm (PB - 1) :=
      AlgState.norm_mul_le_of_star_mul_self_le_one φ_ext hPA_c _
    have ht1 := φ_ext.norm_add_le (PA * (PB * (PC - 1)) + PA * (PB - 1)) (PA - 1)
    have ht2 := φ_ext.norm_add_le (PA * (PB * (PC - 1))) (PA * (PB - 1))
    rw [hsplit]
    linarith
  have hNonempty : Nonempty ((J₁ × J₂) × J₃) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ‖ψ_ext‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      have : IsEmpty (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)) :=
        (tripleRegroupEquiv Bool J₁ Bool J₂ Bool J₃).isEmpty
      simp
    linarith [hψ_ext]
  let e := tripleRegroupEquiv Bool J₁ Bool J₂ Bool J₃
  let re := Matrix.reindexAlgEquiv ℂ ℂ e
  let ψ_reg : EuclideanSpace ℂ (((Bool × Bool) × Bool) × ((J₁ × J₂) × J₃)) :=
    WithLp.toLp 2 (ψ_ext.ofLp ∘ e.symm)
  have hψ_reg_norm : ‖ψ_reg‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← hψ_ext, EuclideanSpace.norm_eq]
    congr 1; exact Equiv.sum_comp e.symm (fun p => ‖ψ_ext.ofLp p‖ ^ 2)
  have hP_reindex : re (PA * PB * PC) =
      pureState ghzState ⊗ₖ (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
    rw [pureState_ghzState_eq_stabilizer_proj]
    have hmul : PA * PB * PC = (8⁻¹ : ℂ) • ((1 + A_ext) * (1 + B_ext) * (1 + C_ext)) := by
      simp only [PA, PB, PC, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    have hK : ∀ (M₁ M₂ M₃ : Matrix Bool Bool ℂ),
        re (tripleKron (M₁ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))
          (M₂ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (M₃ ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) =
        tripleKron M₁ M₂ M₃ ⊗ₖ (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
      intro M₁ M₂ M₃
      ext ⟨⟨⟨q₁, q₂⟩, q₃⟩, ⟨⟨j₁, j₂⟩, j₃⟩⟩ ⟨⟨⟨q₁', q₂'⟩, q₃'⟩, ⟨⟨j₁', j₂'⟩, j₃'⟩⟩
      simp only [re, Matrix.coe_reindexAlgEquiv, reindex_apply, submatrix_apply, tripleKron,
        kronecker_apply, Matrix.one_apply, e, tripleRegroupEquiv, Prod.mk.injEq]
      by_cases h1 : j₁ = j₁' <;> by_cases h2 : j₂ = j₂' <;> by_cases h3 : j₃ = j₃' <;>
        simp [h1, h2, h3]
    have h1 : re 1 = (1 : Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ) ⊗ₖ
        (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
      rw [map_one, one_kronecker_one]
    have hB_r : re B_ext =
        (-tripleKron sigmaY sigmaY sigmaX) ⊗ₖ (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
      change re (-tripleKron SY₁ SY₂ SX₃) = _
      rw [map_neg, hK]; ext p q; simp
    have hC_r : re C_ext =
        (-tripleKron sigmaX sigmaY sigmaY) ⊗ₖ (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
      change re (-tripleKron SX₁ SY₂ SY₃) = _
      rw [map_neg, hK]; ext p q; simp
    rw [hmul, map_smul, smul_kronecker]
    congr 1
    rw [map_mul, map_mul, map_add, map_add, map_add, h1, hK sigmaX sigmaX sigmaX, hB_r, hC_r]
    simp only [← add_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
  have hreg_err : ‖(WithLp.toLp 2 (((pureState ghzState ⊗ₖ
      (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ)) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) :
      EuclideanSpace ℂ (((Bool × Bool) × Bool) × ((J₁ × J₂) × J₃)))‖ ≤ (δA + δB + δC) / 2 := by
    rw [← hP_reindex]
    have hcomp : ((re (PA * PB * PC) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) =
        ((PA * PB * PC - 1) *ᵥ ψ_ext.ofLp) ∘ e.symm := by
      ext q
      simp only [Pi.sub_apply, Function.comp_apply, sub_mulVec, one_mulVec]
      congr 1
      simp only [re, Matrix.coe_reindexAlgEquiv, mulVec, dotProduct, reindex_apply,
        submatrix_apply, ψ_reg, Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun p => (PA * PB * PC) (e.symm q) p * ψ_ext.ofLp p)
    have hnorm_eq : ‖(WithLp.toLp 2 ((re (PA * PB * PC) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) :
        EuclideanSpace ℂ (((Bool × Bool) × Bool) × ((J₁ × J₂) × J₃)))‖ =
        φ_ext.norm (PA * PB * PC - 1) := by
      rw [AlgState.norm_vector, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; simp_rw [hcomp]
      exact Equiv.sum_comp e.symm (fun p => ‖((PA * PB * PC - 1) *ᵥ ψ_ext.ofLp) p‖ ^ 2)
    rw [hnorm_eq]; exact hP_err
  obtain ⟨ψ', hψ'_norm, hψ'_close⟩ :=
    exists_ancilla_of_norm_pureState_kronecker_sub_le ghzState norm_ghzState
      ψ_reg hψ_reg_norm hreg_err
  refine ⟨ψ', hψ'_norm, ?_⟩
  have hdist_eq : ‖ghzTargetState ψ' - ψ_ext‖ = ‖prodState ghzState ψ' - ψ_reg‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp e (fun q => ‖(prodState ghzState ψ' - ψ_reg).ofLp q‖ ^ 2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖(prodState ghzState ψ').ofLp (e p) - ψ_ext.ofLp p‖ ^ 2 =
      ‖(prodState ghzState ψ').ofLp (e p) - ψ_ext.ofLp (e.symm (e p))‖ ^ 2
    rw [e.symm_apply_apply]
  rw [hdist_eq]; linarith

private theorem ghz_binary_rigidity {ε : ℝ}
    {κ₁ κ₂ κ₃ : Type} [Fintype κ₁] [DecidableEq κ₁]
    [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    (ψ : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)) (hψ : ‖ψ‖ = 1)
    {X₁ Y₁ : Matrix κ₁ κ₁ ℂ} {X₂ Y₂ : Matrix κ₂ κ₂ ℂ} {X₃ Y₃ : Matrix κ₃ κ₃ ℂ}
    (hX₁ : IsBinaryObs X₁) (hY₁ : IsBinaryObs Y₁) (hX₂ : IsBinaryObs X₂)
    (hY₂ : IsBinaryObs Y₂) (hX₃ : IsBinaryObs X₃) (hY₃ : IsBinaryObs Y₃)
    (hG : 1 - 2 * ε ≤ (star ψ.ofLp ⬝ᵥ (ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ *ᵥ ψ.ofLp)).re) :
    ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
      (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
      (W₁ : Matrix (Bool × J₁) κ₁ ℂ) (W₂ : Matrix (Bool × J₂) κ₂ ℂ)
      (W₃ : Matrix (Bool × J₃) κ₃ ℂ) (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
      IsMatrixIsometry W₁ ∧ IsMatrixIsometry W₂ ∧ IsMatrixIsometry W₃ ∧
      ‖ψ'‖ = 1 ∧
      ‖ghzTargetState ψ' - WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ψ.ofLp)‖ ≤ 92 * Real.sqrt ε ∧
      W₁ * Y₁ = (sigmaY ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁ ∧
      W₂ * Y₂ = (sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂ ∧
      W₃ * Y₃ = (sigmaY ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) * W₃ ∧
      ‖(WithLp.toLp 2 (tripleKron (W₁ * X₁ - (sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) * W₁) W₂ W₃ *ᵥ
        ψ.ofLp) : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤
        16 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * X₂ - (sigmaX ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) * W₂) W₃ *ᵥ
        ψ.ofLp) : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤
        16 * Real.sqrt ε ∧
      ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * X₃ - (sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) * W₃) *ᵥ
        ψ.ofLp) : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤
        16 * Real.sqrt ε := by
  let φ := AlgState.vector ψ hψ
  let A := tripleKron X₁ X₂ X₃
  let B := -tripleKron Y₁ Y₂ X₃
  let C := -tripleKron X₁ Y₂ Y₃
  let D := -tripleKron Y₁ X₂ Y₃
  have hA_bin : IsBinaryObs A := (hX₁.kronecker hX₂).kronecker hX₃
  have hB_bin : IsBinaryObs B :=
    ⟨((hY₁.kronecker hY₂).kronecker hX₃).1.neg,
      by simpa only [B, neg_mul_neg, tripleKron] using ((hY₁.kronecker hY₂).kronecker hX₃).2⟩
  have hC_bin : IsBinaryObs C :=
    ⟨((hX₁.kronecker hY₂).kronecker hY₃).1.neg,
      by simpa only [C, neg_mul_neg, tripleKron] using ((hX₁.kronecker hY₂).kronecker hY₃).2⟩
  have hD_bin : IsBinaryObs D :=
    ⟨((hY₁.kronecker hX₂).kronecker hY₃).1.neg,
      by simpa only [D, neg_mul_neg, tripleKron] using ((hY₁.kronecker hX₂).kronecker hY₃).2⟩
  have hre_le_one : ∀ {M}, IsBinaryObs M → (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re ≤ 1 := by
    intro M hM
    have h := φ.norm_sub_sq_eq_of_mul_self hM.isSelfAdjoint (IsSelfAdjoint.one _) hM.2
      (Matrix.mul_one 1)
    rw [Matrix.mul_one, AlgState.vector_apply] at h
    nlinarith [sq_nonneg (φ.norm (M - 1))]
  have hG_re : 1 - 2 * ε ≤ ((star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)).re + (star ψ.ofLp ⬝ᵥ (B *ᵥ ψ.ofLp)).re +
      (star ψ.ofLp ⬝ᵥ (C *ᵥ ψ.ofLp)).re + (star ψ.ofLp ⬝ᵥ (D *ᵥ ψ.ofLp)).re) / 4 := by
    have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
    have hG_eq : ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ = ((4⁻¹ : ℝ) : ℂ) • (A + B + C + D) := by
      simp only [ghzOperator, h4, A, B, C, D, sub_eq_add_neg]
    rw [hG_eq, smul_mulVec, add_mulVec, add_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
      dotProduct_add, dotProduct_add, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.add_re, Complex.add_re, Complex.add_re] at hG
    linarith
  have hstab_err : ∀ {M}, IsBinaryObs M →
      1 - 8 * ε ≤ (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re → φ.norm (M - 1) ≤ 4 * Real.sqrt ε := by
    intro M hM hle
    calc φ.norm (M - 1) ≤ Real.sqrt (2 * (8 * ε)) := norm_sub_one_le_of_re_ge ψ hψ hM hle
      _ = Real.sqrt (4 ^ 2 * ε) := by ring_nf
      _ = 4 * Real.sqrt ε := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hA_err : φ.norm (A - 1) ≤ 4 * Real.sqrt ε :=
    hstab_err hA_bin (by linarith [hre_le_one hB_bin, hre_le_one hC_bin, hre_le_one hD_bin])
  have hB_err : φ.norm (B - 1) ≤ 4 * Real.sqrt ε :=
    hstab_err hB_bin (by linarith [hre_le_one hA_bin, hre_le_one hC_bin, hre_le_one hD_bin])
  have hC_err : φ.norm (C - 1) ≤ 4 * Real.sqrt ε :=
    hstab_err hC_bin (by linarith [hre_le_one hA_bin, hre_le_one hB_bin, hre_le_one hD_bin])
  have hD_err : φ.norm (D - 1) ≤ 4 * Real.sqrt ε :=
    hstab_err hD_bin (by linarith [hre_le_one hA_bin, hre_le_one hB_bin, hre_le_one hC_bin])
  have hT_bin₁ : ∀ {M : Matrix κ₁ κ₁ ℂ}, IsBinaryObs M →
      IsBinaryObs (tripleOp1 (ι₂ := κ₂) (ι₃ := κ₃) M) :=
    fun hM => (hM.kronecker isBinaryObs_one).kronecker isBinaryObs_one
  have hT_bin₂ : ∀ {M : Matrix κ₂ κ₂ ℂ}, IsBinaryObs M →
      IsBinaryObs (tripleOp2 (ι₁ := κ₁) (ι₃ := κ₃) M) :=
    fun hM => (isBinaryObs_one.kronecker hM).kronecker isBinaryObs_one
  have hT_bin₃ : ∀ {M : Matrix κ₃ κ₃ ℂ}, IsBinaryObs M →
      IsBinaryObs (tripleOp3 (ι₁ := κ₁) (ι₂ := κ₂) M) :=
    fun hM => (isBinaryObs_one.kronecker isBinaryObs_one).kronecker hM
  have hmul123 : ∀ (M₁ : Matrix κ₁ κ₁ ℂ) (M₂ : Matrix κ₂ κ₂ ℂ) (M₃ : Matrix κ₃ κ₃ ℂ),
      tripleOp1 M₁ * tripleOp2 M₂ * tripleOp3 M₃ = tripleKron M₁ M₂ M₃ := fun M₁ M₂ M₃ => by
    change tripleKron M₁ 1 1 * tripleKron 1 M₂ 1 * tripleKron 1 1 M₃ = tripleKron M₁ M₂ M₃
    simp only [tripleKron_mul_tripleKron, Matrix.mul_one, Matrix.one_mul]
  have hmul213 : ∀ (M₁ : Matrix κ₁ κ₁ ℂ) (M₂ : Matrix κ₂ κ₂ ℂ) (M₃ : Matrix κ₃ κ₃ ℂ),
      tripleOp2 M₂ * tripleOp1 M₁ * tripleOp3 M₃ = tripleKron M₁ M₂ M₃ := fun M₁ M₂ M₃ => by
    rw [(commute_tripleOp1_tripleOp2 M₁ M₂).eq.symm, hmul123]
  have hmul312 : ∀ (M₁ : Matrix κ₁ κ₁ ℂ) (M₂ : Matrix κ₂ κ₂ ℂ) (M₃ : Matrix κ₃ κ₃ ℂ),
      tripleOp3 M₃ * tripleOp1 M₁ * tripleOp2 M₂ = tripleKron M₁ M₂ M₃ := fun M₁ M₂ M₃ => by
    rw [(commute_tripleOp1_tripleOp3 M₁ M₃).eq.symm, Matrix.mul_assoc,
      (commute_tripleOp2_tripleOp3 M₂ M₃).eq.symm, ← Matrix.mul_assoc, hmul123]
  have hanti₁ : φ.norm (tripleOp1 (Y₁ * X₁ + X₁ * Y₁)) ≤ 16 * Real.sqrt ε := by
    rw [← tripleOp1Hom_apply, map_add, map_mul, map_mul, tripleOp1Hom_apply, tripleOp1Hom_apply]
    have h := ghz_anticomm_aux φ (δ := 4 * Real.sqrt ε) (hT_bin₁ hX₁) (hT_bin₁ hY₁)
      (hT_bin₂ hX₂) (hT_bin₂ hY₂) (hT_bin₃ hX₃)
      (commute_tripleOp1_tripleOp2 _ _) (commute_tripleOp1_tripleOp3 _ _)
      (commute_tripleOp1_tripleOp2 _ _) (commute_tripleOp1_tripleOp3 _ _)
      (commute_tripleOp2_tripleOp3 _ _) (commute_tripleOp2_tripleOp3 _ _)
      (by rw [hmul123]; exact hA_err) (by rw [neg_mul, neg_mul, hmul123]; exact hB_err)
      (by rw [neg_mul, neg_mul, hmul123]; exact hC_err)
      (by rw [neg_mul, neg_mul, hmul123]; exact hD_err)
    linarith
  have hanti₂ : φ.norm (tripleOp2 (Y₂ * X₂ + X₂ * Y₂)) ≤ 16 * Real.sqrt ε := by
    rw [← tripleOp2Hom_apply, map_add, map_mul, map_mul, tripleOp2Hom_apply, tripleOp2Hom_apply]
    have h := ghz_anticomm_aux φ (δ := 4 * Real.sqrt ε) (hT_bin₂ hX₂) (hT_bin₂ hY₂)
      (hT_bin₁ hX₁) (hT_bin₁ hY₁) (hT_bin₃ hX₃)
      (commute_tripleOp1_tripleOp2 _ _).symm (commute_tripleOp2_tripleOp3 _ _)
      (commute_tripleOp1_tripleOp2 _ _).symm (commute_tripleOp2_tripleOp3 _ _)
      (commute_tripleOp1_tripleOp3 _ _) (commute_tripleOp1_tripleOp3 _ _)
      (by rw [hmul213]; exact hA_err) (by rw [neg_mul, neg_mul, hmul213]; exact hB_err)
      (by rw [neg_mul, neg_mul, hmul213]; exact hD_err)
      (by rw [neg_mul, neg_mul, hmul213]; exact hC_err)
    linarith
  have hanti₃ : φ.norm (tripleOp3 (Y₃ * X₃ + X₃ * Y₃)) ≤ 16 * Real.sqrt ε := by
    rw [← tripleOp3Hom_apply, map_add, map_mul, map_mul, tripleOp3Hom_apply, tripleOp3Hom_apply]
    have h := ghz_anticomm_aux φ (δ := 4 * Real.sqrt ε) (hT_bin₃ hX₃) (hT_bin₃ hY₃)
      (hT_bin₁ hX₁) (hT_bin₁ hY₁) (hT_bin₂ hX₂)
      (commute_tripleOp1_tripleOp3 _ _).symm (commute_tripleOp2_tripleOp3 _ _).symm
      (commute_tripleOp1_tripleOp3 _ _).symm (commute_tripleOp2_tripleOp3 _ _).symm
      (commute_tripleOp1_tripleOp2 _ _) (commute_tripleOp1_tripleOp2 _ _)
      (by rw [hmul312]; exact hA_err) (by rw [neg_mul, neg_mul, hmul312]; exact hD_err)
      (by rw [neg_mul, neg_mul, hmul312]; exact hB_err)
      (by rw [neg_mul, neg_mul, hmul312]; exact hC_err)
    linarith
  obtain ⟨J₁, _, _, W₁, hW₁_iso, hW₁_Y, hW₁_X⟩ := exists_singleQubit_isometry hX₁ hY₁
  obtain ⟨J₂, _, _, W₂, hW₂_iso, hW₂_Y, hW₂_X⟩ := exists_singleQubit_isometry hX₂ hY₂
  obtain ⟨J₃, _, _, W₃, hW₃_iso, hW₃_Y, hW₃_X⟩ := exists_singleQubit_isometry hX₃ hY₃
  let SX₁ := sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ); let SY₁ := sigmaY ⊗ₖ (1 : Matrix J₁ J₁ ℂ)
  let SX₂ := sigmaX ⊗ₖ (1 : Matrix J₂ J₂ ℂ); let SY₂ := sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ)
  let SX₃ := sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ); let SY₃ := sigmaY ⊗ₖ (1 : Matrix J₃ J₃ ℂ)
  let φ₁ := φ.comap (tripleOp1Hom (ι₂ := κ₂) (ι₃ := κ₃)) (OrderHomClass.mono _)
  let φ₂ := φ.comap (tripleOp2Hom (ι₁ := κ₁) (ι₃ := κ₃)) (OrderHomClass.mono _)
  let φ₃ := φ.comap (tripleOp3Hom (ι₁ := κ₁) (ι₂ := κ₂)) (OrderHomClass.mono _)
  have hX₁_inter : ‖(WithLp.toLp 2 (tripleKron (W₁ * X₁ - SX₁ * W₁) W₂ W₃ *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
    let D₁ := W₁ * X₁ - SX₁ * W₁
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (tripleKron D₁ W₂ W₃ *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
    have hsq : ‖(WithLp.toLp 2 (tripleKron D₁ W₂ W₃ *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ^ 2 =
          (φ₁ (D₁ᴴ * D₁)).re := by
      rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
        tripleKron_mul_tripleKron, hW₂_iso, hW₃_iso]
      simp only [φ₁, φ, AlgState.comap_apply, AlgState.vector_apply, tripleOp1Hom_apply,
        tripleOp1_eq_tripleKron]
    have hval := hW₁_X φ₁; dsimp only at hval
    rw [hval, AlgState.norm_comap, tripleOp1Hom_apply] at hsq
    exact le_of_sq_le_half_sq (norm_nonneg _) (by positivity) hsq hanti₁ (φ.norm_nonneg _)
  have hX₂_inter : ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * X₂ - SX₂ * W₂) W₃ *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
    let D₂ := W₂ * X₂ - SX₂ * W₂
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (tripleKron W₁ D₂ W₃ *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
    have hsq : ‖(WithLp.toLp 2 (tripleKron W₁ D₂ W₃ *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ^ 2 =
          (φ₂ (D₂ᴴ * D₂)).re := by
      rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
        tripleKron_mul_tripleKron, hW₁_iso, hW₃_iso]
      simp only [φ₂, φ, AlgState.comap_apply, AlgState.vector_apply, tripleOp2Hom_apply,
        tripleOp2_eq_tripleKron]
    have hval := hW₂_X φ₂; dsimp only at hval
    rw [hval, AlgState.norm_comap, tripleOp2Hom_apply] at hsq
    exact le_of_sq_le_half_sq (norm_nonneg _) (by positivity) hsq hanti₂ (φ.norm_nonneg _)
  have hX₃_inter : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * X₃ - SX₃ * W₃) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
    let D₃ := W₃ * X₃ - SX₃ * W₃
    have h3 := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
      (WithLp.toLp 2 (tripleKron W₁ W₂ D₃ *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))))
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h3
    have hsq : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ D₃ *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ^ 2 =
          (φ₃ (D₃ᴴ * D₃)).re := by
      rw [← h3, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
        tripleKron_mul_tripleKron, hW₁_iso, hW₂_iso]
      simp only [φ₃, φ, AlgState.comap_apply, AlgState.vector_apply, tripleOp3Hom_apply,
        tripleOp3_eq_tripleKron]
    have hval := hW₃_X φ₃; dsimp only at hval
    rw [hval, AlgState.norm_comap, tripleOp3Hom_apply] at hsq
    exact le_of_sq_le_half_sq (norm_nonneg _) (by positivity) hsq hanti₃ (φ.norm_nonneg _)
  let ψ_ext : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)) :=
    WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ψ.ofLp)
  have hψ_ext_norm : ‖ψ_ext‖ = 1 := by
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.tripleKron hW₁_iso hW₂_iso hW₃_iso), hψ]
  let φ_ext := AlgState.vector ψ_ext hψ_ext_norm
  have hnorm_iso : ∀ M : Matrix ((κ₁ × κ₂) × κ₃) ((κ₁ × κ₂) × κ₃) ℂ,
      ‖(WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ * M) *ᵥ ψ.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ = φ.norm M := fun M => by
    rw [← mulVec_mulVec, Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
      (IsMatrixIsometry.tripleKron hW₁_iso hW₂_iso hW₃_iso), AlgState.norm_vector]
  have hnorm_U : ∀ {U₁ : Matrix (Bool × J₁) (Bool × J₁) ℂ}
      {U₂ : Matrix (Bool × J₂) (Bool × J₂) ℂ} {U₃ : Matrix (Bool × J₃) (Bool × J₃) ℂ},
      IsBinaryObs U₁ → IsBinaryObs U₂ → IsBinaryObs U₃ →
      ∀ (v : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))),
      ‖(WithLp.toLp 2 (tripleKron U₁ U₂ U₃ *ᵥ v.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ = ‖v‖ :=
    fun hU₁ hU₂ hU₃ v =>
      Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
        (IsMatrixIsometry.tripleKron
          (IsMatrixIsometry.of_mem_unitaryGroup hU₁.mem_unitaryGroup)
          (IsMatrixIsometry.of_mem_unitaryGroup hU₂.mem_unitaryGroup)
          (IsMatrixIsometry.of_mem_unitaryGroup hU₃.mem_unitaryGroup)) v
  have hSX₁_bin : IsBinaryObs SX₁ := isBinaryObs_sigmaX.kronecker isBinaryObs_one
  have hSY₁_bin : IsBinaryObs SY₁ := isBinaryObs_sigmaY.kronecker isBinaryObs_one
  have hSX₂_bin : IsBinaryObs SX₂ := isBinaryObs_sigmaX.kronecker isBinaryObs_one
  have hSY₂_bin : IsBinaryObs SY₂ := isBinaryObs_sigmaY.kronecker isBinaryObs_one
  have hSY₃_bin : IsBinaryObs SY₃ := isBinaryObs_sigmaY.kronecker isBinaryObs_one
  have hA_ext_err : φ_ext.norm (tripleKron SX₁ SX₂ SX₃ - 1) ≤ 52 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (WithLp.toLp 2 ((tripleKron SX₁ SX₂ SX₃ - 1) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))) =
        WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((A - 1) *ᵥ ψ.ofLp)) -
        WithLp.toLp 2 (tripleKron (W₁ * X₁ - SX₁ * W₁) W₂ W₃ *ᵥ (tripleKron 1 X₂ X₃ *ᵥ ψ.ofLp)) -
        WithLp.toLp 2 (tripleKron SX₁ 1 1 *ᵥ
          (tripleKron W₁ (W₂ * X₂ - SX₂ * W₂) W₃ *ᵥ (tripleKron 1 1 X₃ *ᵥ ψ.ofLp))) -
        WithLp.toLp 2 (tripleKron SX₁ SX₂ 1 *ᵥ (tripleKron W₁ W₂ (W₃ * X₃ -
          SX₃ * W₃) *ᵥ ψ.ofLp)) := by
      ext p
      simp only [WithLp.ofLp_sub]
      exact congrFun (by
        simp only [ψ_ext, A, mulVec_mulVec]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          tripleKron_mul_tripleKron, tripleKron_sub_left, tripleKron_sub_mid,
          tripleKron_sub_right, sub_mulVec]; abel) p
    rw [hvec]
    have h1 : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((A - 1) *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 4 * Real.sqrt ε := by
      rw [mulVec_mulVec, hnorm_iso]; exact hA_err
    have h2 : ‖(WithLp.toLp 2 (tripleKron (W₁ * X₁ -
      SX₁ * W₁) W₂ W₃ *ᵥ (tripleKron 1 X₂ X₃ *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
      rw [norm_tripleKron_right_unitary_eq _ _ _ 1 X₂ X₃ (by rw [Matrix.mul_one])
        (conj_iso_mul_bin hW₂_iso hX₂) (conj_iso_mul_bin hW₃_iso hX₃)]; exact hX₁_inter
    have h3 : ‖(WithLp.toLp 2 (tripleKron SX₁ 1 1 *ᵥ (tripleKron W₁ (W₂ * X₂ - SX₂ * W₂) W₃ *ᵥ
        (tripleKron 1 1 X₃ *ᵥ ψ.ofLp))) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
      rw [hnorm_U hSX₁_bin isBinaryObs_one isBinaryObs_one
        (WithLp.toLp 2 (tripleKron W₁ (W₂ * X₂ - SX₂ * W₂) W₃ *ᵥ (tripleKron 1 1 X₃ *ᵥ ψ.ofLp))),
        norm_tripleKron_right_unitary_eq _ _ _ 1 1 X₃ (by rw [Matrix.mul_one])
          (by rw [Matrix.mul_one]) (conj_iso_mul_bin hW₃_iso hX₃)]; exact hX₂_inter
    have h4 : ‖(WithLp.toLp 2 (tripleKron SX₁ SX₂ 1 *ᵥ
        (tripleKron W₁ W₂ (W₃ * X₃ - SX₃ * W₃) *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
      rw [hnorm_U hSX₁_bin hSX₂_bin isBinaryObs_one
        (WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * X₃ - SX₃ * W₃) *ᵥ ψ.ofLp))]; exact hX₃_inter
    have := norm_sub_le (WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((A - 1) *ᵥ ψ.ofLp)) -
      WithLp.toLp 2 (tripleKron (W₁ * X₁ - SX₁ * W₁) W₂ W₃ *ᵥ (tripleKron 1 X₂ X₃ *ᵥ ψ.ofLp)) -
      WithLp.toLp 2 (tripleKron SX₁ 1 1 *ᵥ (tripleKron W₁ (W₂ * X₂ - SX₂ * W₂) W₃ *ᵥ
        (tripleKron 1 1 X₃ *ᵥ ψ.ofLp))) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleKron SX₁ SX₂ 1 *ᵥ (tripleKron W₁ W₂ (W₃ * X₃ - SX₃ * W₃) *ᵥ ψ.ofLp)))
    have := norm_sub_le (WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((A - 1) *ᵥ ψ.ofLp)) -
      WithLp.toLp 2 (tripleKron (W₁ * X₁ - SX₁ * W₁) W₂ W₃ *ᵥ (tripleKron 1 X₂ X₃ *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleKron SX₁ 1 1 *ᵥ (tripleKron W₁ (W₂ * X₂ - SX₂ * W₂) W₃ *ᵥ
        (tripleKron 1 1 X₃ *ᵥ ψ.ofLp))))
    have := norm_sub_le (WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((A -
      1) *ᵥ ψ.ofLp)) : EuclideanSpace ℂ _)
      (WithLp.toLp 2 (tripleKron (W₁ * X₁ - SX₁ * W₁) W₂ W₃ *ᵥ (tripleKron 1 X₂ X₃ *ᵥ ψ.ofLp)))
    linarith
  have hB_ext_err : φ_ext.norm (-tripleKron SY₁ SY₂ SX₃ - 1) ≤ 20 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (WithLp.toLp 2 ((-tripleKron SY₁ SY₂ SX₃ - 1) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))) =
        WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((B - 1) *ᵥ ψ.ofLp)) +
        WithLp.toLp 2 (tripleKron SY₁ SY₂ 1 *ᵥ (tripleKron W₁ W₂ (W₃ * X₃ -
          SX₃ * W₃) *ᵥ ψ.ofLp)) := by
      ext p
      simp only [WithLp.ofLp_add]
      exact congrFun (by
        simp only [ψ_ext, B, mulVec_mulVec]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.one_mul, Matrix.mul_one, tripleKron_mul_tripleKron, tripleKron_sub_right,
          sub_mulVec, neg_mulVec]
        rw [hW₁_Y, hW₂_Y]; abel) p
    rw [hvec]
    have h1 : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((B - 1) *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 4 * Real.sqrt ε := by
      rw [mulVec_mulVec, hnorm_iso]; exact hB_err
    have h2 : ‖(WithLp.toLp 2 (tripleKron SY₁ SY₂ 1 *ᵥ (tripleKron W₁ W₂ (W₃ * X₃ -
      SX₃ * W₃) *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
      rw [hnorm_U hSY₁_bin hSY₂_bin isBinaryObs_one
        (WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * X₃ - SX₃ * W₃) *ᵥ ψ.ofLp))]; exact hX₃_inter
    exact (norm_add_le _ _).trans (by linarith)
  have hC_ext_err : φ_ext.norm (-tripleKron SX₁ SY₂ SY₃ - 1) ≤ 20 * Real.sqrt ε := by
    rw [AlgState.norm_vector]
    have hvec : (WithLp.toLp 2 ((-tripleKron SX₁ SY₂ SY₃ - 1) *ᵥ ψ_ext.ofLp) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃))) =
        WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((C - 1) *ᵥ ψ.ofLp)) +
        WithLp.toLp 2 (tripleKron 1 SY₂ SY₃ *ᵥ (tripleKron (W₁ * X₁ -
          SX₁ * W₁) W₂ W₃ *ᵥ ψ.ofLp)) := by
      ext p
      simp only [WithLp.ofLp_add]
      exact congrFun (by
        simp only [ψ_ext, C, mulVec_mulVec]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.one_mul, Matrix.mul_one, tripleKron_mul_tripleKron, tripleKron_sub_left,
          sub_mulVec, neg_mulVec]
        rw [hW₂_Y, hW₃_Y]; abel) p
    rw [hvec]
    have h1 : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ((C - 1) *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 4 * Real.sqrt ε := by
      rw [mulVec_mulVec, hnorm_iso]; exact hC_err
    have h2 : ‖(WithLp.toLp 2 (tripleKron 1 SY₂ SY₃ *ᵥ (tripleKron (W₁ * X₁ -
      SX₁ * W₁) W₂ W₃ *ᵥ ψ.ofLp)) :
        EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ 16 * Real.sqrt ε := by
      rw [hnorm_U isBinaryObs_one hSY₂_bin hSY₃_bin
        (WithLp.toLp 2 (tripleKron (W₁ * X₁ - SX₁ * W₁) W₂ W₃ *ᵥ ψ.ofLp))]; exact hX₁_inter
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨ψ', hψ'_norm, hψ'_close⟩ :=
    exists_ancilla_of_ghz_stabilizer_errors ψ_ext hψ_ext_norm hA_ext_err hB_ext_err hC_ext_err
  exact ⟨J₁, J₂, J₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, W₁, W₂, W₃, ψ', hW₁_iso, hW₂_iso, hW₃_iso, hψ'_norm,
    hψ'_close.trans (by linarith), hW₁_Y, hW₂_Y, hW₃_Y, hX₁_inter, hX₂_inter, hX₃_inter⟩

private theorem compress_dilate_fac {κ J : Type} [Fintype κ] [DecidableEq κ]
    [Fintype J] (M : POVM Bool κ) (W : Matrix (Bool × J) (κ × Bool) ℂ)
    (T : Matrix (Bool × J) (Bool × J) ℂ) (hW : IsMatrixIsometry W) :
    M.observable - (W * ancillaEmbed (ι := κ) false)ᴴ * T * (W * ancillaEmbed (ι := κ) false) =
      (ancillaEmbed (ι := κ) false)ᴴ * (Wᴴ * (W * (M.dilate false).observable - T * W)) *
        ancillaEmbed (ι := κ) false := by
  classical
  rw [← compress_dilate_observable M, Matrix.mul_sub, ← Matrix.mul_assoc Wᴴ W, hW,
    Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem isMatrixIsometry_comp_ancilla {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J]
    {W : Matrix (Bool × J) (κ × Bool) ℂ} (hW : IsMatrixIsometry W) :
    IsMatrixIsometry (W * ancillaEmbed (ι := κ) false) :=
  hW.comp (conjTranspose_ancillaEmbed_mul false)

private theorem op_isometric_of_dilate_intertwine₁ {ι₁ ι₂ ι₃ J₁ J₂ J₃ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (M : POVM Bool ι₁)
    (W₁ : Matrix (Bool × J₁) (ι₁ × Bool) ℂ) (W₂ : Matrix (Bool × J₂) (ι₂ × Bool) ℂ)
    (W₃ : Matrix (Bool × J₃) (ι₃ × Bool) ℂ) (T : Matrix (Bool × J₁) (Bool × J₁) ℂ)
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃) {δ : ℝ}
    (hδ : ‖(WithLp.toLp 2 (tripleKron (W₁ * (M.dilate false).observable - T * W₁) W₂ W₃ *ᵥ
      (tripleKron (ancillaEmbed false) (ancillaEmbed false) (ancillaEmbed false) *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ δ) :
    IsOpIsometric3₁ ψ δ M.observable T (W₁ * ancillaEmbed false) := by
  classical
  have hV₁ := isMatrixIsometry_comp_ancilla hW₁
  have hV₂ := isMatrixIsometry_comp_ancilla hW₂
  have hV₃ := isMatrixIsometry_comp_ancilla hW₃
  refine ⟨hV₁, ?_⟩
  let v : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)) :=
    WithLp.toLp 2 (tripleKron (W₁ * (M.dilate false).observable - T * W₁) W₂ W₃ *ᵥ
      (tripleKron (ancillaEmbed (ι := ι₁) false) (ancillaEmbed (ι := ι₂) false)
        (ancillaEmbed (ι := ι₃) false) *ᵥ ψ.ofLp))
  have htr : (WithLp.toLp 2 (tripleOp1 (ι₂ := ι₂) (ι₃ := ι₃)
      (M.observable - (W₁ * ancillaEmbed (ι := ι₁) false)ᴴ * T *
        (W₁ * ancillaEmbed (ι := ι₁) false)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) =
      WithLp.toLp 2 ((tripleKron (W₁ * ancillaEmbed (ι := ι₁) false)
        (W₂ * ancillaEmbed (ι := ι₂) false) (W₃ * ancillaEmbed (ι := ι₃) false))ᴴ *ᵥ v.ofLp) := by
    ext p; refine congrFun ?_ p
    rw [compress_dilate_fac M W₁ T hW₁]
    simp only [v, tripleOp1_eq_tripleKron, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron]
    have h2 : (W₂ * ancillaEmbed (ι := ι₂) false)ᴴ * (W₂ * ancillaEmbed (ι := ι₂) false) = 1 := hV₂
    have h3 : (W₃ * ancillaEmbed (ι := ι₃) false)ᴴ * (W₃ * ancillaEmbed (ι := ι₃) false) = 1 := hV₃
    simp only [Matrix.mul_assoc, conjTranspose_mul] at h2 h3 ⊢
    rw [h2, h3]
  rw [htr]
  exact (norm_conjTranspose_isometry_mulVec_le (IsMatrixIsometry.tripleKron hV₁ hV₂ hV₃) v).trans hδ

private theorem op_isometric_of_dilate_intertwine₂ {ι₁ ι₂ ι₃ J₁ J₂ J₃ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (M : POVM Bool ι₂)
    (W₁ : Matrix (Bool × J₁) (ι₁ × Bool) ℂ) (W₂ : Matrix (Bool × J₂) (ι₂ × Bool) ℂ)
    (W₃ : Matrix (Bool × J₃) (ι₃ × Bool) ℂ) (T : Matrix (Bool × J₂) (Bool × J₂) ℂ)
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃) {δ : ℝ}
    (hδ : ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * (M.dilate false).observable - T * W₂) W₃ *ᵥ
      (tripleKron (ancillaEmbed false) (ancillaEmbed false) (ancillaEmbed false) *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ δ) :
    IsOpIsometric3₂ ψ δ M.observable T (W₂ * ancillaEmbed false) := by
  classical
  have hV₁ := isMatrixIsometry_comp_ancilla hW₁
  have hV₂ := isMatrixIsometry_comp_ancilla hW₂
  have hV₃ := isMatrixIsometry_comp_ancilla hW₃
  refine ⟨hV₂, ?_⟩
  let v : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)) :=
    WithLp.toLp 2 (tripleKron W₁ (W₂ * (M.dilate false).observable - T * W₂) W₃ *ᵥ
      (tripleKron (ancillaEmbed (ι := ι₁) false) (ancillaEmbed (ι := ι₂) false)
        (ancillaEmbed (ι := ι₃) false) *ᵥ ψ.ofLp))
  have htr : (WithLp.toLp 2 (tripleOp2 (ι₁ := ι₁) (ι₃ := ι₃)
      (M.observable - (W₂ * ancillaEmbed (ι := ι₂) false)ᴴ * T *
        (W₂ * ancillaEmbed (ι := ι₂) false)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) =
      WithLp.toLp 2 ((tripleKron (W₁ * ancillaEmbed (ι := ι₁) false)
        (W₂ * ancillaEmbed (ι := ι₂) false) (W₃ * ancillaEmbed (ι := ι₃) false))ᴴ *ᵥ v.ofLp) := by
    ext p; refine congrFun ?_ p
    rw [compress_dilate_fac M W₂ T hW₂]
    simp only [v, tripleOp2_eq_tripleKron, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron]
    have h1 : (W₁ * ancillaEmbed (ι := ι₁) false)ᴴ * (W₁ * ancillaEmbed (ι := ι₁) false) = 1 := hV₁
    have h3 : (W₃ * ancillaEmbed (ι := ι₃) false)ᴴ * (W₃ * ancillaEmbed (ι := ι₃) false) = 1 := hV₃
    simp only [Matrix.mul_assoc, conjTranspose_mul] at h1 h3 ⊢
    rw [h1, h3]
  rw [htr]
  exact (norm_conjTranspose_isometry_mulVec_le (IsMatrixIsometry.tripleKron hV₁ hV₂ hV₃) v).trans hδ

private theorem op_isometric_of_dilate_intertwine₃ {ι₁ ι₂ ι₃ J₁ J₂ J₃ : Type}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) (M : POVM Bool ι₃)
    (W₁ : Matrix (Bool × J₁) (ι₁ × Bool) ℂ) (W₂ : Matrix (Bool × J₂) (ι₂ × Bool) ℂ)
    (W₃ : Matrix (Bool × J₃) (ι₃ × Bool) ℂ) (T : Matrix (Bool × J₃) (Bool × J₃) ℂ)
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃) {δ : ℝ}
    (hδ : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * (M.dilate false).observable - T * W₃) *ᵥ
      (tripleKron (ancillaEmbed false) (ancillaEmbed false) (ancillaEmbed false) *ᵥ ψ.ofLp)) :
      EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)))‖ ≤ δ) :
    IsOpIsometric3₃ ψ δ M.observable T (W₃ * ancillaEmbed false) := by
  classical
  have hV₁ := isMatrixIsometry_comp_ancilla hW₁
  have hV₂ := isMatrixIsometry_comp_ancilla hW₂
  have hV₃ := isMatrixIsometry_comp_ancilla hW₃
  refine ⟨hV₃, ?_⟩
  let v : EuclideanSpace ℂ (((Bool × J₁) × (Bool × J₂)) × (Bool × J₃)) :=
    WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * (M.dilate false).observable - T * W₃) *ᵥ
      (tripleKron (ancillaEmbed (ι := ι₁) false) (ancillaEmbed (ι := ι₂) false)
        (ancillaEmbed (ι := ι₃) false) *ᵥ ψ.ofLp))
  have htr : (WithLp.toLp 2 (tripleOp3 (ι₁ := ι₁) (ι₂ := ι₂)
      (M.observable - (W₃ * ancillaEmbed (ι := ι₃) false)ᴴ * T *
        (W₃ * ancillaEmbed (ι := ι₃) false)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) =
      WithLp.toLp 2 ((tripleKron (W₁ * ancillaEmbed (ι := ι₁) false)
        (W₂ * ancillaEmbed (ι := ι₂) false) (W₃ * ancillaEmbed (ι := ι₃) false))ᴴ *ᵥ v.ofLp) := by
    ext p; refine congrFun ?_ p
    rw [compress_dilate_fac M W₃ T hW₃]
    simp only [v, tripleOp3_eq_tripleKron, mulVec_mulVec, conjTranspose_tripleKron,
      tripleKron_mul_tripleKron]
    have h1 : (W₁ * ancillaEmbed (ι := ι₁) false)ᴴ * (W₁ * ancillaEmbed (ι := ι₁) false) = 1 := hV₁
    have h2 : (W₂ * ancillaEmbed (ι := ι₂) false)ᴴ * (W₂ * ancillaEmbed (ι := ι₂) false) = 1 := hV₂
    simp only [Matrix.mul_assoc, conjTranspose_mul] at h1 h2 ⊢
    rw [h1, h2]
  rw [htr]
  exact (norm_conjTranspose_isometry_mulVec_le (IsMatrixIsometry.tripleKron hV₁ hV₂ hV₃) v).trans hδ

/-- Soundness / self-testing of the GHZ test (`thm:ghz`, item 4): any strategy winning with
probability `≥ 1 - ε` is `O(√ε)`-isometric to `|GHZ⟩_{123} ⊗ |ψ'⟩` with `x, y` observables
`O(√ε)`-isometric to `σ_x, σ_y`. -/
theorem ghzGame_rigidity :
    ∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
        (S : ThreePlayerStrategy GHZQuestion GHZQuestion GHZQuestion Bool Bool Bool ι₁ ι₂ ι₃),
        1 - ε ≤ ghzGame.winProb S →
        ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
          (V₁ : Matrix (Bool × J₁) ι₁ ℂ) (V₂ : Matrix (Bool × J₂) ι₂ ℂ)
          (V₃ : Matrix (Bool × J₃) ι₃ ℂ)
          (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
          ‖ψ'‖ = 1 ∧
          IsStateIsometric3 S.state (ghzTargetState ψ') (C * Real.sqrt ε) V₁ V₂ V₃ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (S.meas₁ .x).observable
            (sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) V₁ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (S.meas₁ .y).observable
            (sigmaY ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) V₁ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (S.meas₂ .x).observable
            (sigmaX ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) V₂ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (S.meas₂ .y).observable
            (sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) V₂ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (S.meas₃ .x).observable
            (sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) V₃ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (S.meas₃ .y).observable
            (sigmaY ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) V₃ := by
  refine ⟨100, by norm_num, ?_⟩
  intro ε _hε ι₁ ι₂ ι₃ _ _ _ _ _ _ S hwin
  have hwin_d : 1 - ε ≤ ghzGame.winProb (S.dilate false false false) := by
    rwa [ghzGame.winProb_dilate]
  rw [ghzGame_winProb_eq] at hwin_d
  obtain ⟨J₁, J₂, J₃, _, _, _, _, _, _, W₁, W₂, W₃, ψ', hW₁, hW₂, hW₃, hψ', hstate,
    hW₁Y, hW₂Y, hW₃Y, hX₁, hX₂, hX₃⟩ := ghz_binary_rigidity (ε := ε)
    (S.dilate false false false).state (S.dilate false false false).norm_state
    (povm_projective_isBinaryObs _ (S.isProjective_meas₁_dilate false false false .x))
    (povm_projective_isBinaryObs _ (S.isProjective_meas₁_dilate false false false .y))
    (povm_projective_isBinaryObs _ (S.isProjective_meas₂_dilate false false false .x))
    (povm_projective_isBinaryObs _ (S.isProjective_meas₂_dilate false false false .y))
    (povm_projective_isBinaryObs _ (S.isProjective_meas₃_dilate false false false .x))
    (povm_projective_isBinaryObs _ (S.isProjective_meas₃_dilate false false false .y))
    (by linarith)
  have hE₁ : IsMatrixIsometry (ancillaEmbed (ι := ι₁) false) := conjTranspose_ancillaEmbed_mul false
  have hE₂ : IsMatrixIsometry (ancillaEmbed (ι := ι₂) false) := conjTranspose_ancillaEmbed_mul false
  have hE₃ : IsMatrixIsometry (ancillaEmbed (ι := ι₃) false) := conjTranspose_ancillaEmbed_mul false
  have hV₁ : IsMatrixIsometry (W₁ * ancillaEmbed false) := hW₁.comp hE₁
  have hV₂ : IsMatrixIsometry (W₂ * ancillaEmbed false) := hW₂.comp hE₂
  have hV₃ : IsMatrixIsometry (W₃ * ancillaEmbed false) := hW₃.comp hE₃
  rw [ThreePlayerStrategy.dilate_state, ThreePlayerStrategy.dilate_meas₁] at hX₁
  rw [ThreePlayerStrategy.dilate_state, ThreePlayerStrategy.dilate_meas₂] at hX₂
  rw [ThreePlayerStrategy.dilate_state, ThreePlayerStrategy.dilate_meas₃] at hX₃
  rw [ThreePlayerStrategy.dilate_meas₁] at hW₁Y
  rw [ThreePlayerStrategy.dilate_meas₂] at hW₂Y
  rw [ThreePlayerStrategy.dilate_meas₃] at hW₃Y
  refine ⟨J₁, J₂, J₃, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, W₁ * ancillaEmbed false, W₂ * ancillaEmbed false, W₃ * ancillaEmbed false,
    ψ', hψ', ⟨hV₁, hV₂, hV₃, ?_⟩,
    op_isometric_of_dilate_intertwine₁ S.state (S.meas₁ .x) W₁ W₂ W₃ _ hW₁ hW₂ hW₃
      (hX₁.trans (by linarith [Real.sqrt_nonneg ε])),
    ⟨hV₁, ?_⟩,
    op_isometric_of_dilate_intertwine₂ S.state (S.meas₂ .x) W₁ W₂ W₃ _ hW₁ hW₂ hW₃
      (hX₂.trans (by linarith [Real.sqrt_nonneg ε])),
    ⟨hV₂, ?_⟩,
    op_isometric_of_dilate_intertwine₃ S.state (S.meas₃ .x) W₁ W₂ W₃ _ hW₁ hW₂ hW₃
      (hX₃.trans (by linarith [Real.sqrt_nonneg ε])),
    ⟨hV₃, ?_⟩⟩
  · have hVst : tripleKron (W₁ * ancillaEmbed false) (W₂ * ancillaEmbed false)
        (W₃ * ancillaEmbed false) *ᵥ S.state.ofLp =
        tripleKron W₁ W₂ W₃ *ᵥ (S.dilate false false false).state.ofLp := by
      rw [ThreePlayerStrategy.dilate_state, mulVec_mulVec, tripleKron_mul_tripleKron]
    rw [hVst]; exact hstate.trans (by linarith [Real.sqrt_nonneg ε])
  · rw [compress_dilate_fac (S.meas₁ .y) W₁ _ hW₁, sub_eq_zero.mpr hW₁Y]
    simp only [Matrix.mul_zero, Matrix.zero_mul, tripleOp1_zero, zero_mulVec,
      WithLp.toLp_zero, norm_zero]; positivity
  · rw [compress_dilate_fac (S.meas₂ .y) W₂ _ hW₂, sub_eq_zero.mpr hW₂Y]
    simp only [Matrix.mul_zero, Matrix.zero_mul, tripleOp2_zero, zero_mulVec,
      WithLp.toLp_zero, norm_zero]; positivity
  · rw [compress_dilate_fac (S.meas₃ .y) W₃ _ hW₃, sub_eq_zero.mpr hW₃Y]
    simp only [Matrix.mul_zero, Matrix.zero_mul, tripleOp3_zero, zero_mulVec,
      WithLp.toLp_zero, norm_zero]; positivity

/-- Theorem 3 (`thm:ghz`, Miller–Shi 2012 Proposition 4): the three-player GHZ test has uniform
marginals over `{x, y}`, single-bit answers, completeness on arbitrary anti-commuting binary
observables, and `O(√ε)` self-testing rigidity. -/
theorem thm_ghz :
    (ghzGame.seed.map (fun r => (ghzGame.query r).1) =
        Cslib.Probability.PMF.uniformOfFintype GHZQuestion ∧
      ghzGame.seed.map (fun r => (ghzGame.query r).2.1) =
        Cslib.Probability.PMF.uniformOfFintype GHZQuestion ∧
      ghzGame.seed.map (fun r => (ghzGame.query r).2.2) =
        Cslib.Probability.PMF.uniformOfFintype GHZQuestion) ∧
    Fintype.card Bool = 2 ∧
    (∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
        [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
        {X₁ Y₁ : Matrix ι₁ ι₁ ℂ} {X₂ Y₂ : Matrix ι₂ ι₂ ℂ} {X₃ Y₃ : Matrix ι₃ ι₃ ℂ},
      IsAntiCommutingPair X₁ Y₁ → IsAntiCommutingPair X₂ Y₂ → IsAntiCommutingPair X₃ Y₃ →
      ∃ ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃), ‖ψ‖ = 1 ∧
        ghzOperator X₁ Y₁ X₂ Y₂ X₃ Y₃ *ᵥ ψ.ofLp = ψ.ofLp ∧
        ∃ S : ThreePlayerStrategy GHZQuestion GHZQuestion GHZQuestion Bool Bool Bool ι₁ ι₂ ι₃,
          S.state = ψ ∧ ghzGame.winProb S = 1) ∧
    (∃ C > 0, ∀ (ε : ℝ), 0 ≤ ε →
      ∀ {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [DecidableEq ι₁]
        [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
        (S : ThreePlayerStrategy GHZQuestion GHZQuestion GHZQuestion Bool Bool Bool ι₁ ι₂ ι₃),
        1 - ε ≤ ghzGame.winProb S →
        ∃ (J₁ J₂ J₃ : Type) (_ : Fintype J₁) (_ : DecidableEq J₁)
          (_ : Fintype J₂) (_ : DecidableEq J₂) (_ : Fintype J₃) (_ : DecidableEq J₃)
          (V₁ : Matrix (Bool × J₁) ι₁ ℂ) (V₂ : Matrix (Bool × J₂) ι₂ ℂ)
          (V₃ : Matrix (Bool × J₃) ι₃ ℂ)
          (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)),
          ‖ψ'‖ = 1 ∧
          IsStateIsometric3 S.state (ghzTargetState ψ') (C * Real.sqrt ε) V₁ V₂ V₃ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (S.meas₁ .x).observable
            (sigmaX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) V₁ ∧
          IsOpIsometric3₁ S.state (C * Real.sqrt ε) (S.meas₁ .y).observable
            (sigmaY ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) V₁ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (S.meas₂ .x).observable
            (sigmaX ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) V₂ ∧
          IsOpIsometric3₂ S.state (C * Real.sqrt ε) (S.meas₂ .y).observable
            (sigmaY ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) V₂ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (S.meas₃ .x).observable
            (sigmaX ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) V₃ ∧
          IsOpIsometric3₃ S.state (C * Real.sqrt ε) (S.meas₃ .y).observable
            (sigmaY ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) V₃) := by
  refine ⟨⟨ghzGame_marginal₁, ghzGame_marginal₂, ghzGame_marginal₃⟩, by decide, ?_,
    ghzGame_rigidity⟩
  intro ι₁ ι₂ ι₃ _ _ _ _ _ _ _ _ _ X₁ Y₁ X₂ Y₂ X₃ Y₃ h₁ h₂ h₃
  obtain ⟨ψ, hψ, heig, hwin⟩ := ghzGame_completeness h₁ h₂ h₃
  exact ⟨ψ, hψ, heig, _, rfl, hwin⟩

end Papers.arxiv_1802_04926
