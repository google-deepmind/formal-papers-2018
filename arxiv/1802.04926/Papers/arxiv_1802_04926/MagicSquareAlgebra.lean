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

public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Foundations.Quantum.PauliCompression
public import Papers.arxiv_1802_04926.Defs
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import CslibFrontier.Foundations.Quantum.Algebra.Expect
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Magic Square questions, observables, and two-qubit Pauli algebra

This module defines the six Magic Square line questions (`MSQuestion`), the two-player Magic
Square game (`msGame`), the extracted line observables (`msObs`), joint projective POVMs for
commuting binary observables (`povmOfCommutingObs`), and the reusable approximate Pauli-algebra
and two-qubit Pauli-compression lemmas (`ms_approx_pauli_relations`, `exists_twoQubit_isometry`)
shared between Theorem 4 (`thm:ms-rigid`) and Theorem 5 (`thm:3pauli`) of Ji, Leung, and Vidick,
*A three-player coherent state embezzlement game* (`arXiv:1802.04926`).

## Main definitions

* `MSQuestion`: the 6-element question set `{c₁, c₂, c₃, r₁, r₂, r₃}` (`eq:def-e-p`).
* `msGame`: the two-player Magic Square game with uniform queries over `MSQuestion × MSQuestion`
  and 2-bit answers in `Bool × Bool`.
* `msOperator`: the game operator `MS(X, Z)` of Theorem 4, item 3.
* `msObs`: the three binary observables extracted from a 4-outcome POVM on a row or column.
* `povmOfCommutingObs`: the 4-outcome projective POVM jointly measuring two commuting binary
  observables.
* `twoEPRTargetState`: the target state `|EPR⟩₁ ⊗ |EPR⟩₂ ⊗ |ψ'⟩` in player register order.

## Main results

* `ms_approx_pauli_relations`: reusable approximate Magic Square algebra lemma deriving `O(η)`
  commutation and anti-commutation relations from `η`-consistent row/column/partner observables.
* `exists_twoQubit_isometry`: two-qubit Pauli compression isometry from commuting `X₁, X₂` and
  commuting `Z₁, Z₂` binary observables via
  `Cslib.Quantum.exists_isometry_compress_intertwine_pauliFamily`.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.PCP
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Questions, derived line bits, and the Magic Square game -/

/-- The six row/column questions `Q = {c₁, c₂, c₃, r₁, r₂, r₃}` (`eq:def-e-p`). -/
inductive MSQuestion : Type
  | c1
  | c2
  | c3
  | r1
  | r2
  | r3
  deriving DecidableEq, Repr

instance : Fintype MSQuestion where
  elems := {.c1, .c2, .c3, .r1, .r2, .r3}
  complete q := by cases q <;> simp

instance : Nonempty MSQuestion := ⟨.r1⟩

/-- There are 6 questions in `MSQuestion`. -/
theorem card_msQuestion : Fintype.card MSQuestion = 6 := by decide

/-- Row question corresponding to row index `r : Fin 3`. -/
@[expose] def msRow : Fin 3 → MSQuestion
  | 0 => .r1
  | 1 => .r2
  | 2 => .r3

theorem msRow_zero : msRow 0 = .r1 := rfl
theorem msRow_one : msRow 1 = .r2 := rfl
theorem msRow_two : msRow 2 = .r3 := rfl

/-- Column question corresponding to column index `c : Fin 3`. -/
@[expose] def msCol : Fin 3 → MSQuestion
  | 0 => .c1
  | 1 => .c2
  | 2 => .c3

theorem msCol_zero : msCol 0 = .c1 := rfl
theorem msCol_one : msCol 1 = .c2 := rfl
theorem msCol_two : msCol 2 = .c3 := rfl

/-- The derived answer bit at position `k : Fin 3` along a Magic Square line `q` from the
player's 2-bit reply `a = (a₁, a₂)`. For `c₃`, the third entry is `-a₁ a₂` (negated XOR);
for all other lines it is `a₁ a₂` (XOR). -/
@[expose] def msLineBit (q : MSQuestion) (k : Fin 3) (a : Bool × Bool) : Bool :=
  match k with
  | 0 => a.1
  | 1 => a.2
  | 2 => if q = .c3 then !(xor a.1 a.2) else xor a.1 a.2

theorem msLineBit_zero (q : MSQuestion) (a : Bool × Bool) : msLineBit q 0 a = a.1 := rfl
theorem msLineBit_one (q : MSQuestion) (a : Bool × Bool) : msLineBit q 1 a = a.2 := rfl
theorem msLineBit_two (q : MSQuestion) (a : Bool × Bool) :
    msLineBit q 2 a = if q = .c3 then !(xor a.1 a.2) else xor a.1 a.2 := rfl

/-- Row index of a row question, or `none` for column questions. -/
@[expose] def msRowIdx : MSQuestion → Option (Fin 3)
  | .r1 => some 0
  | .r2 => some 1
  | .r3 => some 2
  | _ => none

/-- Column index of a column question, or `none` for row questions. -/
@[expose] def msColIdx : MSQuestion → Option (Fin 3)
  | .c1 => some 0
  | .c2 => some 1
  | .c3 => some 2
  | _ => none

theorem msRowIdx_eq_some_iff {q : MSQuestion} {r : Fin 3} :
    msRowIdx q = some r ↔ q = msRow r := by
  cases q <;> fin_cases r <;> decide

theorem msColIdx_eq_some_iff {q : MSQuestion} {c : Fin 3} :
    msColIdx q = some c ↔ q = msCol c := by
  cases q <;> fin_cases c <;> decide

theorem msColIdx_eq_none_of_msRowIdx_eq_some {q : MSQuestion} {r : Fin 3}
    (h : msRowIdx q = some r) : msColIdx q = none := by
  cases q <;> simp [msRowIdx, msColIdx] at h ⊢

theorem msRowIdx_or_msColIdx_ne_none (q : MSQuestion) :
    msRowIdx q ≠ none ∨ msColIdx q ≠ none := by
  cases q <;> decide

/-- Decidable Boolean form of the 2-player Magic Square acceptance predicate (`thm:ms-rigid`). -/
@[expose] def msAcceptsBool (q₁ q₂ : MSQuestion) (a b : Bool × Bool) : Bool :=
  if q₁ = q₂ then decide (a = b)
  else match msRowIdx q₁, msColIdx q₂ with
    | some r, some c => decide (msLineBit q₁ c a = msLineBit q₂ r b)
    | _, _ => match msColIdx q₁, msRowIdx q₂ with
      | some c, some r => decide (msLineBit q₁ r a = msLineBit q₂ c b)
      | _, _ => true

/-- Acceptance predicate of the 2-player Magic Square game (`thm:ms-rigid`): identical lines
must receive identical 2-bit answers; intersecting row/column pairs must agree on their shared
cell; non-intersecting distinct lines are automatically accepted. -/
@[expose] def msAccepts (q₁ q₂ : MSQuestion) (a b : Bool × Bool) : Prop :=
  msAcceptsBool q₁ q₂ a b = true

theorem msAccepts_self (q : MSQuestion) (a b : Bool × Bool) :
    msAccepts q q a b ↔ a = b := by
  simp [msAccepts, msAcceptsBool]

theorem msAccepts_of_row_col {q₁ q₂ : MSQuestion} {r c : Fin 3}
    (h1 : msRowIdx q₁ = some r) (h2 : msColIdx q₂ = some c) (a b : Bool × Bool) :
    msAccepts q₁ q₂ a b ↔ msLineBit q₁ c a = msLineBit q₂ r b := by
  have hne : q₁ ≠ q₂ := by
    rintro rfl
    have := msColIdx_eq_none_of_msRowIdx_eq_some h1
    rw [this] at h2; cases h2
  simp [msAccepts, msAcceptsBool, hne, h1, h2]

theorem msAccepts_of_col_row {q₁ q₂ : MSQuestion} {c r : Fin 3}
    (h1 : msColIdx q₁ = some c) (h2 : msRowIdx q₂ = some r) (a b : Bool × Bool) :
    msAccepts q₁ q₂ a b ↔ msLineBit q₁ r a = msLineBit q₂ c b := by
  have hne : q₁ ≠ q₂ := by
    rintro rfl
    have := msColIdx_eq_none_of_msRowIdx_eq_some h2
    rw [this] at h1; cases h1
  have hr1 : msRowIdx q₁ = none := by cases q₁ <;> simp [msColIdx, msRowIdx] at h1 ⊢
  simp [msAccepts, msAcceptsBool, hne, hr1, h1, h2]

theorem msAccepts_of_row_noncol {q₁ q₂ : MSQuestion} {r : Fin 3}
    (hq : q₁ ≠ q₂) (h1 : msRowIdx q₁ = some r) (h2 : msColIdx q₂ = none) (a b : Bool × Bool) :
    msAccepts q₁ q₂ a b := by
  have hc1 := msColIdx_eq_none_of_msRowIdx_eq_some h1
  simp [msAccepts, msAcceptsBool, hq, h1, h2, hc1]

theorem msAccepts_of_col_nonrow {q₁ q₂ : MSQuestion} {c : Fin 3}
    (hq : q₁ ≠ q₂) (h1 : msColIdx q₁ = some c) (h2 : msRowIdx q₂ = none) (a b : Bool × Bool) :
    msAccepts q₁ q₂ a b := by
  have hr1 : msRowIdx q₁ = none := by cases q₁ <;> simp [msColIdx, msRowIdx] at h1 ⊢
  simp [msAccepts, msAcceptsBool, hq, hr1, h1, h2]

theorem msAccepts_row_col (r c : Fin 3) (a b : Bool × Bool) :
    msAccepts (msRow r) (msCol c) a b ↔ msLineBit (msRow r) c a = msLineBit (msCol c) r b :=
  msAccepts_of_row_col (msRowIdx_eq_some_iff.mpr rfl) (msColIdx_eq_some_iff.mpr rfl) a b

theorem msAccepts_col_row (c r : Fin 3) (a b : Bool × Bool) :
    msAccepts (msCol c) (msRow r) a b ↔ msLineBit (msCol c) r a = msLineBit (msRow r) c b :=
  msAccepts_of_col_row (msColIdx_eq_some_iff.mpr rfl) (msRowIdx_eq_some_iff.mpr rfl) a b

instance (q₁ q₂ : MSQuestion) (a b : Bool × Bool) : Decidable (msAccepts q₁ q₂ a b) :=
  inferInstanceAs (Decidable (msAcceptsBool q₁ q₂ a b = true))

/-- The two-player Magic Square game `MS` of Theorem 4 (`thm:ms-rigid`), with uniform queries
over `MSQuestion × MSQuestion` and 2-bit answers in `Bool × Bool`. -/
noncomputable def msGame :
    TwoProverGame MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) where
  questions := Cslib.Probability.PMF.uniformOfFintype (MSQuestion × MSQuestion)
  accepts := msAccepts

/-- Question distribution of `msGame`. -/
theorem msGame_questions :
    msGame.questions = Cslib.Probability.PMF.uniformOfFintype (MSQuestion × MSQuestion) := by rfl

/-- Acceptance predicate of `msGame`. -/
theorem msGame_accepts (q₁ q₂ : MSQuestion) (a b : Bool × Bool) :
    msGame.accepts q₁ q₂ a b ↔ msAccepts q₁ q₂ a b := by rfl

instance (q₁ q₂ : MSQuestion) (a b : Bool × Bool) : Decidable (msGame.accepts q₁ q₂ a b) :=
  inferInstanceAs (Decidable (msAccepts q₁ q₂ a b))

/-- Player-2 (right-factor) `δ`-isometry of operators `R` and `S` on a bipartite state `ψ`:
`‖(I_A ⊗ (R - Vᴴ S V)) ψ‖ ≤ δ`. -/
@[expose] def IsOpIsometricRight {ιA ιB ιB' : Type*} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype ιB']
    (ψ : EuclideanSpace ℂ (ιA × ιB)) (δ : ℝ)
    (R : Matrix ιB ιB ℂ) (S : Matrix ιB' ιB' ℂ) (V : Matrix ιB' ιB ℂ) : Prop :=
  IsMatrixIsometry V ∧
    ‖(WithLp.toLp 2 (((1 : Matrix ιA ιA ℂ) ⊗ₖ (R - Vᴴ * S * V)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ (ιA × ιB))‖ ≤ δ

/-- The Magic Square game operator `MS(X, Z)` of Theorem 4, item 3. -/
noncomputable def msOperator {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X₁₁ Z₁₁ X₁₂ Z₁₂ : Matrix ι₁ ι₁ ℂ) (X₂₁ Z₂₁ X₂₂ Z₂₂ : Matrix ι₂ ι₂ ℂ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  ((2⁻¹ : ℂ) • (X₁₁ ⊗ₖ X₂₁ + Z₁₁ ⊗ₖ Z₂₁)) * ((2⁻¹ : ℂ) • (X₁₂ ⊗ₖ X₂₂ + Z₁₂ ⊗ₖ Z₂₂))

/-- Factorized formula for `msOperator`. -/
theorem msOperator_eq_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (X₁₁ Z₁₁ X₁₂ Z₁₂ : Matrix ι₁ ι₁ ℂ) (X₂₁ Z₂₁ X₂₂ Z₂₂ : Matrix ι₂ ι₂ ℂ) :
    msOperator X₁₁ Z₁₁ X₁₂ Z₁₂ X₂₁ Z₂₁ X₂₂ Z₂₂ =
      ((2⁻¹ : ℂ) • (X₁₁ ⊗ₖ X₂₁ + Z₁₁ ⊗ₖ Z₂₁)) * ((2⁻¹ : ℂ) • (X₁₂ ⊗ₖ X₂₂ + Z₁₂ ⊗ₖ Z₂₂)) := by
  rfl

/-- The two-qubit Pauli observable `σ_x ⊗ I`. -/
noncomputable abbrev pauliXI : Matrix (Bool × Bool) (Bool × Bool) ℂ := sigmaX ⊗ₖ sigmaI

/-- The two-qubit Pauli observable `I ⊗ σ_x`. -/
noncomputable abbrev pauliIX : Matrix (Bool × Bool) (Bool × Bool) ℂ := sigmaI ⊗ₖ sigmaX

/-- The two-qubit Pauli observable `σ_z ⊗ I`. -/
noncomputable abbrev pauliZI : Matrix (Bool × Bool) (Bool × Bool) ℂ := sigmaZ ⊗ₖ sigmaI

/-- The two-qubit Pauli observable `I ⊗ σ_z`. -/
noncomputable abbrev pauliIZ : Matrix (Bool × Bool) (Bool × Bool) ℂ := sigmaI ⊗ₖ sigmaZ

theorem pauliXI_eq_kronecker : pauliXI = sigmaX ⊗ₖ (1 : Matrix Bool Bool ℂ) := rfl
theorem pauliIX_eq_kronecker : pauliIX = (1 : Matrix Bool Bool ℂ) ⊗ₖ sigmaX := rfl
theorem pauliZI_eq_kronecker : pauliZI = sigmaZ ⊗ₖ (1 : Matrix Bool Bool ℂ) := rfl
theorem pauliIZ_eq_kronecker : pauliIZ = (1 : Matrix Bool Bool ℂ) ⊗ₖ sigmaZ := rfl

theorem pauliXI_apply (p q : Bool × Bool) :
    pauliXI p q = (if p.1 = !q.1 then 1 else 0) * (if p.2 = q.2 then 1 else 0) := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  simp only [pauliXI, kronecker_apply, sigmaX_apply, sigmaI_apply]

theorem pauliIX_apply (p q : Bool × Bool) :
    pauliIX p q = (if p.1 = q.1 then 1 else 0) * (if p.2 = !q.2 then 1 else 0) := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  simp only [pauliIX, kronecker_apply, sigmaX_apply, sigmaI_apply]

theorem pauliZI_apply (p q : Bool × Bool) :
    pauliZI p q =
      (if p.1 = q.1 then (if p.1 then -1 else 1) else 0) * (if p.2 = q.2 then 1 else 0) := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  simp only [pauliZI, kronecker_apply, sigmaZ_apply, sigmaI_apply]

theorem pauliIZ_apply (p q : Bool × Bool) :
    pauliIZ p q =
      (if p.1 = q.1 then 1 else 0) * (if p.2 = q.2 then (if p.2 then -1 else 1) else 0) := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  simp only [pauliIZ, kronecker_apply, sigmaZ_apply, sigmaI_apply]

/-- The target state `|EPR⟩_{A₁ B₁} ⊗ |EPR⟩_{A₂ B₂} ⊗ |ψ'⟩` regrouped into player register order
`((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)`. -/
noncomputable def twoEPRTargetState {J₁ J₂ : Type*}
    (ψ' : EuclideanSpace ℂ (J₁ × J₂)) :
    EuclideanSpace ℂ (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) :=
  WithLp.toLp 2 fun p =>
    (prodState (maxEntangled (Bool × Bool)) ψ').ofLp
      (Equiv.prodProdProdComm (Bool × Bool) J₁ (Bool × Bool) J₂ p)

/-- Coordinate evaluation of `twoEPRTargetState`. -/
theorem twoEPRTargetState_ofLp {J₁ J₂ : Type*} (ψ' : EuclideanSpace ℂ (J₁ × J₂))
    (p : ((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) :
    (twoEPRTargetState ψ').ofLp p =
      (prodState (maxEntangled (Bool × Bool)) ψ').ofLp
        (Equiv.prodProdProdComm (Bool × Bool) J₁ (Bool × Bool) J₂ p) := by rfl

/-- `twoEPRTargetState ψ'` has the same norm as `ψ'`. -/
theorem norm_twoEPRTargetState {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    (ψ' : EuclideanSpace ℂ (J₁ × J₂)) : ‖twoEPRTargetState ψ'‖ = ‖ψ'‖ := by
  rw [EuclideanSpace.norm_eq, ← one_mul ‖ψ'‖, ← norm_maxEntangled (ι := Bool × Bool),
    ← norm_prodState, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (Equiv.prodProdProdComm (Bool × Bool) J₁ (Bool × Bool) J₂)
    (fun q => ‖(prodState (maxEntangled (Bool × Bool)) ψ').ofLp q‖ ^ 2)

/-! ### 4-outcome projective POVMs and extracted Magic Square observables -/

/-- The product of two commuting binary observables is a binary observable. -/
theorem IsBinaryObs.mul_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsBinaryObs A) (hB : IsBinaryObs B) (hc : Commute A B) :
    IsBinaryObs (A * B) := by
  refine ⟨by rw [IsHermitian, conjTranspose_mul, hA.1.eq, hB.1.eq, hc.eq], ?_⟩
  calc (A * B) * (A * B) = A * ((B * A) * B) := by simp only [Matrix.mul_assoc]
    _ = A * ((A * B) * B) := by rw [hc.eq.symm]
    _ = (A * A) * (B * B) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hA.2, hB.2, Matrix.mul_one]

/-- The binary observable associated with position `k : Fin 3` of line `q` for a 4-outcome
POVM `M : POVM (Bool × Bool) κ`. -/
noncomputable def msObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) (k : Fin 3) : Matrix κ κ ℂ :=
  ∑ a : Bool × Bool, (signVal (msLineBit q k a) : ℂ) • M.effect a

/-- Sum expansion of `msObs`. -/
theorem msObs_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) (k : Fin 3) :
    msObs M q k = ∑ a : Bool × Bool, (signVal (msLineBit q k a) : ℂ) • M.effect a := by rfl

/-- Joint 4-outcome projective POVM for two commuting binary observables `O₀, O₁`. -/
noncomputable def povmOfCommutingObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (O₀ O₁ : Matrix κ κ ℂ) (h₀ : IsBinaryObs O₀) (h₁ : IsBinaryObs O₁)
    (hcomm : Commute O₀ O₁) : POVM (Bool × Bool) κ where
  effect a := signProj O₀ a.1 * signProj O₁ a.2
  posSemidef a := by
    have hP₀ : (signProj O₀ a.1).PosSemidef := Matrix.nonneg_iff_posSemidef.mp <|
      nonneg_of_isSelfAdjoint_of_mul_self (isSelfAdjoint_signProj h₀.isSelfAdjoint a.1)
        (signProj_mul_self h₀.2 a.1)
    have hP₁ : (signProj O₁ a.2).PosSemidef := Matrix.nonneg_iff_posSemidef.mp <|
      nonneg_of_isSelfAdjoint_of_mul_self (isSelfAdjoint_signProj h₁.isSelfAdjoint a.2)
        (signProj_mul_self h₁.2 a.2)
    exact Matrix.nonneg_iff_posSemidef.mp <|
      Commute.mul_nonneg hP₀.nonneg hP₁.nonneg (hcomm.signProj a.1 a.2)
  sum_effect := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Matrix.mul_sum, sum_signProj, Matrix.mul_one]
    exact sum_signProj O₀

private theorem signProj_false_add_true {κ : Type*} [Fintype κ] [DecidableEq κ]
    (O : Matrix κ κ ℂ) : signProj O false + signProj O true = 1 := by
  simpa [Bool.not_false] using signProj_add_signProj_not O false

private theorem signProj_false_sub_true {κ : Type*} [Fintype κ] [DecidableEq κ]
    (O : Matrix κ κ ℂ) : signProj O false - signProj O true = O := by
  simp only [signProj, signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one,
    Complex.ofReal_neg, one_smul, neg_smul, smul_add, smul_neg]
  module

/-- `msObs` of `povmOfCommutingObs O₀ O₁` at position `0` is `O₀`. -/
theorem msObs_povmOfCommutingObs_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    (O₀ O₁ : Matrix κ κ ℂ) (h₀ : IsBinaryObs O₀) (h₁ : IsBinaryObs O₁)
    (hcomm : Commute O₀ O₁) (q : MSQuestion) :
    msObs (povmOfCommutingObs O₀ O₁ h₀ h₁ hcomm) q 0 = O₀ := by
  simp only [msObs, povmOfCommutingObs, msLineBit, Fintype.sum_prod_type, Fintype.sum_bool,
    signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one, Complex.ofReal_neg,
    one_smul, neg_smul]
  have h : -(signProj O₀ true * signProj O₁ true) + -(signProj O₀ true * signProj O₁ false) +
      (signProj O₀ false * signProj O₁ true + signProj O₀ false * signProj O₁ false) =
      (signProj O₀ false - signProj O₀ true) * (signProj O₁ false + signProj O₁ true) := by
    simp only [Matrix.sub_mul, Matrix.mul_add]; abel
  rw [h, signProj_false_sub_true, signProj_false_add_true, Matrix.mul_one]

/-- `msObs` of `povmOfCommutingObs O₀ O₁` at position `1` is `O₁`. -/
theorem msObs_povmOfCommutingObs_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (O₀ O₁ : Matrix κ κ ℂ) (h₀ : IsBinaryObs O₀) (h₁ : IsBinaryObs O₁)
    (hcomm : Commute O₀ O₁) (q : MSQuestion) :
    msObs (povmOfCommutingObs O₀ O₁ h₀ h₁ hcomm) q 1 = O₁ := by
  simp only [msObs, povmOfCommutingObs, msLineBit, Fintype.sum_prod_type, Fintype.sum_bool,
    signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one, Complex.ofReal_neg,
    one_smul, neg_smul]
  have h : -(signProj O₀ true * signProj O₁ true) + signProj O₀ true * signProj O₁ false +
      (-(signProj O₀ false * signProj O₁ true) + signProj O₀ false * signProj O₁ false) =
      (signProj O₀ false + signProj O₀ true) * (signProj O₁ false - signProj O₁ true) := by
    simp only [Matrix.add_mul, Matrix.mul_sub]; abel
  rw [h, signProj_false_add_true, signProj_false_sub_true, Matrix.one_mul]

/-- `msObs` of `povmOfCommutingObs O₀ O₁` at position `2` is `± O₀ * O₁`. -/
theorem msObs_povmOfCommutingObs_two {κ : Type*} [Fintype κ] [DecidableEq κ]
    (O₀ O₁ : Matrix κ κ ℂ) (h₀ : IsBinaryObs O₀) (h₁ : IsBinaryObs O₁)
    (hcomm : Commute O₀ O₁) (q : MSQuestion) :
    msObs (povmOfCommutingObs O₀ O₁ h₀ h₁ hcomm) q 2 =
      if q = .c3 then -(O₀ * O₁) else O₀ * O₁ := by
  have hprod : (signProj O₀ false - signProj O₀ true) * (signProj O₁ false - signProj O₁ true) =
      O₀ * O₁ := by rw [signProj_false_sub_true, signProj_false_sub_true]
  cases q <;>
  · simp only [msObs, povmOfCommutingObs, msLineBit, Fintype.sum_prod_type, Fintype.sum_bool,
      signVal, eq_self, ite_true, ite_false, Bool.false_eq_true, Bool.bne_false, Bool.bne_true,
      Bool.not_false, Bool.not_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul,
      reduceCtorEq]
    rw [← hprod]
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel

/-- Compressing `msObs` of a Naimark-dilated 4-outcome POVM recovers `msObs` of the original. -/
theorem compress_dilate_msObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) (k : Fin 3) :
    (ancillaEmbed (false, false))ᴴ * msObs (M.dilate (false, false)) q k *
      ancillaEmbed (false, false) = msObs M q k := by
  simp only [msObs, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    POVM.compress_dilate]

/-- Orthogonality of distinct effects in a projective POVM. -/
theorem projective_effect_mul_of_ne {A κ : Type*} [Fintype A]
    [Fintype κ] [DecidableEq κ] (M : POVM A κ) (hM : M.toMeasurement.IsProjective)
    {a b : A} (hab : a ≠ b) : M.effect a * M.effect b = 0 := by
  classical
  have hMa : ∀ x, M.effect x * M.effect x = M.effect x := hM
  have hsum : ∑ x : A, M.effect a * M.effect x * M.effect a = M.effect a := by
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, M.sum_effect, Matrix.mul_one, hMa a]
  have hterm_a : M.effect a * M.effect a * M.effect a = M.effect a := by
    rw [hMa a, hMa a]
  have hrest : ∑ x ∈ univ.erase a, M.effect a * M.effect x * M.effect a = 0 := by
    have h1 := Finset.add_sum_erase univ (fun x => M.effect a * M.effect x * M.effect a)
      (mem_univ a)
    rw [hterm_a, hsum] at h1
    exact add_eq_left.mp h1
  have hpsd : ∀ x : A, (M.effect a * M.effect x * M.effect a).PosSemidef := fun x => by
    have h := (M.posSemidef x).mul_mul_conjTranspose_same (M.effect a)
    rwa [(M.posSemidef a).isHermitian.eq] at h
  have htr_zero : (M.effect a * M.effect b * M.effect a).trace = 0 := by
    have hsum_tr : ∑ x ∈ univ.erase a, (M.effect a * M.effect x * M.effect a).trace.re = 0 := by
      have := congrArg (fun X : Matrix κ κ ℂ => X.trace.re) hrest
      simpa only [trace_sum, Complex.re_sum, trace_zero, Complex.zero_re] using this
    have hge : ∀ x ∈ univ.erase a, 0 ≤ (M.effect a * M.effect x * M.effect a).trace.re :=
      fun x _ => (Complex.nonneg_iff.mp (hpsd x).trace_nonneg).1
    have hre0 : (M.effect a * M.effect b * M.effect a).trace.re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum_tr b
        (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)
    have him0 : (M.effect a * M.effect b * M.effect a).trace.im = 0 :=
      (Complex.nonneg_iff.mp (hpsd b).trace_nonneg).2.symm
    exact Complex.ext hre0 him0
  have hba : (M.effect a * M.effect b) * (M.effect a * M.effect b)ᴴ =
      M.effect a * M.effect b * M.effect a := by
    rw [conjTranspose_mul, (M.posSemidef a).isHermitian.eq, (M.posSemidef b).isHermitian.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (M.effect b), hMa b, ← Matrix.mul_assoc]
  have hnorm : ((M.effect a * M.effect b)ᴴ * (M.effect a * M.effect b)).trace = 0 := by
    rw [trace_mul_comm, hba, htr_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hnorm

/-- A projective 4-outcome POVM yields binary observables on every position `k : Fin 3`. -/
theorem isBinaryObs_msObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (hM : M.toMeasurement.IsProjective)
    (q : MSQuestion) (k : Fin 3) : IsBinaryObs (msObs M q k) := by
  have hMa : ∀ x, M.effect x * M.effect x = M.effect x := hM
  have hHerm : (msObs M q k).IsHermitian := by
    unfold msObs IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (M.posSemidef a).isHermitian.eq]
  refine ⟨hHerm, ?_⟩
  unfold msObs
  rw [Matrix.sum_mul]
  have hrow : ∀ a : Bool × Bool,
      ((signVal (msLineBit q k a) : ℂ) • M.effect a) *
        ∑ b : Bool × Bool, (signVal (msLineBit q k b) : ℂ) • M.effect b = M.effect a := by
    intro a
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        signVal_mul_self, Complex.ofReal_one, one_smul, hMa a]
    · intro b _ hba
      rw [Matrix.smul_mul, Matrix.mul_smul, projective_effect_mul_of_ne M hM hba.symm,
        smul_zero, smul_zero]
    · simp
  simp_rw [hrow]
  exact M.sum_effect

/-- Any two observables extracted from the same projective 4-outcome POVM commute and multiply
by multiplying their sign functions. -/
theorem msObs_mul_msObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (hM : M.toMeasurement.IsProjective)
    (q : MSQuestion) (j k : Fin 3) :
    msObs M q j * msObs M q k =
      ∑ a : Bool × Bool, ((signVal (msLineBit q j a) * signVal (msLineBit q k a) : ℝ) : ℂ) •
        M.effect a := by
  have hMa : ∀ x, M.effect x * M.effect x = M.effect x := hM
  unfold msObs
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single a]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, hMa a]
  · intro b _ hba
    rw [Matrix.smul_mul, Matrix.mul_smul, projective_effect_mul_of_ne M hM hba.symm,
      smul_zero, smul_zero]
  · simp

/-- Observables from the same projective 4-outcome POVM pairwise commute. -/
theorem commute_msObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (hM : M.toMeasurement.IsProjective)
    (q : MSQuestion) (j k : Fin 3) : Commute (msObs M q j) (msObs M q k) := by
  change msObs M q j * msObs M q k = msObs M q k * msObs M q j
  rw [msObs_mul_msObs M hM, msObs_mul_msObs M hM]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]

/-- The triple product of the three observables along line `q` is `-1` for `c₃` and `1`
otherwise. -/
theorem msObs_triple_prod {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (hM : M.toMeasurement.IsProjective) (q : MSQuestion) :
    msObs M q 0 * msObs M q 1 * msObs M q 2 = if q = .c3 then -1 else 1 := by
  have hMa : ∀ x, M.effect x * M.effect x = M.effect x := hM
  rw [msObs_mul_msObs M hM, msObs, Matrix.sum_mul]
  have hrow : ∀ a : Bool × Bool,
      (((signVal (msLineBit q 0 a) * signVal (msLineBit q 1 a) : ℝ) : ℂ) • M.effect a) *
        ∑ b : Bool × Bool, (signVal (msLineBit q 2 b) : ℂ) • M.effect b =
      (if q = .c3 then (-1 : ℂ) else 1) • M.effect a := by
    intro a
    rw [Matrix.mul_sum, Finset.sum_eq_single a]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, hMa a]
      congr 1
      rcases a with ⟨a₁, a₂⟩
      cases q <;> cases a₁ <;> cases a₂ <;> simp [msLineBit, signVal]
    · intro b _ hba
      rw [Matrix.smul_mul, Matrix.mul_smul, projective_effect_mul_of_ne M hM hba.symm,
        smul_zero, smul_zero]
    · simp
  simp_rw [hrow, ← Finset.smul_sum, M.sum_effect]
  split_ifs <;> simp

/-! ### Reusable approximate Magic Square algebra (`ms_approx_pauli_relations`) -/

private theorem approx_mul_left_replace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : AlgState (Matrix κ κ ℂ)) {U U' V B : Matrix κ κ ℂ}
    (hU : IsBinaryObs U) (hU' : IsBinaryObs U') (hB : IsBinaryObs B)
    (hcU : Commute U B) (hcU' : Commute U' B) :
    φ.norm (U * V - U' * V) ≤ φ.norm (U - U') + 2 * φ.norm (V - B) := by
  have hsplit : U * V - U' * V = (U - U') * (V - B) + B * (U - U') := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, hcU.eq, hcU'.eq]
    abel
  have h1 : φ.norm ((U - U') * (V - B)) ≤ 2 * φ.norm (V - B) := by
    rw [Matrix.sub_mul]
    calc φ.norm (U * (V - B) - U' * (V - B))
        ≤ φ.norm (U * (V - B)) + φ.norm (U' * (V - B)) := φ.norm_sub_le _ _
      _ ≤ φ.norm (V - B) + φ.norm (V - B) := add_le_add
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (by rw [Matrix.star_eq_conjTranspose, hU.1.eq, hU.2]) _)
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (by rw [Matrix.star_eq_conjTranspose, hU'.1.eq, hU'.2]) _)
      _ = 2 * φ.norm (V - B) := by ring
  have h2 : φ.norm (B * (U - U')) ≤ φ.norm (U - U') :=
    AlgState.norm_mul_le_of_star_mul_self_le_one φ
      (by rw [Matrix.star_eq_conjTranspose, hB.1.eq, hB.2]) _
  rw [hsplit]
  exact (φ.norm_add_le _ _).trans (by linarith)

private theorem approx_mul_right_replace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : AlgState (Matrix κ κ ℂ)) {U V V' : Matrix κ κ ℂ} (hU : IsBinaryObs U) :
    φ.norm (U * V - U * V') ≤ φ.norm (V - V') := by
  rw [← Matrix.mul_sub]
  exact AlgState.norm_mul_le_of_star_mul_self_le_one φ
    (by rw [Matrix.star_eq_conjTranspose, hU.1.eq, hU.2]) _

private theorem approx_mul_both_replace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : AlgState (Matrix κ κ ℂ)) {U U' V V' B : Matrix κ κ ℂ}
    (hU : IsBinaryObs U) (hU' : IsBinaryObs U') (hB : IsBinaryObs B)
    (hcU : Commute U B) (hcU' : Commute U' B) :
    φ.norm (U * V - U' * V') ≤ φ.norm (U - U') + φ.norm (V - V') + 2 * φ.norm (V - B) := by
  have h1 := approx_mul_left_replace φ hU hU' hB hcU hcU' (V := V)
  have h2 := approx_mul_right_replace φ hU' (V := V) (V' := V')
  have htr := φ.norm_add_le (U * V - U' * V) (U' * V - U' * V')
  rw [show (U * V - U' * V) + (U' * V - U' * V') = U * V - U' * V' by abel] at htr
  linarith

private theorem approx_right_cancel_bin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : AlgState (Matrix κ κ ℂ)) {A₁ A₂ V B : Matrix κ κ ℂ}
    (hA₁ : star A₁ * A₁ ≤ 1) (hA₂ : star A₂ * A₂ ≤ 1)
    (hV : IsBinaryObs V) (hB : IsBinaryObs B)
    (hc1 : Commute A₁ B) (hc2 : Commute A₂ B) (hcV : Commute V B) :
    φ.norm (A₁ + A₂) ≤ φ.norm ((A₁ + A₂) * V) + 2 * φ.norm (V - B) := by
  have hid : A₁ + A₂ = B * ((A₁ + A₂) * V) + (A₁ * V + A₂ * V) * (V - B) := by
    have hB_comm : B * ((A₁ + A₂) * V) = (A₁ * V + A₂ * V) * B := by
      rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hc1.eq.symm, hc2.eq.symm, Matrix.mul_assoc, Matrix.mul_assoc, hcV.eq.symm,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.add_mul]
    rw [hB_comm]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc, hV.2, Matrix.mul_one]
    abel
  have h1 : φ.norm (B * ((A₁ + A₂) * V)) ≤ φ.norm ((A₁ + A₂) * V) :=
    AlgState.norm_mul_le_of_star_mul_self_le_one φ
      (by rw [Matrix.star_eq_conjTranspose, hB.1.eq, hB.2]) _
  have h2 : φ.norm ((A₁ * V + A₂ * V) * (V - B)) ≤ 2 * φ.norm (V - B) := by
    have hV_c : star V * V ≤ 1 := by rw [Matrix.star_eq_conjTranspose, hV.1.eq, hV.2]
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    calc φ.norm (A₁ * (V * (V - B)) + A₂ * (V * (V - B)))
        ≤ φ.norm (A₁ * (V * (V - B))) + φ.norm (A₂ * (V * (V - B))) := φ.norm_add_le _ _
      _ ≤ φ.norm (V * (V - B)) + φ.norm (V * (V - B)) := add_le_add
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ hA₁ _)
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ hA₂ _)
      _ ≤ φ.norm (V - B) + φ.norm (V - B) := add_le_add
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ hV_c _)
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ hV_c _)
      _ = 2 * φ.norm (V - B) := by ring
  conv_lhs => rw [hid]
  exact (φ.norm_add_le _ _).trans (by linarith)

/-- Reusable approximate Magic Square algebra lemma: given 9 row observables `R r c`, 9 column
observables `C r c`, and 9 commuting partner observables `B r c` satisfying the exact Magic
Square row/column relations and `η`-agreement with `B r c` under `φ`, the four corner
observables `X₁ = R 0 0`, `X₂ = R 0 1`, `Z₂ = R 1 0`, `Z₁ = R 1 1` satisfy all two-qubit Pauli
commutation and anti-commutation relations up to `O(η)`. -/
theorem ms_approx_pauli_relations {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : AlgState (Matrix κ κ ℂ)) (R C B : Fin 3 → Fin 3 → Matrix κ κ ℂ) {η : ℝ}
    (hR_bin : ∀ r c, IsBinaryObs (R r c))
    (hC_bin : ∀ r c, IsBinaryObs (C r c))
    (hB_bin : ∀ r c, IsBinaryObs (B r c))
    (hR_comm : ∀ r c₁ c₂, Commute (R r c₁) (R r c₂))
    (hC_comm : ∀ c r₁ r₂, Commute (C r₁ c) (C r₂ c))
    (hR_prod : ∀ r, R r 0 * R r 1 * R r 2 = 1)
    (hC_prod0 : C 0 0 * C 1 0 * C 2 0 = 1)
    (hC_prod1 : C 0 1 * C 1 1 * C 2 1 = 1)
    (hC_prod2 : C 0 2 * C 1 2 * C 2 2 = -1)
    (hRB_comm : ∀ r c r' c', Commute (R r c) (B r' c'))
    (hCB_comm : ∀ r c r' c', Commute (C r c) (B r' c'))
    (hR_close : ∀ r c, φ.norm (R r c - B r c) ≤ η)
    (hC_close : ∀ r c, φ.norm (C r c - B r c) ≤ η) :
    let X₁ := R 0 0
    let X₂ := R 0 1
    let Z₂ := R 1 0
    let Z₁ := R 1 1
    φ.norm (Z₂ * X₁ - X₁ * Z₂) ≤ 12 * η ∧
    φ.norm (Z₁ * X₂ - X₂ * Z₁) ≤ 12 * η ∧
    φ.norm (Z₁ * X₁ + X₁ * Z₁) ≤ 32 * η ∧
    φ.norm (Z₂ * X₂ + X₂ * Z₂) ≤ 32 * η ∧
    φ.norm ((Z₁ * Z₂) * X₁ + X₁ * (Z₁ * Z₂)) ≤ 46 * η ∧
    φ.norm ((Z₁ * Z₂) * X₂ + X₂ * (Z₁ * Z₂)) ≤ 46 * η := by
  dsimp only
  have hRC : ∀ r c, φ.norm (R r c - C r c) ≤ 2 * η := fun r c => by
    have h := φ.norm_sub_le (R r c - B r c) (C r c - B r c)
    rw [show (R r c - B r c) - (C r c - B r c) = R r c - C r c by abel] at h
    linarith [hR_close r c, hC_close r c]
  have hCR : ∀ r c, φ.norm (C r c - R r c) ≤ 2 * η := fun r c => by
    rw [φ.norm_sub_comm]; exact hRC r c
  have hprod_eq : ∀ {A₁ A₂ A₃ : Matrix κ κ ℂ}, IsBinaryObs A₃ → A₁ * A₂ * A₃ = 1 →
      A₃ = A₁ * A₂ := by
    intro A₁ A₂ A₃ h3 h
    have := congrArg (· * A₃) h
    rw [Matrix.mul_assoc, h3.2, Matrix.mul_one, Matrix.one_mul] at this
    exact this.symm
  have hR02 : R 0 2 = R 0 0 * R 0 1 := hprod_eq (hR_bin 0 2) (hR_prod 0)
  have hR12 : R 1 2 = R 1 0 * R 1 1 := hprod_eq (hR_bin 1 2) (hR_prod 1)
  have hR22 : R 2 2 = R 2 0 * R 2 1 := hprod_eq (hR_bin 2 2) (hR_prod 2)
  have hC20 : C 2 0 = C 0 0 * C 1 0 := hprod_eq (hC_bin 2 0) hC_prod0
  have hC21 : C 2 1 = C 0 1 * C 1 1 := hprod_eq (hC_bin 2 1) hC_prod1
  have hC22 : C 2 2 = -(C 0 2 * C 1 2) := by
    have h := congrArg (· * C 2 2) hC_prod2
    rw [Matrix.mul_assoc, (hC_bin 2 2).2, Matrix.mul_one, neg_mul, Matrix.one_mul] at h
    rw [← neg_neg (C 2 2), ← h]
  have hη : 0 ≤ η := (φ.norm_nonneg _).trans (hR_close 0 0)
  have hZ2X1 : φ.norm (R 1 0 * R 0 0 - R 0 0 * R 1 0) ≤ 12 * η := by
    have h1 := approx_mul_both_replace φ (hR_bin 1 0) (hC_bin 1 0) (hB_bin 0 0)
      (hRB_comm 1 0 0 0) (hCB_comm 1 0 0 0) (V := R 0 0) (V' := C 0 0)
    rw [(hC_comm 0 1 0).eq] at h1
    have h2 := approx_mul_both_replace φ (hC_bin 0 0) (hR_bin 0 0) (hB_bin 1 0)
      (hCB_comm 0 0 1 0) (hRB_comm 0 0 1 0) (V := C 1 0) (V' := R 1 0)
    have htr := φ.norm_add_le (R 1 0 * R 0 0 - C 0 0 * C 1 0) (C 0 0 * C 1 0 - R 0 0 * R 1 0)
    rw [show (R 1 0 * R 0 0 - C 0 0 * C 1 0) + (C 0 0 * C 1 0 - R 0 0 * R 1 0) =
      R 1 0 * R 0 0 - R 0 0 * R 1 0 by abel] at htr
    linarith [hRC 1 0, hRC 0 0, hCR 0 0, hCR 1 0, hR_close 0 0, hC_close 1 0]
  have hZ1X2 : φ.norm (R 1 1 * R 0 1 - R 0 1 * R 1 1) ≤ 12 * η := by
    have h1 := approx_mul_both_replace φ (hR_bin 1 1) (hC_bin 1 1) (hB_bin 0 1)
      (hRB_comm 1 1 0 1) (hCB_comm 1 1 0 1) (V := R 0 1) (V' := C 0 1)
    rw [(hC_comm 1 1 0).eq] at h1
    have h2 := approx_mul_both_replace φ (hC_bin 0 1) (hR_bin 0 1) (hB_bin 1 1)
      (hCB_comm 0 1 1 1) (hRB_comm 0 1 1 1) (V := C 1 1) (V' := R 1 1)
    have htr := φ.norm_add_le (R 1 1 * R 0 1 - C 0 1 * C 1 1) (C 0 1 * C 1 1 - R 0 1 * R 1 1)
    rw [show (R 1 1 * R 0 1 - C 0 1 * C 1 1) + (C 0 1 * C 1 1 - R 0 1 * R 1 1) =
      R 1 1 * R 0 1 - R 0 1 * R 1 1 by abel] at htr
    linarith [hRC 1 1, hRC 0 1, hCR 0 1, hCR 1 1, hR_close 0 1, hC_close 1 1]
  have hC20_err : φ.norm (C 2 0 - R 0 0 * R 1 0) ≤ 6 * η := by
    rw [hC20]
    have h := approx_mul_both_replace φ (hC_bin 0 0) (hR_bin 0 0) (hB_bin 1 0)
      (hCB_comm 0 0 1 0) (hRB_comm 0 0 1 0) (V := C 1 0) (V' := R 1 0)
    linarith [hCR 0 0, hCR 1 0, hC_close 1 0]
  have hC21_err : φ.norm (C 2 1 - R 0 1 * R 1 1) ≤ 6 * η := by
    rw [hC21]
    have h := approx_mul_both_replace φ (hC_bin 0 1) (hR_bin 0 1) (hB_bin 1 1)
      (hCB_comm 0 1 1 1) (hRB_comm 0 1 1 1) (V := C 1 1) (V' := R 1 1)
    linarith [hCR 0 1, hCR 1 1, hC_close 1 1]
  have hC22_err : φ.norm (C 2 2 + R 0 2 * R 1 2) ≤ 6 * η := by
    rw [hC22, show -(C 0 2 * C 1 2) + R 0 2 * R 1 2 = -(C 0 2 * C 1 2 - R 0 2 * R 1 2) by abel,
      φ.norm_neg]
    have h := approx_mul_both_replace φ (hC_bin 0 2) (hR_bin 0 2) (hB_bin 1 2)
      (hCB_comm 0 2 1 2) (hRB_comm 0 2 1 2) (V := C 1 2) (V' := R 1 2)
    linarith [hCR 0 2, hCR 1 2, hC_close 1 2]
  have hstar_prod : ∀ {U V : Matrix κ κ ℂ}, IsBinaryObs U → IsBinaryObs V →
      star (U * V) * (U * V) ≤ 1 := by
    intro U V hU hV
    rw [star_mul, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, hU.1.eq, hV.1.eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc U U, hU.2, Matrix.one_mul, hV.2]
  have hZ2X2 : φ.norm (R 1 0 * R 0 1 + R 0 1 * R 1 0) ≤ 32 * η := by
    have hR22_a : φ.norm (R 2 2 - C 2 0 * C 2 1) ≤ 6 * η := by
      rw [hR22]
      have h := approx_mul_both_replace φ (hR_bin 2 0) (hC_bin 2 0) (hB_bin 2 1)
        (hRB_comm 2 0 2 1) (hCB_comm 2 0 2 1) (V := R 2 1) (V' := C 2 1)
      linarith [hRC 2 0, hRC 2 1, hR_close 2 1]
    have hC20C21_a : φ.norm (C 2 0 * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1)) ≤ 14 * η := by
      have h1 : φ.norm (C 2 0 * C 2 1 - (R 0 0 * R 1 0) * C 2 1) ≤ 8 * η := by
        have hsplit : C 2 0 * C 2 1 - (R 0 0 * R 1 0) * C 2 1 =
            (C 2 0 - R 0 0 * R 1 0) * (C 2 1 - B 2 1) + B 2 1 * (C 2 0 - R 0 0 * R 1 0) := by
          have hcXZ : Commute (R 0 0 * R 1 0) (B 2 1) :=
            (hRB_comm 0 0 2 1).mul_left (hRB_comm 1 0 2 1)
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
            (hCB_comm 2 0 2 1).eq, hcXZ.eq]; abel
        have ha : φ.norm ((C 2 0 - R 0 0 * R 1 0) * (C 2 1 - B 2 1)) ≤ 2 * η := by
          rw [Matrix.sub_mul]
          have h := φ.norm_sub_le (C 2 0 * (C 2 1 - B 2 1)) ((R 0 0 * R 1 0) * (C 2 1 - B 2 1))
          have ha1 := AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (by rw [Matrix.star_eq_conjTranspose, (hC_bin 2 0).1.eq, (hC_bin 2 0).2])
            (C 2 1 - B 2 1)
          have ha2 := AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (hstar_prod (hR_bin 0 0) (hR_bin 1 0)) (C 2 1 - B 2 1)
          linarith [hC_close 2 1]
        have hb : φ.norm (B 2 1 * (C 2 0 - R 0 0 * R 1 0)) ≤ 6 * η :=
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (by rw [Matrix.star_eq_conjTranspose, (hB_bin 2 1).1.eq, (hB_bin 2 1).2]) _).trans
            hC20_err
        rw [hsplit]; exact (φ.norm_add_le _ _).trans (by linarith)
      have h2 : φ.norm ((R 0 0 * R 1 0) * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1)) ≤ 6 * η := by
        rw [← Matrix.mul_sub]
        exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ
          (hstar_prod (hR_bin 0 0) (hR_bin 1 0)) _).trans hC21_err
      have htr := φ.norm_add_le (C 2 0 * C 2 1 - (R 0 0 * R 1 0) * C 2 1)
        ((R 0 0 * R 1 0) * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1))
      rw [show (C 2 0 * C 2 1 - (R 0 0 * R 1 0) * C 2 1) +
          ((R 0 0 * R 1 0) * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1)) =
          C 2 0 * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1) by abel] at htr
      linarith
    have hsum28 : φ.norm ((R 0 0 * R 1 0) * (R 0 1 * R 1 1) +
        (R 0 0 * R 0 1) * (R 1 0 * R 1 1)) ≤ 28 * η := by
      rw [← hR02, ← hR12]
      have hid : (R 0 0 * R 1 0) * (R 0 1 * R 1 1) + R 0 2 * R 1 2 =
          (C 2 2 + R 0 2 * R 1 2) + (R 2 2 - C 2 2) - (R 2 2 - C 2 0 * C 2 1) -
          (C 2 0 * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1)) := by abel
      rw [hid]
      have h1 := φ.norm_sub_le ((C 2 2 + R 0 2 * R 1 2) + (R 2 2 - C 2 2) -
        (R 2 2 - C 2 0 * C 2 1)) (C 2 0 * C 2 1 - (R 0 0 * R 1 0) * (R 0 1 * R 1 1))
      have h2 := φ.norm_sub_le ((C 2 2 + R 0 2 * R 1 2) + (R 2 2 - C 2 2)) (R 2 2 - C 2 0 * C 2 1)
      have h3 := φ.norm_add_le (C 2 2 + R 0 2 * R 1 2) (R 2 2 - C 2 2)
      linarith [hC22_err, hRC 2 2, hR22_a, hC20C21_a]
    have hmulX1 : φ.norm ((R 1 0 * R 0 1 + R 0 1 * R 1 0) * R 1 1) ≤ 28 * η := by
      have heq : R 0 0 * ((R 0 0 * R 1 0) * (R 0 1 * R 1 1) +
          (R 0 0 * R 0 1) * (R 1 0 * R 1 1)) = (R 1 0 * R 0 1 + R 0 1 * R 1 0) * R 1 1 := by
        simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, (hR_bin 0 0).2,
          Matrix.one_mul]
      rw [← heq]
      exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (by rw [Matrix.star_eq_conjTranspose, (hR_bin 0 0).1.eq, (hR_bin 0 0).2]) _).trans hsum28
    have hcan := approx_right_cancel_bin φ (hstar_prod (hR_bin 1 0) (hR_bin 0 1))
      (hstar_prod (hR_bin 0 1) (hR_bin 1 0)) (hR_bin 1 1) (hB_bin 1 1)
      ((hRB_comm 1 0 1 1).mul_left (hRB_comm 0 1 1 1))
      ((hRB_comm 0 1 1 1).mul_left (hRB_comm 1 0 1 1)) (hRB_comm 1 1 1 1)
    linarith [hR_close 1 1, hη]
  have hZ1X1 : φ.norm (R 1 1 * R 0 0 + R 0 0 * R 1 1) ≤ 32 * η := by
    have hR22' : R 2 2 = R 2 1 * R 2 0 := by rw [hR22, (hR_comm 2 0 1).eq]
    have hR22_a : φ.norm (R 2 2 - C 2 1 * C 2 0) ≤ 6 * η := by
      rw [hR22']
      have h := approx_mul_both_replace φ (hR_bin 2 1) (hC_bin 2 1) (hB_bin 2 0)
        (hRB_comm 2 1 2 0) (hCB_comm 2 1 2 0) (V := R 2 0) (V' := C 2 0)
      linarith [hRC 2 1, hRC 2 0, hR_close 2 0]
    have hC21C20_a : φ.norm (C 2 1 * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0)) ≤ 14 * η := by
      have h1 : φ.norm (C 2 1 * C 2 0 - (R 0 1 * R 1 1) * C 2 0) ≤ 8 * η := by
        have hsplit : C 2 1 * C 2 0 - (R 0 1 * R 1 1) * C 2 0 =
            (C 2 1 - R 0 1 * R 1 1) * (C 2 0 - B 2 0) + B 2 0 * (C 2 1 - R 0 1 * R 1 1) := by
          have hcXZ : Commute (R 0 1 * R 1 1) (B 2 0) :=
            (hRB_comm 0 1 2 0).mul_left (hRB_comm 1 1 2 0)
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
            (hCB_comm 2 1 2 0).eq, hcXZ.eq]; abel
        have ha : φ.norm ((C 2 1 - R 0 1 * R 1 1) * (C 2 0 - B 2 0)) ≤ 2 * η := by
          rw [Matrix.sub_mul]
          have h := φ.norm_sub_le (C 2 1 * (C 2 0 - B 2 0)) ((R 0 1 * R 1 1) * (C 2 0 - B 2 0))
          have ha1 := AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (by rw [Matrix.star_eq_conjTranspose, (hC_bin 2 1).1.eq, (hC_bin 2 1).2])
            (C 2 0 - B 2 0)
          have ha2 := AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (hstar_prod (hR_bin 0 1) (hR_bin 1 1)) (C 2 0 - B 2 0)
          linarith [hC_close 2 0]
        have hb : φ.norm (B 2 0 * (C 2 1 - R 0 1 * R 1 1)) ≤ 6 * η :=
          (AlgState.norm_mul_le_of_star_mul_self_le_one φ
            (by rw [Matrix.star_eq_conjTranspose, (hB_bin 2 0).1.eq, (hB_bin 2 0).2]) _).trans
            hC21_err
        rw [hsplit]; exact (φ.norm_add_le _ _).trans (by linarith)
      have h2 : φ.norm ((R 0 1 * R 1 1) * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0)) ≤ 6 * η := by
        rw [← Matrix.mul_sub]
        exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ
          (hstar_prod (hR_bin 0 1) (hR_bin 1 1)) _).trans hC20_err
      have htr := φ.norm_add_le (C 2 1 * C 2 0 - (R 0 1 * R 1 1) * C 2 0)
        ((R 0 1 * R 1 1) * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0))
      rw [show (C 2 1 * C 2 0 - (R 0 1 * R 1 1) * C 2 0) +
          ((R 0 1 * R 1 1) * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0)) =
          C 2 1 * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0) by abel] at htr
      linarith
    have hsum28 : φ.norm ((R 0 1 * R 1 1) * (R 0 0 * R 1 0) +
        (R 0 1 * R 0 0) * (R 1 1 * R 1 0)) ≤ 28 * η := by
      have hR02' : R 0 1 * R 0 0 = R 0 2 := by rw [hR02, (hR_comm 0 0 1).eq]
      have hR12' : R 1 1 * R 1 0 = R 1 2 := by rw [hR12, (hR_comm 1 0 1).eq]
      rw [hR02', hR12']
      have hid : (R 0 1 * R 1 1) * (R 0 0 * R 1 0) + R 0 2 * R 1 2 =
          (C 2 2 + R 0 2 * R 1 2) + (R 2 2 - C 2 2) - (R 2 2 - C 2 1 * C 2 0) -
          (C 2 1 * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0)) := by abel
      rw [hid]
      have h1 := φ.norm_sub_le ((C 2 2 + R 0 2 * R 1 2) + (R 2 2 - C 2 2) -
        (R 2 2 - C 2 1 * C 2 0)) (C 2 1 * C 2 0 - (R 0 1 * R 1 1) * (R 0 0 * R 1 0))
      have h2 := φ.norm_sub_le ((C 2 2 + R 0 2 * R 1 2) + (R 2 2 - C 2 2)) (R 2 2 - C 2 1 * C 2 0)
      have h3 := φ.norm_add_le (C 2 2 + R 0 2 * R 1 2) (R 2 2 - C 2 2)
      linarith [hC22_err, hRC 2 2, hR22_a, hC21C20_a]
    have hmulX2 : φ.norm ((R 1 1 * R 0 0 + R 0 0 * R 1 1) * R 1 0) ≤ 28 * η := by
      have heq : R 0 1 * ((R 0 1 * R 1 1) * (R 0 0 * R 1 0) +
          (R 0 1 * R 0 0) * (R 1 1 * R 1 0)) = (R 1 1 * R 0 0 + R 0 0 * R 1 1) * R 1 0 := by
        simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, (hR_bin 0 1).2,
          Matrix.one_mul]
      rw [← heq]
      exact (AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (by rw [Matrix.star_eq_conjTranspose, (hR_bin 0 1).1.eq, (hR_bin 0 1).2]) _).trans hsum28
    have hcan := approx_right_cancel_bin φ (hstar_prod (hR_bin 1 1) (hR_bin 0 0))
      (hstar_prod (hR_bin 0 0) (hR_bin 1 1)) (hR_bin 1 0) (hB_bin 1 0)
      ((hRB_comm 1 1 1 0).mul_left (hRB_comm 0 0 1 0))
      ((hRB_comm 0 0 1 0).mul_left (hRB_comm 1 1 1 0)) (hRB_comm 1 0 1 0)
    linarith [hR_close 1 0, hη]
  have hZ12X1 : φ.norm ((R 1 1 * R 1 0) * R 0 0 + R 0 0 * (R 1 1 * R 1 0)) ≤ 46 * η := by
    have hsplit : (R 1 1 * R 1 0) * R 0 0 + R 0 0 * (R 1 1 * R 1 0) =
        R 1 1 * (R 1 0 * R 0 0 - R 0 0 * R 1 0) +
        (R 1 1 * R 0 0 + R 0 0 * R 1 1) * (R 1 0 - B 1 0) +
        B 1 0 * (R 1 1 * R 0 0 + R 0 0 * R 1 1) := by
      have hc : B 1 0 * (R 1 1 * R 0 0 + R 0 0 * R 1 1) =
          (R 1 1 * R 0 0 + R 0 0 * R 1 1) * B 1 0 := by
        rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          (hRB_comm 1 1 1 0).eq.symm, (hRB_comm 0 0 1 0).eq.symm,
          Matrix.mul_assoc, Matrix.mul_assoc, (hRB_comm 0 0 1 0).eq.symm,
          (hRB_comm 1 1 1 0).eq.symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [hc]
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
    have h1 : φ.norm (R 1 1 * (R 1 0 * R 0 0 - R 0 0 * R 1 0)) ≤ 12 * η :=
      (AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (by rw [Matrix.star_eq_conjTranspose, (hR_bin 1 1).1.eq, (hR_bin 1 1).2]) _).trans hZ2X1
    have h2 : φ.norm ((R 1 1 * R 0 0 + R 0 0 * R 1 1) * (R 1 0 - B 1 0)) ≤ 2 * η := by
      rw [Matrix.add_mul]
      have h := φ.norm_add_le ((R 1 1 * R 0 0) * (R 1 0 - B 1 0))
        ((R 0 0 * R 1 1) * (R 1 0 - B 1 0))
      have ha := AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (hstar_prod (hR_bin 1 1) (hR_bin 0 0)) (R 1 0 - B 1 0)
      have hb := AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (hstar_prod (hR_bin 0 0) (hR_bin 1 1)) (R 1 0 - B 1 0)
      linarith [hR_close 1 0]
    have h3 : φ.norm (B 1 0 * (R 1 1 * R 0 0 + R 0 0 * R 1 1)) ≤ 32 * η :=
      (AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (by rw [Matrix.star_eq_conjTranspose, (hB_bin 1 0).1.eq, (hB_bin 1 0).2]) _).trans hZ1X1
    rw [hsplit]
    have ht1 := φ.norm_add_le
      (R 1 1 * (R 1 0 * R 0 0 - R 0 0 * R 1 0) +
        (R 1 1 * R 0 0 + R 0 0 * R 1 1) * (R 1 0 - B 1 0))
      (B 1 0 * (R 1 1 * R 0 0 + R 0 0 * R 1 1))
    have ht2 := φ.norm_add_le (R 1 1 * (R 1 0 * R 0 0 - R 0 0 * R 1 0))
      ((R 1 1 * R 0 0 + R 0 0 * R 1 1) * (R 1 0 - B 1 0))
    linarith
  have hZ12X2 : φ.norm ((R 1 1 * R 1 0) * R 0 1 + R 0 1 * (R 1 1 * R 1 0)) ≤ 46 * η := by
    have hZ12 : R 1 1 * R 1 0 = R 1 0 * R 1 1 := (hR_comm 1 0 1).eq.symm
    rw [hZ12]
    have hsplit : (R 1 0 * R 1 1) * R 0 1 + R 0 1 * (R 1 0 * R 1 1) =
        R 1 0 * (R 1 1 * R 0 1 - R 0 1 * R 1 1) +
        (R 1 0 * R 0 1 + R 0 1 * R 1 0) * (R 1 1 - B 1 1) +
        B 1 1 * (R 1 0 * R 0 1 + R 0 1 * R 1 0) := by
      have hc : B 1 1 * (R 1 0 * R 0 1 + R 0 1 * R 1 0) =
          (R 1 0 * R 0 1 + R 0 1 * R 1 0) * B 1 1 := by
        rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          (hRB_comm 1 0 1 1).eq.symm, (hRB_comm 0 1 1 1).eq.symm,
          Matrix.mul_assoc, Matrix.mul_assoc, (hRB_comm 0 1 1 1).eq.symm,
          (hRB_comm 1 0 1 1).eq.symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rw [hc]
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
    have h1 : φ.norm (R 1 0 * (R 1 1 * R 0 1 - R 0 1 * R 1 1)) ≤ 12 * η :=
      (AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (by rw [Matrix.star_eq_conjTranspose, (hR_bin 1 0).1.eq, (hR_bin 1 0).2]) _).trans hZ1X2
    have h2 : φ.norm ((R 1 0 * R 0 1 + R 0 1 * R 1 0) * (R 1 1 - B 1 1)) ≤ 2 * η := by
      rw [Matrix.add_mul]
      have h := φ.norm_add_le ((R 1 0 * R 0 1) * (R 1 1 - B 1 1))
        ((R 0 1 * R 1 0) * (R 1 1 - B 1 1))
      have ha := AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (hstar_prod (hR_bin 1 0) (hR_bin 0 1)) (R 1 1 - B 1 1)
      have hb := AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (hstar_prod (hR_bin 0 1) (hR_bin 1 0)) (R 1 1 - B 1 1)
      linarith [hR_close 1 1]
    have h3 : φ.norm (B 1 1 * (R 1 0 * R 0 1 + R 0 1 * R 1 0)) ≤ 32 * η :=
      (AlgState.norm_mul_le_of_star_mul_self_le_one φ
        (by rw [Matrix.star_eq_conjTranspose, (hB_bin 1 1).1.eq, (hB_bin 1 1).2]) _).trans hZ2X2
    rw [hsplit]
    have ht1 := φ.norm_add_le
      (R 1 0 * (R 1 1 * R 0 1 - R 0 1 * R 1 1) +
        (R 1 0 * R 0 1 + R 0 1 * R 1 0) * (R 1 1 - B 1 1))
      (B 1 1 * (R 1 0 * R 0 1 + R 0 1 * R 1 0))
    have ht2 := φ.norm_add_le (R 1 0 * (R 1 1 * R 0 1 - R 0 1 * R 1 1))
      ((R 1 0 * R 0 1 + R 0 1 * R 1 0) * (R 1 1 - B 1 1))
    linarith
  exact ⟨hZ2X1, hZ1X2, hZ1X1, hZ2X2, hZ12X1, hZ12X2⟩

/-! ### Reusable two-qubit Pauli compression isometry (`exists_twoQubit_isometry`) -/

/-- Equivalence between `Fin 2 → Bool` and `Bool × Bool`. -/
@[expose] def fin2FunEquivProd : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

theorem fin2FunEquivProd_apply (f : Fin 2 → Bool) :
    fin2FunEquivProd f = (f 0, f 1) := rfl

theorem fin2FunEquivProd_symm_apply (p : Bool × Bool) :
    fin2FunEquivProd.symm p = ![p.1, p.2] := rfl

/-- Reindexing `pauliXPow ![true, false]` yields `pauliXI`. -/
theorem reindex_pauliXPow_e0 :
    Matrix.reindex fin2FunEquivProd fin2FunEquivProd (pauliXPow ![true, false]) = pauliXI := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [reindex_apply, submatrix_apply, pauliXPow_apply, fin2FunEquivProd_symm_apply,
    pauliXI_apply]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [funext_iff, Fin.forall_fin_two, Bool.add_eq_xor]

/-- Reindexing `pauliXPow ![false, true]` yields `pauliIX`. -/
theorem reindex_pauliXPow_e1 :
    Matrix.reindex fin2FunEquivProd fin2FunEquivProd (pauliXPow ![false, true]) = pauliIX := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [reindex_apply, submatrix_apply, pauliXPow_apply, fin2FunEquivProd_symm_apply,
    pauliIX_apply]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [funext_iff, Fin.forall_fin_two, Bool.add_eq_xor]

/-- Reindexing `pauliZPow ![true, false]` yields `pauliZI`. -/
theorem reindex_pauliZPow_e0 :
    Matrix.reindex fin2FunEquivProd fin2FunEquivProd (pauliZPow ![true, false]) = pauliZI := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [reindex_apply, submatrix_apply, pauliZPow_apply, fin2FunEquivProd_symm_apply,
    pauliZI_apply]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and,
      Bool.add_eq_xor]

/-- Reindexing `pauliZPow ![false, true]` yields `pauliIZ`. -/
theorem reindex_pauliZPow_e1 :
    Matrix.reindex fin2FunEquivProd fin2FunEquivProd (pauliZPow ![false, true]) = pauliIZ := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [reindex_apply, submatrix_apply, pauliZPow_apply, fin2FunEquivProd_symm_apply,
    pauliIZ_apply]
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and,
      Bool.add_eq_xor]

private theorem ite_bin_mul_ite_bin {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U * U = 1) (b₁ b₂ : Bool) :
    (if b₁ then U else 1) * (if b₂ then U else 1) = if b₁ + b₂ then U else 1 := by
  cases b₁ <;> cases b₂ <;> simp [hU, Bool.add_eq_xor]

private theorem commute_ite_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U V : Matrix κ κ ℂ} (h : Commute U V) (b₁ b₂ : Bool) :
    Commute (if b₁ then U else 1) (if b₂ then V else 1) := by
  cases b₁ <;> cases b₂ <;> simp [h, Commute.one_left, Commute.one_right]

/-- Two-qubit Pauli extraction isometry: given commuting binary observables `(X₁, X₂)` and
commuting binary observables `(Z₁, Z₂)` on `ℂ^κ`, constructs an isometry
`W : Matrix ((Bool × Bool) × J) κ ℂ` intertwining `Z₁, Z₂` exactly with `σ_z ⊗ I`, `I ⊗ σ_z`
and `X₁, X₂` with `σ_x ⊗ I`, `I ⊗ σ_x` up to the twisted-commutator defect. -/
theorem exists_twoQubit_isometry.{u} {κ : Type u} [Fintype κ] [DecidableEq κ]
    {X₁ X₂ Z₁ Z₂ : Matrix κ κ ℂ}
    (hX₁ : IsBinaryObs X₁) (hX₂ : IsBinaryObs X₂) (hZ₁ : IsBinaryObs Z₁) (hZ₂ : IsBinaryObs Z₂)
    (hcX : Commute X₁ X₂) (hcZ : Commute Z₁ Z₂) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J)
      (W : Matrix ((Bool × Bool) × J) κ ℂ),
      IsMatrixIsometry W ∧
      W * Z₁ = (pauliZI ⊗ₖ (1 : Matrix J J ℂ)) * W ∧
      W * Z₂ = (pauliIZ ⊗ₖ (1 : Matrix J J ℂ)) * W ∧
      (∀ φ : AlgState (Matrix κ κ ℂ),
        let D₁ := W * X₁ - (pauliXI ⊗ₖ (1 : Matrix J J ℂ)) * W
        (φ (D₁ᴴ * D₁)).re = (1 / 4 : ℝ) *
          (φ.norm (Z₁ * X₁ + X₁ * Z₁) ^ 2 + φ.norm (Z₂ * X₁ - X₁ * Z₂) ^ 2 +
            φ.norm ((Z₁ * Z₂) * X₁ + X₁ * (Z₁ * Z₂)) ^ 2)) ∧
      (∀ φ : AlgState (Matrix κ κ ℂ),
        let D₂ := W * X₂ - (pauliIX ⊗ₖ (1 : Matrix J J ℂ)) * W
        (φ (D₂ᴴ * D₂)).re = (1 / 4 : ℝ) *
          (φ.norm (Z₁ * X₂ - X₂ * Z₁) ^ 2 + φ.norm (Z₂ * X₂ + X₂ * Z₂) ^ 2 +
            φ.norm ((Z₁ * Z₂) * X₂ + X₂ * (Z₁ * Z₂)) ^ 2)) := by
  let Xf : (Fin 2 → Bool) → Matrix κ κ ℂ := fun a =>
    (if a 0 then X₁ else 1) * (if a 1 then X₂ else 1)
  let Zf : (Fin 2 → Bool) → Matrix κ κ ℂ := fun b =>
    (if b 0 then Z₁ else 1) * (if b 1 then Z₂ else 1)
  have hXf_u : ∀ a, (Xf a)ᴴ * Xf a = 1 := fun a => by
    dsimp only [Xf]
    cases a 0 <;> cases a 1 <;>
      simp [conjTranspose_mul, hX₁.1.eq, hX₂.1.eq, hX₁.2, hX₂.2, Matrix.mul_assoc,
        ← Matrix.mul_assoc X₁ X₁]
  have hZf_u : ∀ b, (Zf b)ᴴ * Zf b = 1 := fun b => by
    dsimp only [Zf]
    cases b 0 <;> cases b 1 <;>
      simp [conjTranspose_mul, hZ₁.1.eq, hZ₂.1.eq, hZ₁.2, hZ₂.2, Matrix.mul_assoc,
        ← Matrix.mul_assoc Z₁ Z₁]
  have hXf_mul : ∀ a a', Xf a * Xf a' = Xf (a + a') := fun a a' => by
    dsimp only [Xf, Pi.add_apply]
    calc ((if a 0 then X₁ else 1) * (if a 1 then X₂ else 1)) *
          ((if a' 0 then X₁ else 1) * (if a' 1 then X₂ else 1))
        = (if a 0 then X₁ else 1) * ((if a 1 then X₂ else 1) * (if a' 0 then X₁ else 1)) *
            (if a' 1 then X₂ else 1) := by simp only [Matrix.mul_assoc]
      _ = (if a 0 then X₁ else 1) * ((if a' 0 then X₁ else 1) * (if a 1 then X₂ else 1)) *
            (if a' 1 then X₂ else 1) := by rw [(commute_ite_one hcX.symm (a 1) (a' 0)).eq]
      _ = ((if a 0 then X₁ else 1) * (if a' 0 then X₁ else 1)) *
            ((if a 1 then X₂ else 1) * (if a' 1 then X₂ else 1)) := by
            simp only [Matrix.mul_assoc]
      _ = (if a 0 + a' 0 then X₁ else 1) * (if a 1 + a' 1 then X₂ else 1) := by
            rw [ite_bin_mul_ite_bin hX₁.2, ite_bin_mul_ite_bin hX₂.2]
  have hZf_mul : ∀ b b', Zf b * Zf b' = Zf (b + b') := fun b b' => by
    dsimp only [Zf, Pi.add_apply]
    calc ((if b 0 then Z₁ else 1) * (if b 1 then Z₂ else 1)) *
          ((if b' 0 then Z₁ else 1) * (if b' 1 then Z₂ else 1))
        = (if b 0 then Z₁ else 1) * ((if b 1 then Z₂ else 1) * (if b' 0 then Z₁ else 1)) *
            (if b' 1 then Z₂ else 1) := by simp only [Matrix.mul_assoc]
      _ = (if b 0 then Z₁ else 1) * ((if b' 0 then Z₁ else 1) * (if b 1 then Z₂ else 1)) *
            (if b' 1 then Z₂ else 1) := by rw [(commute_ite_one hcZ.symm (b 1) (b' 0)).eq]
      _ = ((if b 0 then Z₁ else 1) * (if b' 0 then Z₁ else 1)) *
            ((if b 1 then Z₂ else 1) * (if b' 1 then Z₂ else 1)) := by
            simp only [Matrix.mul_assoc]
      _ = (if b 0 + b' 0 then Z₁ else 1) * (if b 1 + b' 1 then Z₂ else 1) := by
            rw [ite_bin_mul_ite_bin hZ₁.2, ite_bin_mul_ite_bin hZ₂.2]
  obtain ⟨J, _, _, W₀, hW₀_iso, hW₀_Z, _, hW₀_X⟩ :=
    exists_isometry_compress_intertwine_pauliFamily Xf Zf hXf_u hZf_u hXf_mul hZf_mul
  let e : (Fin 2 → Bool) × J ≃ (Bool × Bool) × J :=
    Equiv.prodCongr fin2FunEquivProd (Equiv.refl J)
  let R : Matrix ((Bool × Bool) × J) ((Fin 2 → Bool) × J) ℂ :=
    Matrix.reindex e (Equiv.refl _) (1 : Matrix ((Fin 2 → Bool) × J) ((Fin 2 → Bool) × J) ℂ)
  have hR_iso : IsMatrixIsometry R := by
    ext p q
    simp only [R, Matrix.mul_apply, conjTranspose_apply, reindex_apply, submatrix_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e p)]
    · by_cases h : p = q <;> simp [h]
    · intro x _ hx
      have hne : e.symm x ≠ p := fun h => hx (by rw [← h, e.apply_symm_apply])
      simp [hne]
    · simp
  have hR_kron : ∀ M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      R * (M ⊗ₖ (1 : Matrix J J ℂ)) =
        (Matrix.reindex fin2FunEquivProd fin2FunEquivProd M ⊗ₖ (1 : Matrix J J ℂ)) * R := by
    intro M
    ext ⟨q, j⟩ ⟨f, j'⟩
    simp only [R, Matrix.mul_apply, reindex_apply, submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm (q, j))
      (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    rw [Finset.sum_eq_single (e (f, j'))
      (fun x _ hx => by
        have hne : e.symm x ≠ (f, j') := fun h => hx (by rw [← h, e.apply_symm_apply])
        simp [hne]) (by simp)]
    simp only [ite_true, one_mul, mul_one, e.symm_apply_apply]
    change M (fin2FunEquivProd.symm q) f * (1 : Matrix J J ℂ) j j' =
      M (fin2FunEquivProd.symm q) (fin2FunEquivProd.symm (fin2FunEquivProd f)) *
        (1 : Matrix J J ℂ) j j'
    rw [fin2FunEquivProd.symm_apply_apply]
  let W : Matrix ((Bool × Bool) × J) κ ℂ := R * W₀
  have hW_iso : IsMatrixIsometry W := hR_iso.comp hW₀_iso
  have hWZ₁ : W * Z₁ = (pauliZI ⊗ₖ (1 : Matrix J J ℂ)) * W := by
    have hz := hW₀_Z ![true, false]
    have hZf0 : Zf ![true, false] = Z₁ := by simp [Zf]
    rw [hZf0] at hz
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc R, hR_kron, reindex_pauliZPow_e0,
      Matrix.mul_assoc]
  have hWZ₂ : W * Z₂ = (pauliIZ ⊗ₖ (1 : Matrix J J ℂ)) * W := by
    have hz := hW₀_Z ![false, true]
    have hZf1 : Zf ![false, true] = Z₂ := by simp [Zf]
    rw [hZf1] at hz
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc R, hR_kron, reindex_pauliZPow_e1,
      Matrix.mul_assoc]
  have hexp4 : ∀ (g : (Fin 2 → Bool) → Matrix κ κ ℂ),
      (𝔼 b : Fin 2 → Bool, g b) =
        ((4 : ℂ)⁻¹) • (g ![false, false] + g ![true, false] +
          g ![false, true] + g ![true, true]) := by
    intro g
    simp only [Finset.expect]
    have hcard : (univ : Finset (Fin 2 → Bool)).card = 4 := by decide
    have hsum : ∑ b : Fin 2 → Bool, g b =
        g ![false, false] + g ![true, false] + g ![false, true] + g ![true, true] := by
      rw [← Equiv.sum_comp fin2FunEquivProd.symm]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, fin2FunEquivProd, Equiv.coe_fn_symm_mk]
      abel
    rw [hcard, hsum, ← NNRat.cast_smul_eq_nnqsmul ℂ]
    norm_num
  refine ⟨J, inferInstance, inferInstance, W, hW_iso, hWZ₁, hWZ₂, ?_, ?_⟩
  · intro φ D₁
    have hD : D₁ = R * (W₀ * X₁ - (pauliXPow ![true, false] ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
      dsimp only [D₁, W]
      rw [Matrix.mul_sub, Matrix.mul_assoc R W₀, ← Matrix.mul_assoc R (pauliXPow _ ⊗ₖ _),
        hR_kron, reindex_pauliXPow_e0, Matrix.mul_assoc]
    have hDD : D₁ᴴ * D₁ =
        (W₀ * X₁ - (pauliXPow ![true, false] ⊗ₖ (1 : Matrix J J ℂ)) * W₀)ᴴ *
        (W₀ * X₁ - (pauliXPow ![true, false] ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
      rw [hD, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ R, hR_iso, Matrix.one_mul]
    have hx := hW₀_X ![true, false]
    have hXf0 : Xf ![true, false] = X₁ := by simp [Xf]
    rw [hXf0] at hx
    rw [hDD, hx, hexp4]
    have hb00 : Zf ![false, false] * X₁ -
        (signVal (![true, false] ⬝ᵥ ![false, false]) : ℂ) • (X₁ * Zf ![false, false]) = 0 := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor]
    have hb10 : Zf ![true, false] * X₁ -
        (signVal (![true, false] ⬝ᵥ ![true, false]) : ℂ) • (X₁ * Zf ![true, false]) =
        Z₁ * X₁ + X₁ * Z₁ := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor,
        sub_eq_add_neg]
    have hb01 : Zf ![false, true] * X₁ -
        (signVal (![true, false] ⬝ᵥ ![false, true]) : ℂ) • (X₁ * Zf ![false, true]) =
        Z₂ * X₁ - X₁ * Z₂ := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor]
    have hb11 : Zf ![true, true] * X₁ -
        (signVal (![true, false] ⬝ᵥ ![true, true]) : ℂ) • (X₁ * Zf ![true, true]) =
        (Z₁ * Z₂) * X₁ + X₁ * (Z₁ * Z₂) := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor,
        sub_eq_add_neg]
    dsimp only
    rw [hb00, hb10, hb01, hb11, conjTranspose_zero, Matrix.zero_mul, zero_add]
    have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h4, map_smul, map_add, map_add, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re,
      Complex.add_re, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← φ.norm_sq, ← φ.norm_sq, ← φ.norm_sq]
    ring
  · intro φ D₂
    have hD : D₂ = R * (W₀ * X₂ - (pauliXPow ![false, true] ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
      dsimp only [D₂, W]
      rw [Matrix.mul_sub, Matrix.mul_assoc R W₀, ← Matrix.mul_assoc R (pauliXPow _ ⊗ₖ _),
        hR_kron, reindex_pauliXPow_e1, Matrix.mul_assoc]
    have hDD : D₂ᴴ * D₂ =
        (W₀ * X₂ - (pauliXPow ![false, true] ⊗ₖ (1 : Matrix J J ℂ)) * W₀)ᴴ *
        (W₀ * X₂ - (pauliXPow ![false, true] ⊗ₖ (1 : Matrix J J ℂ)) * W₀) := by
      rw [hD, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ R, hR_iso, Matrix.one_mul]
    have hx := hW₀_X ![false, true]
    have hXf1 : Xf ![false, true] = X₂ := by simp [Xf]
    rw [hXf1] at hx
    rw [hDD, hx, hexp4]
    have hb00 : Zf ![false, false] * X₂ -
        (signVal (![false, true] ⬝ᵥ ![false, false]) : ℂ) • (X₂ * Zf ![false, false]) = 0 := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor]
    have hb10 : Zf ![true, false] * X₂ -
        (signVal (![false, true] ⬝ᵥ ![true, false]) : ℂ) • (X₂ * Zf ![true, false]) =
        Z₁ * X₂ - X₂ * Z₁ := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor]
    have hb01 : Zf ![false, true] * X₂ -
        (signVal (![false, true] ⬝ᵥ ![false, true]) : ℂ) • (X₂ * Zf ![false, true]) =
        Z₂ * X₂ + X₂ * Z₂ := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor,
        sub_eq_add_neg]
    have hb11 : Zf ![true, true] * X₂ -
        (signVal (![false, true] ⬝ᵥ ![true, true]) : ℂ) • (X₂ * Zf ![true, true]) =
        (Z₁ * Z₂) * X₂ + X₂ * (Z₁ * Z₂) := by
      simp [Zf, dotProduct, Fin.sum_univ_two, signVal, Bool.mul_eq_and, Bool.add_eq_xor,
        sub_eq_add_neg]
    dsimp only
    rw [hb00, hb10, hb01, hb11, conjTranspose_zero, Matrix.zero_mul, zero_add]
    have h4 : (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h4, map_smul, map_add, map_add, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re,
      Complex.add_re, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← φ.norm_sq, ← φ.norm_sq, ← φ.norm_sq]
    ring

end Papers.arxiv_1802_04926
