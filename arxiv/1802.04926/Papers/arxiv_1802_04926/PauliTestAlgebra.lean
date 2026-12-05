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
public import Papers.arxiv_1802_04926.GHZTest
public import Papers.arxiv_1802_04926.MagicSquareAlgebra
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The three-player Pauli test: game definition, marginals, and completeness (`fig:3pauli`)

This module formalizes the game definition (`fig:3pauli`), uniform question marginals, honest
strategies, and completeness (Theorem 5, items 1–3) of Ji, Leung, and Vidick,
*A three-player coherent state embezzlement game* (`arXiv:1802.04926`).

## Main definitions

* `Pauli1`: single-qubit Pauli label `{I, X, Y, Z}`.
* `msCellPauli`, `msGroupPauli`, `msGroupBit`: the 4-element Pauli group `G_q` and derived answer
  bits associated with each Magic Square line `q : MSQuestion`.
* `ghzStabSign`, `twoGHZStabSign`: the exact signed stabilizer tables of `|GHZ⟩` and `|GHZ⟩⊗²`.
* `pauliTestAccepts`, `pauliTestGame`: the three-player `Pauli` test of Figure 1 (`fig:3pauli`).
* `twoGHZState`, `twoGHZTargetState`: the target state `|GHZ⟩₁₂₃ ⊗ |GHZ⟩₁₂₃ ⊗ |ψ'⟩` in player
  register order.
* `pauliHonestMeas`, `stdPauliMeas`: honest strategies from commuting Pauli triples and on standard
  two-qubit registers.

## Main results

* `pauliTestGame_marginal₁`, `pauliTestGame_marginal₂`, `pauliTestGame_marginal₃`: uniform
  question marginals over `MSQuestion` (Theorem 5, item 1).
* `pauliTestGame_completeness`: probability-1 strategy from two commuting Pauli triples per player
  on an eigenvalue-1 eigenstate of `G(X₁, Y₁) · G(X₂, Y₂)` (Theorem 5, item 3).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.PCP
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Single-qubit Pauli labels, `G_q`, and the two-GHZ stabilizer table -/

/-- Single-qubit Pauli operator labels `{I, X, Y, Z}`. -/
inductive Pauli1 : Type
  | I
  | X
  | Y
  | Z
  deriving DecidableEq, Repr

instance : Fintype Pauli1 where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

/-- Unsigned two-qubit Pauli operator at position `k : Fin 3` of Magic Square line `q`
(`eq:ms`). -/
@[expose] def msCellPauli : MSQuestion → Fin 3 → Pauli1 × Pauli1
  | .r1, 0 => (.X, .I)
  | .r1, 1 => (.I, .X)
  | .r1, 2 => (.X, .X)
  | .r2, 0 => (.I, .Z)
  | .r2, 1 => (.Z, .I)
  | .r2, 2 => (.Z, .Z)
  | .r3, 0 => (.X, .Z)
  | .r3, 1 => (.Z, .X)
  | .r3, 2 => (.Y, .Y)
  | .c1, 0 => (.X, .I)
  | .c1, 1 => (.I, .Z)
  | .c1, 2 => (.X, .Z)
  | .c2, 0 => (.I, .X)
  | .c2, 1 => (.Z, .I)
  | .c2, 2 => (.Z, .X)
  | .c3, 0 => (.X, .X)
  | .c3, 1 => (.Z, .Z)
  | .c3, 2 => (.Y, .Y)

/-- Unsigned two-qubit Pauli element of the 4-element group `G_q` (`fig:3pauli`), indexed by
`Option (Fin 3)` with `none ↦ (I, I)`. -/
@[expose] def msGroupPauli (q : MSQuestion) : Option (Fin 3) → Pauli1 × Pauli1
  | none => (.I, .I)
  | some k => msCellPauli q k

/-- Answer bit (`false ↔ +1`, `true ↔ -1`) associated with element `s` of `G_q` given a player's
2-bit reply `a : Bool × Bool`. For `c₃` and `some 2`, `msLineBit` supplies the negated product. -/
@[expose] def msGroupBit (q : MSQuestion) (s : Option (Fin 3)) (a : Bool × Bool) : Bool :=
  match s with
  | none => false
  | some k => msLineBit q k a

/-- Observable associated with element `s` of `G_q` for a 4-outcome POVM `M`. -/
noncomputable def msGroupObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) : Option (Fin 3) → Matrix κ κ ℂ
  | none => 1
  | some k => msObs M q k

/-- `msGroupObs` at `none` is the identity matrix. -/
theorem msGroupObs_none {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) : msGroupObs M q none = 1 := by rfl

/-- `msGroupObs` at `some k` is `msObs M q k`. -/
theorem msGroupObs_some {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) (k : Fin 3) :
    msGroupObs M q (some k) = msObs M q k := by rfl

/-- `msGroupObs` expands as a signed sum of POVM effects. -/
theorem msGroupObs_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) (s : Option (Fin 3)) :
    msGroupObs M q s = ∑ a : Bool × Bool, (signVal (msGroupBit q s a) : ℂ) • M.effect a := by
  cases s with
  | none => simp [msGroupObs, msGroupBit, signVal, M.sum_effect]
  | some k => exact msObs_eq_sum M q k

/-- For a projective 4-outcome POVM, `msGroupObs` is a binary observable. -/
theorem isBinaryObs_msGroupObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (hM : M.toMeasurement.IsProjective)
    (q : MSQuestion) (s : Option (Fin 3)) : IsBinaryObs (msGroupObs M q s) := by
  cases s with
  | none => exact isBinaryObs_one
  | some k => exact isBinaryObs_msObs M hM q k

/-- Exact stabilizer sign table for one copy of `|GHZ⟩`: returns `some false` when `+P₁⊗P₂⊗P₃`
stabilizes `|GHZ⟩`, `some true` when `-P₁⊗P₂⊗P₃` stabilizes `|GHZ⟩`, and `none` otherwise. -/
@[expose] def ghzStabSign : Pauli1 → Pauli1 → Pauli1 → Option Bool
  | .I, .I, .I => some false
  | .Z, .Z, .I => some false
  | .I, .Z, .Z => some false
  | .Z, .I, .Z => some false
  | .X, .X, .X => some false
  | .Y, .Y, .X => some true
  | .X, .Y, .Y => some true
  | .Y, .X, .Y => some true
  | _, _, _ => none

/-- Exact stabilizer sign table for two copies `|GHZ⟩⊗²` (`fig:3pauli`). -/
@[expose] def twoGHZStabSign (p₁ p₂ p₃ : Pauli1 × Pauli1) : Option Bool :=
  match ghzStabSign p₁.1 p₂.1 p₃.1, ghzStabSign p₁.2 p₂.2 p₃.2 with
  | some s₁, some s₂ => some (xor s₁ s₂)
  | _, _ => none

/-- Acceptance predicate of the 3-player `Pauli` test (`fig:3pauli`): checks every triple
`P ∈ G_{q₁} × G_{q₂} × G_{q₃}` such that `±P` stabilizes `|GHZ⟩⊗²`. -/
@[expose] def pauliTestAccepts (q₁ q₂ q₃ : MSQuestion) (a b c : Bool × Bool) : Bool :=
  decide (∀ t : Option (Fin 3) × Option (Fin 3) × Option (Fin 3),
    (match twoGHZStabSign (msGroupPauli q₁ t.1) (msGroupPauli q₂ t.2.1)
        (msGroupPauli q₃ t.2.2) with
    | none => true
    | some s => decide (xor (xor (msGroupBit q₁ t.1 a) (msGroupBit q₂ t.2.1 b))
        (msGroupBit q₃ t.2.2 c) = s)) = true)

theorem pauliTestAccepts_eq_true_iff (q₁ q₂ q₃ : MSQuestion) (a b c : Bool × Bool) :
    pauliTestAccepts q₁ q₂ q₃ a b c = true ↔
      ∀ t : Option (Fin 3) × Option (Fin 3) × Option (Fin 3),
        (match twoGHZStabSign (msGroupPauli q₁ t.1) (msGroupPauli q₂ t.2.1)
            (msGroupPauli q₃ t.2.2) with
        | none => true
        | some s => decide (xor (xor (msGroupBit q₁ t.1 a) (msGroupBit q₂ t.2.1 b))
            (msGroupBit q₃ t.2.2 c) = s)) = true := by
  rw [pauliTestAccepts, decide_eq_true_eq]

theorem pauliTestAccepts_eq_false_iff (q₁ q₂ q₃ : MSQuestion) (a b c : Bool × Bool) :
    pauliTestAccepts q₁ q₂ q₃ a b c = false ↔
      ¬ ∀ t : Option (Fin 3) × Option (Fin 3) × Option (Fin 3),
        (match twoGHZStabSign (msGroupPauli q₁ t.1) (msGroupPauli q₂ t.2.1)
            (msGroupPauli q₃ t.2.2) with
        | none => true
        | some s => decide (xor (xor (msGroupBit q₁ t.1 a) (msGroupBit q₂ t.2.1 b))
            (msGroupBit q₃ t.2.2 c) = s)) = true := by
  rw [pauliTestAccepts, decide_eq_false_iff_not]

/-- The three-player `Pauli` test of Figure 1 (`fig:3pauli`). -/
noncomputable def pauliTestGame :
    ThreePlayerGame (MSQuestion × MSQuestion × MSQuestion)
      MSQuestion MSQuestion MSQuestion (Bool × Bool) (Bool × Bool) (Bool × Bool) where
  seed := Cslib.Probability.PMF.uniformOfFintype (MSQuestion × MSQuestion × MSQuestion)
  query r := r
  accepts r a b c := pauliTestAccepts r.1 r.2.1 r.2.2 a b c

/-- Seed distribution of `pauliTestGame`. -/
theorem pauliTestGame_seed :
    pauliTestGame.seed =
      Cslib.Probability.PMF.uniformOfFintype (MSQuestion × MSQuestion × MSQuestion) := by rfl

/-- Query map of `pauliTestGame`. -/
theorem pauliTestGame_query (r : MSQuestion × MSQuestion × MSQuestion) :
    pauliTestGame.query r = r := by rfl

/-- Acceptance predicate of `pauliTestGame`. -/
theorem pauliTestGame_accepts (r : MSQuestion × MSQuestion × MSQuestion) (a b c : Bool × Bool) :
    pauliTestGame.accepts r a b c = pauliTestAccepts r.1 r.2.1 r.2.2 a b c := by rfl

/-- Regrouping equivalence between player order `((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)`
and copy order `((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)`. -/
@[expose, simps] def twoGHZRegroupEquiv :
    (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) ≃
      (((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) where
  toFun p := (((p.1.1.1, p.1.2.1), p.2.1), ((p.1.1.2, p.1.2.2), p.2.2))
  invFun q := (((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), (q.1.2, q.2.2))
  left_inv p := by rcases p with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩; rfl

/-- Two copies of `|GHZ⟩` in player register order `((P₁) × (P₂)) × (P₃)`. -/
noncomputable def twoGHZState :
    EuclideanSpace ℂ (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) :=
  WithLp.toLp 2 fun p => (prodState ghzState ghzState).ofLp (twoGHZRegroupEquiv p)

/-- Coordinate evaluation of `twoGHZState`. -/
theorem twoGHZState_ofLp (p : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) :
    twoGHZState.ofLp p = (prodState ghzState ghzState).ofLp (twoGHZRegroupEquiv p) := by rfl

/-- `twoGHZState` has unit norm. -/
theorem norm_twoGHZState : ‖twoGHZState‖ = 1 := by
  rw [EuclideanSpace.norm_eq, ← one_mul (1 : ℝ), ← norm_ghzState, ← norm_prodState,
    EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp twoGHZRegroupEquiv
    (fun q => ‖(prodState ghzState ghzState).ofLp q‖ ^ 2)

/-- Target state `|GHZ⟩₁₂₃ ⊗ |GHZ⟩₁₂₃ ⊗ |ψ'⟩` in player register order. -/
noncomputable def twoGHZTargetState {J₁ J₂ J₃ : Type*}
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) :
    EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
  WithLp.toLp 2 fun p =>
    (prodState twoGHZState ψ').ofLp (tripleRegroupEquiv (Bool × Bool) J₁ (Bool × Bool) J₂
      (Bool × Bool) J₃ p)

/-- Coordinate evaluation of `twoGHZTargetState`. -/
theorem twoGHZTargetState_ofLp {J₁ J₂ J₃ : Type*} (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃))
    (p : (((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :
    (twoGHZTargetState ψ').ofLp p =
      (prodState twoGHZState ψ').ofLp (tripleRegroupEquiv (Bool × Bool) J₁ (Bool × Bool) J₂
        (Bool × Bool) J₃ p) := by rfl

/-- `twoGHZTargetState ψ'` has the same norm as `ψ'`. -/
theorem norm_twoGHZTargetState {J₁ J₂ J₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) : ‖twoGHZTargetState ψ'‖ = ‖ψ'‖ := by
  rw [EuclideanSpace.norm_eq, ← one_mul ‖ψ'‖, ← norm_twoGHZState, ← norm_prodState,
    EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp (tripleRegroupEquiv (Bool × Bool) J₁ (Bool × Bool) J₂ (Bool × Bool) J₃)
    (fun q => ‖(prodState twoGHZState ψ').ofLp q‖ ^ 2)

/-- Product of three finite sums expanded in exact `(a, b, c)` nesting order. -/
theorem sum_triple_mul {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [Semiring R]
    (f : α → R) (g : β → R) (h : γ → R) :
    ((∑ a, f a) * (∑ b, g b)) * (∑ c, h c) = ∑ a, ∑ b, ∑ c, f a * g b * h c := by
  calc ((∑ a, f a) * (∑ b, g b)) * (∑ c, h c)
      = (∑ a, f a * ∑ b, g b) * (∑ c, h c) := by rw [Finset.sum_mul]
    _ = ∑ a, (f a * ∑ b, g b) * (∑ c, h c) := Finset.sum_mul ..
    _ = ∑ a, (∑ b, f a * g b) * (∑ c, h c) := by simp_rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, (f a * g b) * (∑ c, h c) := by simp_rw [Finset.sum_mul]
    _ = ∑ a, ∑ b, ∑ c, f a * g b * h c := by simp_rw [Finset.mul_sum]

/-! ### Item 1: Uniform question marginals -/

/-- The cardinality of the triple question space `MSQuestion × MSQuestion × MSQuestion` is 216. -/
theorem card_msQuestion_triple :
    Fintype.card (MSQuestion × MSQuestion × MSQuestion) = 216 := by
  simp [Fintype.card_prod, card_msQuestion]

/-- Player 1's marginal question distribution in `pauliTestGame` is uniform over `MSQuestion`. -/
theorem pauliTestGame_marginal₁ :
    pauliTestGame.seed.map (fun r => (pauliTestGame.query r).1) =
      Cslib.Probability.PMF.uniformOfFintype MSQuestion := by
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [pauliTestGame_seed, pauliTestGame_query, Cslib.Probability.PMF.uniformOfFintype_apply,
    card_msQuestion_triple, card_msQuestion, Nat.cast_ofNat]
  rw [Finset.sum_eq_single q (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx])
    (by simp)]
  simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_msQuestion,
    nsmul_eq_mul]
  rw [show (216 : ENNReal) = 36 * 6 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    show (6 * 6 : ℕ) = 36 by norm_num, Nat.cast_ofNat,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Player 2's marginal question distribution in `pauliTestGame` is uniform over `MSQuestion`. -/
theorem pauliTestGame_marginal₂ :
    pauliTestGame.seed.map (fun r => (pauliTestGame.query r).2.1) =
      Cslib.Probability.PMF.uniformOfFintype MSQuestion := by
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [pauliTestGame_seed, pauliTestGame_query, Cslib.Probability.PMF.uniformOfFintype_apply,
    card_msQuestion_triple, card_msQuestion, Nat.cast_ofNat]
  have hinner : (∑ y : MSQuestion, ∑ z : MSQuestion, if q = y then (216 : ENNReal)⁻¹ else 0) =
      6 * (216 : ENNReal)⁻¹ := by
    rw [Finset.sum_eq_single q (fun y _ hy => Finset.sum_eq_zero fun z _ => by simp [Ne.symm hy])
      (by simp)]
    simp [Finset.sum_const, Finset.card_univ, card_msQuestion]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_msQuestion, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← mul_assoc, show (6 : ENNReal) * 6 = 36 by norm_num,
    show (216 : ENNReal) = 36 * 6 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Player 3's marginal question distribution in `pauliTestGame` is uniform over `MSQuestion`. -/
theorem pauliTestGame_marginal₃ :
    pauliTestGame.seed.map (fun r => (pauliTestGame.query r).2.2) =
      Cslib.Probability.PMF.uniformOfFintype MSQuestion := by
  ext q
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [pauliTestGame_seed, pauliTestGame_query, Cslib.Probability.PMF.uniformOfFintype_apply,
    card_msQuestion_triple, card_msQuestion, Nat.cast_ofNat]
  have hinner : (∑ z : MSQuestion, if q = z then (216 : ENNReal)⁻¹ else 0) = (216 : ENNReal)⁻¹ := by
    rw [Finset.sum_eq_single q (fun z _ hz => by simp [Ne.symm hz]) (by simp)]
    simp only [ite_true]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, card_msQuestion, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← mul_assoc, show (6 : ENNReal) * 6 = 36 by norm_num,
    show (216 : ENNReal) = 36 * 6 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-! ### Item 3: Honest strategy and completeness (`thm:3pauli`, item 3) -/

/-- Interpret a `Pauli1` label using a Pauli triple `(X, Y, Z)`. -/
@[expose] def pauli1Op {ι : Type*} [DecidableEq ι] (X Y Z : Matrix ι ι ℂ) :
    Pauli1 → Matrix ι ι ℂ
  | .I => 1
  | .X => X
  | .Y => Y
  | .Z => Z

/-- Interpret a two-qubit Pauli label using two commuting Pauli triples. -/
@[expose] def pauli2Op {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Matrix ι ι ℂ) (p : Pauli1 × Pauli1) : Matrix ι ι ℂ :=
  pauli1Op X₁ Y₁ Z₁ p.1 * pauli1Op X₂ Y₂ Z₂ p.2

private theorem pauli1Op_isBinaryObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : Matrix ι ι ℂ} (h : IsPauliTriple X Y Z) (p : Pauli1) :
    IsBinaryObs (pauli1Op X Y Z p) := by
  cases p
  · exact isBinaryObs_one
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

private theorem commute_pauli1Op {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Matrix ι ι ℂ}
    (cXX : Commute X₁ X₂) (cXY : Commute X₁ Y₂) (cXZ : Commute X₁ Z₂)
    (cYX : Commute Y₁ X₂) (cYY : Commute Y₁ Y₂) (cYZ : Commute Y₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZY : Commute Z₁ Y₂) (cZZ : Commute Z₁ Z₂)
    (p₁ p₂ : Pauli1) : Commute (pauli1Op X₁ Y₁ Z₁ p₁) (pauli1Op X₂ Y₂ Z₂ p₂) := by
  cases p₁ <;> cases p₂ <;>
    first | exact Commute.one_left _ | exact Commute.one_right _ | assumption

private theorem mul_four_swap_pt {ι : Type*} [Fintype ι] {A B C D : Matrix ι ι ℂ}
    (h : Commute B C) : (A * B) * (C * D) = (A * C) * (B * D) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B C, h.eq, Matrix.mul_assoc, ← Matrix.mul_assoc]

private theorem pauli2Op_isBinaryObs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Matrix ι ι ℂ}
    (h1 : IsPauliTriple X₁ Y₁ Z₁) (h2 : IsPauliTriple X₂ Y₂ Z₂)
    (cXX : Commute X₁ X₂) (cXY : Commute X₁ Y₂) (cXZ : Commute X₁ Z₂)
    (cYX : Commute Y₁ X₂) (cYY : Commute Y₁ Y₂) (cYZ : Commute Y₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZY : Commute Z₁ Y₂) (cZZ : Commute Z₁ Z₂)
    (p : Pauli1 × Pauli1) : IsBinaryObs (pauli2Op X₁ Y₁ Z₁ X₂ Y₂ Z₂ p) :=
  (pauli1Op_isBinaryObs h1 p.1).mul_of_commute (pauli1Op_isBinaryObs h2 p.2)
    (commute_pauli1Op cXX cXY cXZ cYX cYY cYZ cZX cZY cZZ p.1 p.2)

/-- Honest 4-outcome projective POVM on line `q` built solely from two commuting Pauli triples. -/
noncomputable def pauliHonestMeas {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Matrix ι ι ℂ}
    (h1 : IsPauliTriple X₁ Y₁ Z₁) (h2 : IsPauliTriple X₂ Y₂ Z₂)
    (cXX : Commute X₁ X₂) (cXY : Commute X₁ Y₂) (cXZ : Commute X₁ Z₂)
    (cYX : Commute Y₁ X₂) (cYY : Commute Y₁ Y₂) (cYZ : Commute Y₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZY : Commute Z₁ Y₂) (cZZ : Commute Z₁ Z₂)
    (q : MSQuestion) : POVM (Bool × Bool) ι :=
  povmOfCommutingObs (pauli2Op X₁ Y₁ Z₁ X₂ Y₂ Z₂ (msCellPauli q 0))
    (pauli2Op X₁ Y₁ Z₁ X₂ Y₂ Z₂ (msCellPauli q 1))
    (pauli2Op_isBinaryObs h1 h2 cXX cXY cXZ cYX cYY cYZ cZX cZY cZZ _)
    (pauli2Op_isBinaryObs h1 h2 cXX cXY cXZ cYX cYY cYZ cZX cZY cZZ _) (by
      have hXZ1 := h1.isAntiCommutingPair_XZ.2.2
      have hXZ2 := h2.isAntiCommutingPair_XZ.2.2
      have hZX2 : Z₂ * X₂ = -(X₂ * Z₂) := by rw [hXZ2, neg_neg]
      cases q <;>
      · change _ * _ = _ * _
        simp only [msCellPauli, pauli2Op, pauli1Op, Matrix.one_mul, Matrix.mul_one]
        first
        | exact cXX
        | exact cZZ.symm
        | exact cXZ
        | exact cZX.symm
        | (calc (X₁ * Z₂) * (Z₁ * X₂) = (X₁ * Z₁) * (Z₂ * X₂) := mul_four_swap_pt cZZ.symm
            _ = (-(Z₁ * X₁)) * (-(X₂ * Z₂)) := by rw [hXZ1, hZX2]
            _ = (Z₁ * X₁) * (X₂ * Z₂) := by simp
            _ = (Z₁ * X₂) * (X₁ * Z₂) := mul_four_swap_pt cXX)
        | (calc (X₁ * X₂) * (Z₁ * Z₂) = (X₁ * Z₁) * (X₂ * Z₂) := mul_four_swap_pt cZX.symm
            _ = (-(Z₁ * X₁)) * (-(Z₂ * X₂)) := by rw [hXZ1, hXZ2]
            _ = (Z₁ * X₁) * (Z₂ * X₂) := by simp
            _ = (Z₁ * Z₂) * (X₁ * X₂) := mul_four_swap_pt cXZ))

/-- On every line `q` and group element `s`, `msGroupObs` of `pauliHonestMeas` equals `pauli2Op`. -/
theorem msGroupObs_pauliHonestMeas {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Matrix ι ι ℂ}
    (h1 : IsPauliTriple X₁ Y₁ Z₁) (h2 : IsPauliTriple X₂ Y₂ Z₂)
    (cXX : Commute X₁ X₂) (cXY : Commute X₁ Y₂) (cXZ : Commute X₁ Z₂)
    (cYX : Commute Y₁ X₂) (cYY : Commute Y₁ Y₂) (cYZ : Commute Y₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZY : Commute Z₁ Y₂) (cZZ : Commute Z₁ Z₂)
    (q : MSQuestion) (s : Option (Fin 3)) :
    msGroupObs (pauliHonestMeas h1 h2 cXX cXY cXZ cYX cYY cYZ cZX cZY cZZ q) q s =
      pauli2Op X₁ Y₁ Z₁ X₂ Y₂ Z₂ (msGroupPauli q s) := by
  cases s with
  | none => simp [msGroupObs, msGroupPauli, pauli2Op, pauli1Op]
  | some k =>
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact msObs_povmOfCommutingObs_zero ..
    · exact msObs_povmOfCommutingObs_one ..
    · rw [msGroupObs, pauliHonestMeas, msObs_povmOfCommutingObs_two]
      cases q with
      | r1 => simp [msGroupPauli, msCellPauli, pauli2Op, pauli1Op]
      | r2 => simp [msGroupPauli, msCellPauli, pauli2Op, pauli1Op, cZZ.eq]
      | r3 =>
        simp only [msGroupPauli, msCellPauli, pauli2Op, pauli1Op, reduceCtorEq, ite_false]
        calc (X₁ * Z₂) * (Z₁ * X₂) = (X₁ * Z₁) * (Z₂ * X₂) := mul_four_swap_pt cZZ.symm
          _ = (-(Complex.I • Y₁)) * (Complex.I • Y₂) := by rw [h1.mul_XZ, h2.mul_ZX]
          _ = Y₁ * Y₂ := by
              rw [neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
                neg_smul, one_smul, neg_neg]
      | c1 => simp [msGroupPauli, msCellPauli, pauli2Op, pauli1Op]
      | c2 => simp [msGroupPauli, msCellPauli, pauli2Op, pauli1Op, cZX.eq.symm]
      | c3 =>
        simp only [msGroupPauli, msCellPauli, pauli2Op, pauli1Op, ite_true]
        calc -((X₁ * X₂) * (Z₁ * Z₂)) = -((X₁ * Z₁) * (X₂ * Z₂)) := by
              rw [mul_four_swap_pt cZX.symm]
          _ = -((-(Complex.I • Y₁)) * (-(Complex.I • Y₂))) := by rw [h1.mul_XZ, h2.mul_XZ]
          _ = Y₁ * Y₂ := by
              rw [neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
                neg_smul, one_smul, neg_neg]

private theorem isPauliTriple_kron_left :
    IsPauliTriple (sigmaX ⊗ₖ (1 : Matrix Bool Bool ℂ)) (sigmaY ⊗ₖ 1) (sigmaZ ⊗ₖ 1) :=
  ⟨isBinaryObs_sigmaX.kronecker isBinaryObs_one,
   isBinaryObs_sigmaY.kronecker isBinaryObs_one,
   isBinaryObs_sigmaZ.kronecker isBinaryObs_one, by
    rw [← mul_kronecker_mul, sigmaX_mul_sigmaY, Matrix.mul_one, smul_kronecker]⟩

private theorem isPauliTriple_kron_right :
    IsPauliTriple ((1 : Matrix Bool Bool ℂ) ⊗ₖ sigmaX) (1 ⊗ₖ sigmaY) (1 ⊗ₖ sigmaZ) :=
  ⟨isBinaryObs_one.kronecker isBinaryObs_sigmaX,
   isBinaryObs_one.kronecker isBinaryObs_sigmaY,
   isBinaryObs_one.kronecker isBinaryObs_sigmaZ, by
    rw [← mul_kronecker_mul, sigmaX_mul_sigmaY, Matrix.mul_one, kronecker_smul]⟩

/-- Standard two-qubit honest measurement for `pauliTestGame` on `Bool × Bool`. -/
noncomputable def stdPauliMeas : MSQuestion → POVM (Bool × Bool) (Bool × Bool) :=
  pauliHonestMeas isPauliTriple_kron_left isPauliTriple_kron_right
    (by change (sigmaX ⊗ₖ 1) * (1 ⊗ₖ sigmaX) = (1 ⊗ₖ sigmaX) * (sigmaX ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaX ⊗ₖ 1) * (1 ⊗ₖ sigmaY) = (1 ⊗ₖ sigmaY) * (sigmaX ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaX ⊗ₖ 1) * (1 ⊗ₖ sigmaZ) = (1 ⊗ₖ sigmaZ) * (sigmaX ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaY ⊗ₖ 1) * (1 ⊗ₖ sigmaX) = (1 ⊗ₖ sigmaX) * (sigmaY ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaY ⊗ₖ 1) * (1 ⊗ₖ sigmaY) = (1 ⊗ₖ sigmaY) * (sigmaY ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaY ⊗ₖ 1) * (1 ⊗ₖ sigmaZ) = (1 ⊗ₖ sigmaZ) * (sigmaY ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaZ ⊗ₖ 1) * (1 ⊗ₖ sigmaX) = (1 ⊗ₖ sigmaX) * (sigmaZ ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaZ ⊗ₖ 1) * (1 ⊗ₖ sigmaY) = (1 ⊗ₖ sigmaY) * (sigmaZ ⊗ₖ 1)
        simp [← mul_kronecker_mul])
    (by change (sigmaZ ⊗ₖ 1) * (1 ⊗ₖ sigmaZ) = (1 ⊗ₖ sigmaZ) * (sigmaZ ⊗ₖ 1)
        simp [← mul_kronecker_mul])

/-- `msGroupObs` of `stdPauliMeas q` equals the corresponding tensor product of standard
single-qubit Pauli matrices. -/
theorem msGroupObs_stdPauliMeas (q : MSQuestion) (s : Option (Fin 3)) :
    msGroupObs (stdPauliMeas q) q s =
      pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q s).1 ⊗ₖ
      pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q s).2 := by
  rw [stdPauliMeas, msGroupObs_pauliHonestMeas]
  cases h1 : (msGroupPauli q s).1 <;> cases h2 : (msGroupPauli q s).2 <;>
    simp [pauli2Op, pauli1Op, h1, h2, ← mul_kronecker_mul]

/-- Explicit Walsh-Hadamard inversion formula recovering each effect of any 4-outcome POVM from its
`msGroupObs` observables. -/
theorem povm_effect_eq_msGroupObs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : POVM (Bool × Bool) κ) (q : MSQuestion) (a : Bool × Bool) :
    M.effect a =
      (4⁻¹ : ℂ) • (1 + (signVal (msLineBit q 0 a) : ℂ) • msGroupObs M q (some 0) +
        (signVal (msLineBit q 1 a) : ℂ) • msGroupObs M q (some 1) +
        (signVal (msLineBit q 2 a) : ℂ) • msGroupObs M q (some 2)) := by
  have hsum : 1 = ∑ b : Bool × Bool, M.effect b := M.sum_effect.symm
  rw [msGroupObs_eq_sum, msGroupObs_eq_sum, msGroupObs_eq_sum, hsum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rcases a with ⟨a₁, a₂⟩
  cases q <;> cases a₁ <;> cases a₂ <;>
    simp [msGroupBit, msLineBit_zero, msLineBit_one, msLineBit_two, signVal] <;> module

/-- `stdPauliMeas q` is a projective measurement for every `q : MSQuestion`. -/
theorem isProjective_stdPauliMeas (q : MSQuestion) :
    (stdPauliMeas q).toMeasurement.IsProjective := by
  intro a
  change (stdPauliMeas q).effect a * (stdPauliMeas q).effect a = (stdPauliMeas q).effect a
  let P₀ := msGroupObs (stdPauliMeas q) q (some 0)
  let P₁ := msGroupObs (stdPauliMeas q) q (some 1)
  let P₂ := msGroupObs (stdPauliMeas q) q (some 2)
  have hP0 : P₀ * P₀ = 1 := by
    simp only [P₀, msGroupObs_stdPauliMeas, msGroupPauli]
    have h1 := pauli1Op_isBinaryObs
      ⟨isBinaryObs_sigmaX, isBinaryObs_sigmaY, isBinaryObs_sigmaZ, sigmaX_mul_sigmaY⟩
      (msCellPauli q 0).1
    have h2 := pauli1Op_isBinaryObs
      ⟨isBinaryObs_sigmaX, isBinaryObs_sigmaY, isBinaryObs_sigmaZ, sigmaX_mul_sigmaY⟩
      (msCellPauli q 0).2
    rw [← mul_kronecker_mul, h1.2, h2.2, one_kronecker_one]
  have hP1 : P₁ * P₁ = 1 := by
    simp only [P₁, msGroupObs_stdPauliMeas, msGroupPauli]
    have h1 := pauli1Op_isBinaryObs
      ⟨isBinaryObs_sigmaX, isBinaryObs_sigmaY, isBinaryObs_sigmaZ, sigmaX_mul_sigmaY⟩
      (msCellPauli q 1).1
    have h2 := pauli1Op_isBinaryObs
      ⟨isBinaryObs_sigmaX, isBinaryObs_sigmaY, isBinaryObs_sigmaZ, sigmaX_mul_sigmaY⟩
      (msCellPauli q 1).2
    rw [← mul_kronecker_mul, h1.2, h2.2, one_kronecker_one]
  have hcomm : P₀ * P₁ = P₁ * P₀ := by
    simp only [P₀, P₁, msGroupObs_stdPauliMeas, msGroupPauli]
    cases q <;>
      simp only [msCellPauli, pauli1Op, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        sigmaX_mul_sigmaZ, sigmaZ_mul_sigmaX] <;>
      (ext p q; simp [kroneckerMap_apply])
  have hP2_eq : (signVal (msLineBit q 2 a) : ℂ) • P₂ =
      ((signVal a.1 : ℂ) * (signVal a.2 : ℂ)) • (P₀ * P₁) := by
    have hmul : P₂ = if q = .c3 then -(P₀ * P₁) else P₀ * P₁ := by
      simp only [P₀, P₁, P₂, stdPauliMeas, msGroupObs_some, pauliHonestMeas,
        msObs_povmOfCommutingObs_zero, msObs_povmOfCommutingObs_one, msObs_povmOfCommutingObs_two]
    rw [hmul]
    rcases a with ⟨a₁, a₂⟩
    cases q <;> cases a₁ <;> cases a₂ <;> simp [msLineBit_two, signVal]
  have heff : (stdPauliMeas q).effect a =
      ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) * ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) := by
    rw [povm_effect_eq_msGroupObs (stdPauliMeas q) q a]
    change (4⁻¹ : ℂ) • (1 + (signVal (msLineBit q 0 a) : ℂ) • P₀ +
      (signVal (msLineBit q 1 a) : ℂ) • P₁ + (signVal (msLineBit q 2 a) : ℂ) • P₂) = _
    rw [hP2_eq]
    have hb0 : msLineBit q 0 a = a.1 := rfl
    have hb1 : msLineBit q 1 a = a.2 := rfl
    rw [hb0, hb1, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (2⁻¹ : ℂ) * 2⁻¹ = 4⁻¹ by norm_num]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul]
    rw [mul_comm (signVal a.2 : ℂ) (signVal a.1 : ℂ)]
    abel
  rw [heff]
  have hsq : ∀ (b : Bool) (P : Matrix (Bool × Bool) (Bool × Bool) ℂ), P * P = 1 →
      ((2⁻¹ : ℂ) • (1 + (signVal b : ℂ) • P)) * ((2⁻¹ : ℂ) • (1 + (signVal b : ℂ) • P)) =
        (2⁻¹ : ℂ) • (1 + (signVal b : ℂ) • P) := by
    intro b P hP
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, hP]
    cases b <;> simp [signVal] <;> module
  have hcomm_p : ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) *
      ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) =
      ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) * ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, smul_add, smul_smul, hcomm]
    cases a.1 <;> cases a.2 <;> simp [signVal] <;> module
  calc (((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) * ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁))) *
        (((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) * ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)))
      = ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) *
        (((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) * ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀))) *
        ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) := by simp only [Matrix.mul_assoc]
    _ = (((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) * ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀))) *
        (((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) * ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)))
        := by rw [hcomm_p]; simp only [Matrix.mul_assoc]
    _ = ((2⁻¹ : ℂ) • (1 + (signVal a.1 : ℂ) • P₀)) *
        ((2⁻¹ : ℂ) • (1 + (signVal a.2 : ℂ) • P₁)) := by rw [hsq a.1 P₀ hP0, hsq a.2 P₁ hP1]

/-- Explicit matrix entries of `(stdPauliMeas .r2).effect a`. -/
theorem stdPauliMeas_effect_r2 (a x y : Bool × Bool) :
    (stdPauliMeas .r2).effect a x y = if x = y ∧ x.2 = a.1 ∧ x.1 = a.2 then 1 else 0 := by
  rw [povm_effect_eq_msGroupObs (stdPauliMeas .r2) .r2 a]
  simp only [msGroupObs_stdPauliMeas, msGroupPauli, msCellPauli, pauli1Op]
  rcases a with ⟨a₁, a₂⟩; rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
  cases a₁ <;> cases a₂ <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    simp [kroneckerMap_apply, sigmaZ_apply, msLineBit_zero, msLineBit_one, msLineBit_two,
      signVal] <;> norm_num

/-- Explicit matrix entries of `(stdPauliMeas .c1).effect c`. -/
theorem stdPauliMeas_effect_c1 (c x y : Bool × Bool) :
    (stdPauliMeas .c1).effect c x y =
      if x.2 = c.2 ∧ y.2 = c.2 then
        (2⁻¹ : ℂ) * (if x.1 = y.1 then 1 else (signVal c.1 : ℂ))
      else 0 := by
  rw [povm_effect_eq_msGroupObs (stdPauliMeas .c1) .c1 c]
  simp only [msGroupObs_stdPauliMeas, msGroupPauli, msCellPauli, pauli1Op]
  rcases c with ⟨c₁, c₂⟩; rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
  cases c₁ <;> cases c₂ <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    simp [kroneckerMap_apply, sigmaX_apply, sigmaZ_apply, msLineBit_zero, msLineBit_one,
      msLineBit_two, signVal] <;> norm_num

/-- Every signed stabilizer triple of `|GHZ⟩⊗²` in `G_{q₁} × G_{q₂} × G_{q₃}` acts on
`twoGHZState` by its exact eigenvalue `signVal s` under `stdPauliMeas`. -/
theorem stdPauliMeas_twoGHZ_stabilizes (q₁ q₂ q₃ : MSQuestion)
    (s₁ s₂ s₃ : Option (Fin 3)) (s : Bool)
    (hs : twoGHZStabSign (msGroupPauli q₁ s₁) (msGroupPauli q₂ s₂)
      (msGroupPauli q₃ s₃) = some s) :
    tripleKron (msGroupObs (stdPauliMeas q₁) q₁ s₁) (msGroupObs (stdPauliMeas q₂) q₂ s₂)
      (msGroupObs (stdPauliMeas q₃) q₃ s₃) *ᵥ twoGHZState.ofLp =
      (signVal s : ℂ) • twoGHZState.ofLp := by
  have hstab1 : ∀ (p₁ p₂ p₃ : Pauli1) (b : Bool), ghzStabSign p₁ p₂ p₃ = some b →
      tripleKron (pauli1Op sigmaX sigmaY sigmaZ p₁) (pauli1Op sigmaX sigmaY sigmaZ p₂)
        (pauli1Op sigmaX sigmaY sigmaZ p₃) *ᵥ ghzState.ofLp = (signVal b : ℂ) • ghzState.ofLp := by
    intro p₁ p₂ p₃ b hb
    ext ⟨⟨x₁, x₂⟩, x₃⟩
    cases p₁ <;> cases p₂ <;> cases p₃ <;>
      simp only [ghzStabSign, Option.some.injEq, reduceCtorEq] at hb <;> subst hb <;>
      cases x₁ <;> cases x₂ <;> cases x₃ <;>
      simp [pauli1Op, signVal, tripleKron, mulVec, dotProduct, kroneckerMap_apply,
        ghzState_apply, sigmaX_apply, sigmaZ_apply, sigmaY_apply, Fintype.sum_prod_type]
  simp only [twoGHZStabSign] at hs
  cases h1 : ghzStabSign (msGroupPauli q₁ s₁).1 (msGroupPauli q₂ s₂).1 (msGroupPauli q₃ s₃).1
    with
  | none => simp [h1] at hs
  | some b₁ =>
    cases h2 : ghzStabSign (msGroupPauli q₁ s₁).2 (msGroupPauli q₂ s₂).2 (msGroupPauli q₃ s₃).2
      with
    | none => simp [h1, h2] at hs
    | some b₂ =>
      simp only [h1, h2, Option.some.injEq] at hs; subst hs
      rw [msGroupObs_stdPauliMeas, msGroupObs_stdPauliMeas, msGroupObs_stdPauliMeas]
      ext ⟨⟨⟨a₁, a₂⟩, ⟨b₁', b₂'⟩⟩, ⟨c₁, c₂⟩⟩
      have h1' := congrFun (hstab1 _ _ _ b₁ h1) ((a₁, b₁'), c₁)
      have h2' := congrFun (hstab1 _ _ _ b₂ h2) ((a₂, b₂'), c₂)
      simp only [mulVec, dotProduct, tripleKron, kroneckerMap_apply, Fintype.sum_prod_type,
        Pi.smul_apply, smul_eq_mul] at h1' h2' ⊢
      simp only [twoGHZState_ofLp, prodState_apply, twoGHZRegroupEquiv_apply]
      calc ∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
            pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).1 a₁ x₁ *
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).2 a₂ x₂ *
              (pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).1 b₁' y₁ *
                pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).2 b₂' y₂) *
              (pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).1 c₁ z₁ *
                pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).2 c₂ z₂) *
              (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((x₂, y₂), z₂))
          = (∑ x₁, ∑ y₁, ∑ z₁,
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).1 a₁ x₁ *
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).1 b₁' y₁ *
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).1 c₁ z₁ *
              ghzState.ofLp ((x₁, y₁), z₁)) *
            (∑ x₂, ∑ y₂, ∑ z₂,
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).2 a₂ x₂ *
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).2 b₂' y₂ *
              pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).2 c₂ z₂ *
              ghzState.ofLp ((x₂, y₂), z₂)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y₁ _ => ?_
            have hswap : ∀ x₂ : Bool,
                ∑ y₂ : Bool, ∑ z₁ : Bool, ∑ z₂ : Bool,
                  pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).1 a₁ x₁ *
                    pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).2 a₂ x₂ *
                    (pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).1 b₁' y₁ *
                      pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).2 b₂' y₂) *
                    (pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).1 c₁ z₁ *
                      pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).2 c₂ z₂) *
                    (ghzState.ofLp ((x₁, y₁), z₁) * ghzState.ofLp ((x₂, y₂), z₂)) =
                ∑ z₁ : Bool, ∑ y₂ : Bool, ∑ z₂ : Bool,
                  pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).1 a₁ x₁ *
                    pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).1 b₁' y₁ *
                    pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).1 c₁ z₁ *
                    ghzState.ofLp ((x₁, y₁), z₁) *
                    (pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₁ s₁).2 a₂ x₂ *
                      pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₂ s₂).2 b₂' y₂ *
                      pauli1Op sigmaX sigmaY sigmaZ (msGroupPauli q₃ s₃).2 c₂ z₂ *
                      ghzState.ofLp ((x₂, y₂), z₂)) := fun x₂ => by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun y₂ _ =>
                Finset.sum_congr rfl fun z₂ _ => by ring
            simp_rw [hswap]
            rw [Finset.sum_comm]
        _ = ((signVal b₁ : ℂ) * ghzState.ofLp ((a₁, b₁'), c₁)) *
            ((signVal b₂ : ℂ) * ghzState.ofLp ((a₂, b₂'), c₂)) := by rw [h1', h2']
        _ = (signVal (xor b₁ b₂) : ℂ) *
            (ghzState.ofLp ((a₁, b₁'), c₁) * ghzState.ofLp ((a₂, b₂'), c₂)) := by
            cases b₁ <;> cases b₂ <;> simp [signVal]

private theorem trace_zero_of_anticomm_pt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hB : IsBinaryObs B) (hAB : A * B = -(B * A)) : A.trace = 0 := by
  have h1 : (B * A * B).trace = A.trace := by rw [trace_mul_cycle, hB.2, Matrix.one_mul]
  have h2 : B * A * B = -A := by
    rw [Matrix.mul_assoc, hAB, Matrix.mul_neg, ← Matrix.mul_assoc, hB.2, Matrix.one_mul]
  rw [h2, trace_neg] at h1
  have h3 : (2 : ℂ) * A.trace = 0 := by linear_combination -h1
  exact (mul_eq_zero.mp h3).resolve_left (by norm_num)

private theorem trace_pauli2Op_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Matrix ι ι ℂ}
    (h1 : IsPauliTriple X₁ Y₁ Z₁) (h2 : IsPauliTriple X₂ Y₂ Z₂)
    (cXX : Commute X₁ X₂) (cXY : Commute X₁ Y₂) (cXZ : Commute X₁ Z₂)
    (cYX : Commute Y₁ X₂) (cYY : Commute Y₁ Y₂) (cYZ : Commute Y₁ Z₂)
    (cZX : Commute Z₁ X₂) (cZY : Commute Z₁ Y₂) (cZZ : Commute Z₁ Z₂)
    {p : Pauli1 × Pauli1} (hp : p ≠ (.I, .I)) : (pauli2Op X₁ Y₁ Z₁ X₂ Y₂ Z₂ p).trace = 0 := by
  have hcomm := commute_pauli1Op cXX cXY cXZ cYX cYY cYZ cZX cZY cZZ
  have h1_anti : ∀ a : Pauli1, a ≠ .I → ∃ b : Pauli1,
      pauli1Op X₁ Y₁ Z₁ a * pauli1Op X₁ Y₁ Z₁ b = -(pauli1Op X₁ Y₁ Z₁ b * pauli1Op X₁ Y₁ Z₁ a) := by
    intro a ha; cases a
    · exact absurd rfl ha
    · exact ⟨.Y, h1.isAntiCommutingPair_XY.2.2⟩
    · exact ⟨.X, by rw [← neg_eq_iff_eq_neg]; exact h1.isAntiCommutingPair_XY.2.2.symm⟩
    · exact ⟨.X, by rw [← neg_eq_iff_eq_neg]; exact h1.isAntiCommutingPair_XZ.2.2.symm⟩
  have h2_anti : ∀ a : Pauli1, a ≠ .I → ∃ b : Pauli1,
      pauli1Op X₂ Y₂ Z₂ a * pauli1Op X₂ Y₂ Z₂ b = -(pauli1Op X₂ Y₂ Z₂ b * pauli1Op X₂ Y₂ Z₂ a) := by
    intro a ha; cases a
    · exact absurd rfl ha
    · exact ⟨.Y, h2.isAntiCommutingPair_XY.2.2⟩
    · exact ⟨.X, by rw [← neg_eq_iff_eq_neg]; exact h2.isAntiCommutingPair_XY.2.2.symm⟩
    · exact ⟨.X, by rw [← neg_eq_iff_eq_neg]; exact h2.isAntiCommutingPair_XZ.2.2.symm⟩
  rcases p with ⟨p₁, p₂⟩
  by_cases h1I : p₁ = .I
  · subst h1I
    have h2ne : p₂ ≠ .I := fun h => hp (by rw [h])
    obtain ⟨b, hb⟩ := h2_anti p₂ h2ne
    apply trace_zero_of_anticomm_pt (pauli1Op_isBinaryObs h2 b)
    simpa [pauli2Op, pauli1Op] using hb
  · obtain ⟨b, hb⟩ := h1_anti p₁ h1I
    apply trace_zero_of_anticomm_pt (pauli1Op_isBinaryObs h1 b)
    change (pauli1Op X₁ Y₁ Z₁ p₁ * pauli1Op X₂ Y₂ Z₂ p₂) * pauli1Op X₁ Y₁ Z₁ b =
      -(pauli1Op X₁ Y₁ Z₁ b * (pauli1Op X₁ Y₁ Z₁ p₁ * pauli1Op X₂ Y₂ Z₂ p₂))
    rw [Matrix.mul_assoc, (hcomm b p₂).eq.symm, ← Matrix.mul_assoc, hb, neg_mul,
      Matrix.mul_assoc]

private theorem ghzTriple_prod_Z {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    {X₁ Y₁ Z₁ : Matrix ι₁ ι₁ ℂ} {X₂ Y₂ Z₂ : Matrix ι₂ ι₂ ℂ} {X₃ Y₃ Z₃ : Matrix ι₃ ι₃ ℂ}
    (h1 : IsPauliTriple X₁ Y₁ Z₁) (h2 : IsPauliTriple X₂ Y₂ Z₂) (h3 : IsPauliTriple X₃ Y₃ Z₃) :
    tripleKron X₁ X₂ X₃ * (-tripleKron Y₁ Y₂ X₃) = tripleKron Z₁ Z₂ 1 ∧
    tripleKron X₁ X₂ X₃ * (-tripleKron X₁ Y₂ Y₃) = tripleKron 1 Z₂ Z₃ ∧
    (-tripleKron Y₁ Y₂ X₃) * (-tripleKron X₁ Y₂ Y₃) = tripleKron Z₁ 1 Z₃ ∧
    tripleKron X₁ X₂ X₃ * (-tripleKron Y₁ Y₂ X₃) * (-tripleKron X₁ Y₂ Y₃) =
      -tripleKron Y₁ X₂ Y₃ := by
  have hYX1 : Y₁ * X₁ = -(Complex.I • Z₁) := by
    rw [← neg_eq_iff_eq_neg, ← h1.isAntiCommutingPair_XY.2.2, h1.2.2.2]
  have hZX1 : Z₁ * X₁ = Complex.I • Y₁ := h1.mul_ZX
  have hZY2 : Z₂ * Y₂ = -(Complex.I • X₂) := by
    rw [← neg_eq_iff_eq_neg, ← h2.isAntiCommutingPair_YZ.2.2, h2.mul_YZ]
  have h12 : tripleKron X₁ X₂ X₃ * (-tripleKron Y₁ Y₂ X₃) = tripleKron Z₁ Z₂ 1 := by
    rw [Matrix.mul_neg, tripleKron_mul_tripleKron, h1.2.2.2, h2.2.2.2, h3.1.2]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
    simp [tripleKron]; ring_nf; simp [Complex.I_sq]
  refine ⟨h12, ?_, ?_, ?_⟩
  · rw [Matrix.mul_neg, tripleKron_mul_tripleKron, h1.1.2, h2.2.2.2, h3.2.2.2]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
    simp [tripleKron]; ring_nf; simp [Complex.I_sq]
  · rw [neg_mul_neg, tripleKron_mul_tripleKron, hYX1, h2.2.1.2, h3.2.2.2]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
    simp [tripleKron]; ring_nf; simp [Complex.I_sq]
  · rw [h12, Matrix.mul_neg, tripleKron_mul_tripleKron, hZX1, hZY2, Matrix.one_mul]
    ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
    simp [tripleKron]; ring_nf; simp [Complex.I_sq]

private theorem commute_proj3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₁ B₁ C₁ A₂ B₂ C₂ : Matrix ι ι ℂ}
    (h11 : Commute A₁ A₂) (h12 : Commute A₁ B₂) (h13 : Commute A₁ C₂)
    (h21 : Commute B₁ A₂) (h22 : Commute B₁ B₂) (h23 : Commute B₁ C₂)
    (h31 : Commute C₁ A₂) (h32 : Commute C₁ B₂) (h33 : Commute C₁ C₂) :
    Commute ((8⁻¹ : ℂ) • ((1 + A₁) * (1 + B₁) * (1 + C₁)))
      ((8⁻¹ : ℂ) • ((1 + A₂) * (1 + B₂) * (1 + C₂))) := by
  have cadd : ∀ (X Y : Matrix ι ι ℂ), Commute X Y → Commute (1 + X) (1 + Y) := fun X Y h =>
    ((Commute.one_left 1).add_left (Commute.one_right X)).add_right
      ((Commute.one_left Y).add_left h)
  have c1 : Commute (1 + A₁) ((1 + A₂) * (1 + B₂) * (1 + C₂)) :=
    ((cadd _ _ h11).mul_right (cadd _ _ h12)).mul_right (cadd _ _ h13)
  have c2 : Commute (1 + B₁) ((1 + A₂) * (1 + B₂) * (1 + C₂)) :=
    ((cadd _ _ h21).mul_right (cadd _ _ h22)).mul_right (cadd _ _ h23)
  have c3 : Commute (1 + C₁) ((1 + A₂) * (1 + B₂) * (1 + C₂)) :=
    ((cadd _ _ h31).mul_right (cadd _ _ h32)).mul_right (cadd _ _ h33)
  exact (((c1.mul_left c2).mul_left c3).smul_left _).smul_right _

/-- Completeness of `pauliTestGame` (`thm:3pauli`, item 3): given two commuting Pauli triples per
player, there is a unit eigenvalue-1 eigenstate of `G(X₁, Y₁) · G(X₂, Y₂)` on which
`pauliHonestMeas` wins `pauliTestGame` with probability 1. -/
theorem pauliTestGame_completeness {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    [Fintype ι₃] [DecidableEq ι₃] [Nonempty ι₃]
    {X₁₁ Y₁₁ Z₁₁ X₁₂ Y₁₂ Z₁₂ : Matrix ι₁ ι₁ ℂ}
    {X₂₁ Y₂₁ Z₂₁ X₂₂ Y₂₂ Z₂₂ : Matrix ι₂ ι₂ ℂ}
    {X₃₁ Y₃₁ Z₃₁ X₃₂ Y₃₂ Z₃₂ : Matrix ι₃ ι₃ ℂ}
    (h11 : IsPauliTriple X₁₁ Y₁₁ Z₁₁) (h12 : IsPauliTriple X₁₂ Y₁₂ Z₁₂)
    (c1XX : Commute X₁₁ X₁₂) (c1XY : Commute X₁₁ Y₁₂) (c1XZ : Commute X₁₁ Z₁₂)
    (c1YX : Commute Y₁₁ X₁₂) (c1YY : Commute Y₁₁ Y₁₂) (c1YZ : Commute Y₁₁ Z₁₂)
    (c1ZX : Commute Z₁₁ X₁₂) (c1ZY : Commute Z₁₁ Y₁₂) (c1ZZ : Commute Z₁₁ Z₁₂)
    (h21 : IsPauliTriple X₂₁ Y₂₁ Z₂₁) (h22 : IsPauliTriple X₂₂ Y₂₂ Z₂₂)
    (c2XX : Commute X₂₁ X₂₂) (c2XY : Commute X₂₁ Y₂₂) (c2XZ : Commute X₂₁ Z₂₂)
    (c2YX : Commute Y₂₁ X₂₂) (c2YY : Commute Y₂₁ Y₂₂) (c2YZ : Commute Y₂₁ Z₂₂)
    (c2ZX : Commute Z₂₁ X₂₂) (c2ZY : Commute Z₂₁ Y₂₂) (c2ZZ : Commute Z₂₁ Z₂₂)
    (h31 : IsPauliTriple X₃₁ Y₃₁ Z₃₁) (h32 : IsPauliTriple X₃₂ Y₃₂ Z₃₂)
    (c3XX : Commute X₃₁ X₃₂) (c3XY : Commute X₃₁ Y₃₂) (c3XZ : Commute X₃₁ Z₃₂)
    (c3YX : Commute Y₃₁ X₃₂) (c3YY : Commute Y₃₁ Y₃₂) (c3YZ : Commute Y₃₁ Z₃₂)
    (c3ZX : Commute Z₃₁ X₃₂) (c3ZY : Commute Z₃₁ Y₃₂) (c3ZZ : Commute Z₃₁ Z₃₂) :
    ∃ ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃), ‖ψ‖ = 1 ∧
      (ghzOperator X₁₁ Y₁₁ X₂₁ Y₂₁ X₃₁ Y₃₁ * ghzOperator X₁₂ Y₁₂ X₂₂ Y₂₂ X₃₂ Y₃₂) *ᵥ ψ.ofLp =
        ψ.ofLp ∧
      ∃ S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
          (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃,
        S.state = ψ ∧
        S.meas₁ = pauliHonestMeas h11 h12 c1XX c1XY c1XZ c1YX c1YY c1YZ c1ZX c1ZY c1ZZ ∧
        S.meas₂ = pauliHonestMeas h21 h22 c2XX c2XY c2XZ c2YX c2YY c2YZ c2ZX c2ZY c2ZZ ∧
        S.meas₃ = pauliHonestMeas h31 h32 c3XX c3XY c3XZ c3YX c3YY c3YZ c3ZX c3ZY c3ZZ ∧
        pauliTestGame.winProb S = 1 := by
  let A₁ := tripleKron X₁₁ X₂₁ X₃₁
  let B₁ := -tripleKron Y₁₁ Y₂₁ X₃₁
  let C₁ := -tripleKron X₁₁ Y₂₁ Y₃₁
  let A₂ := tripleKron X₁₂ X₂₂ X₃₂
  let B₂ := -tripleKron Y₁₂ Y₂₂ X₃₂
  let C₂ := -tripleKron X₁₂ Y₂₂ Y₃₂
  have h1prod := ghzTriple_prod_Z h11 h21 h31
  have h2prod := ghzTriple_prod_Z h12 h22 h32
  have hA1_sq : A₁ * A₁ = 1 := by
    simp only [A₁, tripleKron_mul_tripleKron, h11.1.2, h21.1.2, h31.1.2]
    simp [tripleKron]
  have hB1_sq : B₁ * B₁ = 1 := by
    simp only [B₁, neg_mul_neg, tripleKron_mul_tripleKron, h11.2.1.2, h21.2.1.2, h31.1.2]
    simp [tripleKron]
  have hC1_sq : C₁ * C₁ = 1 := by
    simp only [C₁, neg_mul_neg, tripleKron_mul_tripleKron, h11.1.2, h21.2.1.2, h31.2.1.2]
    simp [tripleKron]
  have hA2_sq : A₂ * A₂ = 1 := by
    simp only [A₂, tripleKron_mul_tripleKron, h12.1.2, h22.1.2, h32.1.2]
    simp [tripleKron]
  have hB2_sq : B₂ * B₂ = 1 := by
    simp only [B₂, neg_mul_neg, tripleKron_mul_tripleKron, h12.2.1.2, h22.2.1.2, h32.1.2]
    simp [tripleKron]
  have hC2_sq : C₂ * C₂ = 1 := by
    simp only [C₂, neg_mul_neg, tripleKron_mul_tripleKron, h12.1.2, h22.2.1.2, h32.2.1.2]
    simp [tripleKron]
  have hAB1 : Commute A₁ B₁ := by
    change A₁ * B₁ = B₁ * A₁
    simp only [A₁, B₁, Matrix.mul_neg, Matrix.neg_mul, tripleKron_mul_tripleKron,
      h11.isAntiCommutingPair_XY.2.2, h21.isAntiCommutingPair_XY.2.2]
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [tripleKron]
  have hAC1 : Commute A₁ C₁ := by
    change A₁ * C₁ = C₁ * A₁
    simp only [A₁, C₁, Matrix.mul_neg, Matrix.neg_mul, tripleKron_mul_tripleKron,
      h21.isAntiCommutingPair_XY.2.2, h31.isAntiCommutingPair_XY.2.2]
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [tripleKron]
  have hBC1 : Commute B₁ C₁ := by
    change B₁ * C₁ = C₁ * B₁
    simp only [B₁, C₁, neg_mul_neg, tripleKron_mul_tripleKron,
      h11.isAntiCommutingPair_XY.2.2, h31.isAntiCommutingPair_XY.2.2]
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [tripleKron]
  have hAB2 : Commute A₂ B₂ := by
    change A₂ * B₂ = B₂ * A₂
    simp only [A₂, B₂, Matrix.mul_neg, Matrix.neg_mul, tripleKron_mul_tripleKron,
      h12.isAntiCommutingPair_XY.2.2, h22.isAntiCommutingPair_XY.2.2]
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [tripleKron]
  have hAC2 : Commute A₂ C₂ := by
    change A₂ * C₂ = C₂ * A₂
    simp only [A₂, C₂, Matrix.mul_neg, Matrix.neg_mul, tripleKron_mul_tripleKron,
      h22.isAntiCommutingPair_XY.2.2, h32.isAntiCommutingPair_XY.2.2]
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [tripleKron]
  have hBC2 : Commute B₂ C₂ := by
    change B₂ * C₂ = C₂ * B₂
    simp only [B₂, C₂, neg_mul_neg, tripleKron_mul_tripleKron,
      h12.isAntiCommutingPair_XY.2.2, h32.isAntiCommutingPair_XY.2.2]
    ext ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; simp [tripleKron]
  have hcomm12 : ∀ (p₁ p₂ p₃ q₁ q₂ q₃ : Pauli1),
      Commute (tripleKron (pauli1Op X₁₁ Y₁₁ Z₁₁ p₁) (pauli1Op X₂₁ Y₂₁ Z₂₁ p₂)
          (pauli1Op X₃₁ Y₃₁ Z₃₁ p₃))
        (tripleKron (pauli1Op X₁₂ Y₁₂ Z₁₂ q₁) (pauli1Op X₂₂ Y₂₂ Z₂₂ q₂)
          (pauli1Op X₃₂ Y₃₂ Z₃₂ q₃)) := fun p₁ p₂ p₃ q₁ q₂ q₃ => by
    change _ * _ = _ * _
    rw [tripleKron_mul_tripleKron, tripleKron_mul_tripleKron,
      (commute_pauli1Op c1XX c1XY c1XZ c1YX c1YY c1YZ c1ZX c1ZY c1ZZ p₁ q₁).eq,
      (commute_pauli1Op c2XX c2XY c2XZ c2YX c2YY c2YZ c2ZX c2ZY c2ZZ p₂ q₂).eq,
      (commute_pauli1Op c3XX c3XY c3XZ c3YX c3YY c3YZ c3ZX c3ZY c3ZZ p₃ q₃).eq]
  let P₁ := (8⁻¹ : ℂ) • ((1 + A₁) * (1 + B₁) * (1 + C₁))
  let P₂ := (8⁻¹ : ℂ) • ((1 + A₂) * (1 + B₂) * (1 + C₂))
  let P := P₁ * P₂
  have hP12 : Commute P₁ P₂ :=
    commute_proj3
      (hcomm12 .X .X .X .X .X .X)
      ((hcomm12 .X .X .X .Y .Y .X).neg_right)
      ((hcomm12 .X .X .X .X .Y .Y).neg_right)
      ((hcomm12 .Y .Y .X .X .X .X).neg_left)
      (((hcomm12 .Y .Y .X .Y .Y .X).neg_left).neg_right)
      (((hcomm12 .Y .Y .X .X .Y .Y).neg_left).neg_right)
      ((hcomm12 .X .Y .Y .X .X .X).neg_left)
      (((hcomm12 .X .Y .Y .Y .Y .X).neg_left).neg_right)
      (((hcomm12 .X .Y .Y .X .Y .Y).neg_left).neg_right)
  have hA1P1 : A₁ * P₁ = P₁ := by
    simp only [P₁, Matrix.mul_smul, ← Matrix.mul_assoc,
      show A₁ * (1 + A₁) = 1 + A₁ by rw [mul_add, Matrix.mul_one, hA1_sq, add_comm]]
  have hB1P1 : B₁ * P₁ = P₁ := by
    have h21 : B₁ * (1 + A₁) = (1 + A₁) * B₁ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hAB1.eq.symm]
    simp only [P₁, Matrix.mul_smul]; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h21, Matrix.mul_assoc (1 + A₁) B₁,
      show B₁ * (1 + B₁) = 1 + B₁ by rw [mul_add, Matrix.mul_one, hB1_sq, add_comm]]
  have hC1P1 : C₁ * P₁ = P₁ := by
    have h31 : C₁ * (1 + A₁) = (1 + A₁) * C₁ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hAC1.eq.symm]
    have h32 : C₁ * (1 + B₁) = (1 + B₁) * C₁ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hBC1.eq.symm]
    simp only [P₁, Matrix.mul_smul]; congr 1
    calc C₁ * ((1 + A₁) * (1 + B₁) * (1 + C₁))
        = (C₁ * (1 + A₁)) * (1 + B₁) * (1 + C₁) := by simp only [Matrix.mul_assoc]
      _ = (1 + A₁) * (C₁ * (1 + B₁)) * (1 + C₁) := by rw [h31]; simp only [Matrix.mul_assoc]
      _ = (1 + A₁) * (1 + B₁) * (C₁ * (1 + C₁)) := by rw [h32]; simp only [Matrix.mul_assoc]
      _ = (1 + A₁) * (1 + B₁) * (1 + C₁) := by
          rw [show C₁ * (1 + C₁) = 1 + C₁ by rw [mul_add, Matrix.mul_one, hC1_sq, add_comm]]
  have hA2P2 : A₂ * P₂ = P₂ := by
    simp only [P₂, Matrix.mul_smul, ← Matrix.mul_assoc,
      show A₂ * (1 + A₂) = 1 + A₂ by rw [mul_add, Matrix.mul_one, hA2_sq, add_comm]]
  have hB2P2 : B₂ * P₂ = P₂ := by
    have h21 : B₂ * (1 + A₂) = (1 + A₂) * B₂ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hAB2.eq.symm]
    simp only [P₂, Matrix.mul_smul]; congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h21, Matrix.mul_assoc (1 + A₂) B₂,
      show B₂ * (1 + B₂) = 1 + B₂ by rw [mul_add, Matrix.mul_one, hB2_sq, add_comm]]
  have hC2P2 : C₂ * P₂ = P₂ := by
    have h31 : C₂ * (1 + A₂) = (1 + A₂) * C₂ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hAC2.eq.symm]
    have h32 : C₂ * (1 + B₂) = (1 + B₂) * C₂ := by
      rw [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, hBC2.eq.symm]
    simp only [P₂, Matrix.mul_smul]; congr 1
    calc C₂ * ((1 + A₂) * (1 + B₂) * (1 + C₂))
        = (C₂ * (1 + A₂)) * (1 + B₂) * (1 + C₂) := by simp only [Matrix.mul_assoc]
      _ = (1 + A₂) * (C₂ * (1 + B₂)) * (1 + C₂) := by rw [h31]; simp only [Matrix.mul_assoc]
      _ = (1 + A₂) * (1 + B₂) * (C₂ * (1 + C₂)) := by rw [h32]; simp only [Matrix.mul_assoc]
      _ = (1 + A₂) * (1 + B₂) * (1 + C₂) := by
          rw [show C₂ * (1 + C₂) = 1 + C₂ by rw [mul_add, Matrix.mul_one, hC2_sq, add_comm]]
  have hP_ne : P ≠ 0 := by
    intro hP0
    have ht0 : P.trace = 0 := by rw [hP0, trace_zero]
    let g1 : Fin 8 → Pauli1 × Pauli1 × Pauli1
      | 0 => (.I, .I, .I)
      | 1 => (.X, .X, .X)
      | 2 => (.Y, .Y, .X)
      | 3 => (.X, .Y, .Y)
      | 4 => (.Z, .Z, .I)
      | 5 => (.I, .Z, .Z)
      | 6 => (.Z, .I, .Z)
      | 7 => (.Y, .X, .Y)
    let sg : Fin 8 → ℂ := fun k => if k = 2 ∨ k = 3 ∨ k = 7 then -1 else 1
    have hP1_exp : (1 + A₁) * (1 + B₁) * (1 + C₁) =
        ∑ k : Fin 8, sg k • tripleKron (pauli1Op X₁₁ Y₁₁ Z₁₁ (g1 k).1)
          (pauli1Op X₂₁ Y₂₁ Z₂₁ (g1 k).2.1) (pauli1Op X₃₁ Y₃₁ Z₃₁ (g1 k).2.2) := by
      simp only [Fin.sum_univ_eight, sg, g1, pauli1Op, ite_true, ite_false, Fin.reduceEq,
        or_self, or_true, true_or, one_smul, neg_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, A₁, B₁, C₁]
      rw [h1prod.2.2.2, h1prod.1, h1prod.2.1, h1prod.2.2.1,
        show (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) = tripleKron 1 1 1 by
          simp [tripleKron]]
      abel
    have hP2_exp : (1 + A₂) * (1 + B₂) * (1 + C₂) =
        ∑ k : Fin 8, sg k • tripleKron (pauli1Op X₁₂ Y₁₂ Z₁₂ (g1 k).1)
          (pauli1Op X₂₂ Y₂₂ Z₂₂ (g1 k).2.1) (pauli1Op X₃₂ Y₃₂ Z₃₂ (g1 k).2.2) := by
      simp only [Fin.sum_univ_eight, sg, g1, pauli1Op, ite_true, ite_false, Fin.reduceEq,
        or_self, or_true, true_or, one_smul, neg_smul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, A₂, B₂, C₂]
      rw [h2prod.2.2.2, h2prod.1, h2prod.2.1, h2prod.2.2.1,
        show (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) = tripleKron 1 1 1 by
          simp [tripleKron]]
      abel
    have hterm_tr : ∀ j k : Fin 8, (j, k) ≠ (0, 0) →
        (tripleKron (pauli2Op X₁₁ Y₁₁ Z₁₁ X₁₂ Y₁₂ Z₁₂ ((g1 j).1, (g1 k).1))
          (pauli2Op X₂₁ Y₂₁ Z₂₁ X₂₂ Y₂₂ Z₂₂ ((g1 j).2.1, (g1 k).2.1))
          (pauli2Op X₃₁ Y₃₁ Z₃₁ X₃₂ Y₃₂ Z₃₂ ((g1 j).2.2, (g1 k).2.2))).trace = 0 := by
      intro j k hjk
      simp only [tripleKron, trace_kronecker]
      by_cases h1 : ((g1 j).1, (g1 k).1) ≠ (.I, .I)
      · rw [trace_pauli2Op_eq_zero h11 h12 c1XX c1XY c1XZ c1YX c1YY c1YZ c1ZX c1ZY c1ZZ h1,
          zero_mul, zero_mul]
      · by_cases h2 : ((g1 j).2.1, (g1 k).2.1) ≠ (.I, .I)
        · rw [trace_pauli2Op_eq_zero h21 h22 c2XX c2XY c2XZ c2YX c2YY c2YZ c2ZX c2ZY c2ZZ h2,
            mul_zero, zero_mul]
        · push Not at h1 h2
          have h3 : ((g1 j).2.2, (g1 k).2.2) ≠ (.I, .I) := by
            fin_cases j <;> fin_cases k <;> simp [g1] at h1 h2 hjk ⊢
          rw [trace_pauli2Op_eq_zero h31 h32 c3XX c3XY c3XZ c3YX c3YY c3YZ c3ZX c3ZY c3ZZ h3,
            mul_zero]
    have htrP : P.trace = (64⁻¹ : ℂ) * (Fintype.card ((ι₁ × ι₂) × ι₃) : ℂ) := by
      have hP_smul : P = (64⁻¹ : ℂ) •
          (((1 + A₁) * (1 + B₁) * (1 + C₁)) * ((1 + A₂) * (1 + B₂) * (1 + C₂))) := by
        simp only [P, P₁, P₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      rw [hP_smul, trace_smul, smul_eq_mul, hP1_exp, hP2_exp, Matrix.sum_mul, trace_sum]
      congr 1
      have hrow : ∀ j : Fin 8, ((sg j • tripleKron (pauli1Op X₁₁ Y₁₁ Z₁₁ (g1 j).1)
          (pauli1Op X₂₁ Y₂₁ Z₂₁ (g1 j).2.1) (pauli1Op X₃₁ Y₃₁ Z₃₁ (g1 j).2.2)) *
          ∑ k : Fin 8, sg k • tripleKron (pauli1Op X₁₂ Y₁₂ Z₁₂ (g1 k).1)
            (pauli1Op X₂₂ Y₂₂ Z₂₂ (g1 k).2.1) (pauli1Op X₃₂ Y₃₂ Z₃₂ (g1 k).2.2)).trace =
          if j = 0 then (Fintype.card ((ι₁ × ι₂) × ι₃) : ℂ) else 0 := by
        intro j
        rw [Matrix.mul_sum, trace_sum]
        have hinner : ∀ k : Fin 8, ((sg j • tripleKron (pauli1Op X₁₁ Y₁₁ Z₁₁ (g1 j).1)
            (pauli1Op X₂₁ Y₂₁ Z₂₁ (g1 j).2.1) (pauli1Op X₃₁ Y₃₁ Z₃₁ (g1 j).2.2)) *
            (sg k • tripleKron (pauli1Op X₁₂ Y₁₂ Z₁₂ (g1 k).1)
              (pauli1Op X₂₂ Y₂₂ Z₂₂ (g1 k).2.1) (pauli1Op X₃₂ Y₃₂ Z₃₂ (g1 k).2.2))).trace =
            if j = 0 ∧ k = 0 then (Fintype.card ((ι₁ × ι₂) × ι₃) : ℂ) else 0 := by
          intro k
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, tripleKron_mul_tripleKron, trace_smul,
            smul_eq_mul]
          by_cases hjk : j = 0 ∧ k = 0
          · rcases hjk with ⟨rfl, rfl⟩
            simp [sg, g1, pauli1Op, tripleKron, trace_one]
          · have hne : (j, k) ≠ (0, 0) := fun h => hjk (Prod.mk.inj h)
            simp only [hjk, ite_false]
            change sg j * sg k * (tripleKron (pauli2Op X₁₁ Y₁₁ Z₁₁ X₁₂ Y₁₂ Z₁₂ ((g1 j).1, (g1 k).1))
              (pauli2Op X₂₁ Y₂₁ Z₂₁ X₂₂ Y₂₂ Z₂₂ ((g1 j).2.1, (g1 k).2.1))
              (pauli2Op X₃₁ Y₃₁ Z₃₁ X₃₂ Y₃₂ Z₃₂ ((g1 j).2.2, (g1 k).2.2))).trace = 0
            rw [hterm_tr j k hne, mul_zero]
        simp_rw [hinner]
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj]
      simp_rw [hrow]
      simp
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
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm fun h0 => hp₀ <| by
    have hv0 := norm_eq_zero.mp h0
    funext q; simpa [v] using congrArg (fun x : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) => x.ofLp q) hv0)
  let ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃) := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
  have hψ_norm : ‖ψ‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
      inv_mul_cancel₀ hv_pos.ne']
  have hstab1 : ∀ M, M * P₁ = P₁ → M *ᵥ ψ.ofLp = ψ.ofLp := fun M hM => by
    change M *ᵥ ((((‖v‖⁻¹ : ℝ) : ℂ)) • ((P₁ * P₂) *ᵥ Pi.single p₀ 1)) = _
    rw [mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hM]; rfl
  have hstab2 : ∀ M, M * P₂ = P₂ → M *ᵥ ψ.ofLp = ψ.ofLp := fun M hM => by
    change M *ᵥ ((((‖v‖⁻¹ : ℝ) : ℂ)) • ((P₁ * P₂) *ᵥ Pi.single p₀ 1)) = _
    rw [hP12.eq, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hM, ← hP12.eq]; rfl
  have hA1ψ := hstab1 A₁ hA1P1; have hB1ψ := hstab1 B₁ hB1P1; have hC1ψ := hstab1 C₁ hC1P1
  have hA2ψ := hstab2 A₂ hA2P2; have hB2ψ := hstab2 B₂ hB2P2; have hC2ψ := hstab2 C₂ hC2P2
  have hD1ψ : (-tripleKron Y₁₁ X₂₁ Y₃₁) *ᵥ ψ.ofLp = ψ.ofLp := by
    rw [← h1prod.2.2.2, ← mulVec_mulVec, hC1ψ, ← mulVec_mulVec, hB1ψ, hA1ψ]
  have hD2ψ : (-tripleKron Y₁₂ X₂₂ Y₃₂) *ᵥ ψ.ofLp = ψ.ofLp := by
    rw [← h2prod.2.2.2, ← mulVec_mulVec, hC2ψ, ← mulVec_mulVec, hB2ψ, hA2ψ]
  have hG1ψ : ghzOperator X₁₁ Y₁₁ X₂₁ Y₂₁ X₃₁ Y₃₁ *ᵥ ψ.ofLp = ψ.ofLp := by
    change ((4⁻¹ : ℂ) • (A₁ + B₁ + C₁ + (-tripleKron Y₁₁ X₂₁ Y₃₁))) *ᵥ ψ.ofLp = ψ.ofLp
    rw [smul_mulVec, add_mulVec, add_mulVec, add_mulVec, hA1ψ, hB1ψ, hC1ψ, hD1ψ]
    ext p; simp; ring
  have hG2ψ : ghzOperator X₁₂ Y₁₂ X₂₂ Y₂₂ X₃₂ Y₃₂ *ᵥ ψ.ofLp = ψ.ofLp := by
    change ((4⁻¹ : ℂ) • (A₂ + B₂ + C₂ + (-tripleKron Y₁₂ X₂₂ Y₃₂))) *ᵥ ψ.ofLp = ψ.ofLp
    rw [smul_mulVec, add_mulVec, add_mulVec, add_mulVec, hA2ψ, hB2ψ, hC2ψ, hD2ψ]
    ext p; simp; ring
  have hG12ψ : (ghzOperator X₁₁ Y₁₁ X₂₁ Y₂₁ X₃₁ Y₃₁ * ghzOperator X₁₂ Y₁₂ X₂₂ Y₂₂ X₃₂ Y₃₂) *ᵥ
      ψ.ofLp = ψ.ofLp := by rw [← mulVec_mulVec, hG2ψ, hG1ψ]
  have h1_all : ∀ p₁ p₂ p₃ s, ghzStabSign p₁ p₂ p₃ = some s →
      tripleKron (pauli1Op X₁₁ Y₁₁ Z₁₁ p₁) (pauli1Op X₂₁ Y₂₁ Z₂₁ p₂)
        (pauli1Op X₃₁ Y₃₁ Z₃₁ p₃) *ᵥ ψ.ofLp = (signVal s : ℂ) • ψ.ofLp := by
    intro p₁ p₂ p₃ s hs
    cases p₁ <;> cases p₂ <;> cases p₃ <;>
      simp only [ghzStabSign, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
      simp only [pauli1Op, signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one,
        Complex.ofReal_neg, one_smul, neg_smul]
    · rw [show tripleKron (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) (1 : Matrix ι₃ ι₃ ℂ) = 1 by
        simp [tripleKron], one_mulVec]
    · rw [← h1prod.2.1, ← mulVec_mulVec, hC1ψ, hA1ψ]
    · exact hA1ψ
    · rw [← neg_eq_iff_eq_neg, ← neg_mulVec]; exact hC1ψ
    · rw [← neg_eq_iff_eq_neg, ← neg_mulVec]; exact hD1ψ
    · rw [← neg_eq_iff_eq_neg, ← neg_mulVec]; exact hB1ψ
    · rw [← h1prod.2.2.1, ← mulVec_mulVec, hC1ψ, hB1ψ]
    · rw [← h1prod.1, ← mulVec_mulVec, hB1ψ, hA1ψ]
  have h2_all : ∀ p₁ p₂ p₃ s, ghzStabSign p₁ p₂ p₃ = some s →
      tripleKron (pauli1Op X₁₂ Y₁₂ Z₁₂ p₁) (pauli1Op X₂₂ Y₂₂ Z₂₂ p₂)
        (pauli1Op X₃₂ Y₃₂ Z₃₂ p₃) *ᵥ ψ.ofLp = (signVal s : ℂ) • ψ.ofLp := by
    intro p₁ p₂ p₃ s hs
    cases p₁ <;> cases p₂ <;> cases p₃ <;>
      simp only [ghzStabSign, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
      simp only [pauli1Op, signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one,
        Complex.ofReal_neg, one_smul, neg_smul]
    · rw [show tripleKron (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) (1 : Matrix ι₃ ι₃ ℂ) = 1 by
        simp [tripleKron], one_mulVec]
    · rw [← h2prod.2.1, ← mulVec_mulVec, hC2ψ, hA2ψ]
    · exact hA2ψ
    · rw [← neg_eq_iff_eq_neg, ← neg_mulVec]; exact hC2ψ
    · rw [← neg_eq_iff_eq_neg, ← neg_mulVec]; exact hD2ψ
    · rw [← neg_eq_iff_eq_neg, ← neg_mulVec]; exact hB2ψ
    · rw [← h2prod.2.2.1, ← mulVec_mulVec, hC2ψ, hB2ψ]
    · rw [← h2prod.1, ← mulVec_mulVec, hB2ψ, hA2ψ]
  let S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃ :=
    { state := ψ
      norm_state := hψ_norm
      meas₁ := pauliHonestMeas h11 h12 c1XX c1XY c1XZ c1YX c1YY c1YZ c1ZX c1ZY c1ZZ
      meas₂ := pauliHonestMeas h21 h22 c2XX c2XY c2XZ c2YX c2YY c2YZ c2ZX c2ZY c2ZZ
      meas₃ := pauliHonestMeas h31 h32 c3XX c3XY c3XZ c3YX c3YY c3YZ c3ZX c3ZY c3ZZ }
  refine ⟨ψ, hψ_norm, hG12ψ, S, rfl, rfl, rfl, rfl, ?_⟩
  rw [ThreePlayerGame.winProb_eq_sum]
  simp only [pauliTestGame_query]
  have hquery_one : ∀ r : MSQuestion × MSQuestion × MSQuestion,
      ∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
        (if pauliTestGame.accepts r a b c then S.prob r.1 r.2.1 r.2.2 a b c else 0) = 1 := by
    intro ⟨q₁, q₂, q₃⟩
    have hcheck_zero : ∀ s₁ s₂ s₃ s,
        twoGHZStabSign (msGroupPauli q₁ s₁) (msGroupPauli q₂ s₂) (msGroupPauli q₃ s₃) = some s →
        ∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
          (if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) ≠ s
            then S.prob q₁ q₂ q₃ a b c else 0) = 0 := by
      intro s₁ s₂ s₃ s hs
      have hst : tripleKron (msGroupObs (S.meas₁ q₁) q₁ s₁) (msGroupObs (S.meas₂ q₂) q₂ s₂)
          (msGroupObs (S.meas₃ q₃) q₃ s₃) *ᵥ ψ.ofLp = (signVal s : ℂ) • ψ.ofLp := by
        rw [msGroupObs_pauliHonestMeas, msGroupObs_pauliHonestMeas, msGroupObs_pauliHonestMeas]
        simp only [pauli2Op, ← tripleKron_mul_tripleKron, ← mulVec_mulVec]
        unfold twoGHZStabSign at hs
        cases h1s : ghzStabSign (msGroupPauli q₁ s₁).1 (msGroupPauli q₂ s₂).1
            (msGroupPauli q₃ s₃).1 with
        | none => simp [h1s] at hs
        | some b₁ =>
          cases h2s : ghzStabSign (msGroupPauli q₁ s₁).2 (msGroupPauli q₂ s₂).2
              (msGroupPauli q₃ s₃).2 with
          | none => simp [h1s, h2s] at hs
          | some b₂ =>
            simp only [h1s, h2s, Option.some.injEq] at hs
            rw [h2_all _ _ _ b₂ h2s, mulVec_smul, h1_all _ _ _ b₁ h1s, smul_smul, ← hs]
            congr 1
            cases b₁ <;> cases b₂ <;> simp [signVal]
      have hsum : ∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
          (if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) ≠ s
            then tripleKron ((S.meas₁ q₁).effect a) ((S.meas₂ q₂).effect b) ((S.meas₃ q₃).effect c)
            else 0) =
          (2⁻¹ : ℂ) • (1 - (signVal s : ℂ) • tripleKron (msGroupObs (S.meas₁ q₁) q₁ s₁)
            (msGroupObs (S.meas₂ q₂) q₂ s₂) (msGroupObs (S.meas₃ q₃) q₃ s₃)) := by
        have h1 : (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) =
            tripleKron (∑ a, (S.meas₁ q₁).effect a) (∑ b, (S.meas₂ q₂).effect b)
              (∑ c, (S.meas₃ q₃).effect c) := by
          rw [(S.meas₁ q₁).sum_effect, (S.meas₂ q₂).sum_effect, (S.meas₃ q₃).sum_effect]
          simp [tripleKron]
        rw [h1, msGroupObs_eq_sum, msGroupObs_eq_sum, msGroupObs_eq_sum]
        ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, tripleKron,
          kronecker_apply, smul_eq_mul]
        rw [sum_triple_mul, sum_triple_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        cases msGroupBit q₁ s₁ a <;> cases msGroupBit q₂ s₂ b <;> cases msGroupBit q₃ s₃ c <;>
          cases s <;> simp [signVal] <;> ring
      have hval := congrArg (fun M => (star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)).re) hsum
      have hlhs : (star ψ.ofLp ⬝ᵥ ((∑ a, ∑ b, ∑ c,
          if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) ≠ s
            then tripleKron ((S.meas₁ q₁).effect a) ((S.meas₂ q₂).effect b) ((S.meas₃ q₃).effect c)
            else 0) *ᵥ ψ.ofLp)).re =
          ∑ a, ∑ b, ∑ c,
            if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) ≠ s
              then S.prob q₁ q₂ q₃ a b c else 0 := by
        simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        split_ifs
        · exact (S.prob_eq q₁ q₂ q₃ a b c).symm
        · simp
      rw [hlhs] at hval
      rw [hval, smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, hst, smul_smul,
        ← Complex.ofReal_mul, signVal_mul_self, Complex.ofReal_one, one_smul, sub_self,
        smul_zero, dotProduct_zero, Complex.zero_re]
    have hrej : ∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
        (if pauliTestGame.accepts (q₁, q₂, q₃) a b c = false then S.prob q₁ q₂ q₃ a b c else 0) =
        0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by
          split_ifs
          · exact S.prob_nonneg ..
          · exact le_rfl)
      calc (∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
              if pauliTestGame.accepts (q₁, q₂, q₃) a b c = false then S.prob q₁ q₂ q₃ a b c else 0)
          ≤ ∑ t : Option (Fin 3) × Option (Fin 3) × Option (Fin 3),
              ∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
                (match twoGHZStabSign (msGroupPauli q₁ t.1) (msGroupPauli q₂ t.2.1)
                    (msGroupPauli q₃ t.2.2) with
                  | none => (0 : ℝ)
                  | some s =>
                      if xor (xor (msGroupBit q₁ t.1 a) (msGroupBit q₂ t.2.1 b))
                          (msGroupBit q₃ t.2.2 c) ≠ s then S.prob q₁ q₂ q₃ a b c else 0) := by
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun a _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun b _ => ?_
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun c _ => ?_
            split_ifs with hacc
            · rw [pauliTestGame_accepts, pauliTestAccepts, decide_eq_false_iff_not] at hacc
              push Not at hacc
              obtain ⟨t, htf⟩ := hacc
              refine (Finset.single_le_sum (f := fun x : Option (Fin 3) × Option (Fin 3) ×
                  Option (Fin 3) =>
                (match twoGHZStabSign (msGroupPauli q₁ x.1) (msGroupPauli q₂ x.2.1)
                    (msGroupPauli q₃ x.2.2) with
                  | none => (0 : ℝ)
                  | some s =>
                      if xor (xor (msGroupBit q₁ x.1 a) (msGroupBit q₂ x.2.1 b))
                          (msGroupBit q₃ x.2.2 c) ≠ s then S.prob q₁ q₂ q₃ a b c else 0))
                (fun x _ => ?_) (mem_univ t)).trans' ?_
              · cases twoGHZStabSign (msGroupPauli q₁ x.1) (msGroupPauli q₂ x.2.1)
                    (msGroupPauli q₃ x.2.2) with
                | none => exact le_rfl
                | some s =>
                  dsimp only
                  split_ifs
                  · exact S.prob_nonneg ..
                  · exact le_rfl
              · cases hst : twoGHZStabSign (msGroupPauli q₁ t.1) (msGroupPauli q₂ t.2.1)
                    (msGroupPauli q₃ t.2.2) with
                | none => simp [hst] at htf
                | some s =>
                  simp only [hst, ne_eq, decide_eq_true_eq] at htf
                  dsimp only
                  split_ifs with hneq
                  · exact le_rfl
                  · exact absurd htf hneq
            · refine Finset.sum_nonneg fun x _ => ?_
              cases twoGHZStabSign (msGroupPauli q₁ x.1) (msGroupPauli q₂ x.2.1)
                  (msGroupPauli q₃ x.2.2) with
              | none => exact le_rfl
              | some s =>
                dsimp only
                split_ifs
                · exact S.prob_nonneg ..
                · exact le_rfl
        _ = 0 := Finset.sum_eq_zero fun t _ => by
            cases hst : twoGHZStabSign (msGroupPauli q₁ t.1) (msGroupPauli q₂ t.2.1)
                (msGroupPauli q₃ t.2.2) with
            | none => simp only [Finset.sum_const_zero]
            | some s => exact hcheck_zero t.1 t.2.1 t.2.2 s hst
    have htot := S.sum_prob q₁ q₂ q₃
    have hsub : (∑ a, ∑ b, ∑ c, S.prob q₁ q₂ q₃ a b c) -
        (∑ a, ∑ b, ∑ c, if pauliTestGame.accepts (q₁, q₂, q₃) a b c then S.prob q₁ q₂ q₃ a b c
          else 0) =
        ∑ a, ∑ b, ∑ c, if pauliTestGame.accepts (q₁, q₂, q₃) a b c = false
          then S.prob q₁ q₂ q₃ a b c else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      cases pauliTestGame.accepts (q₁, q₂, q₃) a b c <;> simp
    linarith
  simp_rw [hquery_one, mul_one]
  have h1 := pauliTestGame.seed.tsum_coe
  rw [tsum_fintype] at h1
  rw [← ENNReal.toReal_sum (fun r _ => pauliTestGame.seed.apply_ne_top r), h1, ENNReal.toReal_one]


end Papers.arxiv_1802_04926
