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
public import Papers.arxiv_1802_04926.PauliTestAlgebra
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# The three-player coherent state embezzlement game (`fig:game-n`, `eq:emb-overlap`)

This module formalizes the three-player nonlocal game `G_{3EMB}` of Figure 2 (`fig:game-n`) and
the embezzlement state `|Γ_d⟩` with its cyclic left-shift unitaries (`eq:emb-overlap`) from Ji,
Leung, and Vidick, *A three-player coherent state embezzlement game* (`arXiv:1802.04926`).

## Main definitions

* `EmbQuestion`, `PVAnswer`, `PABAnswer`, `EmbSeed`: question, answer, and referee seed types for
  `G_{3EMB}`.
* `game3EMB`: the three-player coherent state embezzlement game (`fig:game-n`).
* `game3EMB_a`, `game3EMB_b`, `game3EMB_c`, `game3EMB_d`: the four equal-weight component tests
  `(a)`, `(b)`, `(c)`, and `(d)` of `game3EMB`.
* `embezzleState`, `leftShiftEquiv`, `leftShiftUnitary`, `pairWithAnc`: the embezzlement state
  `|Γ_d⟩` on `d` qubit pairs and the cyclic left-shift unitary `W` on `d + 1` qubits.

## Main results

* `game3EMB_winProb_eq_avg`: `game3EMB.winProb S` equals the uniform average of the four parts
  `(a)`, `(b)`, `(c)`, `(d)`.
* `norm_sq_leftShift_embezzleState_sub_le`: `‖(W ⊗ W)|EPR⟩|Γ_d⟩ - |11⟩|Γ_d⟩‖² ≤ 2 / d`.
* `eq_emb_overlap`: `|⟨11|⟨Γ_d|(W ⊗ W)|EPR⟩|Γ_d⟩| ≥ 1 - 1 / d` (`eq:emb-overlap`).
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Game definition (`fig:game-n`) and component tests -/

/-- Question alphabet `{0, 1} × Q` of `G_{3EMB}` (`fig:game-n`), where `false ↔ 0` and
`true ↔ 1`. -/
abbrev EmbQuestion : Type := Bool × MSQuestion

/-- Answer alphabet `{0, 1} × {±1}²` of `P_V` in `G_{3EMB}` (`false ↔ 0` for `u`; `false ↔ +1`,
`true ↔ -1` for `v = (v₁, v₂)`). -/
abbrev PVAnswer : Type := Bool × (Bool × Bool)

/-- Answer alphabet `{±1}²` of `P_A` and `P_B` in `G_{3EMB}` (`false ↔ +1`, `true ↔ -1`). -/
abbrev PABAnswer : Type := Bool × Bool

/-- Cardinality of `EmbQuestion`: 12 questions per player (`thm:main`, item 1). -/
theorem card_embQuestion : Fintype.card EmbQuestion = 12 := by
  simp [EmbQuestion, Fintype.card_prod, card_msQuestion]

/-- Cardinality of `PVAnswer`: 3 bits (`2³ = 8`) for `P_V` (`thm:main`, item 1). -/
theorem card_pvAnswer : Fintype.card PVAnswer = 8 := by decide

/-- Cardinality of `PABAnswer`: 2 bits (`2² = 4`) for `P_A, P_B` (`thm:main`, item 1). -/
theorem card_pabAnswer : Fintype.card PABAnswer = 4 := by decide

/-- Referee randomness indexing the four parts `(a)`, `(b.i)`, `(b.ii)`, `(c)`, `(d)` of
`G_{3EMB}` (`fig:game-n`). -/
inductive EmbSeed : Type
  | partA (qV qA qB : MSQuestion)
  | partBi (qV : MSQuestion)
  | partBii (qV : MSQuestion)
  | partC
  | partD (qV qA qB : MSQuestion)
  deriving DecidableEq, Repr

/-- Explicit equivalence between `EmbSeed` and a finite disjoint union. -/
def embSeedEquiv :
    EmbSeed ≃
      (MSQuestion × MSQuestion × MSQuestion) ⊕
      MSQuestion ⊕ MSQuestion ⊕ Unit ⊕ (MSQuestion × MSQuestion × MSQuestion) where
  toFun
    | .partA qV qA qB => Sum.inl (qV, qA, qB)
    | .partBi qV => Sum.inr (Sum.inl qV)
    | .partBii qV => Sum.inr (Sum.inr (Sum.inl qV))
    | .partC => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .partD qV qA qB => Sum.inr (Sum.inr (Sum.inr (Sum.inr (qV, qA, qB))))
  invFun
    | Sum.inl (qV, qA, qB) => .partA qV qA qB
    | Sum.inr (Sum.inl qV) => .partBi qV
    | Sum.inr (Sum.inr (Sum.inl qV)) => .partBii qV
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .partC
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (qV, qA, qB)))) => .partD qV qA qB
  left_inv r := by cases r <;> rfl
  right_inv x := by
    rcases x with ⟨qV, qA, qB⟩ | qV | qV | ⟨⟩ | ⟨qV, qA, qB⟩ <;> rfl

instance : Fintype EmbSeed := Fintype.ofEquiv _ embSeedEquiv.symm

/-- Seed probability mass function of `G_{3EMB}` (`1/4` for each of `(a)`, `(b)`, `(c)`, `(d)`,
with `(b)` split equally between `(b.i)` and `(b.ii)`). -/
@[expose] noncomputable def embSeedWeight : EmbSeed → ENNReal
  | .partA _ _ _ => (864 : ENNReal)⁻¹
  | .partBi _ => (48 : ENNReal)⁻¹
  | .partBii _ => (48 : ENNReal)⁻¹
  | .partC => (4 : ENNReal)⁻¹
  | .partD _ _ _ => (864 : ENNReal)⁻¹

private theorem sum_embSeedWeight : ∑ r : EmbSeed, embSeedWeight r = 1 := by
  rw [← Equiv.sum_comp embSeedEquiv.symm]
  simp only [Fintype.sum_sum_type, embSeedEquiv, Equiv.coe_fn_symm_mk, embSeedWeight,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, card_msQuestion, Fintype.card_unit,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, one_mul]
  have h1 : ((6 : ENNReal) * (6 * 6)) * (864 : ENNReal)⁻¹ = (4 : ENNReal)⁻¹ := by
    rw [show (6 : ENNReal) * (6 * 6) = 216 by norm_num,
      show (864 : ENNReal) = 216 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  have h2 : (6 : ENNReal) * (48 : ENNReal)⁻¹ = (8 : ENNReal)⁻¹ := by
    rw [show (48 : ENNReal) = 6 * 8 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  have h3 : (8 : ENNReal)⁻¹ + (8 : ENNReal)⁻¹ = (4 : ENNReal)⁻¹ := by
    rw [← two_mul, show (8 : ENNReal) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  rw [h1, h2, ← add_assoc, ← add_assoc, add_assoc ((4 : ENNReal)⁻¹) ((8 : ENNReal)⁻¹), h3]
  rw [← add_assoc, show (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ =
    4 * (4 : ENNReal)⁻¹ by ring, ENNReal.mul_inv_cancel (by norm_num) (by simp)]

/-- Referee seed distribution of `G_{3EMB}`. -/
noncomputable def embSeedPMF : PMF EmbSeed :=
  PMF.ofFintype embSeedWeight sum_embSeedWeight

/-- Question triple sent to `(P_V, P_A, P_B)` for seed `r : EmbSeed` (`fig:game-n`). -/
@[expose] def embQuery : EmbSeed → EmbQuestion × EmbQuestion × EmbQuestion
  | .partA qV qA qB => ((false, qV), (false, qA), (false, qB))
  | .partBi qV => ((true, qV), (false, .r2), (false, .r2))
  | .partBii qV => ((true, qV), (false, .c1), (false, .c1))
  | .partC => ((true, .r2), (false, .r2), (false, .r2))
  | .partD qV qA qB => ((true, qV), (true, qA), (true, qB))

/-- Acceptance predicate of `G_{3EMB}` (`fig:game-n`). -/
@[expose] def embAccepts : EmbSeed → PVAnswer → PABAnswer → PABAnswer → Bool
  | .partA qV qA qB, (_, v), a, b => pauliTestAccepts qV qA qB v a b
  | .partBi _, (u, _), a, _ => a.1 || decide (a.2 = u)
  | .partBii _, (u, _), a, b => (!a.2) || decide (xor a.1 b.1 = u)
  | .partC, (_, v), a, b => decide (a.1 = v.2 && b.1 = v.2)
  | .partD qV qA qB, (u, v), a, b => u || pauliTestAccepts qV qA qB v a b

/-- The three-player coherent state embezzlement game `G_{3EMB}` (`fig:game-n`). -/
noncomputable def game3EMB :
    ThreePlayerGame EmbSeed EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer where
  seed := embSeedPMF
  query := embQuery
  accepts := embAccepts

/-- Part (a) of `G_{3EMB}`: `π_V = π = 0`, executing `Pauli`. -/
noncomputable def game3EMB_a :
    ThreePlayerGame (MSQuestion × MSQuestion × MSQuestion)
      EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer where
  seed := Cslib.Probability.PMF.uniformOfFintype (MSQuestion × MSQuestion × MSQuestion)
  query r := ((false, r.1), (false, r.2.1), (false, r.2.2))
  accepts r p a b := pauliTestAccepts r.1 r.2.1 r.2.2 p.2 a b

/-- Part (b) of `G_{3EMB}`: `π_V = 1, π = 0`, subtests `(b.i)` (`false`) and `(b.ii)` (`true`). -/
noncomputable def game3EMB_b :
    ThreePlayerGame (Bool × MSQuestion)
      EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer where
  seed := Cslib.Probability.PMF.uniformOfFintype (Bool × MSQuestion)
  query r :=
    if r.1 then ((true, r.2), (false, .c1), (false, .c1))
    else ((true, r.2), (false, .r2), (false, .r2))
  accepts r p a b :=
    if r.1 then (!a.2) || decide (xor a.1 b.1 = p.1)
    else a.1 || decide (a.2 = p.1)

/-- Part (c) of `G_{3EMB}`: `π_V = 1, π = 0`, fixed `r₂`, checking `a₁ = v₂` and `b₁ = v₂`. -/
noncomputable def game3EMB_c :
    ThreePlayerGame Unit
      EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer where
  seed := PMF.pure ()
  query _ := ((true, .r2), (false, .r2), (false, .r2))
  accepts _ p a b := decide (a.1 = p.2.2 && b.1 = p.2.2)

/-- Part (d) of `G_{3EMB}`: `π_V = π = 1`, executing `Pauli` when `u = 0` (`false`). -/
noncomputable def game3EMB_d :
    ThreePlayerGame (MSQuestion × MSQuestion × MSQuestion)
      EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer where
  seed := Cslib.Probability.PMF.uniformOfFintype (MSQuestion × MSQuestion × MSQuestion)
  query r := ((true, r.1), (true, r.2.1), (true, r.2.2))
  accepts r p a b := p.1 || pauliTestAccepts r.1 r.2.1 r.2.2 p.2 a b

/-- Seed probability of `game3EMB_a`. -/
theorem game3EMB_a_seed_toReal (r : MSQuestion × MSQuestion × MSQuestion) :
    (game3EMB_a.seed r).toReal = (216 : ℝ)⁻¹ := by
  simp only [game3EMB_a, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    card_msQuestion, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  norm_num

/-- Seed probability of `game3EMB_b`. -/
theorem game3EMB_b_seed_toReal (r : Bool × MSQuestion) :
    (game3EMB_b.seed r).toReal = (12 : ℝ)⁻¹ := by
  simp only [game3EMB_b, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    Fintype.card_bool, card_msQuestion, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  norm_num

/-- Seed probability of `game3EMB_d`. -/
theorem game3EMB_d_seed_toReal (r : MSQuestion × MSQuestion × MSQuestion) :
    (game3EMB_d.seed r).toReal = (216 : ℝ)⁻¹ := by
  simp only [game3EMB_d, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    card_msQuestion, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  norm_num

/-- Query map of `game3EMB_a`. -/
theorem game3EMB_a_query (r : MSQuestion × MSQuestion × MSQuestion) :
    game3EMB_a.query r = ((false, r.1), (false, r.2.1), (false, r.2.2)) := by rfl

/-- Acceptance predicate of `game3EMB_a`. -/
theorem game3EMB_a_accepts (r : MSQuestion × MSQuestion × MSQuestion)
    (p : PVAnswer) (a b : PABAnswer) :
    game3EMB_a.accepts r p a b = pauliTestAccepts r.1 r.2.1 r.2.2 p.2 a b := by rfl

/-- Query map of `game3EMB_b`. -/
theorem game3EMB_b_query (r : Bool × MSQuestion) :
    game3EMB_b.query r =
      if r.1 then ((true, r.2), (false, .c1), (false, .c1))
      else ((true, r.2), (false, .r2), (false, .r2)) := by rfl

/-- Acceptance predicate of `game3EMB_b`. -/
theorem game3EMB_b_accepts (r : Bool × MSQuestion) (p : PVAnswer) (a b : PABAnswer) :
    game3EMB_b.accepts r p a b =
      if r.1 then (!a.2) || decide (xor a.1 b.1 = p.1)
      else a.1 || decide (a.2 = p.1) := by rfl

/-- Query map of `game3EMB_c`. -/
theorem game3EMB_c_query (r : Unit) :
    game3EMB_c.query r = ((true, .r2), (false, .r2), (false, .r2)) := by rfl

/-- Acceptance predicate of `game3EMB_c`. -/
theorem game3EMB_c_accepts (r : Unit) (p : PVAnswer) (a b : PABAnswer) :
    game3EMB_c.accepts r p a b = decide (a.1 = p.2.2 && b.1 = p.2.2) := by rfl

/-- Seed of `game3EMB_c`. -/
theorem game3EMB_c_seed : game3EMB_c.seed = PMF.pure () := by rfl

/-- Query map of `game3EMB_d`. -/
theorem game3EMB_d_query (r : MSQuestion × MSQuestion × MSQuestion) :
    game3EMB_d.query r = ((true, r.1), (true, r.2.1), (true, r.2.2)) := by rfl

/-- Acceptance predicate of `game3EMB_d`. -/
theorem game3EMB_d_accepts (r : MSQuestion × MSQuestion × MSQuestion)
    (p : PVAnswer) (a b : PABAnswer) :
    game3EMB_d.accepts r p a b = (p.1 || pauliTestAccepts r.1 r.2.1 r.2.2 p.2 a b) := by rfl

/-- The winning probability of any strategy in `G_{3EMB}` is the uniform average of its winning
probabilities in parts `(a)`, `(b)`, `(c)`, and `(d)`. -/
theorem game3EMB_winProb_eq_avg {ιV ιA ιB : Type*}
    [Fintype ιV] [DecidableEq ιV] [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : ThreePlayerStrategy EmbQuestion EmbQuestion EmbQuestion PVAnswer PABAnswer PABAnswer
      ιV ιA ιB) :
    game3EMB.winProb S =
      (game3EMB_a.winProb S + game3EMB_b.winProb S + game3EMB_c.winProb S +
        game3EMB_d.winProb S) / 4 := by
  rw [ThreePlayerGame.winProb_eq_sum, ThreePlayerGame.winProb_eq_sum,
    ThreePlayerGame.winProb_eq_sum, ThreePlayerGame.winProb_eq_sum, ThreePlayerGame.winProb_eq_sum]
  rw [← Equiv.sum_comp embSeedEquiv.symm]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hA : (∑ r : MSQuestion × MSQuestion × MSQuestion,
      (game3EMB.seed (embSeedEquiv.symm (Sum.inl r))).toReal * ∑ p, ∑ a, ∑ b,
        (if game3EMB.accepts (embSeedEquiv.symm (Sum.inl r)) p a b = true then
          S.prob (game3EMB.query (embSeedEquiv.symm (Sum.inl r))).1
            (game3EMB.query (embSeedEquiv.symm (Sum.inl r))).2.1
            (game3EMB.query (embSeedEquiv.symm (Sum.inl r))).2.2 p a b else 0)) =
      (4 : ℝ)⁻¹ * ∑ r : MSQuestion × MSQuestion × MSQuestion,
        (game3EMB_a.seed r).toReal * ∑ p, ∑ a, ∑ b,
          (if game3EMB_a.accepts r p a b = true then
            S.prob (game3EMB_a.query r).1 (game3EMB_a.query r).2.1 (game3EMB_a.query r).2.2 p a b
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsd : (game3EMB.seed (embSeedEquiv.symm (Sum.inl r))).toReal = (864 : ℝ)⁻¹ := by
      simp [game3EMB, embSeedEquiv, embSeedPMF, embSeedWeight]
    rw [hsd, game3EMB_a_seed_toReal, game3EMB_a_query]
    have hsum : (∑ p, ∑ a, ∑ b,
          if game3EMB.accepts (embSeedEquiv.symm (Sum.inl r)) p a b = true then
            S.prob (game3EMB.query (embSeedEquiv.symm (Sum.inl r))).1
              (game3EMB.query (embSeedEquiv.symm (Sum.inl r))).2.1
              (game3EMB.query (embSeedEquiv.symm (Sum.inl r))).2.2 p a b else 0) =
        ∑ p, ∑ a, ∑ b, if game3EMB_a.accepts r p a b = true then
          S.prob (false, r.1) (false, r.2.1) (false, r.2.2) p a b else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum]; ring
  have hD : (∑ r : MSQuestion × MSQuestion × MSQuestion,
      (game3EMB.seed (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).toReal *
        ∑ p, ∑ a, ∑ b,
          (if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))
              p a b = true then
            S.prob (game3EMB.query
              (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).2.1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).2.2 p a b
          else 0)) =
      (4 : ℝ)⁻¹ * ∑ r : MSQuestion × MSQuestion × MSQuestion,
        (game3EMB_d.seed r).toReal * ∑ p, ∑ a, ∑ b,
          (if game3EMB_d.accepts r p a b = true then
            S.prob (game3EMB_d.query r).1 (game3EMB_d.query r).2.1 (game3EMB_d.query r).2.2 p a b
          else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsd : (game3EMB.seed
        (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).toReal = (864 : ℝ)⁻¹ := by
      simp [game3EMB, embSeedEquiv, embSeedPMF, embSeedWeight]
    rw [hsd, game3EMB_d_seed_toReal, game3EMB_d_query]
    have hsum : (∑ p, ∑ a, ∑ b,
          if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))
              p a b = true then
            S.prob (game3EMB.query
              (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).2.1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))).2.2 p a b
          else 0) =
        ∑ p, ∑ a, ∑ b, if game3EMB_d.accepts r p a b = true then
          S.prob (true, r.1) (true, r.2.1) (true, r.2.2) p a b else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum]; ring
  have hB : ((∑ qV : MSQuestion,
        (game3EMB.seed (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).toReal * ∑ p, ∑ a, ∑ b,
          (if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inl qV))) p a b = true then
            S.prob (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).1
              (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).2.1
              (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).2.2 p a b else 0)) +
      (∑ qV : MSQuestion,
        (game3EMB.seed (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).toReal *
          ∑ p, ∑ a, ∑ b,
            (if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))
                p a b = true then
              S.prob (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).1
                (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).2.1
                (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).2.2 p a b
            else 0))) =
      (4 : ℝ)⁻¹ * ∑ r : Bool × MSQuestion,
        (game3EMB_b.seed r).toReal * ∑ p, ∑ a, ∑ b,
          (if game3EMB_b.accepts r p a b = true then
            S.prob (game3EMB_b.query r).1 (game3EMB_b.query r).2.1 (game3EMB_b.query r).2.2 p a b
          else 0) := by
    conv_rhs =>
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, mul_add, Finset.mul_sum,
        Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun qV _ => ?_
    · have hsd : (game3EMB.seed (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).toReal =
          (48 : ℝ)⁻¹ := by simp [game3EMB, embSeedEquiv, embSeedPMF, embSeedWeight]
      rw [hsd, game3EMB_b_seed_toReal, game3EMB_b_query]
      have hsum : (∑ p, ∑ a, ∑ b,
            if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inl qV))) p a b = true then
              S.prob (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).1
                (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).2.1
                (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inl qV)))).2.2 p a b else 0) =
          ∑ p, ∑ a, ∑ b, if game3EMB_b.accepts (false, qV) p a b = true then
            S.prob (true, qV) (false, .r2) (false, .r2) p a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => rfl
      rw [hsum]; simp only [Bool.false_eq_true, ite_false]; ring
    · have hsd : (game3EMB.seed (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).toReal =
          (48 : ℝ)⁻¹ := by simp [game3EMB, embSeedEquiv, embSeedPMF, embSeedWeight]
      rw [hsd, game3EMB_b_seed_toReal, game3EMB_b_query]
      have hsum : (∑ p, ∑ a, ∑ b,
            if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))
                p a b = true then
              S.prob (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).1
                (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).2.1
                (game3EMB.query (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inl qV))))).2.2 p a b
            else 0) =
          ∑ p, ∑ a, ∑ b, if game3EMB_b.accepts (true, qV) p a b = true then
            S.prob (true, qV) (false, .c1) (false, .c1) p a b else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => rfl
      rw [hsum]; simp only [ite_true]; ring
  have hC : (∑ r : Unit,
      (game3EMB.seed (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))).toReal *
        ∑ p, ∑ a, ∑ b,
          (if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))
              p a b = true then
            S.prob (game3EMB.query
              (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))).1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))).2.1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))))).2.2 p a b
          else 0)) =
      (4 : ℝ)⁻¹ * ∑ r : Unit, (game3EMB_c.seed r).toReal * ∑ p, ∑ a, ∑ b,
        (if game3EMB_c.accepts r p a b = true then
          S.prob (game3EMB_c.query r).1 (game3EMB_c.query r).2.1 (game3EMB_c.query r).2.2 p a b
        else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨⟩ _ => ?_
    have hsd : (game3EMB.seed
        (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))).toReal = (4 : ℝ)⁻¹ := by
      simp [game3EMB, embSeedEquiv, embSeedPMF, embSeedWeight]
    rw [hsd, game3EMB_c_seed, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, game3EMB_c_query]
    have hsum : (∑ p, ∑ a, ∑ b,
          if game3EMB.accepts (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
              p a b = true then
            S.prob (game3EMB.query
              (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))).1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))).2.1
              (game3EMB.query
                (embSeedEquiv.symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))).2.2 p a b
          else 0) =
        ∑ p, ∑ a, ∑ b, if game3EMB_c.accepts () p a b = true then
          S.prob (true, .r2) (false, .r2) (false, .r2) p a b else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => rfl
    rw [hsum]
  linarith only [hA, hB, hC, hD]

/-! ### Embezzlement state `|Γ_d⟩` and left-shift unitaries (`eq:emb-overlap`) -/

/-- Real amplitude of the `k`-th term `|11⟩^{⊗ k} ⊗ |EPR⟩^{⊗ (d - k)}` at basis pair `(x, y)` in
`(Fin d → Bool) × (Fin d → Bool)`. -/
private noncomputable def embTermReal (d k : ℕ) (p : (Fin d → Bool) × (Fin d → Bool)) : ℝ :=
  ∏ i : Fin d,
    if (i : ℕ) < k then
      if p.1 i = true ∧ p.2 i = true then 1 else 0
    else
      if p.1 i = p.2 i then (Real.sqrt 2)⁻¹ else 0

private theorem embTermReal_nonneg (d k : ℕ) (p : (Fin d → Bool) × (Fin d → Bool)) :
    0 ≤ embTermReal d k p :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity

/-- The unit vector `|11⟩^{⊗ k} ⊗ |EPR⟩^{⊗ (d - k)}` in
`EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool))`. -/
private noncomputable def embTerm (d k : ℕ) :
    EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool)) :=
  WithLp.toLp 2 fun p => (embTermReal d k p : ℂ)

private theorem norm_embTerm (d k : ℕ) : ‖embTerm d k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ p : (Fin d → Bool) × (Fin d → Bool), ‖(embTerm d k).ofLp p‖ ^ 2 = 1 := by
    let e : ((Fin d → Bool) × (Fin d → Bool)) ≃ (Fin d → Bool × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    let g : Fin d → Bool × Bool → ℝ := fun i ab =>
      (if (i : ℕ) < k then
        (if ab.1 = true ∧ ab.2 = true then (1 : ℝ) else 0)
      else (if ab.1 = ab.2 then (Real.sqrt 2)⁻¹ else 0)) ^ 2
    rw [← Equiv.sum_comp e.symm]
    have hprod : ∀ f : Fin d → Bool × Bool,
        ‖(embTerm d k).ofLp (e.symm f)‖ ^ 2 = ∏ i : Fin d, g i (f i) := fun f => by
      simp only [embTerm, embTermReal, e, g, Equiv.coe_fn_symm_mk, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Finset.prod_pow]
    simp_rw [hprod]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only [g]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases h : (i : ℕ) < k
    · simp only [h, ite_true]; norm_num
    · simp only [h, ite_false]; norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsum, Real.sqrt_one]

private noncomputable def embRaw (d : ℕ) :
    EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool)) :=
  ∑ j : Fin d, embTerm d (j.1 + 1)

private theorem norm_sq_embRaw_ge {d : ℕ} : (d : ℝ) ≤ ‖embRaw d‖ ^ 2 := by
  have hsq_ge : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
    intro s f hf
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, sq]
    exact Finset.single_le_sum (fun j hj => mul_nonneg (hf i hi) (hf j hj)) hi
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hof : ∀ p, ‖(embRaw d).ofLp p‖ ^ 2 = (∑ j : Fin d, embTermReal d (j.1 + 1) p) ^ 2 := by
    intro p
    have hsum : (embRaw d).ofLp p = ((∑ j : Fin d, embTermReal d (j.1 + 1) p : ℝ) : ℂ) := by
      simp [embRaw, embTerm, Complex.ofReal_sum]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hof]
  calc (d : ℝ) = ∑ _j : Fin d, (1 : ℝ) := by simp
    _ = ∑ j : Fin d, ‖embTerm d (j.1 + 1)‖ ^ 2 := by simp [norm_embTerm]
    _ = ∑ j : Fin d, ∑ p, (embTermReal d (j.1 + 1) p) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun p _ => by
          simp [embTerm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∑ p, ∑ j : Fin d, (embTermReal d (j.1 + 1) p) ^ 2 := Finset.sum_comm
    _ ≤ ∑ p, (∑ j : Fin d, embTermReal d (j.1 + 1) p) ^ 2 :=
        Finset.sum_le_sum fun p _ => hsq_ge _ _ fun j _ => embTermReal_nonneg d (j.1 + 1) p

/-- The embezzlement state `|Γ_d⟩` on `d` qubit pairs (`main.tex:732`). -/
noncomputable def embezzleState (d : ℕ) (_hd : 1 ≤ d) :
    EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool)) :=
  ((‖embRaw d‖⁻¹ : ℝ) : ℂ) • embRaw d

/-- `|Γ_d⟩` has unit norm for all `d ≥ 1`. -/
theorem norm_embezzleState {d : ℕ} (hd : 1 ≤ d) : ‖embezzleState d hd‖ = 1 := by
  have hpos : 0 < ‖embRaw d‖ := by
    have hge : (1 : ℝ) ≤ ‖embRaw d‖ ^ 2 :=
      le_trans (by exact_mod_cast hd) norm_sq_embRaw_ge
    nlinarith [norm_nonneg (embRaw d)]
  rw [embezzleState, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

/-- Cyclic left-shift permutation on `d + 1` qubits (`Bool × (Fin d → Bool)`): shifts `x 0` into
the leading qubit, `x (i + 1)` into `x i`, and the leading qubit `b` into `x (d - 1)`. -/
def leftShiftEquiv (d : ℕ) (hd : 1 ≤ d) :
    (Bool × (Fin d → Bool)) ≃ (Bool × (Fin d → Bool)) where
  toFun p := (p.2 ⟨0, hd⟩, fun i => if h : i.1 + 1 < d then p.2 ⟨i.1 + 1, h⟩ else p.1)
  invFun q := (q.2 ⟨d - 1, by omega⟩, fun i =>
    if h : i.1 = 0 then q.1 else q.2 ⟨i.1 - 1, by omega⟩)
  left_inv p := by
    rcases p with ⟨b, x⟩
    ext
    · simp only
      split_ifs with h
      · omega
      · rfl
    · rename_i i
      simp only
      split_ifs with h0 h1
      · congr 1; ext; dsimp only; omega
      · congr 1; ext; dsimp only; omega
      · have := i.2; omega
  right_inv q := by
    rcases q with ⟨b, x⟩
    ext
    · simp
    · rename_i i
      by_cases h1 : i.1 + 1 < d
      · have hne : (⟨i.1 + 1, h1⟩ : Fin d).1 ≠ 0 := by dsimp only; omega
        simp only [h1, dite_true, hne, dite_false]
        congr 1
      · have := i.2
        simp only [h1, dite_false]
        congr 1; ext; dsimp only; omega

/-- Cyclic left-shift unitary `W` on `Bool × (Fin d → Bool)` (`eq:emb-overlap`). -/
noncomputable def leftShiftUnitary (d : ℕ) (hd : 1 ≤ d) :
    Matrix (Bool × (Fin d → Bool)) (Bool × (Fin d → Bool)) ℂ :=
  fun q p => if q = leftShiftEquiv d hd p then 1 else 0

/-- `leftShiftUnitary d hd` is unitary. -/
theorem leftShiftUnitary_mem_unitaryGroup {d : ℕ} (hd : 1 ≤ d) :
    leftShiftUnitary d hd ∈ unitaryGroup (Bool × (Fin d → Bool)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext p₁ p₂
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (leftShiftEquiv d hd p₁)]
  · by_cases h : p₁ = p₂
    · subst h; simp [leftShiftUnitary, conjTranspose_apply]
    · have hne : leftShiftEquiv d hd p₁ ≠ leftShiftEquiv d hd p₂ :=
        (leftShiftEquiv d hd).injective.ne h
      simp [leftShiftUnitary, conjTranspose_apply, h, hne]
  · intro q _ hq; simp [leftShiftUnitary, conjTranspose_apply, hq]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Action of `leftShiftUnitary ⊗ leftShiftUnitary` on a bipartite state in player order. -/
theorem leftShiftUnitary_kron_mulVec {d : ℕ} (hd : 1 ≤ d)
    (ψ : EuclideanSpace ℂ ((Bool × (Fin d → Bool)) × (Bool × (Fin d → Bool))))
    (q₁ q₂ : Bool × (Fin d → Bool)) :
    ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ ψ.ofLp) (q₁, q₂) =
      ψ.ofLp ((leftShiftEquiv d hd).symm q₁, (leftShiftEquiv d hd).symm q₂) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, leftShiftUnitary]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single ((leftShiftEquiv d hd).symm q₁)]
  · rw [Finset.sum_eq_single ((leftShiftEquiv d hd).symm q₂)]
    · simp
    · intro p₂ _ hp₂
      have hne : q₂ ≠ leftShiftEquiv d hd p₂ := fun h =>
        hp₂ (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p₁ _ hp₁
    refine Finset.sum_eq_zero fun p₂ _ => ?_
    have hne : q₁ ≠ leftShiftEquiv d hd p₁ := fun h =>
      hp₁ (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Regroups a two-qubit-plus-`d`-qubit-pair product `|α⟩_{AB} ⊗ |β⟩_{A'B'}` into player order
`(Bool × (Fin d → Bool)) × (Bool × (Fin d → Bool))`. -/
@[expose] noncomputable def pairWithAnc {d : ℕ}
    (α : EuclideanSpace ℂ (Bool × Bool))
    (β : EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool))) :
    EuclideanSpace ℂ ((Bool × (Fin d → Bool)) × (Bool × (Fin d → Bool))) :=
  WithLp.toLp 2 fun p => α.ofLp (p.1.1, p.2.1) * β.ofLp (p.1.2, p.2.2)

theorem pairWithAnc_ofLp {d : ℕ}
    (α : EuclideanSpace ℂ (Bool × Bool))
    (β : EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool)))
    (p : (Bool × (Fin d → Bool)) × (Bool × (Fin d → Bool))) :
    (pairWithAnc α β).ofLp p = α.ofLp (p.1.1, p.2.1) * β.ofLp (p.1.2, p.2.2) := rfl

private theorem leftShift_epr_embTerm {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
      (pairWithAnc eprState (embTerm d (j.1 + 1))).ofLp) =
      pairWithAnc (prodState ket1 ket1) (embTerm d j.1) := by
  ext ⟨⟨a', x'⟩, ⟨b', y'⟩⟩
  rw [show (WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
      (pairWithAnc eprState (embTerm d (j.1 + 1))).ofLp) :
      EuclideanSpace ℂ _).ofLp ((a', x'), (b', y')) =
      ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
        (pairWithAnc eprState (embTerm d (j.1 + 1))).ofLp) ((a', x'), (b', y')) from rfl]
  rw [leftShiftUnitary_kron_mulVec]
  simp only [pairWithAnc, embTerm, embTermReal, prodState_apply, leftShiftEquiv,
    Equiv.coe_fn_symm_mk, Complex.ofReal_prod]
  let i0 : Fin d := ⟨0, hd⟩
  let ilast : Fin d := ⟨d - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ilast)]
  have hi0 : ((if (i0 : ℕ) < j.1 + 1 then
        if (if h : (i0 : ℕ) = 0 then a' else x' ⟨(i0 : ℕ) - 1, by omega⟩) = true ∧
            (if h : (i0 : ℕ) = 0 then b' else y' ⟨(i0 : ℕ) - 1, by omega⟩) = true
        then (1 : ℝ) else 0
      else if (if h : (i0 : ℕ) = 0 then a' else x' ⟨(i0 : ℕ) - 1, by omega⟩) =
          (if h : (i0 : ℕ) = 0 then b' else y' ⟨(i0 : ℕ) - 1, by omega⟩)
        then (Real.sqrt 2)⁻¹ else 0 : ℝ) : ℂ) = ket1.ofLp a' * ket1.ofLp b' := by
    have hlt : (i0 : ℕ) < j.1 + 1 := Nat.succ_pos j.1
    simp only [hlt, ite_true, i0, dite_true]
    cases a' <;> cases b' <;> simp [ket1_apply]
  have hilast : eprState.ofLp (x' ilast, y' ilast) =
      ((if (ilast : ℕ) < j.1 then if x' ilast = true ∧ y' ilast = true then (1 : ℝ) else 0
        else if x' ilast = y' ilast then (Real.sqrt 2)⁻¹ else 0 : ℝ) : ℂ) := by
    have hnot : ¬ (ilast : ℕ) < j.1 := by dsimp only [ilast]; omega
    simp only [hnot, ite_false, eprState_apply]
    cases x' ilast <;> cases y' ilast <;> simp
  have hrest : (∏ i ∈ Finset.univ.erase i0,
      ((if (i : ℕ) < j.1 + 1 then
          if (if h : (i : ℕ) = 0 then a' else x' ⟨(i : ℕ) - 1, by omega⟩) = true ∧
              (if h : (i : ℕ) = 0 then b' else y' ⟨(i : ℕ) - 1, by omega⟩) = true
          then (1 : ℝ) else 0
        else if (if h : (i : ℕ) = 0 then a' else x' ⟨(i : ℕ) - 1, by omega⟩) =
            (if h : (i : ℕ) = 0 then b' else y' ⟨(i : ℕ) - 1, by omega⟩)
          then (Real.sqrt 2)⁻¹ else 0 : ℝ) : ℂ)) =
      ∏ m ∈ Finset.univ.erase ilast,
        ((if (m : ℕ) < j.1 then if x' m = true ∧ y' m = true then (1 : ℝ) else 0
          else if x' m = y' m then (Real.sqrt 2)⁻¹ else 0 : ℝ) : ℂ) := by
    refine Finset.prod_bij (fun i hi => ⟨(i : ℕ) - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
      intro h; apply hi; ext; have := congrArg Fin.val h; dsimp only [i0, ilast] at this ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi₁ hi₂
      have h1 : (i₁ : ℕ) ≠ 0 := fun h0 => hi₁ (by ext; exact h0)
      have h2 : (i₂ : ℕ) ≠ 0 := fun h0 => hi₂ (by ext; exact h0)
      have hv := congrArg Fin.val h
      dsimp only at hv
      ext; omega
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hm
      have hmlt : (m : ℕ) + 1 < d := by
        have hne : (m : ℕ) ≠ d - 1 := fun h => hm (by ext; exact h)
        omega
      refine ⟨⟨(m : ℕ) + 1, hmlt⟩, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h; have := congrArg Fin.val h; dsimp only [i0] at this; omega
      · ext; simp
    · intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hne : (i : ℕ) ≠ 0 := fun h0 => hi (by ext; exact h0)
      have hiff : (i : ℕ) < j.1 + 1 ↔ (i : ℕ) - 1 < j.1 := by omega
      simp only [hne, dite_false, hiff]
  change eprState.ofLp (x' ilast, y' ilast) * _ = _
  rw [hi0, hilast, hrest]
  ring

/-- Norm-squared discrepancy of left-shifting `|EPR⟩ ⊗ |Γ_d⟩` to `|11⟩ ⊗ |Γ_d⟩`: bounded by
`2 / d`. -/
theorem norm_sq_leftShift_embezzleState_sub_le {d : ℕ} (hd : 1 ≤ d) :
    ‖WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
        (pairWithAnc eprState (embezzleState d hd)).ofLp) -
      pairWithAnc (prodState ket1 ket1) (embezzleState d hd)‖ ^ 2 ≤ 2 / (d : ℝ) := by
  have hraw_pos : 0 < ‖embRaw d‖ := by
    have hge : (1 : ℝ) ≤ ‖embRaw d‖ ^ 2 := le_trans (by exact_mod_cast hd) norm_sq_embRaw_ge
    nlinarith [norm_nonneg (embRaw d)]
  have hdiff : WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
        (pairWithAnc eprState (embezzleState d hd)).ofLp) -
      pairWithAnc (prodState ket1 ket1) (embezzleState d hd) =
      ((‖embRaw d‖⁻¹ : ℝ) : ℂ) •
        pairWithAnc (prodState ket1 ket1) (embTerm d 0 - embTerm d d) := by
    have htele : ∑ j : Fin d, embTerm d j.1 - ∑ j : Fin d, embTerm d (j.1 + 1) =
        embTerm d 0 - embTerm d d := by
      have h1 : ∑ j : Fin d, embTerm d j.1 = ∑ k ∈ Finset.range d, embTerm d k :=
        Fin.sum_univ_eq_sum_range (fun k => embTerm d k) d
      have h2 : ∑ j : Fin d, embTerm d (j.1 + 1) = ∑ k ∈ Finset.range d, embTerm d (k + 1) :=
        Fin.sum_univ_eq_sum_range (fun k => embTerm d (k + 1)) d
      rw [h1, h2]
      have hs := Finset.sum_range_sub (fun k => embTerm d k) d
      rw [Finset.sum_sub_distrib] at hs
      have := congrArg Neg.neg hs
      simpa [neg_sub] using this
    have hact : WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
        (pairWithAnc eprState (embRaw d)).ofLp) =
        pairWithAnc (prodState ket1 ket1) (∑ j : Fin d, embTerm d j.1) := by
      have hlin : pairWithAnc eprState (embRaw d) =
          ∑ j : Fin d, pairWithAnc eprState (embTerm d (j.1 + 1)) := by
        ext p; simp [pairWithAnc, embRaw, Finset.mul_sum]
      have hrhs : pairWithAnc (prodState ket1 ket1) (∑ j : Fin d, embTerm d j.1) =
          ∑ j : Fin d, pairWithAnc (prodState ket1 ket1) (embTerm d j.1) := by
        ext p; simp [pairWithAnc, Finset.mul_sum]
      rw [hlin, hrhs]
      have hmv : WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
          (∑ j : Fin d, pairWithAnc eprState (embTerm d (j.1 + 1))).ofLp) =
          ∑ j : Fin d, WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
            (pairWithAnc eprState (embTerm d (j.1 + 1))).ofLp) := by
        ext p
        simp only [WithLp.ofLp_sum, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hmv]
      refine Finset.sum_congr rfl fun j _ => leftShift_epr_embTerm hd j
    have hpair_smul : ∀ (c : ℂ) (α : EuclideanSpace ℂ (Bool × Bool))
        (β : EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool))),
        pairWithAnc α (c • β) = c • pairWithAnc α β := by
      intro c α β; ext p; simp [pairWithAnc]; ring
    have hpair_sub : ∀ (α : EuclideanSpace ℂ (Bool × Bool))
        (β₁ β₂ : EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool))),
        pairWithAnc α β₁ - pairWithAnc α β₂ = pairWithAnc α (β₁ - β₂) := by
      intro α β₁ β₂; ext p; simp [pairWithAnc, mul_sub]
    rw [embezzleState, hpair_smul, hpair_smul]
    have hmv_smul : WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
        ((((‖embRaw d‖⁻¹ : ℝ) : ℂ) • pairWithAnc eprState (embRaw d)).ofLp)) =
        ((‖embRaw d‖⁻¹ : ℝ) : ℂ) •
          WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
            (pairWithAnc eprState (embRaw d)).ofLp) := by
      ext p; simp [mulVec_smul]
    rw [hmv_smul, hact, ← smul_sub, hpair_sub]
    congr 2
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hraw_pos), mul_pow, inv_pow]
  have hnorm_pair : ‖pairWithAnc (prodState ket1 ket1) (embTerm d 0 - embTerm d d)‖ ^ 2 =
      ‖embTerm d 0 - embTerm d d‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [pairWithAnc, Fintype.sum_prod_type, norm_mul, mul_pow, prodState_apply]
    calc ∑ a : Bool, ∑ x : Fin d → Bool, ∑ b : Bool, ∑ y : Fin d → Bool,
            ‖ket1.ofLp a‖ ^ 2 * ‖ket1.ofLp b‖ ^ 2 *
              ‖(embTerm d 0 - embTerm d d).ofLp (x, y)‖ ^ 2
        = (∑ a : Bool, ∑ b : Bool, ‖ket1.ofLp a‖ ^ 2 * ‖ket1.ofLp b‖ ^ 2) *
          (∑ x : Fin d → Bool, ∑ y : Fin d → Bool, ‖(embTerm d 0 - embTerm d d).ofLp (x, y)‖ ^ 2)
          := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
      _ = 1 * ∑ x : Fin d → Bool, ∑ y : Fin d → Bool,
            ‖(embTerm d 0 - embTerm d d).ofLp (x, y)‖ ^ 2 := by
          congr 1; simp [ket1_apply]
      _ = _ := one_mul _
  have hterm_sq : ‖embTerm d 0 - embTerm d d‖ ^ 2 ≤ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_embTerm, norm_embTerm]
    have hre_nonneg : 0 ≤ (inner ℂ (embTerm d 0) (embTerm d d)).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun p _ => ?_
      simp only [Pi.star_apply, embTerm, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (embTermReal_nonneg d d p) (embTermReal_nonneg d 0 p)
    simp only [RCLike.re_to_complex]
    linarith
  rw [hnorm_pair]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc (‖embRaw d‖ ^ 2)⁻¹ * ‖embTerm d 0 - embTerm d d‖ ^ 2
      ≤ (‖embRaw d‖ ^ 2)⁻¹ * 2 := by gcongr
    _ ≤ (d : ℝ)⁻¹ * 2 := by gcongr; exact norm_sq_embRaw_ge
    _ = 2 / (d : ℝ) := by ring

/-- Equation (14) (`eq:emb-overlap`): left-shifting `|EPR⟩ ⊗ |Γ_d⟩` has overlap at least `1 - 1/d`
with `|11⟩ ⊗ |Γ_d⟩`. -/
theorem eq_emb_overlap {d : ℕ} (hd : 1 ≤ d) :
    1 - 1 / (d : ℝ) ≤
      ‖inner ℂ (WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
          (pairWithAnc eprState (embezzleState d hd)).ofLp))
        (pairWithAnc (prodState ket1 ket1) (embezzleState d hd))‖ := by
  let x := WithLp.toLp 2 ((leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) *ᵥ
    (pairWithAnc eprState (embezzleState d hd)).ofLp)
  let y := pairWithAnc (prodState ket1 ket1) (embezzleState d hd)
  have hnorm_pair : ∀ (α : EuclideanSpace ℂ (Bool × Bool))
      (β : EuclideanSpace ℂ ((Fin d → Bool) × (Fin d → Bool))),
      ‖α‖ = 1 → ‖β‖ = 1 → ‖pairWithAnc α β‖ = 1 := by
    intro α β hα hβ
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ p : (Bool × (Fin d → Bool)) × (Bool × (Fin d → Bool)),
        ‖(pairWithAnc α β).ofLp p‖ ^ 2 = 1 := by
      simp only [pairWithAnc, Fintype.sum_prod_type, norm_mul, mul_pow]
      calc ∑ a : Bool, ∑ x : Fin d → Bool, ∑ b : Bool, ∑ y : Fin d → Bool,
              ‖α.ofLp (a, b)‖ ^ 2 * ‖β.ofLp (x, y)‖ ^ 2
          = (∑ a : Bool, ∑ b : Bool, ‖α.ofLp (a, b)‖ ^ 2) *
            (∑ x : Fin d → Bool, ∑ y : Fin d → Bool, ‖β.ofLp (x, y)‖ ^ 2) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
        _ = ‖α‖ ^ 2 * ‖β‖ ^ 2 := by
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Fintype.sum_prod_type, Fintype.sum_prod_type]
        _ = 1 := by rw [hα, hβ]; norm_num
    rw [hsum, Real.sqrt_one]
  have hy_norm : ‖y‖ = 1 :=
    hnorm_pair (prodState ket1 ket1) (embezzleState d hd)
      (by rw [norm_prodState, norm_ket1]; norm_num) (norm_embezzleState hd)
  have hx_norm : ‖x‖ = 1 := by
    have hW := leftShiftUnitary_mem_unitaryGroup hd
    have hWl : (leftShiftUnitary d hd)ᴴ * leftShiftUnitary d hd = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
    have hWW : (leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd)ᴴ *
        (leftShiftUnitary d hd ⊗ₖ leftShiftUnitary d hd) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hWl, one_kronecker_one]
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self hWW,
      hnorm_pair eprState (embezzleState d hd) norm_eprState (norm_embezzleState hd)]
  have hsq : ‖x - y‖ ^ 2 ≤ 2 / (d : ℝ) := norm_sq_leftShift_embezzleState_sub_le hd
  have hexp : ‖x - y‖ ^ 2 = 2 - 2 * (inner ℂ x y).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hx_norm, hy_norm]; simp only [RCLike.re_to_complex]; ring
  have hdiv : 2 / (d : ℝ) = 2 * (1 / (d : ℝ)) := by ring
  have hre : 1 - 1 / (d : ℝ) ≤ (inner ℂ x y).re := by linarith
  exact hre.trans (Complex.re_le_norm _)

end Papers.arxiv_1802_04926
