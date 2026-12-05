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

public import Papers.arxiv_1802_04926.PauliTestAlgebra
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Algebra.Approx
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# The three-player Pauli test: stabilizer bounds and ancilla extraction

This module proves the stabilizer error bounds, partner lookup table, and two-GHZ ancilla
extraction lemmas supporting Theorem 5 (`thm:3pauli`, Section 3) of Ji, Leung, and Vidick,
*A three-player coherent state embezzlement game* (`arXiv:1802.04926`).

## Main results

* `pauliTest_stab_err`: every two-GHZ stabilizer constraint in `G_{q₁} × G_{q₂} × G_{q₃}` holds up
  to `30 √ε` in state norm for any projective strategy winning `pauliTestGame` with probability
  `≥ 1 - ε`.
* `exists_ancilla_of_twoGHZ_stabilizer_errors`: extracts an ancilla state `|ψ'⟩` with
  `IsTwoGHZAncillaProj` from approximate stabilization by the six `|GHZ⟩⊗²` generators.
* `pauli_x_stab_err`: propagates per-player `X` intertwining bounds to the triple `X ⊗ X ⊗ X`
  stabilizer.
-/

public section

namespace Papers.arxiv_1802_04926

open Matrix Finset Cslib.Quantum Cslib.BitString Cslib.PCP
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Stabilizer error bounds for projective strategies -/

/-- Any projective strategy winning `pauliTestGame` with probability `≥ 1 - ε` satisfies every
two-GHZ stabilizer constraint in `G_{q₁} × G_{q₂} × G_{q₃}` up to `30 √ε` in state norm. -/
theorem pauliTest_stab_err {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype ι₃] [DecidableEq ι₃]
    (S : ThreePlayerStrategy MSQuestion MSQuestion MSQuestion
      (Bool × Bool) (Bool × Bool) (Bool × Bool) ι₁ ι₂ ι₃)
    (hP1 : ∀ q, (S.meas₁ q).toMeasurement.IsProjective)
    (hP2 : ∀ q, (S.meas₂ q).toMeasurement.IsProjective)
    (hP3 : ∀ q, (S.meas₃ q).toMeasurement.IsProjective)
    {ε : ℝ} (hwin : 1 - ε ≤ pauliTestGame.winProb S)
    (q₁ q₂ q₃ : MSQuestion) (s₁ s₂ s₃ : Option (Fin 3)) (s : Bool)
    (hs : twoGHZStabSign (msGroupPauli q₁ s₁) (msGroupPauli q₂ s₂) (msGroupPauli q₃ s₃) = some s) :
    (AlgState.vector S.state S.norm_state).norm
      (tripleKron (msGroupObs (S.meas₁ q₁) q₁ s₁) (msGroupObs (S.meas₂ q₂) q₂ s₂)
        (msGroupObs (S.meas₃ q₃) q₃ s₃) - (signVal s : ℂ) • 1) ≤ 30 * Real.sqrt ε := by
  let φ := AlgState.vector S.state S.norm_state
  let O₁ := msGroupObs (S.meas₁ q₁) q₁ s₁
  let O₂ := msGroupObs (S.meas₂ q₂) q₂ s₂
  let O₃ := msGroupObs (S.meas₃ q₃) q₃ s₃
  let M := tripleKron O₁ O₂ O₃
  have hM : IsBinaryObs M :=
    ((isBinaryObs_msGroupObs _ (hP1 q₁) q₁ s₁).kronecker
      (isBinaryObs_msGroupObs _ (hP2 q₂) q₂ s₂)).kronecker
      (isBinaryObs_msGroupObs _ (hP3 q₃) q₃ s₃)
  have hq_prob : (pauliTestGame.seed (q₁, q₂, q₃)).toReal = (216 : ℝ)⁻¹ := by
    simp only [pauliTestGame_seed, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_prod, card_msQuestion, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    norm_num
  have hterm_le : ∀ r : MSQuestion × MSQuestion × MSQuestion,
      ∑ a, ∑ b, ∑ c,
        (if pauliTestGame.accepts r a b c then S.prob r.1 r.2.1 r.2.2 a b c else 0) ≤ 1 := by
    intro r
    calc _ ≤ ∑ a, ∑ b, ∑ c, S.prob r.1 r.2.1 r.2.2 a b c :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            split_ifs
            · exact le_rfl
            · exact S.prob_nonneg ..
      _ = 1 := S.sum_prob r.1 r.2.1 r.2.2
  have hrej_le : 1 - (∑ a, ∑ b, ∑ c,
      if pauliTestGame.accepts (q₁, q₂, q₃) a b c then S.prob q₁ q₂ q₃ a b c else 0) ≤
      216 * ε := by
    have hsum_r : ∑ r : MSQuestion × MSQuestion × MSQuestion, (pauliTestGame.seed r).toReal =
      1 := by
      have h1 := pauliTestGame.seed.tsum_coe
      rw [tsum_fintype] at h1
      rw [← ENNReal.toReal_sum (fun r _ => pauliTestGame.seed.apply_ne_top r), h1,
        ENNReal.toReal_one]
    have h1sub : 1 - pauliTestGame.winProb S = ∑ r : MSQuestion × MSQuestion × MSQuestion,
        (pauliTestGame.seed r).toReal *
          (1 - ∑ a, ∑ b, ∑ c,
            if pauliTestGame.accepts r a b c then S.prob r.1 r.2.1 r.2.2 a b c else 0) := by
      rw [ThreePlayerGame.winProb_eq_sum]
      simp only [pauliTestGame_query]
      have hrew : (1 : ℝ) = ∑ r, (pauliTestGame.seed r).toReal * 1 := by
        simp_rw [mul_one]; exact hsum_r.symm
      conv_lhs => rw [hrew]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hsingle := Finset.single_le_sum (f := fun r : MSQuestion × MSQuestion × MSQuestion =>
      (pauliTestGame.seed r).toReal *
        (1 - ∑ a, ∑ b, ∑ c,
          if pauliTestGame.accepts r a b c then S.prob r.1 r.2.1 r.2.2 a b c else 0))
      (fun r _ => mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hterm_le r)))
      (mem_univ (q₁, q₂, q₃))
    rw [hq_prob] at hsingle
    linarith
  have hbit_ge : ∑ a, ∑ b, ∑ c,
      (if pauliTestGame.accepts (q₁, q₂, q₃) a b c then S.prob q₁ q₂ q₃ a b c else 0) ≤
      ∑ a, ∑ b, ∑ c,
        (if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) = s
          then S.prob q₁ q₂ q₃ a b c else 0) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · rw [pauliTestGame_accepts, pauliTestAccepts_eq_true_iff] at h1
      have ht := h1 (s₁, s₂, s₃)
      simp only [hs, decide_eq_true_eq] at ht
      exact absurd ht h2
    · exact S.prob_nonneg ..
    · exact le_rfl
  have hexp_eq : ∑ a, ∑ b, ∑ c,
      (if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) = s
        then S.prob q₁ q₂ q₃ a b c else 0) =
      (1 + signVal s * (star S.state.ofLp ⬝ᵥ (M *ᵥ S.state.ofLp)).re) / 2 := by
    have hsum : ∑ a : Bool × Bool, ∑ b : Bool × Bool, ∑ c : Bool × Bool,
        (if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) = s
          then tripleKron ((S.meas₁ q₁).effect a) ((S.meas₂ q₂).effect b) ((S.meas₃ q₃).effect c)
          else 0) =
        (2⁻¹ : ℂ) • (1 + (signVal s : ℂ) • M) := by
      have h1 : (1 : Matrix ((ι₁ × ι₂) × ι₃) ((ι₁ × ι₂) × ι₃) ℂ) =
          tripleKron (∑ a, (S.meas₁ q₁).effect a) (∑ b, (S.meas₂ q₂).effect b)
            (∑ c, (S.meas₃ q₃).effect c) := by
        rw [(S.meas₁ q₁).sum_effect, (S.meas₂ q₂).sum_effect, (S.meas₃ q₃).sum_effect]
        simp [tripleKron]
      rw [h1]
      dsimp only [M, O₁, O₂, O₃]
      rw [msGroupObs_eq_sum, msGroupObs_eq_sum, msGroupObs_eq_sum]
      ext ⟨⟨i₁, i₂⟩, i₃⟩ ⟨⟨j₁, j₂⟩, j₃⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, tripleKron,
        kronecker_apply, smul_eq_mul]
      rw [sum_triple_mul, sum_triple_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases msGroupBit q₁ s₁ a <;> cases msGroupBit q₂ s₂ b <;> cases msGroupBit q₃ s₃ c <;>
        cases s <;> simp [signVal] <;> ring
    have hval := congrArg (fun X => (star S.state.ofLp ⬝ᵥ (X *ᵥ S.state.ofLp)).re) hsum
    have hlhs : (star S.state.ofLp ⬝ᵥ ((∑ a, ∑ b, ∑ c,
        if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) = s
          then tripleKron ((S.meas₁ q₁).effect a) ((S.meas₂ q₂).effect b) ((S.meas₃ q₃).effect c)
          else 0) *ᵥ S.state.ofLp)).re =
        ∑ a, ∑ b, ∑ c,
          if xor (xor (msGroupBit q₁ s₁ a) (msGroupBit q₂ s₂ b)) (msGroupBit q₃ s₃ c) = s
            then S.prob q₁ q₂ q₃ a b c else 0 := by
      simp only [sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · exact (S.prob_eq q₁ q₂ q₃ a b c).symm
      · simp
    rw [hlhs] at hval
    rw [hval]
    have hn := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq S.state)
    simp only [S.norm_state, one_pow, Complex.ofReal_one, Complex.one_re] at hn
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re,
      Complex.re_ofReal_mul, hn]
    ring
  have hS_bin : IsBinaryObs ((signVal s : ℂ) • M) := by
    cases s <;> simp only [signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one,
      Complex.ofReal_neg, one_smul, neg_smul]
    · exact hM
    · exact ⟨hM.1.neg, by simp [hM.2]⟩
  have hnsq : φ.norm (M - (signVal s : ℂ) • 1) ^ 2 =
      2 - 2 * signVal s * (star S.state.ofLp ⬝ᵥ (M *ᵥ S.state.ofLp)).re := by
    have hnorm_eq : φ.norm (M - (signVal s : ℂ) • 1) = φ.norm ((signVal s : ℂ) • M - 1) := by
      cases s <;> simp only [signVal, ite_true, ite_false, Bool.false_eq_true, Complex.ofReal_one,
        Complex.ofReal_neg, one_smul, neg_smul]
      rw [← φ.norm_neg]
      congr 1
      abel
    rw [hnorm_eq]
    have h := φ.norm_sub_sq_eq_of_mul_self hS_bin.isSelfAdjoint (IsSelfAdjoint.one _)
      hS_bin.2 (Matrix.mul_one 1)
    rw [Matrix.mul_one] at h
    simpa only [φ, AlgState.vector_apply, smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, mul_assoc] using h
  have hle : φ.norm (M - (signVal s : ℂ) • 1) ^ 2 ≤ 900 * ε := by
    have hε0 : 0 ≤ ε := by
      have := hterm_le (q₁, q₂, q₃)
      linarith
    linarith
  exact Real.le_sqrt_of_sq_le hle |>.trans_eq (by
    rw [show (900 : ℝ) * ε = 30 ^ 2 * ε by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)])

/-! ### Partner table and two-GHZ stabilizer extraction -/

/-- Partner query and group-element table realizing every Magic Square cell as a `+1` stabilizer
of `|GHZ⟩⊗²`. -/
@[expose] def pauliPartner (r c : Fin 3) : MSQuestion × Option (Fin 3) × MSQuestion × Option (Fin 3)
    :=
  match r, c with
  | 0, 0 => (.r1, some 0, .r1, some 0)
  | 0, 1 => (.r1, some 1, .r1, some 1)
  | 0, 2 => (.r1, some 2, .r1, some 2)
  | 1, 0 => (.r2, some 0, .r1, none)
  | 1, 1 => (.r2, some 1, .r1, none)
  | 1, 2 => (.r2, some 2, .r1, none)
  | 2, 0 => (.r3, some 0, .r1, some 0)
  | 2, 1 => (.r3, some 1, .r1, some 1)
  | 2, 2 => (.r3, some 2, .r1, some 2)

/-- Every row cell paired with `pauliPartner` gives a `+1` stabilizer of `|GHZ⟩⊗²` for all three
players. -/
theorem pauliPartner_row_valid (r c : Fin 3) :
    let t := pauliPartner r c
    twoGHZStabSign (msGroupPauli (msRow r) (some c)) (msGroupPauli t.1 t.2.1)
      (msGroupPauli t.2.2.1 t.2.2.2) = some false ∧
    twoGHZStabSign (msGroupPauli t.1 t.2.1) (msGroupPauli (msRow r) (some c))
      (msGroupPauli t.2.2.1 t.2.2.2) = some false ∧
    twoGHZStabSign (msGroupPauli t.1 t.2.1) (msGroupPauli t.2.2.1 t.2.2.2)
      (msGroupPauli (msRow r) (some c)) = some false := by
  fin_cases r <;> fin_cases c <;> decide

/-- Every column cell paired with `pauliPartner` gives a `+1` stabilizer of `|GHZ⟩⊗²` for all
three players. -/
theorem pauliPartner_col_valid (r c : Fin 3) :
    let t := pauliPartner r c
    twoGHZStabSign (msGroupPauli (msCol c) (some r)) (msGroupPauli t.1 t.2.1)
      (msGroupPauli t.2.2.1 t.2.2.2) = some false ∧
    twoGHZStabSign (msGroupPauli t.1 t.2.1) (msGroupPauli (msCol c) (some r))
      (msGroupPauli t.2.2.1 t.2.2.2) = some false ∧
    twoGHZStabSign (msGroupPauli t.1 t.2.1) (msGroupPauli t.2.2.1 t.2.2.2)
      (msGroupPauli (msCol c) (some r)) = some false := by
  fin_cases r <;> fin_cases c <;> decide

private theorem pureState_twoGHZState_eq_stabilizer_proj :
    pureState twoGHZState =
      (64⁻¹ : ℂ) •
        ((1 + tripleKron pauliXI pauliXI pauliXI) *
         (1 + tripleKron pauliZI pauliZI 1) *
         (1 + tripleKron 1 pauliZI pauliZI) *
         (1 + tripleKron pauliIX pauliIX pauliIX) *
         (1 + tripleKron pauliIZ pauliIZ 1) *
         (1 + tripleKron 1 pauliIZ pauliIZ)) := by
  have h1 : pureState ghzState =
      (8⁻¹ : ℂ) • ((1 + tripleKron sigmaX sigmaX sigmaX) *
        (1 + tripleKron sigmaZ sigmaZ 1) * (1 + tripleKron 1 sigmaZ sigmaZ)) := by
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [pureState_apply, ghzState_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.one_apply, tripleKron, kronecker_apply, sigmaX_apply, sigmaZ_apply,
      smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ = 1 / 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
      simp <;> norm_num <;>
      ring_nf <;> norm_num [hsq]
  let e := twoGHZRegroupEquiv
  let re := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hre_kron : ∀ (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix Bool Bool ℂ),
      re (tripleKron A₁ B₁ C₁ ⊗ₖ tripleKron A₂ B₂ C₂) =
        tripleKron (A₁ ⊗ₖ A₂) (B₁ ⊗ₖ B₂) (C₁ ⊗ₖ C₂) := fun A₁ B₁ C₁ A₂ B₂ C₂ => by
    ext ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩, ⟨c₁, c₂⟩⟩ ⟨⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩, ⟨c₁', c₂'⟩⟩
    simp only [re, Matrix.coe_reindexAlgEquiv, reindex_apply, submatrix_apply, e,
      Equiv.symm_symm, twoGHZRegroupEquiv_apply, tripleKron, kronecker_apply]
    ring
  have hpure : re (pureState ghzState ⊗ₖ pureState ghzState) = pureState twoGHZState := by
    ext p q
    simp only [re, Matrix.coe_reindexAlgEquiv, reindex_apply, submatrix_apply, e,
      Equiv.symm_symm, pureState_apply, kroneckerMap_apply, twoGHZState_ofLp, prodState_apply,
      star_mul']
    ring
  rw [← hpure, h1, smul_kronecker, kronecker_smul, smul_smul, map_smul,
    show (8⁻¹ : ℂ) * 8⁻¹ = 64⁻¹ by norm_num]
  congr 1
  have hsplit : ((1 + tripleKron sigmaX sigmaX sigmaX) *
      (1 + tripleKron sigmaZ sigmaZ 1) * (1 + tripleKron 1 sigmaZ sigmaZ)) ⊗ₖ
      ((1 + tripleKron sigmaX sigmaX sigmaX) *
      (1 + tripleKron sigmaZ sigmaZ 1) * (1 + tripleKron 1 sigmaZ sigmaZ)) =
      ((1 + tripleKron sigmaX sigmaX sigmaX) ⊗ₖ 1) *
      ((1 + tripleKron sigmaZ sigmaZ 1) ⊗ₖ 1) *
      ((1 + tripleKron 1 sigmaZ sigmaZ) ⊗ₖ 1) *
      (1 ⊗ₖ (1 + tripleKron sigmaX sigmaX sigmaX)) *
      (1 ⊗ₖ (1 + tripleKron sigmaZ sigmaZ 1)) *
      (1 ⊗ₖ (1 + tripleKron 1 sigmaZ sigmaZ)) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h1id : (1 : Matrix ((Bool × Bool) × Bool) ((Bool × Bool) × Bool) ℂ) =
      tripleKron 1 1 1 := by simp [tripleKron]
  rw [hsplit]
  simp only [add_kronecker, kronecker_add, one_kronecker_one, map_mul, map_add, map_one]
  rw [h1id]
  simp only [hre_kron, pauliXI_eq_kronecker, pauliIX_eq_kronecker, pauliZI_eq_kronecker,
    pauliIZ_eq_kronecker, one_kronecker_one]

/-- Predicate expressing that `ψ'` is either a scaled projection of `ψ_ext` onto `|GHZ⟩⊗²` or a
single computational basis vector (used to bound the Schmidt rank of `ψ'` independently of
`Fintype.card J_k`). -/
@[expose] def IsTwoGHZAncillaProj {J₁ J₂ J₃ : Type*}
    [DecidableEq J₁] [DecidableEq J₂] [DecidableEq J₃]
    (ψ_ext : EuclideanSpace ℂ
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))
    (ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃)) : Prop :=
  (∃ c : ℂ, ∀ j₁ j₂ j₃, ψ'.ofLp ((j₁, j₂), j₃) =
      c * ∑ q : ((Bool × Bool) × (Bool × Bool)) × (Bool × Bool),
        star (twoGHZState.ofLp q) * ψ_ext.ofLp (((q.1.1, j₁), (q.1.2, j₂)), (q.2, j₃))) ∨
    ∃ j₀ : (J₁ × J₂) × J₃, ψ'.ofLp = Pi.single j₀ 1

private theorem star_mul_self_le_one_of_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : star A * A ≤ 1) (hB : star B * B ≤ 1) :
    star (A * B) * (A * B) ≤ 1 := by
  have h1 : star (A * B) * (A * B) ≤ star B * B := by
    have hpos : (1 - star A * A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hA)
    have hconj := hpos.conjTranspose_mul_mul_same B
    have heq : Bᴴ * (1 - star A * A) * B = star B * B - star (A * B) * (A * B) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose, star_mul]
      simp only [Matrix.mul_assoc]
    rw [heq] at hconj
    exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hconj)
  exact h1.trans hB

/-- Extracts a unit ancilla state `ψ'` satisfying `IsTwoGHZAncillaProj` from approximate
stabilization by the six `|GHZ⟩⊗²` generators. -/
theorem exists_ancilla_of_twoGHZ_stabilizer_errors {J₁ J₂ J₃ : Type*}
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    (ψ_ext : EuclideanSpace ℂ
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))
    (hψ_ext : ‖ψ_ext‖ = 1) {δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ}
    (h1 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliXI ⊗ₖ 1) (pauliXI ⊗ₖ 1) - 1) ≤ δ₁)
    (h2 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliZI ⊗ₖ 1) 1 - 1) ≤ δ₂)
    (h3 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron 1 (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliZI ⊗ₖ 1) - 1) ≤ δ₃)
    (h4 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIX ⊗ₖ 1) (pauliIX ⊗ₖ 1) - 1) ≤ δ₄)
    (h5 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIZ ⊗ₖ 1) 1 - 1) ≤ δ₅)
    (h6 : (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron 1 (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliIZ ⊗ₖ 1) - 1) ≤ δ₆) :
    ∃ ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃), ‖ψ'‖ = 1 ∧
      IsTwoGHZAncillaProj ψ_ext ψ' ∧
      ‖twoGHZTargetState ψ' - ψ_ext‖ ≤ δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆ := by
  let φ_ext := AlgState.vector ψ_ext hψ_ext
  let G₁ := tripleKron (pauliXI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliXI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
    (pauliXI ⊗ₖ (1 : Matrix J₃ J₃ ℂ))
  let G₂ := tripleKron (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
    (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ)
  let G₃ := tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
    (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliZI ⊗ₖ (1 : Matrix J₃ J₃ ℂ))
  let G₄ := tripleKron (pauliIX ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIX ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
    (pauliIX ⊗ₖ (1 : Matrix J₃ J₃ ℂ))
  let G₅ := tripleKron (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ))
    (1 : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ)
  let G₆ := tripleKron (1 : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ)
    (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliIZ ⊗ₖ (1 : Matrix J₃ J₃ ℂ))
  let P₁ := (2⁻¹ : ℂ) • (1 + G₁); let P₂ := (2⁻¹ : ℂ) • (1 + G₂); let P₃ := (2⁻¹ : ℂ) • (1 + G₃)
  let P₄ := (2⁻¹ : ℂ) • (1 + G₄); let P₅ := (2⁻¹ : ℂ) • (1 + G₅); let P₆ := (2⁻¹ : ℂ) • (1 + G₆)
  have hP_err : ∀ {G : Matrix ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃))
      _ ℂ} {δ : ℝ}, φ_ext.norm (G - 1) ≤ δ → φ_ext.norm ((2⁻¹ : ℂ) • (1 + G) - 1) ≤ δ / 2 := by
    intro G δ hG
    have heq : (2⁻¹ : ℂ) • (1 + G) - 1 = ((2⁻¹ : ℝ) : ℂ) • (G - 1) := by
      simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, smul_add, smul_sub]
      module
    rw [heq, φ_ext.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hcontr : ∀ {G : Matrix ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃))
      _ ℂ}, IsBinaryObs G → star ((2⁻¹ : ℂ) • (1 + G)) * ((2⁻¹ : ℂ) • (1 + G)) ≤ 1 :=
    fun hG => signProj_false_contr hG
  have hstep : ∀ {A B : Matrix
      ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃))
      _ ℂ} {a b : ℝ}, star A * A ≤ 1 → φ_ext.norm (A - 1) ≤ a → φ_ext.norm (B - 1) ≤ b →
      φ_ext.norm (A * B - 1) ≤ a + b := by
    intro A B a b hAc ha hb
    have hid : A * B - 1 = A * (B - 1) + (A - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
    rw [hid]
    have h1' := AlgState.norm_mul_le_of_star_mul_self_le_one φ_ext hAc (B - 1)
    exact (φ_ext.norm_add_le _ _).trans (by linarith)
  have hbinXI : IsBinaryObs pauliXI := isBinaryObs_sigmaX.kronecker isBinaryObs_one
  have hbinIX : IsBinaryObs pauliIX := isBinaryObs_one.kronecker isBinaryObs_sigmaX
  have hbinZI : IsBinaryObs pauliZI := isBinaryObs_sigmaZ.kronecker isBinaryObs_one
  have hbinIZ : IsBinaryObs pauliIZ := isBinaryObs_one.kronecker isBinaryObs_sigmaZ
  have hG1b : IsBinaryObs G₁ :=
    ((hbinXI.kronecker isBinaryObs_one).kronecker (hbinXI.kronecker isBinaryObs_one)).kronecker
      (hbinXI.kronecker isBinaryObs_one)
  have hG2b : IsBinaryObs G₂ :=
    ((hbinZI.kronecker isBinaryObs_one).kronecker (hbinZI.kronecker isBinaryObs_one)).kronecker
      isBinaryObs_one
  have hG3b : IsBinaryObs G₃ :=
    (isBinaryObs_one.kronecker (hbinZI.kronecker isBinaryObs_one)).kronecker
      (hbinZI.kronecker isBinaryObs_one)
  have hG4b : IsBinaryObs G₄ :=
    ((hbinIX.kronecker isBinaryObs_one).kronecker (hbinIX.kronecker isBinaryObs_one)).kronecker
      (hbinIX.kronecker isBinaryObs_one)
  have hG5b : IsBinaryObs G₅ :=
    ((hbinIZ.kronecker isBinaryObs_one).kronecker (hbinIZ.kronecker isBinaryObs_one)).kronecker
      isBinaryObs_one
  have hP12 := hstep (hcontr hG1b) (hP_err h1) (hP_err h2)
  have hP123 := hstep (star_mul_self_le_one_of_mul (hcontr hG1b) (hcontr hG2b)) hP12 (hP_err h3)
  have hP1234 := hstep (star_mul_self_le_one_of_mul
    (star_mul_self_le_one_of_mul (hcontr hG1b) (hcontr hG2b)) (hcontr hG3b)) hP123 (hP_err h4)
  have hP12345 := hstep (star_mul_self_le_one_of_mul
    (star_mul_self_le_one_of_mul (star_mul_self_le_one_of_mul (hcontr hG1b) (hcontr hG2b))
      (hcontr hG3b)) (hcontr hG4b)) hP1234 (hP_err h5)
  have hP_all := hstep (star_mul_self_le_one_of_mul
    (star_mul_self_le_one_of_mul (star_mul_self_le_one_of_mul
      (star_mul_self_le_one_of_mul (hcontr hG1b) (hcontr hG2b)) (hcontr hG3b)) (hcontr hG4b))
    (hcontr hG5b)) hP12345 (hP_err h6)
  let e := tripleRegroupEquiv (Bool × Bool) J₁ (Bool × Bool) J₂ (Bool × Bool) J₃
  let re := Matrix.reindexAlgEquiv ℂ ℂ e
  let ψ_reg : EuclideanSpace ℂ
      ((((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) × ((J₁ × J₂) × J₃)) :=
    WithLp.toLp 2 (ψ_ext.ofLp ∘ e.symm)
  have hψ_reg_norm : ‖ψ_reg‖ = 1 := by
    rw [EuclideanSpace.norm_eq, ← hψ_ext, EuclideanSpace.norm_eq]
    congr 1; exact Equiv.sum_comp e.symm (fun p => ‖ψ_ext.ofLp p‖ ^ 2)
  have hP_reindex : re (P₁ * P₂ * P₃ * P₄ * P₅ * P₆) =
      pureState twoGHZState ⊗ₖ (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
    rw [pureState_twoGHZState_eq_stabilizer_proj]
    have hmul : P₁ * P₂ * P₃ * P₄ * P₅ * P₆ =
        (64⁻¹ : ℂ) • ((1 + G₁) * (1 + G₂) * (1 + G₃) * (1 + G₄) * (1 + G₅) * (1 + G₆)) := by
      simp only [P₁, P₂, P₃, P₄, P₅, P₆, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    have hK : ∀ (M₁ M₂ M₃ : Matrix (Bool × Bool) (Bool × Bool) ℂ),
        re (tripleKron (M₁ ⊗ₖ (1 : Matrix J₁ J₁ ℂ))
          (M₂ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (M₃ ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) =
        tripleKron M₁ M₂ M₃ ⊗ₖ (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
      intro M₁ M₂ M₃
      ext ⟨⟨⟨q₁, q₂⟩, q₃⟩, ⟨⟨j₁, j₂⟩, j₃⟩⟩ ⟨⟨⟨q₁', q₂'⟩, q₃'⟩, ⟨⟨j₁', j₂'⟩, j₃'⟩⟩
      simp only [re, Matrix.coe_reindexAlgEquiv, reindex_apply, submatrix_apply, tripleKron,
        kronecker_apply, Matrix.one_apply, e, tripleRegroupEquiv_symm_apply, Prod.mk.injEq]
      by_cases h1' : j₁ = j₁' <;> by_cases h2' : j₂ = j₂' <;> by_cases h3' : j₃ = j₃' <;>
        simp [h1', h2', h3']
    have h1id : re 1 = (1 : Matrix (((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) _ ℂ) ⊗ₖ
        (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ) := by
      rw [one_kronecker_one]
      ext p q
      simp [re, Matrix.one_apply]
    have hG2' : G₂ = tripleKron (pauliZI ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliZI ⊗ₖ 1)
        ((1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) := by
      simp [G₂]
    have hG3' : G₃ = tripleKron ((1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (1 : Matrix J₁ J₁ ℂ))
        (pauliZI ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliZI ⊗ₖ 1) := by
      simp [G₃]
    have hG5' : G₅ = tripleKron (pauliIZ ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (pauliIZ ⊗ₖ 1)
        ((1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (1 : Matrix J₃ J₃ ℂ)) := by
      simp [G₅]
    have hG6' : G₆ = tripleKron ((1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) ⊗ₖ (1 : Matrix J₁ J₁ ℂ))
        (pauliIZ ⊗ₖ (1 : Matrix J₂ J₂ ℂ)) (pauliIZ ⊗ₖ 1) := by
      simp [G₆]
    rw [hmul, map_smul, smul_kronecker]
    congr 1
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_add, map_add, map_add, map_add, map_add,
      map_add, h1id, hG2', hG3', hG5', hG6', hK pauliXI pauliXI pauliXI, hK pauliZI pauliZI 1,
      hK 1 pauliZI pauliZI, hK pauliIX pauliIX pauliIX, hK pauliIZ pauliIZ 1, hK 1 pauliIZ pauliIZ]
    simp only [← add_kronecker, ← mul_kronecker_mul, Matrix.mul_one]
  have hreg_err : ‖(WithLp.toLp 2 (((pureState twoGHZState ⊗ₖ
      (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ)) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) :
      EuclideanSpace ℂ
        ((((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) × ((J₁ × J₂) × J₃)))‖ ≤
      (δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆) / 2 := by
    rw [← hP_reindex]
    have hcomp : ((re (P₁ * P₂ * P₃ * P₄ * P₅ * P₆) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) =
        ((P₁ * P₂ * P₃ * P₄ * P₅ * P₆ - 1) *ᵥ ψ_ext.ofLp) ∘ e.symm := by
      ext q
      simp only [Pi.sub_apply, Function.comp_apply, sub_mulVec, one_mulVec]
      congr 1
      simp only [mulVec, dotProduct, re, Matrix.coe_reindexAlgEquiv, reindex_apply, submatrix_apply,
        ψ_reg, Function.comp_apply]
      exact Equiv.sum_comp e.symm (fun p =>
        (P₁ * P₂ * P₃ * P₄ * P₅ * P₆) (e.symm q) p * ψ_ext.ofLp p)
    have hnorm_eq : ‖(WithLp.toLp 2 ((re (P₁ * P₂ * P₃ * P₄ * P₅ * P₆) *ᵥ ψ_reg.ofLp) -
        ψ_reg.ofLp) : EuclideanSpace ℂ
          ((((Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) × ((J₁ × J₂) × J₃)))‖ =
        φ_ext.norm (P₁ * P₂ * P₃ * P₄ * P₅ * P₆ - 1) := by
      rw [AlgState.norm_vector, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; simp_rw [hcomp]
      exact Equiv.sum_comp e.symm (fun p =>
        ‖((P₁ * P₂ * P₃ * P₄ * P₅ * P₆ - 1) *ᵥ ψ_ext.ofLp) p‖ ^ 2)
    rw [hnorm_eq]
    have hP_all' : φ_ext.norm (P₁ * P₂ * P₃ * P₄ * P₅ * P₆ - 1) ≤
        δ₁ / 2 + δ₂ / 2 + δ₃ / 2 + δ₄ / 2 + δ₅ / 2 + δ₆ / 2 := hP_all
    linarith only [hP_all']
  let χ : EuclideanSpace ℂ ((J₁ × J₂) × J₃) :=
    WithLp.toLp 2 fun j => ∑ q, star (twoGHZState.ofLp q) * ψ_reg.ofLp (q, j)
  have hproj_eq : WithLp.toLp 2 ((pureState twoGHZState ⊗ₖ
      (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ)) *ᵥ ψ_reg.ofLp) =
      prodState twoGHZState χ := by
    ext ⟨q, j⟩
    simp only [mulVec, dotProduct, kroneckerMap_apply, pureState_apply, Matrix.one_apply,
      prodState_apply, χ]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
    simp only [ite_true, mul_one, mul_assoc]
  have hdist_chi : ‖prodState twoGHZState χ - ψ_reg‖ ≤ (δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆) / 2 := by
    have heq : prodState twoGHZState χ - ψ_reg =
        WithLp.toLp 2 (((pureState twoGHZState ⊗ₖ
          (1 : Matrix ((J₁ × J₂) × J₃) ((J₁ × J₂) × J₃) ℂ)) *ᵥ ψ_reg.ofLp) - ψ_reg.ofLp) := by
      ext p; rw [← hproj_eq]; rfl
    rw [heq]; exact hreg_err
  have hdist_eq : ∀ ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃),
      ‖twoGHZTargetState ψ' - ψ_ext‖ = ‖prodState twoGHZState ψ' - ψ_reg‖ := fun ψ' => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp e (fun q => ‖(prodState twoGHZState ψ' - ψ_reg).ofLp q‖ ^ 2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖(twoGHZTargetState ψ').ofLp p - ψ_ext.ofLp p‖ ^ 2 =
      ‖(prodState twoGHZState ψ').ofLp (e p) - ψ_ext.ofLp (e.symm (e p))‖ ^ 2
    rw [twoGHZTargetState_ofLp, e.symm_apply_apply]
  by_cases hχ0 : ‖χ‖ = 0
  · have hχz : χ = 0 := norm_eq_zero.mp hχ0
    have hge1 : 1 ≤ (δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆) / 2 := by
      have h0 : prodState twoGHZState χ = 0 := by
        ext ⟨q, j⟩; simp [prodState_apply, hχz]
      rw [h0, zero_sub, norm_neg, hψ_reg_norm] at hdist_chi
      exact hdist_chi
    have hne : Nonempty ((J₁ × J₂) × J₃) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : ‖ψ_reg‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
      linarith [hψ_reg_norm]
    let j₀ : (J₁ × J₂) × J₃ := Classical.arbitrary _
    let ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃) := WithLp.toLp 2 (Pi.single j₀ 1)
    have hψ'_norm : ‖ψ'‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j₀
        (fun j _ hj => by simp [ψ', Pi.single_eq_of_ne hj]) (by simp)]
      simp [ψ']
    refine ⟨ψ', hψ'_norm, Or.inr ⟨j₀, rfl⟩, ?_⟩
    rw [hdist_eq]
    calc ‖prodState twoGHZState ψ' - ψ_reg‖
        ≤ ‖prodState twoGHZState ψ'‖ + ‖ψ_reg‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_prodState, norm_twoGHZState, hψ'_norm, hψ_reg_norm]; norm_num
      _ ≤ δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆ := by linarith
  · have hpos : 0 < ‖χ‖ := lt_of_le_of_ne (norm_nonneg χ) (Ne.symm hχ0)
    let ψ' : EuclideanSpace ℂ ((J₁ × J₂) × J₃) := (((‖χ‖⁻¹ : ℝ) : ℂ)) • χ
    have hψ'_norm : ‖ψ'‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    have hnorm_chi : ‖prodState twoGHZState χ‖ = ‖χ‖ := by
      rw [norm_prodState, norm_twoGHZState, one_mul]
    have hscale : ‖prodState twoGHZState ψ' - prodState twoGHZState χ‖ = |1 - ‖χ‖| := by
      have hsub : prodState twoGHZState ψ' - prodState twoGHZState χ =
          ((((‖χ‖⁻¹ : ℝ) - 1 : ℝ) : ℂ)) • prodState twoGHZState χ := by
        ext ⟨q, j⟩
        simp only [PiLp.sub_apply, PiLp.smul_apply, prodState_apply, ψ', smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm_chi]
      rw [show |‖χ‖⁻¹ - 1| * ‖χ‖ = |(‖χ‖⁻¹ - 1) * ‖χ‖| by rw [abs_mul, abs_of_pos hpos],
        sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    have h1sub : |1 - ‖χ‖| ≤ (δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆) / 2 := by
      have := abs_norm_sub_norm_le ψ_reg (prodState twoGHZState χ)
      rw [hψ_reg_norm, hnorm_chi, norm_sub_rev] at this
      exact this.trans hdist_chi
    refine ⟨ψ', hψ'_norm, Or.inl ⟨((‖χ‖⁻¹ : ℝ) : ℂ), fun j₁ j₂ j₃ => rfl⟩, ?_⟩
    rw [hdist_eq]
    calc ‖prodState twoGHZState ψ' - ψ_reg‖
        = ‖(prodState twoGHZState ψ' - prodState twoGHZState χ) +
            (prodState twoGHZState χ - ψ_reg)‖ := by abel_nf
      _ ≤ ‖prodState twoGHZState ψ' - prodState twoGHZState χ‖ +
            ‖prodState twoGHZState χ - ψ_reg‖ := norm_add_le _ _
      _ = |1 - ‖χ‖| + ‖prodState twoGHZState χ - ψ_reg‖ := by rw [hscale]
      _ ≤ δ₁ + δ₂ + δ₃ + δ₄ + δ₅ + δ₆ := by linarith

/-! ### Tripartite isometry helpers and projective rigidity -/

/-- Norm-squared formula for `tripleKron D A B *ᵥ ψ` when `A, B` are isometries. -/
theorem norm_tripleKron_iso_left {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [DecidableEq ι₂] [DecidableEq ι₃]
    (D : Matrix κ₁ ι₁ ℂ) (A : Matrix κ₂ ι₂ ℂ) (B : Matrix κ₃ ι₃ ℂ)
    (hA : IsMatrixIsometry A) (hB : IsMatrixIsometry B)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron D A B *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      (star ψ.ofLp ⬝ᵥ (tripleOp1 (Dᴴ * D) *ᵥ ψ.ofLp)).re := by
  have h := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
    (WithLp.toLp 2 (tripleKron D A B *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)))
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
    tripleKron_mul_tripleKron, hA, hB, tripleOp1_eq_tripleKron]

/-- Norm-squared formula for `tripleKron A D B *ᵥ ψ` when `A, B` are isometries. -/
theorem norm_tripleKron_iso_mid {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [DecidableEq ι₁] [DecidableEq ι₃]
    (A : Matrix κ₁ ι₁ ℂ) (D : Matrix κ₂ ι₂ ℂ) (B : Matrix κ₃ ι₃ ℂ)
    (hA : IsMatrixIsometry A) (hB : IsMatrixIsometry B)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron A D B *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      (star ψ.ofLp ⬝ᵥ (tripleOp2 (Dᴴ * D) *ᵥ ψ.ofLp)).re := by
  have h := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
    (WithLp.toLp 2 (tripleKron A D B *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)))
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
    tripleKron_mul_tripleKron, hA, hB, tripleOp2_eq_tripleKron]

/-- Norm-squared formula for `tripleKron A B D *ᵥ ψ` when `A, B` are isometries. -/
theorem norm_tripleKron_iso_right {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A : Matrix κ₁ ι₁ ℂ) (B : Matrix κ₂ ι₂ ℂ) (D : Matrix κ₃ ι₃ ℂ)
    (hA : IsMatrixIsometry A) (hB : IsMatrixIsometry B)
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron A B D *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      (star ψ.ofLp ⬝ᵥ (tripleOp3 (Dᴴ * D) *ᵥ ψ.ofLp)).re := by
  have h := congrArg Complex.re (EuclideanSpace.star_dotProduct_self_eq_norm_sq
    (WithLp.toLp 2 (tripleKron A B D *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)))
  simp only [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_tripleKron,
    tripleKron_mul_tripleKron, hA, hB, tripleOp3_eq_tripleKron]

private theorem norm_tripleKron_replace_iso_left {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [DecidableEq ι₂] [DecidableEq ι₃]
    (D : Matrix κ₁ ι₁ ℂ) (A A' : Matrix κ₂ ι₂ ℂ) (B B' : Matrix κ₃ ι₃ ℂ)
    (hA : IsMatrixIsometry A) (hA' : IsMatrixIsometry A')
    (hB : IsMatrixIsometry B) (hB' : IsMatrixIsometry B')
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron D A B *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ =
      ‖(WithLp.toLp 2 (tripleKron D A' B' *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ := by
  have hsq : ‖(WithLp.toLp 2 (tripleKron D A B *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      ‖(WithLp.toLp 2 (tripleKron D A' B' *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 := by
    rw [norm_tripleKron_iso_left D A B hA hB ψ, norm_tripleKron_iso_left D A' B' hA' hB' ψ]
  nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 (tripleKron D A B *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)),
    norm_nonneg (WithLp.toLp 2 (tripleKron D A' B' *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))]

private theorem norm_tripleKron_replace_iso_mid {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [DecidableEq ι₁] [DecidableEq ι₃]
    (A A' : Matrix κ₁ ι₁ ℂ) (D : Matrix κ₂ ι₂ ℂ) (B B' : Matrix κ₃ ι₃ ℂ)
    (hA : IsMatrixIsometry A) (hA' : IsMatrixIsometry A')
    (hB : IsMatrixIsometry B) (hB' : IsMatrixIsometry B')
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron A D B *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ =
      ‖(WithLp.toLp 2 (tripleKron A' D B' *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ := by
  have hsq : ‖(WithLp.toLp 2 (tripleKron A D B *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      ‖(WithLp.toLp 2 (tripleKron A' D B' *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 := by
    rw [norm_tripleKron_iso_mid A D B hA hB ψ, norm_tripleKron_iso_mid A' D B' hA' hB' ψ]
  nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 (tripleKron A D B *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)),
    norm_nonneg (WithLp.toLp 2 (tripleKron A' D B' *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))]

private theorem norm_tripleKron_replace_iso_right {ι₁ ι₂ ι₃ κ₁ κ₂ κ₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype κ₁] [Fintype κ₂] [Fintype κ₃]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A A' : Matrix κ₁ ι₁ ℂ) (B B' : Matrix κ₂ ι₂ ℂ) (D : Matrix κ₃ ι₃ ℂ)
    (hA : IsMatrixIsometry A) (hA' : IsMatrixIsometry A')
    (hB : IsMatrixIsometry B) (hB' : IsMatrixIsometry B')
    (ψ : EuclideanSpace ℂ ((ι₁ × ι₂) × ι₃)) :
    ‖(WithLp.toLp 2 (tripleKron A B D *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ =
      ‖(WithLp.toLp 2 (tripleKron A' B' D *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ := by
  have hsq : ‖(WithLp.toLp 2 (tripleKron A B D *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 =
      ‖(WithLp.toLp 2 (tripleKron A' B' D *ᵥ ψ.ofLp) : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))‖ ^ 2 := by
    rw [norm_tripleKron_iso_right A B D hA hB ψ, norm_tripleKron_iso_right A' B' D hA' hB' ψ]
  nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 (tripleKron A B D *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)),
    norm_nonneg (WithLp.toLp 2 (tripleKron A' B' D *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃))]

private theorem isMatrixIsometry_mul_bin {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {W : Matrix κ ι ℂ} {U : Matrix ι ι ℂ} (hW : IsMatrixIsometry W) (hU : IsBinaryObs U) :
    IsMatrixIsometry (W * U) := by
  change (W * U)ᴴ * (W * U) = 1
  rw [conj_iso_mul_bin hW hU, hW]

private theorem isMatrixIsometry_bin_mul {κ ι : Type*} [Fintype κ]
    [DecidableEq κ] [DecidableEq ι]
    {T : Matrix κ κ ℂ} {W : Matrix κ ι ℂ} (hT : IsBinaryObs T) (hW : IsMatrixIsometry W) :
    IsMatrixIsometry (T * W) := by
  change (T * W)ᴴ * (T * W) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T, hT.1.eq, hT.2, Matrix.one_mul,
    hW]

/-- Propagates three per-player `X` intertwining bounds and a triple-`X` stabilizer bound to the
extracted state `tripleKron W₁ W₂ W₃ *ᵥ ψ`. -/
theorem pauli_x_stab_err {κ₁ κ₂ κ₃ J₁ J₂ J₃ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] [Fintype κ₃] [DecidableEq κ₃]
    [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J₃] [DecidableEq J₃]
    {ψ : EuclideanSpace ℂ ((κ₁ × κ₂) × κ₃)} (hψ : ‖ψ‖ = 1)
    {W₁ : Matrix ((Bool × Bool) × J₁) κ₁ ℂ} {W₂ : Matrix ((Bool × Bool) × J₂) κ₂ ℂ}
    {W₃ : Matrix ((Bool × Bool) × J₃) κ₃ ℂ}
    (hW₁ : IsMatrixIsometry W₁) (hW₂ : IsMatrixIsometry W₂) (hW₃ : IsMatrixIsometry W₃)
    {X₁ : Matrix κ₁ κ₁ ℂ} {X₂ : Matrix κ₂ κ₂ ℂ} {X₃ : Matrix κ₃ κ₃ ℂ}
    (hX₁ : IsBinaryObs X₁) (hX₂ : IsBinaryObs X₂)
    {P : Matrix (Bool × Bool) (Bool × Bool) ℂ} (hP : IsBinaryObs P)
    {δ₁ δ₂ δ₃ δs : ℝ}
    (h1 : ‖(WithLp.toLp 2 (tripleKron (W₁ * X₁ - (P ⊗ₖ 1) * W₁) W₂ W₃ *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        δ₁)
    (h2 : ‖(WithLp.toLp 2 (tripleKron W₁ (W₂ * X₂ - (P ⊗ₖ 1) * W₂) W₃ *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        δ₂)
    (h3 : ‖(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * X₃ - (P ⊗ₖ 1) * W₃) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)))‖ ≤
        δ₃)
    (hs : (AlgState.vector ψ hψ).norm (tripleKron X₁ X₂ X₃ - 1) ≤ δs) :
    let ψ_ext : EuclideanSpace ℂ
        ((((Bool × Bool) × J₁) × ((Bool × Bool) × J₂)) × ((Bool × Bool) × J₃)) :=
      WithLp.toLp 2 (tripleKron W₁ W₂ W₃ *ᵥ ψ.ofLp)
    have hψ_ext : ‖ψ_ext‖ = 1 := by
      dsimp only [ψ_ext, tripleKron]
      rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hW₁.kronecker hW₂).kronecker hW₃), hψ]
    (AlgState.vector ψ_ext hψ_ext).norm
      (tripleKron (P ⊗ₖ (1 : Matrix J₁ J₁ ℂ)) (P ⊗ₖ 1) (P ⊗ₖ 1) - 1) ≤ δ₁ + δ₂ + δ₃ + δs := by
  intro ψ_ext hψ_ext
  rw [AlgState.norm_vector]
  let T₁ : Matrix ((Bool × Bool) × J₁) ((Bool × Bool) × J₁) ℂ := P ⊗ₖ 1
  let T₂ : Matrix ((Bool × Bool) × J₂) ((Bool × Bool) × J₂) ℂ := P ⊗ₖ 1
  let T₃ : Matrix ((Bool × Bool) × J₃) ((Bool × Bool) × J₃) ℂ := P ⊗ₖ 1
  have hT₁ : IsBinaryObs T₁ := hP.kronecker isBinaryObs_one
  have hT₂ : IsBinaryObs T₂ := hP.kronecker isBinaryObs_one
  have hT₃ : IsBinaryObs T₃ := hP.kronecker isBinaryObs_one
  let D₁ := T₁ * W₁ - W₁ * X₁
  let D₂ := T₂ * W₂ - W₂ * X₂
  let D₃ := T₃ * W₃ - W₃ * X₃
  have hsplit : (WithLp.toLp 2 ((tripleKron T₁ T₂ T₃ - 1) *ᵥ ψ_ext.ofLp) : EuclideanSpace ℂ _) =
      WithLp.toLp 2 (tripleKron D₁ (T₂ * W₂) (T₃ * W₃) *ᵥ ψ.ofLp) +
      WithLp.toLp 2 (tripleKron (W₁ * X₁) D₂ (T₃ * W₃) *ᵥ ψ.ofLp) +
      WithLp.toLp 2 (tripleKron (W₁ * X₁) (W₂ * X₂) D₃ *ᵥ ψ.ofLp) +
      WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ * (tripleKron X₁ X₂ X₃ - 1)) *ᵥ ψ.ofLp) := by
    ext ⟨⟨p₁, p₂⟩, p₃⟩
    simp only [WithLp.ofLp_add, Pi.add_apply, ψ_ext, mulVec_mulVec]
    simp only [mulVec, dotProduct]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨⟨q₁, q₂⟩, q₃⟩ _ => ?_
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      tripleKron_mul_tripleKron, tripleKron_mul_tripleKron]
    simp only [Matrix.sub_apply, tripleKron, kronecker_apply, D₁, D₂, D₃]
    ring
  rw [hsplit]
  have hn1 : ‖(WithLp.toLp 2 (tripleKron D₁ (T₂ * W₂) (T₃ * W₃) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ δ₁ := by
    rw [norm_tripleKron_replace_iso_left D₁ (T₂ * W₂) W₂ (T₃ * W₃) W₃
      (isMatrixIsometry_bin_mul hT₂ hW₂) hW₂ (isMatrixIsometry_bin_mul hT₃ hW₃) hW₃ ψ]
    have hneg : (WithLp.toLp 2 (tripleKron D₁ W₂ W₃ *ᵥ ψ.ofLp) : EuclideanSpace ℂ _) =
        -(WithLp.toLp 2 (tripleKron (W₁ * X₁ - T₁ * W₁) W₂ W₃ *ᵥ ψ.ofLp)) := by
      ext ⟨⟨p₁, p₂⟩, p₃⟩
      simp only [WithLp.ofLp_neg, Pi.neg_apply, mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ⟨⟨q₁, q₂⟩, q₃⟩ _ => ?_
      simp only [D₁, tripleKron, kronecker_apply, Matrix.sub_apply]; ring
    rw [hneg, norm_neg]; exact h1
  have hn2 : ‖(WithLp.toLp 2 (tripleKron (W₁ * X₁) D₂ (T₃ * W₃) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ δ₂ := by
    rw [norm_tripleKron_replace_iso_mid (W₁ * X₁) W₁ D₂ (T₃ * W₃) W₃
      (isMatrixIsometry_mul_bin hW₁ hX₁) hW₁ (isMatrixIsometry_bin_mul hT₃ hW₃) hW₃ ψ]
    have hneg : (WithLp.toLp 2 (tripleKron W₁ D₂ W₃ *ᵥ ψ.ofLp) : EuclideanSpace ℂ _) =
        -(WithLp.toLp 2 (tripleKron W₁ (W₂ * X₂ - T₂ * W₂) W₃ *ᵥ ψ.ofLp)) := by
      ext ⟨⟨p₁, p₂⟩, p₃⟩
      simp only [WithLp.ofLp_neg, Pi.neg_apply, mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ⟨⟨q₁, q₂⟩, q₃⟩ _ => ?_
      simp only [D₂, tripleKron, kronecker_apply, Matrix.sub_apply]; ring
    rw [hneg, norm_neg]; exact h2
  have hn3 : ‖(WithLp.toLp 2 (tripleKron (W₁ * X₁) (W₂ * X₂) D₃ *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ δ₃ := by
    rw [norm_tripleKron_replace_iso_right (W₁ * X₁) W₁ (W₂ * X₂) W₂ D₃
      (isMatrixIsometry_mul_bin hW₁ hX₁) hW₁ (isMatrixIsometry_mul_bin hW₂ hX₂) hW₂ ψ]
    have hneg : (WithLp.toLp 2 (tripleKron W₁ W₂ D₃ *ᵥ ψ.ofLp) : EuclideanSpace ℂ _) =
        -(WithLp.toLp 2 (tripleKron W₁ W₂ (W₃ * X₃ - T₃ * W₃) *ᵥ ψ.ofLp)) := by
      ext ⟨⟨p₁, p₂⟩, p₃⟩
      simp only [WithLp.ofLp_neg, Pi.neg_apply, mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ⟨⟨q₁, q₂⟩, q₃⟩ _ => ?_
      simp only [D₃, tripleKron, kronecker_apply, Matrix.sub_apply]; ring
    rw [hneg, norm_neg]; exact h3
  have hns : ‖(WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ * (tripleKron X₁ X₂ X₃ - 1)) *ᵥ ψ.ofLp) :
      EuclideanSpace ℂ _)‖ ≤ δs := by
    rw [← mulVec_mulVec]
    change ‖(WithLp.toLp 2 ((W₁ ⊗ₖ W₂ ⊗ₖ W₃) *ᵥ
      (WithLp.toLp 2 ((tripleKron X₁ X₂ X₃ - 1) *ᵥ ψ.ofLp) : EuclideanSpace ℂ _).ofLp) :
      EuclideanSpace ℂ _)‖ ≤ δs
    rw [Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self ((hW₁.kronecker hW₂).kronecker hW₃)]
    simpa only [AlgState.norm_vector] using hs
  have ha1 := norm_add_le
    (WithLp.toLp 2 (tripleKron D₁ (T₂ * W₂) (T₃ * W₃) *ᵥ ψ.ofLp) +
      WithLp.toLp 2 (tripleKron (W₁ * X₁) D₂ (T₃ * W₃) *ᵥ ψ.ofLp) +
      WithLp.toLp 2 (tripleKron (W₁ * X₁) (W₂ * X₂) D₃ *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)
    (WithLp.toLp 2 ((tripleKron W₁ W₂ W₃ * (tripleKron X₁ X₂ X₃ - 1)) *ᵥ ψ.ofLp))
  have ha2 := norm_add_le
    (WithLp.toLp 2 (tripleKron D₁ (T₂ * W₂) (T₃ * W₃) *ᵥ ψ.ofLp) +
      WithLp.toLp 2 (tripleKron (W₁ * X₁) D₂ (T₃ * W₃) *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)
    (WithLp.toLp 2 (tripleKron (W₁ * X₁) (W₂ * X₂) D₃ *ᵥ ψ.ofLp))
  have ha3 := norm_add_le
    (WithLp.toLp 2 (tripleKron D₁ (T₂ * W₂) (T₃ * W₃) *ᵥ ψ.ofLp) : EuclideanSpace ℂ _)
    (WithLp.toLp 2 (tripleKron (W₁ * X₁) D₂ (T₃ * W₃) *ᵥ ψ.ofLp))
  linarith only [ha1, ha2, ha3, hn1, hn2, hn3, hns]

/-- Numeric helper `(1/4)(b^2 + c^2 + d^2) ≤ (1000 s)^2` for Pauli compression bounds. -/
theorem pauli_sq_bound {a b c d s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : 0 ≤ s) (hsq : a ^ 2 = (1 / 4 : ℝ) * (b ^ 2 + c ^ 2 + d ^ 2))
    (h1 : b ≤ 960 * s) (h2 : c ≤ 360 * s) (h3 : d ≤ 1380 * s) : a ≤ 1000 * s := by
  have hb2 := pow_le_pow_left₀ hb h1 2
  have hc2 := pow_le_pow_left₀ hc h2 2
  have hd2 := pow_le_pow_left₀ hd h3 2
  nlinarith only [hsq, hb2, hc2, hd2, hs, sq_nonneg a, sq_nonneg (1000 * s)]

end Papers.arxiv_1802_04926
