module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00954.PauliAlgebra
public import CslibFrontier.Foundations.Quantum.DensityMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clifford+T Canonical Form and Circuit / Magic-State Counting Bounds

This module completes the counting foundations for the lower bounds of Low, Kliuchnikov, and
Schaeffer (`arXiv:1812.00954`, `main.tex:352-396`):

1. **Elementary Clifford gates & Clifford group size (`main.tex:357`)**: every non-`T` elementary
   `CliffordTGate` is a Clifford unitary (`cliffordGate_isCliffordMatrix`), and any pairwise
   non-collinear set of `q`-qubit Clifford matrices has size `≤ 4^(2 * q^2 + q)`
   (`clifford_card_le`).
2. **Gosset et al. canonical form (`eq:unique_circuits`, `main.tex:353-361`)**: every `q`-qubit
   `LayeredCircuit` with `tCount ≤ Γ` decomposes up to global phase as
   `C · ∏_{j=1}^Γ e^{-iπ P_j / 8}` (`cliffordT_canonical_form`), yielding at most
   `4^(q * Γ + 2 * q^2 + q)` distinct unitaries up to global phase
   (`unique_cliffordT_circuits_card_le`).
3. **BCHK2018 arbitrary-ancilla measurement model (`main.tex:375-396`)**: any set of distinct
   `n`-qubit states prepared by `Γ` `T`-states, `Γ - n` commuting Pauli projections, and a
   `Γ`-qubit Clifford unitary has size `≤ 4 * 4^(Γ * (Γ + n))` (`bchk2018_states_card_le`).

## Main definitions

* `bchkMagicState`, `bchkSplitEquiv`, `BCHKStateSpec`, `bchkProjector`, `bchkMidState`,
  `bchkPrepState`.

## Main results

* `cliffordGate_isCliffordMatrix`, `clifford_card_le`, `cliffordT_canonical_form`,
  `unique_cliffordT_circuits_card_le`, `bchk2018_states_card_le`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Elementary `CliffordTGate` classification -/

private theorem placed_pauliX_eq {q : ℕ} (k : Fin q) :
    ((CliffordTGate.x k).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      pauliX k := by
  ext y x
  rw [← PlacedGate.eval_ket_apply, CliffordTGate.eval_x_ket, ket_apply, pauliX_eq_hermPauli,
    hermPauli_apply]
  have hd0 : boolDot (boolSingle k) (fun _ ↦ false) = 0 := boolDot_false_right _
  have hd1 : boolDot (q := q) (fun _ ↦ false) y = 0 := boolDot_false_left _
  rw [hd0, hd1, pow_zero, pow_zero, mul_one]
  have hiff : (y = Function.update x k (!x k)) ↔ x = boolXor y (boolSingle k) := by
    constructor <;> rintro rfl <;> funext j <;> by_cases hj : j = k <;>
      simp [boolXor_apply, boolSingle_apply, hj]
  rw [if_congr hiff rfl rfl]

private theorem placed_pauliZ_eq {q : ℕ} (k : Fin q) :
    ((CliffordTGate.z k).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      pauliZ k := by
  ext y x
  rw [← PlacedGate.eval_ket_apply, CliffordTGate.eval_z_ket, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul, pauliZ_eq_hermPauli, hermPauli_apply, boolXor_false_right]
  have hd0 : boolDot (q := q) (fun _ ↦ false) (boolSingle k) = 0 := boolDot_false_left _
  have hdb : boolDot (boolSingle k) y = if y k then 1 else 0 := boolDot_boolSingle_left k y
  rw [hd0, pow_zero, one_mul, hdb]
  by_cases hyx : y = x
  · subst hyx; cases y k <;> simp
  · simp [hyx, Ne.symm hyx]

private theorem exp_pos_pi_div_eight :
    (Real.cos (π / 8) : ℂ) + Complex.I * Real.sin (π / 8) =
      Complex.exp (Complex.I * (π / 8)) := by
  rw [show Complex.I * ((π : ℂ) / 8) = ((π / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private theorem exp_neg_pi_div_eight :
    (Real.cos (π / 8) : ℂ) - Complex.I * Real.sin (π / 8) =
      Complex.exp (-(Complex.I * (π / 8))) := by
  rw [show -(Complex.I * ((π : ℂ) / 8)) = ((-(π / 8) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.cos_neg, Complex.sin_neg]
  ring

private theorem placed_t_eq {q : ℕ} (k : Fin q) :
    ((CliffordTGate.t k).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      Complex.exp (Complex.I * (π / 8)) • pauliRotPi8 (fun _ ↦ false) (boolSingle k) := by
  ext y x
  rw [← PlacedGate.eval_ket_apply, CliffordTGate.eval_t_ket, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, pauliRotPi8_eq_sub, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  rw [show hermPauli (fun _ ↦ false) (boolSingle k) = pauliZ k from rfl, ← placed_pauliZ_eq,
    ← PlacedGate.eval_ket_apply, CliffordTGate.eval_z_ket, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one]
    cases hx : y k
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [exp_neg_pi_div_eight, ← Complex.exp_add]; simp
    · simp only [↓reduceIte, mul_neg, mul_one, sub_neg_eq_add]
      rw [exp_pos_pi_div_eight, ← Complex.exp_add]
      congr 1; ring
  · simp [hyx]

private theorem placed_tdg_eq {q : ℕ} (k : Fin q) :
    ((CliffordTGate.tdg k).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      ((CliffordTGate.sdg k).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) *
        ((CliffordTGate.t k).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  ext y x
  rw [← PlacedGate.eval_ket_apply, CliffordTGate.eval_tdg_ket, WithLp.ofLp_smul, Pi.smul_apply,
    ket_apply, smul_eq_mul, Matrix.mul_apply]
  have hcol : ∀ w : Fin q → Bool,
      ((CliffordTGate.t k).toPlacedGate.matrix : Matrix _ _ ℂ) w x =
        (if x k then Complex.exp (Complex.I * (π / 4)) else 1) * if w = x then 1 else 0 :=
    fun w ↦ by
      rw [← PlacedGate.eval_ket_apply, CliffordTGate.eval_t_ket, WithLp.ofLp_smul, Pi.smul_apply,
        ket_apply, smul_eq_mul]
  simp_rw [hcol]
  rw [Finset.sum_eq_single x (fun w _ hw ↦ by simp [hw]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte, mul_one, ← PlacedGate.eval_ket_apply, CliffordTGate.eval_sdg_ket,
    WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte, mul_one]
    cases y k
    · simp
    · simp only [↓reduceIte]
      have hmi : -Complex.I = Complex.exp (-(Complex.I * (π / 2))) := by
        rw [show -(Complex.I * ((π : ℂ) / 2)) = ((-(π / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      rw [hmi, ← Complex.exp_add]; congr 1; ring
  · simp [hyx]

private theorem placed_sdg_eq_conjTranspose_s {q : ℕ} (m : Fin q) :
    ((CliffordTGate.sdg m).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
      ((CliffordTGate.s m).toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)ᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply, ← PlacedGate.eval_ket_apply, ← PlacedGate.eval_ket_apply,
    CliffordTGate.eval_sdg_ket, CliffordTGate.eval_s_ket, WithLp.ofLp_smul, WithLp.ofLp_smul,
    Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply, smul_eq_mul, smul_eq_mul]
  by_cases hyx : y = x
  · subst hyx; cases y m <;> simp
  · simp [hyx, Ne.symm hyx]

private theorem isCliffordMatrix_of_comm {q : ℕ} (U : unitaryGroup (Fin q → Bool) ℂ)
    (hX : ∀ k : Fin q, ∃ (s : Bool) (a b : Fin q → Bool),
      (U : Matrix _ _ ℂ) * pauliX k =
        ((if s then (-1 : ℂ) else 1) • hermPauli a b) * (U : Matrix _ _ ℂ))
    (hZ : ∀ k : Fin q, ∃ (s : Bool) (a b : Fin q → Bool),
      (U : Matrix _ _ ℂ) * pauliZ k =
        ((if s then (-1 : ℂ) else 1) • hermPauli a b) * (U : Matrix _ _ ℂ)) :
    IsCliffordMatrix (U : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  have hUU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  refine isCliffordMatrix_of_gens U.2 (fun k ↦ ?_) (fun k ↦ ?_)
  · obtain ⟨s, a, b, h⟩ := hX k
    exact ⟨s, a, b, by rw [h, Matrix.mul_assoc, hUU, Matrix.mul_one]⟩
  · obtain ⟨s, a, b, h⟩ := hZ k
    exact ⟨s, a, b, by rw [h, Matrix.mul_assoc, hUU, Matrix.mul_one]⟩

private theorem matrix_mul_eq_of_ket {q : ℕ}
    (U P Q : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (h : ∀ x : Fin q → Bool, (U * P) *ᵥ (ket x).ofLp = (Q * U) *ᵥ (ket x).ofLp) :
    U * P = Q * U := by
  ext y x
  have hx := congrFun (h x) y
  simpa [Matrix.mulVec, dotProduct, ket_apply] using hx

private theorem pauliX_mulVec_ket {q : ℕ} (k : Fin q) (x : Fin q → Bool) :
    pauliX k *ᵥ (ket x).ofLp = (ket (Function.update x k (!x k))).ofLp := by
  rw [← placed_pauliX_eq, ← unitaryEquiv_apply]
  exact congrArg WithLp.ofLp (CliffordTGate.eval_x_ket k x)

private theorem pauliZ_mulVec_ket {q : ℕ} (k : Fin q) (x : Fin q → Bool) :
    pauliZ k *ᵥ (ket x).ofLp = ((if x k then (-1 : ℂ) else 1) • ket x).ofLp := by
  rw [← placed_pauliZ_eq, ← unitaryEquiv_apply]
  exact congrArg WithLp.ofLp (CliffordTGate.eval_z_ket k x)

private theorem gateS_isCliffordMatrix {q : ℕ} (m : Fin q) :
    IsCliffordMatrix ((CliffordTGate.s m).toPlacedGate.matrix :
      Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  refine isCliffordMatrix_of_comm (CliffordTGate.s m).toPlacedGate.matrix (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hkm : k = m
    · subst hkm
      refine ⟨false, boolSingle k, boolSingle k, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_ket]
      change ((CliffordTGate.s k).toPlacedGate.eval (ket (Function.update x k (!x k)))).ofLp =
        hermPauli (boolSingle k) (boolSingle k) *ᵥ
          ((CliffordTGate.s k).toPlacedGate.eval (ket x)).ofLp
      rw [CliffordTGate.eval_s_ket, CliffordTGate.eval_s_ket]
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul]
      ext y
      simp only [Matrix.mulVec, dotProduct, hermPauli_apply, Pi.smul_apply, ket_apply,
        smul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd1 : boolDot (boolSingle k) (boolSingle k) = 1 := by
        simp only [boolDot_eq_sum, boolSingle_apply]; rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [hbk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hdb : boolDot (boolSingle k) y = if y k then 1 else 0 := by
        simp only [boolDot_eq_sum, boolSingle_apply]; rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [hbk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hiff : (x = boolXor y (boolSingle k)) ↔ y = Function.update x k (!x k) := by
        constructor <;> rintro rfl <;> funext j <;> by_cases hj : j = k <;>
          simp [boolXor_apply, boolSingle_apply, hj]
      rw [hd1, pow_one, hdb, if_congr hiff rfl rfl]
      by_cases hy : y = Function.update x k (!x k)
      · subst hy; simp only [↓reduceIte, Function.update_self]; cases x k <;> simp
      · simp [hy]
    · refine ⟨false, boolSingle k, fun _ ↦ false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_ket]
      change ((CliffordTGate.s m).toPlacedGate.eval (ket (Function.update x k (!x k)))).ofLp =
        pauliX k *ᵥ ((CliffordTGate.s m).toPlacedGate.eval (ket x)).ofLp
      rw [CliffordTGate.eval_s_ket, CliffordTGate.eval_s_ket]
      simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, pauliX_mulVec_ket,
        Function.update_of_ne (Ne.symm hkm)]
  · refine ⟨false, fun _ ↦ false, boolSingle k, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliZ_mulVec_ket, WithLp.ofLp_smul,
      Matrix.mulVec_smul]
    change (if x k then (-1 : ℂ) else 1) • ((CliffordTGate.s m).toPlacedGate.eval (ket x)).ofLp =
      pauliZ k *ᵥ ((CliffordTGate.s m).toPlacedGate.eval (ket x)).ofLp
    rw [CliffordTGate.eval_s_ket, WithLp.ofLp_smul, Matrix.mulVec_smul, pauliZ_mulVec_ket,
      WithLp.ofLp_smul, smul_comm]

/-- Every non-`T` elementary `CliffordTGate` has a Clifford unitary matrix. -/
theorem cliffordGate_isCliffordMatrix {q : ℕ} (g : CliffordTGate q) (hg : g.isT = false) :
    IsCliffordMatrix (g.toPlacedGate.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  cases g with
  | t k => simp at hg
  | tdg k => simp at hg
  | x k =>
    rw [placed_pauliX_eq]
    refine ⟨hermPauli_mem_unitaryGroup _ _, fun a b ↦ ?_⟩
    rw [pauliX_eq_hermPauli, hermPauli_conjTranspose, hermPauli_comm, Matrix.smul_mul,
      Matrix.mul_assoc,
      hermPauli_mul_self, Matrix.mul_one]
    cases hc : pauliAnticomm (boolSingle k) (fun _ ↦ false) a b
    · have hev : Even (boolDot (boolSingle k) b + boolDot (fun _ ↦ false) a) := by
        simp only [pauliAnticomm_eq_decide, decide_eq_false_iff_not] at hc; rw [Nat.even_iff]; omega
      exact ⟨false, a, b, by rw [hev.neg_one_pow]; simp⟩
    · have hodd : Odd (boolDot (boolSingle k) b + boolDot (fun _ ↦ false) a) := by
        simp only [pauliAnticomm_eq_decide, decide_eq_true_eq] at hc; rw [Nat.odd_iff]; exact hc
      exact ⟨true, a, b, by rw [hodd.neg_one_pow]; simp⟩
  | z k =>
    rw [placed_pauliZ_eq]
    refine ⟨hermPauli_mem_unitaryGroup _ _, fun a b ↦ ?_⟩
    rw [pauliZ_eq_hermPauli, hermPauli_conjTranspose, hermPauli_comm, Matrix.smul_mul,
      Matrix.mul_assoc,
      hermPauli_mul_self, Matrix.mul_one]
    cases hc : pauliAnticomm (fun _ ↦ false) (boolSingle k) a b
    · have hev : Even (boolDot (fun _ ↦ false) b + boolDot (boolSingle k) a) := by
        simp only [pauliAnticomm_eq_decide, decide_eq_false_iff_not] at hc; rw [Nat.even_iff]; omega
      exact ⟨false, a, b, by rw [hev.neg_one_pow]; simp⟩
    · have hodd : Odd (boolDot (fun _ ↦ false) b + boolDot (boolSingle k) a) := by
        simp only [pauliAnticomm_eq_decide, decide_eq_true_eq] at hc; rw [Nat.odd_iff]; exact hc
      exact ⟨true, a, b, by rw [hodd.neg_one_pow]; simp⟩
  | h m =>
    refine isCliffordMatrix_of_comm (CliffordTGate.h m).toPlacedGate.matrix
      (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hkm : k = m
      · subst hkm
        refine ⟨false, fun _ ↦ false, boolSingle k, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_ket]
        change ((CliffordTGate.h k).toPlacedGate.eval (ket (Function.update x k (!x k)))).ofLp =
          pauliZ k *ᵥ ((CliffordTGate.h k).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_h_ket, CliffordTGate.eval_h_ket]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
          pauliZ_mulVec_ket, Function.update_self, Function.update_idem, Bool.false_eq_true,
          ↓reduceIte, one_smul, neg_one_smul]
        cases x k <;> simp [neg_smul]
      · refine ⟨false, boolSingle k, fun _ ↦ false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_ket]
        change ((CliffordTGate.h m).toPlacedGate.eval (ket (Function.update x k (!x k)))).ofLp =
          pauliX k *ᵥ ((CliffordTGate.h m).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_h_ket, CliffordTGate.eval_h_ket]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
          pauliX_mulVec_ket, Function.update_of_ne (Ne.symm hkm),
          Function.update_comm (Ne.symm hkm), Function.update_of_ne hkm]
    · by_cases hkm : k = m
      · subst hkm
        refine ⟨false, boolSingle k, fun _ ↦ false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliZ_mulVec_ket, WithLp.ofLp_smul,
          Matrix.mulVec_smul]
        change (if x k then (-1 : ℂ) else 1) •
            ((CliffordTGate.h k).toPlacedGate.eval (ket x)).ofLp =
          pauliX k *ᵥ ((CliffordTGate.h k).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_h_ket]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
          pauliX_mulVec_ket, Function.update_idem, Function.update_self, Bool.not_false,
          Bool.not_true]
        cases x k
        · simp [add_comm]
        · simp only [↓reduceIte, neg_one_smul, smul_add, smul_neg, neg_neg]
          rw [add_comm]
      · refine ⟨false, fun _ ↦ false, boolSingle k, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliZ_mulVec_ket, WithLp.ofLp_smul,
          Matrix.mulVec_smul]
        change (if x k then (-1 : ℂ) else 1) •
            ((CliffordTGate.h m).toPlacedGate.eval (ket x)).ofLp =
          pauliZ k *ᵥ ((CliffordTGate.h m).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_h_ket]
        simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Matrix.mulVec_smul, Matrix.mulVec_add,
          pauliZ_mulVec_ket, Function.update_of_ne hkm]
        ext y; cases x k <;> cases x m <;> simp [smul_eq_mul, ket_apply] <;> split_ifs <;> ring
  | s m => exact gateS_isCliffordMatrix m
  | sdg m =>
    rw [placed_sdg_eq_conjTranspose_s]
    exact isCliffordMatrix_conjTranspose (gateS_isCliffordMatrix m)
  | cnot c t hct =>
    refine isCliffordMatrix_of_comm (CliffordTGate.cnot c t hct).toPlacedGate.matrix
      (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hkc : k = c
      · subst hkc
        refine ⟨false, boolXor (boolSingle k) (boolSingle t), fun _ ↦ false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_ket]
        change ((CliffordTGate.cnot k t hct).toPlacedGate.eval
            (ket (Function.update x k (!x k)))).ofLp =
          hermPauli (boolXor (boolSingle k) (boolSingle t)) (fun _ ↦ false) *ᵥ
            ((CliffordTGate.cnot k t hct).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_cnot_ket, CliffordTGate.eval_cnot_ket]
        ext y
        simp only [Matrix.mulVec, dotProduct, hermPauli_apply, ket_apply, mul_ite, mul_zero,
          mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hd0 : boolDot (boolXor (boolSingle k) (boolSingle t)) (fun _ ↦ false) = 0 := by
          simp [boolDot_eq_sum]
        have hd1 : boolDot (q := q) (fun _ ↦ false) y = 0 := by simp [boolDot_eq_sum]
        rw [hd0, hd1, pow_zero, pow_zero, mul_one]
        have hiff : (y = Function.update (Function.update x k (!x k)) t
              ((Function.update x k (!x k)) t ^^ (Function.update x k (!x k)) k)) ↔
            Function.update x t (x t ^^ x k) =
              boolXor y (boolXor (boolSingle k) (boolSingle t)) := by
          constructor
          · rintro rfl; funext j
            by_cases hjk : j = k
            · subst hjk; simp [boolXor_apply, boolSingle_apply, hct]
            · by_cases hjt : j = t
              · subst hjt; simp [boolXor_apply, boolSingle_apply, hct.symm]
              · simp [boolXor_apply, boolSingle_apply, hjk, hjt]
          · intro h; funext j
            have hj := congrFun h j
            by_cases hjk : j = k
            · subst hjk; simp [boolXor_apply, boolSingle_apply, hct] at hj ⊢
              cases h1 : x j <;> cases h2 : y j <;> simp [h1, h2] at hj ⊢
            · by_cases hjt : j = t
              · subst hjt; simp [boolXor_apply, boolSingle_apply, hct.symm] at hj ⊢
                cases h1 : x j <;> cases h2 : x k <;> cases h3 : y j <;> simp [h1, h2, h3] at hj ⊢
              · simpa [boolXor_apply, boolSingle_apply, hjk, hjt] using hj.symm
        rw [if_congr hiff rfl rfl]
      · refine ⟨false, boolSingle k, fun _ ↦ false, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliX_mulVec_ket]
        change ((CliffordTGate.cnot c t hct).toPlacedGate.eval
            (ket (Function.update x k (!x k)))).ofLp =
          pauliX k *ᵥ ((CliffordTGate.cnot c t hct).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_cnot_ket, CliffordTGate.eval_cnot_ket, pauliX_mulVec_ket]
        congr 2; funext j
        by_cases hkt : k = t
        · subst hkt
          by_cases hjk : j = k
          · subst hjk
            simp only [Function.update_self, Function.update_of_ne hct]
            cases x j <;> cases x c <;> rfl
          · simp [hjk]
        · by_cases hjt : j = t
          · subst hjt; simp [Ne.symm hkt, Ne.symm hkc]
          · by_cases hjk : j = k <;> simp [hjt, hjk, hkt]
    · by_cases hkt : k = t
      · subst hkt
        refine ⟨false, fun _ ↦ false, boolXor (boolSingle c) (boolSingle k), ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliZ_mulVec_ket, WithLp.ofLp_smul,
          Matrix.mulVec_smul]
        change (if x k then (-1 : ℂ) else 1) •
            ((CliffordTGate.cnot c k hct).toPlacedGate.eval (ket x)).ofLp =
          hermPauli (fun _ ↦ false) (boolXor (boolSingle c) (boolSingle k)) *ᵥ
            ((CliffordTGate.cnot c k hct).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_cnot_ket]
        ext y
        simp only [Matrix.mulVec, dotProduct, hermPauli_apply, boolXor_false_right,
          Pi.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_zero, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hd0 : boolDot (q := q) (fun _ ↦ false) (boolXor (boolSingle c) (boolSingle k)) = 0 :=
          by simp [boolDot_eq_sum]
        rw [hd0, pow_zero, one_mul]
        by_cases hy : y = Function.update x k (x k ^^ x c)
        · subst hy
          simp only [↓reduceIte]
          rw [neg_one_pow_boolDot_xor_left]
          have hdc : boolDot (boolSingle c) (Function.update x k (x k ^^ x c)) =
              if x c then 1 else 0 := by
            simp only [boolDot_eq_sum, boolSingle_apply]
            rw [Finset.sum_eq_single c]
            · simp [hct]
            · intro b _ hbc; simp [hbc]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hdt : boolDot (boolSingle k) (Function.update x k (x k ^^ x c)) =
              if x k ^^ x c then 1 else 0 := by
            simp only [boolDot_eq_sum, boolSingle_apply]
            rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [hbk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hdc, hdt]; cases x k <;> cases x c <;> simp
        · simp [hy, Ne.symm hy]
      · refine ⟨false, fun _ ↦ false, boolSingle k, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
        refine matrix_mul_eq_of_ket _ _ _ fun x ↦ ?_
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pauliZ_mulVec_ket, WithLp.ofLp_smul,
          Matrix.mulVec_smul]
        change (if x k then (-1 : ℂ) else 1) •
            ((CliffordTGate.cnot c t hct).toPlacedGate.eval (ket x)).ofLp =
          pauliZ k *ᵥ ((CliffordTGate.cnot c t hct).toPlacedGate.eval (ket x)).ofLp
        rw [CliffordTGate.eval_cnot_ket, pauliZ_mulVec_ket, Function.update_of_ne hkt,
          WithLp.ofLp_smul]

/-! ### Clifford cardinality and Gosset et al. canonical form (`eq:unique_circuits`) -/

private theorem clifford_eq_smul_of_conj_eq {q : ℕ}
    {C₁ C₂ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hc1 : IsCliffordMatrix C₁) (hc2 : IsCliffordMatrix C₂)
    (hX : ∀ k : Fin q, C₁ * pauliX k * C₁ᴴ = C₂ * pauliX k * C₂ᴴ)
    (hZ : ∀ k : Fin q, C₁ * pauliZ k * C₁ᴴ = C₂ * pauliZ k * C₂ᴴ) :
    ∃ ph : ℂ, ‖ph‖ = 1 ∧ C₁ = ph • C₂ := by
  have hU2 : C₂ * C₂ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hc2.1
  have hU2' : C₂ᴴ * C₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hc2.1
  have hU1' : C₁ᴴ * C₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hc1.1
  set W := C₂ᴴ * C₁
  have hWX : ∀ k : Fin q, W * pauliX k = pauliX k * W := fun k ↦ by
    calc C₂ᴴ * C₁ * pauliX k
        = C₂ᴴ * (C₁ * pauliX k) * (C₁ᴴ * C₁) := by
            rw [hU1', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C₂ᴴ * (C₁ * pauliX k * C₁ᴴ) * C₁ := by simp only [Matrix.mul_assoc]
      _ = C₂ᴴ * (C₂ * pauliX k * C₂ᴴ) * C₁ := by rw [hX k]
      _ = (C₂ᴴ * C₂) * pauliX k * (C₂ᴴ * C₁) := by simp only [Matrix.mul_assoc]
      _ = pauliX k * (C₂ᴴ * C₁) := by rw [hU2', Matrix.one_mul]
  have hWZ : ∀ k : Fin q, W * pauliZ k = pauliZ k * W := fun k ↦ by
    calc C₂ᴴ * C₁ * pauliZ k
        = C₂ᴴ * (C₁ * pauliZ k) * (C₁ᴴ * C₁) := by
            rw [hU1', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C₂ᴴ * (C₁ * pauliZ k * C₁ᴴ) * C₁ := by simp only [Matrix.mul_assoc]
      _ = C₂ᴴ * (C₂ * pauliZ k * C₂ᴴ) * C₁ := by rw [hZ k]
      _ = (C₂ᴴ * C₂) * pauliZ k * (C₂ᴴ * C₁) := by simp only [Matrix.mul_assoc]
      _ = pauliZ k * (C₂ᴴ * C₁) := by rw [hU2', Matrix.one_mul]
  obtain ⟨ph, hph⟩ := commute_all_pauli_eq_scalar W hWX hWZ
  have hCeq : C₁ = ph • C₂ := by
    calc C₁ = C₂ * W := by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      _ = C₂ * (ph • 1) := by rw [hph]
      _ = ph • C₂ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hph_norm : ‖ph‖ = 1 := by
    have hW1 : Wᴴ * W = 1 := by
      calc (C₂ᴴ * C₁)ᴴ * (C₂ᴴ * C₁)
          = C₁ᴴ * (C₂ * C₂ᴴ) * C₁ := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU2, Matrix.mul_one, hU1']
    rw [hph, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul] at hW1
    have h00 := congrFun (congrFun hW1 (fun _ ↦ false)) (fun _ ↦ false)
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      RCLike.star_def, Complex.conj_mul'] at h00
    have hsq : ‖ph‖ ^ 2 = 1 := by exact_mod_cast h00
    nlinarith [norm_nonneg ph]
  exact ⟨ph, hph_norm, hCeq⟩

/-- Exact counting bound for the `q`-qubit Clifford group up to global phase (`main.tex:357`):
any finite family of pairwise non-collinear Clifford matrices has cardinality at most
`4^(2 * q^2 + q)`. -/
theorem clifford_card_le {q : ℕ} (S : Finset (Matrix (Fin q → Bool) (Fin q → Bool) ℂ))
    (hC : ∀ C ∈ S, IsCliffordMatrix C)
    (hdist : ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁ ≠ C₂ → ∀ ph : ℂ, ‖ph‖ = 1 → C₁ ≠ ph • C₂) :
    S.card ≤ 4 ^ (2 * q ^ 2 + q) := by
  classical
  let Sig := (Fin q → Bool × (Fin q → Bool) × (Fin q → Bool)) ×
    (Fin q → Bool × (Fin q → Bool) × (Fin q → Bool))
  let toSig (C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Sig :=
    if h : IsCliffordMatrix C then
      (fun k ↦
        let hx := h.2 (boolSingle k) (fun _ ↦ false)
        (hx.choose, hx.choose_spec.choose, hx.choose_spec.choose_spec.choose),
       fun k ↦
        let hz := h.2 (fun _ ↦ false) (boolSingle k)
        (hz.choose, hz.choose_spec.choose, hz.choose_spec.choose_spec.choose))
    else
      (fun _ ↦ (false, fun _ ↦ false, fun _ ↦ false),
       fun _ ↦ (false, fun _ ↦ false, fun _ ↦ false))
  have hinj : Set.InjOn toSig S := by
    intro C₁ h1 C₂ h2 heq
    by_contra hne
    have hc1 := hC C₁ h1
    have hc2 := hC C₂ h2
    have hX : ∀ k : Fin q, C₁ * pauliX k * C₁ᴴ = C₂ * pauliX k * C₂ᴴ := fun k ↦ by
      have hk := congrFun (congrArg Prod.fst heq) k
      simp only [toSig, hc1, hc2, ↓reduceDIte] at hk
      have hs1 := (hc1.2 (boolSingle k) (fun _ ↦ false)).choose_spec.choose_spec.choose_spec
      have hs2 := (hc2.2 (boolSingle k) (fun _ ↦ false)).choose_spec.choose_spec.choose_spec
      rw [pauliX_eq_hermPauli, hs1, hs2]
      exact congrArg (fun p ↦ (if p.1 then (-1 : ℂ) else 1) • hermPauli p.2.1 p.2.2) hk
    have hZ : ∀ k : Fin q, C₁ * pauliZ k * C₁ᴴ = C₂ * pauliZ k * C₂ᴴ := fun k ↦ by
      have hk := congrFun (congrArg Prod.snd heq) k
      simp only [toSig, hc1, hc2, ↓reduceDIte] at hk
      have hs1 := (hc1.2 (fun _ ↦ false) (boolSingle k)).choose_spec.choose_spec.choose_spec
      have hs2 := (hc2.2 (fun _ ↦ false) (boolSingle k)).choose_spec.choose_spec.choose_spec
      rw [pauliZ_eq_hermPauli, hs1, hs2]
      exact congrArg (fun p ↦ (if p.1 then (-1 : ℂ) else 1) • hermPauli p.2.1 p.2.2) hk
    obtain ⟨ph, hph_norm, hCeq⟩ := clifford_eq_smul_of_conj_eq hc1 hc2 hX hZ
    exact hdist C₁ h1 C₂ h2 hne ph hph_norm hCeq
  have hcard : S.card ≤ Fintype.card Sig := by
    calc S.card = (S.image toSig).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Sig := Finset.card_le_univ _
  have hSig : Fintype.card Sig = 4 ^ (2 * q ^ 2 + q) := by
    simp only [Sig, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h4 : (2 : ℕ) * (2 ^ q * 2 ^ q) = 2 * 4 ^ q := by rw [← mul_pow]; norm_num
    rw [h4, mul_pow, ← pow_mul]
    have h2q : (2 : ℕ) ^ q * 2 ^ q = 4 ^ q := by rw [← mul_pow]; norm_num
    calc (2 ^ q * 4 ^ (q * q)) * (2 ^ q * 4 ^ (q * q))
        = (2 ^ q * 2 ^ q) * (4 ^ (q * q) * 4 ^ (q * q)) := by ring
      _ = 4 ^ q * 4 ^ (q * q + q * q) := by rw [h2q, ← pow_add]
      _ = 4 ^ (2 * q ^ 2 + q) := by rw [← pow_add]; congr 1; ring
  exact hSig ▸ hcard

/-- **Gosset et al. canonical form (`main.tex:353-357`)**: every `LayeredCircuit q` with
`tCount ≤ Γ` equals `ph • (C * ∏_{j : Fin Γ} e^{-iπ P_j / 8})` for a global unit phase `ph`,
a Clifford matrix `C`, and `Γ` Pauli indices `P_j`. -/
theorem cliffordT_canonical_form {q Γ : ℕ} (cir : LayeredCircuit q) (hT : cir.tCount ≤ Γ) :
    ∃ (ph : ℂ) (C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
      (ps : Fin Γ → (Fin q → Bool) × (Fin q → Bool)),
      ‖ph‖ = 1 ∧ IsCliffordMatrix C ∧
      (cir.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
        ph • (C * (List.ofFn fun j : Fin Γ ↦ pauliRotPi8 (ps j).1 (ps j).2).prod) := by
  have hlist : ∀ (gs : List (CliffordTGate q)),
      ∃ (ph : ℂ) (C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
        (ps : List ((Fin q → Bool) × (Fin q → Bool))),
        ‖ph‖ = 1 ∧ IsCliffordMatrix C ∧ ps.length = (gs.filter CliffordTGate.isT).length ∧
        (Circuit.matrix (gs.map CliffordTGate.toPlacedGate) :
          Matrix (Fin q → Bool) (Fin q → Bool) ℂ) =
          ph • (C * (ps.map fun p ↦ pauliRotPi8 p.1 p.2).prod) := by
    intro gs
    induction gs with
    | nil =>
      exact ⟨1, 1, [], by simp, isCliffordMatrix_one, rfl, by simp⟩
    | cons g rest ih =>
      obtain ⟨ph, C, ps, hph, hC, hlen, hEq⟩ := ih
      simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, hEq]
      have hpull : ∀ (G : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
          (qs : List ((Fin q → Bool) × (Fin q → Bool))),
          IsCliffordMatrix G →
          ∃ (G' : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
            (qs' : List ((Fin q → Bool) × (Fin q → Bool))),
            IsCliffordMatrix G' ∧ qs'.length = qs.length ∧
            (qs.map fun p ↦ pauliRotPi8 p.1 p.2).prod * G =
              G' * (qs'.map fun p ↦ pauliRotPi8 p.1 p.2).prod := by
        intro G qs hG
        induction qs generalizing G with
        | nil => exact ⟨G, [], hG, rfl, by simp⟩
        | cons p qs' ihq =>
          obtain ⟨G₁, qs₁, hG₁, hlen₁, h1⟩ := ihq G hG
          obtain ⟨G₂, a₂, b₂, hG₂, h2⟩ := pauliRotPi8_mul_clifford p.1 p.2 hG₁
          refine ⟨G₂, (a₂, b₂) :: qs₁, hG₂, by simp [hlen₁], ?_⟩
          simp only [List.map_cons, List.prod_cons]
          calc pauliRotPi8 p.1 p.2 * (qs'.map fun p ↦ pauliRotPi8 p.1 p.2).prod * G
              = pauliRotPi8 p.1 p.2 * ((qs'.map fun p ↦ pauliRotPi8 p.1 p.2).prod * G) := by
                  rw [Matrix.mul_assoc]
            _ = pauliRotPi8 p.1 p.2 * (G₁ * (qs₁.map fun p ↦ pauliRotPi8 p.1 p.2).prod) := by
                  rw [h1]
            _ = (pauliRotPi8 p.1 p.2 * G₁) * (qs₁.map fun p ↦ pauliRotPi8 p.1 p.2).prod := by
                  rw [Matrix.mul_assoc]
            _ = G₂ * (pauliRotPi8 a₂ b₂ * (qs₁.map fun p ↦ pauliRotPi8 p.1 p.2).prod) := by
                  rw [h2, Matrix.mul_assoc]
      by_cases hgT : g.isT = false
      · have hG := cliffordGate_isCliffordMatrix g hgT
        obtain ⟨G', ps', hG', hlen', hpull_eq⟩ := hpull _ ps hG
        refine ⟨ph, C * G', ps', hph, isCliffordMatrix_mul hC hG', by
          simp [hgT, hlen', hlen], ?_⟩
        rw [Matrix.smul_mul, Matrix.mul_assoc, hpull_eq, ← Matrix.mul_assoc]
      · have hgT' : g.isT = true := Bool.eq_true_of_not_eq_false hgT
        cases g with
        | t k =>
          rw [placed_t_eq k]
          refine ⟨ph * Complex.exp (Complex.I * (π / 8)), C,
            ps ++ [(fun _ ↦ false, boolSingle k)], ?_, hC, by
              simp [hgT', hlen], ?_⟩
          · rw [norm_mul, hph, one_mul,
              show Complex.I * ((π : ℂ) / 8) = ((π / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.map_append,
              List.prod_append, List.map_singleton, List.prod_singleton, Matrix.mul_assoc,
              mul_comm (Complex.exp (Complex.I * (π / 8))) ph]
        | tdg k =>
          rw [placed_tdg_eq k, placed_t_eq k]
          have hSdg := cliffordGate_isCliffordMatrix (CliffordTGate.sdg k) rfl
          obtain ⟨G', ps', hG', hlen', hpull_eq⟩ := hpull _ ps hSdg
          refine ⟨ph * Complex.exp (Complex.I * (π / 8)), C * G',
            ps' ++ [(fun _ ↦ false, boolSingle k)], ?_, isCliffordMatrix_mul hC hG', by
              simp [hgT', hlen', hlen], ?_⟩
          · rw [norm_mul, hph, one_mul,
              show Complex.I * ((π : ℂ) / 8) = ((π / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, List.map_append,
              List.prod_append, List.map_singleton, List.prod_singleton,
              mul_comm (Complex.exp (Complex.I * (π / 8))) ph]
            congr 1
            calc C * (ps.map fun p ↦ pauliRotPi8 p.1 p.2).prod *
                  (((CliffordTGate.sdg k).toPlacedGate.matrix : Matrix _ _ ℂ) *
                    pauliRotPi8 (fun _ ↦ false) (boolSingle k))
                = C * ((ps.map fun p ↦ pauliRotPi8 p.1 p.2).prod *
                    ((CliffordTGate.sdg k).toPlacedGate.matrix : Matrix _ _ ℂ)) *
                    pauliRotPi8 (fun _ ↦ false) (boolSingle k) := by
                  simp only [Matrix.mul_assoc]
              _ = C * G' * ((ps'.map fun p ↦ pauliRotPi8 p.1 p.2).prod *
                    pauliRotPi8 (fun _ ↦ false) (boolSingle k)) := by
                  rw [hpull_eq]; simp only [Matrix.mul_assoc]
        | _ => simp at hgT'
  obtain ⟨ph, C, ps, hph, hC, hlen, hEq⟩ := hlist cir.layers.flatten
  have ht_eq : cir.tCount = (cir.layers.flatten.filter CliffordTGate.isT).length :=
    LayeredCircuit.tCount_mk cir.layers cir.disjoint
  have hle : ps.length ≤ Γ := by omega
  have hrot0 : pauliRotPi8 (q := q) (fun _ ↦ false) (fun _ ↦ false) =
      Complex.exp (-(Complex.I * (π / 8))) • 1 := by
    rw [pauliRotPi8_eq_sub, hermPauli_zero, ← sub_smul, exp_neg_pi_div_eight]
  let pad : List ((Fin q → Bool) × (Fin q → Bool)) :=
    ps ++ List.replicate (Γ - ps.length) (fun _ ↦ false, fun _ ↦ false)
  have hpad_len : pad.length = Γ := by simp [pad]; omega
  let psFn : Fin Γ → (Fin q → Bool) × (Fin q → Bool) := fun j ↦ pad[j.1]'(by omega)
  have hofFn : List.ofFn (fun j : Fin Γ ↦ pauliRotPi8 (psFn j).1 (psFn j).2) =
      pad.map fun p ↦ pauliRotPi8 p.1 p.2 := by
    refine List.ext_getElem (by simp [hpad_len]) fun i h1 h2 ↦ ?_
    simp [psFn]
  have hrep_prod : ∀ k : ℕ,
      ((List.replicate k (fun _ : Fin q ↦ false, fun _ : Fin q ↦ false)).map
        fun p ↦ pauliRotPi8 p.1 p.2).prod =
        (Complex.exp (-(Complex.I * (π / 8))) ^ k) • (1 : Matrix _ _ ℂ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.map_cons, List.prod_cons, ih, hrot0, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
  refine ⟨ph * Complex.exp (Complex.I * (π / 8)) ^ (Γ - ps.length), C, psFn, ?_, hC, ?_⟩
  · rw [norm_mul, hph, one_mul, norm_pow,
      show Complex.I * ((π : ℂ) / 8) = ((π / 8 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  · rw [LayeredCircuit.matrix_eq cir, hEq, hofFn]
    simp only [pad, List.map_append, List.prod_append, hrep_prod, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]
    congr 1
    rw [mul_assoc, ← mul_pow, ← Complex.exp_add]
    simp

/-- **Equation (`eq:unique_circuits`, `main.tex:360`)**: any finite set `S` of `q`-qubit
Clifford+T circuits with `tCount ≤ Γ` whose unitaries are pairwise distinct up to global phase has
cardinality at most `4^(q * Γ + 2 * q^2 + q)`. -/
theorem unique_cliffordT_circuits_card_le {q Γ : ℕ} (S : Finset (LayeredCircuit q))
    (hT : ∀ c ∈ S, c.tCount ≤ Γ)
    (hdist : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → ∀ ph : ℂ, ‖ph‖ = 1 →
      (c₁.matrix : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) ≠ ph • (c₂.matrix : Matrix _ _ ℂ)) :
    S.card ≤ 4 ^ (q * Γ + 2 * q ^ 2 + q) := by
  classical
  let Sig := (Fin q → Bool × (Fin q → Bool) × (Fin q → Bool)) ×
    (Fin q → Bool × (Fin q → Bool) × (Fin q → Bool))
  let Code := Sig × (Fin Γ → (Fin q → Bool) × (Fin q → Bool))
  let cliffSig (C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Sig :=
    if h : IsCliffordMatrix C then
      (fun k ↦
        let hx := h.2 (boolSingle k) (fun _ ↦ false)
        (hx.choose, hx.choose_spec.choose, hx.choose_spec.choose_spec.choose),
       fun k ↦
        let hz := h.2 (fun _ ↦ false) (boolSingle k)
        (hz.choose, hz.choose_spec.choose, hz.choose_spec.choose_spec.choose))
    else
      (fun _ ↦ (false, fun _ ↦ false, fun _ ↦ false),
       fun _ ↦ (false, fun _ ↦ false, fun _ ↦ false))
  let toCode (c : LayeredCircuit q) : Code :=
    if h : c.tCount ≤ Γ then
      let hc := cliffordT_canonical_form c h
      (cliffSig hc.choose_spec.choose, hc.choose_spec.choose_spec.choose)
    else
      ((fun _ ↦ (false, fun _ ↦ false, fun _ ↦ false),
        fun _ ↦ (false, fun _ ↦ false, fun _ ↦ false)),
       fun _ ↦ (fun _ ↦ false, fun _ ↦ false))
  have hinj : Set.InjOn toCode S := by
    intro c₁ h1 c₂ h2 heq
    by_contra hne
    have ht1 := hT c₁ h1
    have ht2 := hT c₂ h2
    simp only [toCode, ht1, ht2, ↓reduceDIte] at heq
    set hc1 := cliffordT_canonical_form c₁ ht1
    set hc2 := cliffordT_canonical_form c₂ ht2
    let ph₁ := hc1.choose
    let C₁ := hc1.choose_spec.choose
    let ps₁ := hc1.choose_spec.choose_spec.choose
    have hspec1 : ‖ph₁‖ = 1 ∧ IsCliffordMatrix C₁ ∧
        (c₁.matrix : Matrix _ _ ℂ) =
          ph₁ • (C₁ * (List.ofFn fun j : Fin Γ ↦ pauliRotPi8 (ps₁ j).1 (ps₁ j).2).prod) :=
      hc1.choose_spec.choose_spec.choose_spec
    let ph₂ := hc2.choose
    let C₂ := hc2.choose_spec.choose
    let ps₂ := hc2.choose_spec.choose_spec.choose
    have hspec2 : ‖ph₂‖ = 1 ∧ IsCliffordMatrix C₂ ∧
        (c₂.matrix : Matrix _ _ ℂ) =
          ph₂ • (C₂ * (List.ofFn fun j : Fin Γ ↦ pauliRotPi8 (ps₂ j).1 (ps₂ j).2).prod) :=
      hc2.choose_spec.choose_spec.choose_spec
    obtain ⟨hph1, hC1, hEq1⟩ := hspec1
    obtain ⟨hph2, hC2, hEq2⟩ := hspec2
    have hps : ps₁ = ps₂ := congrArg Prod.snd heq
    have hsig : cliffSig C₁ = cliffSig C₂ := congrArg Prod.fst heq
    have hX : ∀ k : Fin q, C₁ * pauliX k * C₁ᴴ = C₂ * pauliX k * C₂ᴴ := fun k ↦ by
      have hk := congrFun (congrArg Prod.fst hsig) k
      simp only [cliffSig, hC1, hC2, ↓reduceDIte] at hk
      have hs1 := (hC1.2 (boolSingle k) (fun _ ↦ false)).choose_spec.choose_spec.choose_spec
      have hs2 := (hC2.2 (boolSingle k) (fun _ ↦ false)).choose_spec.choose_spec.choose_spec
      rw [pauliX_eq_hermPauli, hs1, hs2]
      exact congrArg (fun p ↦ (if p.1 then (-1 : ℂ) else 1) • hermPauli p.2.1 p.2.2) hk
    have hZ : ∀ k : Fin q, C₁ * pauliZ k * C₁ᴴ = C₂ * pauliZ k * C₂ᴴ := fun k ↦ by
      have hk := congrFun (congrArg Prod.snd hsig) k
      simp only [cliffSig, hC1, hC2, ↓reduceDIte] at hk
      have hs1 := (hC1.2 (fun _ ↦ false) (boolSingle k)).choose_spec.choose_spec.choose_spec
      have hs2 := (hC2.2 (fun _ ↦ false) (boolSingle k)).choose_spec.choose_spec.choose_spec
      rw [pauliZ_eq_hermPauli, hs1, hs2]
      exact congrArg (fun p ↦ (if p.1 then (-1 : ℂ) else 1) • hermPauli p.2.1 p.2.2) hk
    obtain ⟨α, hα_norm, hCeq⟩ := clifford_eq_smul_of_conj_eq hC1 hC2 hX hZ
    have hph2_ne : ph₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hph2; norm_num at hph2
    refine hdist c₁ h1 c₂ h2 hne (ph₁ * α * ph₂⁻¹) ?_ ?_
    · rw [norm_mul, norm_mul, norm_inv, hph1, hα_norm, hph2]; norm_num
    · rw [hEq1, hEq2, hCeq, hps, Matrix.smul_mul, smul_smul, smul_smul]
      congr 1; field_simp [hph2_ne]
  have hcard : S.card ≤ Fintype.card Code := by
    calc S.card = (S.image toCode).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card Code := Finset.card_le_univ _
  have hCode : Fintype.card Code = 4 ^ (q * Γ + 2 * q ^ 2 + q) := by
    simp only [Code, Sig, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h4 : (2 : ℕ) * (2 ^ q * 2 ^ q) = 2 * 4 ^ q := by rw [← mul_pow]; norm_num
    have h4' : (2 ^ q * 2 ^ q : ℕ) = 4 ^ q := by rw [← mul_pow]; norm_num
    rw [h4, h4', mul_pow, ← pow_mul, ← pow_mul]
    have h2q : (2 : ℕ) ^ q * 4 ^ (q * q) * (2 ^ q * 4 ^ (q * q)) = 4 ^ (2 * q ^ 2 + q) := by
      have h1 : (2 : ℕ) ^ q * 2 ^ q = 4 ^ q := by rw [← mul_pow]; norm_num
      calc (2 ^ q * 4 ^ (q * q)) * (2 ^ q * 4 ^ (q * q))
          = (2 ^ q * 2 ^ q) * (4 ^ (q * q) * 4 ^ (q * q)) := by ring
        _ = 4 ^ q * 4 ^ (q * q + q * q) := by rw [h1, ← pow_add]
        _ = 4 ^ (2 * q ^ 2 + q) := by rw [← pow_add]; congr 1; ring
    rw [h2q, ← pow_add]; congr 1; ring
  exact hCode ▸ hcard

/-! ### BCHK2018 arbitrary-ancilla measurement state-counting bound (`main.tex:375-396`) -/

/-- Single-qubit `T` magic state `(|0⟩ + e^{iπ/4} |1⟩) / √2` tensored across `Γ` qubits
(`main.tex:378`). -/
noncomputable def bchkMagicState (Γ : ℕ) : Qubits Γ :=
  WithLp.toLp 2 fun x : Fin Γ → Bool ↦
    (((Real.sqrt ((2 ^ Γ : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ∏ j : Fin Γ, if x j then Complex.exp (Complex.I * (π / 4)) else 1

/-- Reindexing equivalence splitting `Fin Γ → Bool` into the first `Γ - n` ancilla bits and the
last `n` system bits (`n ≤ Γ`). -/
def bchkSplitEquiv {Γ n : ℕ} (hn : n ≤ Γ) :
    (Fin (Γ - n) → Bool) × (Fin n → Bool) ≃ (Fin Γ → Bool) where
  toFun p j :=
    if h : j.1 < Γ - n then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - (Γ - n), by omega⟩
  invFun x :=
    (fun i ↦ x ⟨i.1, by omega⟩, fun k ↦ x ⟨Γ - n + k.1, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)
    · simp [i.2]
    · simp only [show ¬(Γ - n + k.1 < Γ - n) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
  right_inv x := by
    funext j; by_cases h : j.1 < Γ - n
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)

/-- Specification of a 3-step BCHK2018 arbitrary-ancilla post-selected Pauli state preparation of
an `n`-qubit state using `Γ ≥ n` `T`-states (`main.tex:377-395`):
1. Start from `ρ₀ = |T⟩⟨T|^{⊗ Γ}`.
2. Apply `Γ - n` commuting post-selected Pauli projections `(I + P_j) / 2` (with `P_1 ≠ ±I` when
   `n < Γ`) and normalize by the post-selection probability `Tr(Π ρ₀ Π)` (producing `ρ'`).
3. Apply a `Γ`-qubit Clifford unitary `C` and trace out the first `Γ - n` qubits. -/
structure BCHKStateSpec (Γ n : ℕ) (hn : n ≤ Γ) where
  /-- The `Γ - n` commuting signed Pauli observables measured in step 2. -/
  obs : Fin (Γ - n) → Bool × (Fin Γ → Bool) × (Fin Γ → Bool)
  /-- When `Γ - n > 0`, the first Pauli observable is non-identity (`main.tex:383-385`). -/
  first_nontrivial : ∀ h0 : 0 < Γ - n,
    (obs ⟨0, h0⟩).2.1 ≠ (fun _ ↦ false) ∨ (obs ⟨0, h0⟩).2.2 ≠ (fun _ ↦ false)
  /-- All `Γ - n` measured Pauli observables pairwise commute. -/
  obs_comm : ∀ i j : Fin (Γ - n),
    pauliAnticomm (obs i).2.1 (obs i).2.2 (obs j).2.1 (obs j).2.2 = false
  /-- The `Γ`-qubit Clifford unitary applied in step 3. -/
  cliff : Matrix (Fin Γ → Bool) (Fin Γ → Bool) ℂ
  /-- Proof that `cliff` is a Clifford matrix. -/
  cliff_isClifford : IsCliffordMatrix cliff

/-- The unnormalized post-measurement projector product `∏_j (I + P_j) / 2` of step 2. -/
noncomputable def bchkProjector {Γ n : ℕ} {hn : n ≤ Γ} (spec : BCHKStateSpec Γ n hn) :
    Matrix (Fin Γ → Bool) (Fin Γ → Bool) ℂ :=
  (List.ofFn fun j : Fin (Γ - n) ↦
    ((2 : ℂ)⁻¹) • (1 + signedPauli (spec.obs j).1 (spec.obs j).2.1 (spec.obs j).2.2)).prod

/-- The `Γ`-qubit post-measurement state `ρ'` after step 2 (normalized by its trace when nonzero,
or `0` if post-selection has probability `0`). -/
noncomputable def bchkMidState {Γ n : ℕ} {hn : n ≤ Γ} (spec : BCHKStateSpec Γ n hn) :
    Matrix (Fin Γ → Bool) (Fin Γ → Bool) ℂ :=
  let P := bchkProjector spec
  let ρ_unnorm := P * Cslib.Quantum.pureState (bchkMagicState Γ) * Pᴴ
  (ρ_unnorm.trace)⁻¹ • ρ_unnorm

/-- The prepared `n`-qubit reduced density matrix after steps 1–3 (`main.tex:381-395`). -/
noncomputable def bchkPrepState {Γ n : ℕ} {hn : n ≤ Γ} (spec : BCHKStateSpec Γ n hn) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let ρ_full := spec.cliff * bchkMidState spec * spec.cliffᴴ
  Cslib.Quantum.partialTraceLeft (ρ_full.submatrix (bchkSplitEquiv hn) (bchkSplitEquiv hn))

private theorem pauli_embed_last {Γ n : ℕ} (hn : n ≤ Γ) (a b : Fin n → Bool) :
    let aExt : Fin Γ → Bool := fun j ↦
      if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩ else false
    let bExt : Fin Γ → Bool := fun j ↦
      if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩ else false
    ∀ (ρ : Matrix (Fin Γ → Bool) (Fin Γ → Bool) ℂ),
      (Cslib.Quantum.partialTraceLeft (ρ.submatrix (bchkSplitEquiv hn) (bchkSplitEquiv hn)) *
        hermPauli a b).trace = (ρ * hermPauli aExt bExt).trace := by
  intro aExt bExt ρ
  have ha_ge : ∀ j : Fin Γ, aExt j = true → Γ - n ≤ j.1 := fun j hj ↦ by
    by_contra hlt; dsimp only [aExt] at hj; rw [dite_eq_right hlt] at hj
    exact Bool.false_ne_true hj
  have hb_ge : ∀ j : Fin Γ, bExt j = true → Γ - n ≤ j.1 := fun j hj ↦ by
    by_contra hlt; dsimp only [bExt] at hj; rw [dite_eq_right hlt] at hj
    exact Bool.false_ne_true hj
  have hdot_ab : boolDot aExt bExt = boolDot a b := by
    simp only [boolDot_eq_sum]
    refine Finset.sum_bij_ne_zero (fun j _ hj ↦ ⟨j.1 - (Γ - n), by
        have h1 : Γ - n ≤ j.1 := ha_ge j (by
          by_contra h; simp [Bool.eq_false_iff.mpr h] at hj)
        have := j.2; omega⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ h1 j₂ _ h2 heq ↦ by
        have h1' : Γ - n ≤ j₁.1 := ha_ge j₁ (by by_contra h; simp [Bool.eq_false_iff.mpr h] at h1)
        have h2' : Γ - n ≤ j₂.1 := ha_ge j₂ (by by_contra h; simp [Bool.eq_false_iff.mpr h] at h2)
        have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
      (fun k _ hk ↦ ⟨⟨Γ - n + k.1, by omega⟩, Finset.mem_univ _, by
        have hge : Γ - n ≤ Γ - n + k.1 := by omega
        have ha' : aExt ⟨Γ - n + k.1, by omega⟩ = a k := by
          simp only [aExt, eq_true hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hb' : bExt ⟨Γ - n + k.1, by omega⟩ = b k := by
          simp only [bExt, eq_true hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        simpa [ha', hb'] using hk,
        Fin.ext (by dsimp only; omega)⟩)
      (fun j _ hj ↦ by
        have h1 : Γ - n ≤ j.1 := ha_ge j (by by_contra h; simp [Bool.eq_false_iff.mpr h] at hj)
        simp only [aExt, bExt, eq_true h1, ↓reduceDIte])
  have hdot_b : ∀ (y : Fin (Γ - n) → Bool) (u : Fin n → Bool),
      boolDot bExt (bchkSplitEquiv hn (y, u)) = boolDot b u := fun y u ↦ by
    simp only [boolDot_eq_sum]
    refine Finset.sum_bij_ne_zero (fun j _ hj ↦ ⟨j.1 - (Γ - n), by
        have h1 : Γ - n ≤ j.1 := hb_ge j (by by_contra h; simp [Bool.eq_false_iff.mpr h] at hj)
        have := j.2; omega⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ h1 j₂ _ h2 heq ↦ by
        have h1' : Γ - n ≤ j₁.1 := hb_ge j₁ (by by_contra h; simp [Bool.eq_false_iff.mpr h] at h1)
        have h2' : Γ - n ≤ j₂.1 := hb_ge j₂ (by by_contra h; simp [Bool.eq_false_iff.mpr h] at h2)
        have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega))
      (fun k _ hk ↦ ⟨⟨Γ - n + k.1, by omega⟩, Finset.mem_univ _, by
        have hge : Γ - n ≤ Γ - n + k.1 := by omega
        have hnl : ¬(Γ - n + k.1 < Γ - n) := by omega
        have hb' : bExt ⟨Γ - n + k.1, by omega⟩ = b k := by
          simp only [bExt, eq_true hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        have hs' : bchkSplitEquiv hn (y, u) ⟨Γ - n + k.1, by omega⟩ = u k := by
          simp only [bchkSplitEquiv, Equiv.coe_fn_mk, eq_false hnl, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp only; omega)
        simpa [hb', hs'] using hk,
        Fin.ext (by dsimp only; omega)⟩)
      (fun j _ hj ↦ by
        have h1 : Γ - n ≤ j.1 := hb_ge j (by by_contra h; simp [Bool.eq_false_iff.mpr h] at hj)
        have hnl : ¬(j.1 < Γ - n) := by omega
        simp only [bExt, bchkSplitEquiv, Equiv.coe_fn_mk, eq_true h1, eq_false hnl, ↓reduceDIte])
  have hxor_split : ∀ (y : Fin (Γ - n) → Bool) (u : Fin n → Bool),
      boolXor (bchkSplitEquiv hn (y, u)) aExt = bchkSplitEquiv hn (y, boolXor u a) := fun y u ↦ by
    funext j; by_cases h : j.1 < Γ - n
    · have hnge : ¬(Γ - n ≤ j.1) := by omega
      simp only [boolXor_apply, bchkSplitEquiv, Equiv.coe_fn_mk, aExt, eq_true h, eq_false hnge,
        ↓reduceDIte, Bool.xor_false]
    · have hge : Γ - n ≤ j.1 := by omega
      simp only [boolXor_apply, bchkSplitEquiv, Equiv.coe_fn_mk, aExt, eq_false h, eq_true hge,
        ↓reduceDIte]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Cslib.Quantum.partialTraceLeft_apply,
    Matrix.submatrix_apply, Finset.sum_mul]
  calc ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
        ∑ y : Fin (Γ - n) → Bool,
          ρ (bchkSplitEquiv hn (y, u)) (bchkSplitEquiv hn (y, v)) * hermPauli a b v u
      = ∑ u : Fin n → Bool, ∑ y : Fin (Γ - n) → Bool, ∑ v : Fin n → Bool,
          ρ (bchkSplitEquiv hn (y, u)) (bchkSplitEquiv hn (y, v)) * hermPauli a b v u :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ y : Fin (Γ - n) → Bool, ∑ u : Fin n → Bool, ∑ v : Fin n → Bool,
          ρ (bchkSplitEquiv hn (y, u)) (bchkSplitEquiv hn (y, v)) * hermPauli a b v u :=
        Finset.sum_comm
    _ = ∑ y : Fin (Γ - n) → Bool, ∑ u : Fin n → Bool, ∑ x₂ : Fin Γ → Bool,
          ρ (bchkSplitEquiv hn (y, u)) x₂ * hermPauli aExt bExt x₂ (bchkSplitEquiv hn (y, u)) := by
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Fintype.sum_equiv (bchkSplitEquiv hn) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
        rw [Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          congr 1
          rw [hermPauli_apply, hermPauli_apply, hdot_ab, hdot_b, hxor_split]
          have hiff : (bchkSplitEquiv hn (y, u) = bchkSplitEquiv hn (y, boolXor v a)) ↔
              u = boolXor v a := by
            constructor
            · intro h; exact congrArg Prod.snd ((bchkSplitEquiv hn).injective h)
            · intro h; rw [h]
          rw [if_congr hiff rfl rfl]
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [hermPauli_apply, hxor_split]
          have hne : bchkSplitEquiv hn (y, u) ≠ bchkSplitEquiv hn (y', boolXor v a) := fun h ↦
            hy' (congrArg Prod.fst ((bchkSplitEquiv hn).injective h)).symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    _ = ∑ x₁ : Fin Γ → Bool, ∑ x₂ : Fin Γ → Bool, ρ x₁ x₂ * hermPauli aExt bExt x₂ x₁ := by
        rw [← Fintype.sum_equiv (bchkSplitEquiv hn) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]

/-- **BCHK2018 arbitrary-ancilla measurement state-counting bound (`main.tex:375-396`)**:
for any `n ≤ Γ`, any finite set `S` of `BCHKStateSpec Γ n hn` specifications producing pairwise
distinct `n`-qubit reduced density matrices `bchkPrepState` has cardinality at most
`4 * 4^(Γ * (Γ + n))`. -/
theorem bchk2018_states_card_le {Γ n : ℕ} (hn : n ≤ Γ) (S : Finset (BCHKStateSpec Γ n hn))
    (hdist : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → bchkPrepState s₁ ≠ bchkPrepState s₂) :
    S.card ≤ 4 * 4 ^ (Γ * (Γ + n)) := by
  classical
  let SP := Bool × (Fin Γ → Bool) × (Fin Γ → Bool)
  let Step2 := { f : Fin (Γ - n) → SP //
    (∀ h0 : 0 < Γ - n, (f ⟨0, h0⟩).2.1 ≠ (fun _ ↦ false) ∨ (f ⟨0, h0⟩).2.2 ≠ (fun _ ↦ false)) ∧
    (∀ i j : Fin (Γ - n), pauliAnticomm (f i).2.1 (f i).2.2 (f j).2.1 (f j).2.2 = false) }
  let Step3 := { g : (Fin n → SP) × (Fin n → SP) //
    ∀ h0 : 0 < n,
      ((g.1 ⟨0, h0⟩).2.1 ≠ (fun _ ↦ false) ∨ (g.1 ⟨0, h0⟩).2.2 ≠ (fun _ ↦ false)) ∧
      pauliAnticomm (g.1 ⟨0, h0⟩).2.1 (g.1 ⟨0, h0⟩).2.2 (g.2 ⟨0, h0⟩).2.1 (g.2 ⟨0, h0⟩).2.2 = true ∧
      (∀ k : Fin n, k.1 ≠ 0 →
        pauliAnticomm (g.1 ⟨0, h0⟩).2.1 (g.1 ⟨0, h0⟩).2.2 (g.1 k).2.1 (g.1 k).2.2 = false ∧
        pauliAnticomm (g.1 ⟨0, h0⟩).2.1 (g.1 ⟨0, h0⟩).2.2 (g.2 k).2.1 (g.2 k).2.2 = false) }
  have hconj_comm : ∀ {C : Matrix (Fin Γ → Bool) (Fin Γ → Bool) ℂ} (hC : IsCliffordMatrix C)
      {a₁ b₁ a₂ b₂ : Fin Γ → Bool} {s₁' s₂' : Bool} {a₁' b₁' a₂' b₂' : Fin Γ → Bool},
      Cᴴ * hermPauli a₁ b₁ * C = signedPauli s₁' a₁' b₁' →
      Cᴴ * hermPauli a₂ b₂ * C = signedPauli s₂' a₂' b₂' →
      pauliAnticomm a₁' b₁' a₂' b₂' = pauliAnticomm a₁ b₁ a₂ b₂ := by
    intro C hC a₁ b₁ a₂ b₂ s₁' s₂' a₁' b₁' a₂' b₂' h1 h2
    have hCU : C * Cᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC.1
    have hprod : signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' =
        Cᴴ * (hermPauli a₁ b₁ * hermPauli a₂ b₂) * C := by
      calc signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂'
          = Cᴴ * hermPauli a₁ b₁ * (C * Cᴴ) * hermPauli a₂ b₂ * C := by
              rw [← h1, ← h2]; simp only [Matrix.mul_assoc]
        _ = Cᴴ * (hermPauli a₁ b₁ * hermPauli a₂ b₂) * C := by
              rw [hCU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hprod' : signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁' =
        Cᴴ * (hermPauli a₂ b₂ * hermPauli a₁ b₁) * C := by
      calc signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁'
          = Cᴴ * hermPauli a₂ b₂ * (C * Cᴴ) * hermPauli a₁ b₁ * C := by
              rw [← h1, ← h2]; simp only [Matrix.mul_assoc]
        _ = Cᴴ * (hermPauli a₂ b₂ * hermPauli a₁ b₁) * C := by
              rw [hCU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hne0 : signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁' ≠ 0 := by
      intro hz
      have hsq : signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' *
          (signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁') = 1 := by
        have hss : ∀ (s : Bool) (a b : Fin Γ → Bool),
            signedPauli s a b * signedPauli s a b = 1 := fun s a b ↦ by
          simp only [signedPauli_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            hermPauli_mul_self]
          cases s <;> simp
        calc signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' *
              (signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁')
            = signedPauli s₁' a₁' b₁' * (signedPauli s₂' a₂' b₂' * signedPauli s₂' a₂' b₂') *
              signedPauli s₁' a₁' b₁' := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hss, Matrix.mul_one, hss]
      rw [hz, Matrix.mul_zero] at hsq
      have h0 := congrFun (congrFun hsq (fun _ ↦ false)) (fun _ ↦ false)
      simp at h0
    cases hc1 : pauliAnticomm a₁ b₁ a₂ b₂ <;> cases hc2 : pauliAnticomm a₁' b₁' a₂' b₂'
    · rfl
    · exfalso
      have hA : signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' =
          signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁' := by
        rw [hprod, hermPauli_comm_of_false hc1, ← hprod']
      have hB : signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' =
          -(signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁') := by
        simp only [signedPauli_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hermPauli_anticomm_of_true hc2, smul_neg, mul_comm (if s₁' then (-1 : ℂ) else 1)]
      have h2m : (2 : ℂ) • (signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁') = 0 := by
        rw [two_smul]; rw [hA] at hB
        ext u v; have := congrFun (congrFun hB u) v
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at this ⊢
        linear_combination this
      exact hne0 ((smul_eq_zero.mp h2m).resolve_left (by norm_num))
    · exfalso
      have hA : signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' =
          -(signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁') := by
        rw [hprod, hermPauli_anticomm_of_true hc1, Matrix.mul_neg, Matrix.neg_mul, ← hprod']
      have hB : signedPauli s₁' a₁' b₁' * signedPauli s₂' a₂' b₂' =
          signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁' := by
        simp only [signedPauli_eq_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          hermPauli_comm_of_false hc2, mul_comm (if s₁' then (-1 : ℂ) else 1)]
      have h2m : (2 : ℂ) • (signedPauli s₂' a₂' b₂' * signedPauli s₁' a₁' b₁') = 0 := by
        rw [two_smul]; rw [hB] at hA
        ext u v; have := congrFun (congrFun hA u) v
        simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at this ⊢
        linear_combination this
      exact hne0 ((smul_eq_zero.mp h2m).resolve_left (by norm_num))
    · rfl
  let zImg (spec : BCHKStateSpec Γ n hn) : Fin n → SP := fun k ↦
    let h := (isCliffordMatrix_conjTranspose spec.cliff_isClifford).2
      (fun _ ↦ false) (boolSingle ⟨Γ - n + k.1, by omega⟩)
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  let xImg (spec : BCHKStateSpec Γ n hn) : Fin n → SP := fun k ↦
    let h := (isCliffordMatrix_conjTranspose spec.cliff_isClifford).2
      (boolSingle ⟨Γ - n + k.1, by omega⟩) (fun _ ↦ false)
    (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  have hzSpec : ∀ (spec : BCHKStateSpec Γ n hn) (k : Fin n),
      spec.cliffᴴ * pauliZ ⟨Γ - n + k.1, by omega⟩ * spec.cliff =
        signedPauli (zImg spec k).1 (zImg spec k).2.1 (zImg spec k).2.2 := fun spec k ↦ by
    simpa only [zImg, pauliZ_eq_hermPauli, signedPauli_eq_smul,
      Matrix.conjTranspose_conjTranspose] using
      ((isCliffordMatrix_conjTranspose spec.cliff_isClifford).2 (fun _ ↦ false)
        (boolSingle ⟨Γ - n + k.1, by omega⟩)).choose_spec.choose_spec.choose_spec
  have hxSpec : ∀ (spec : BCHKStateSpec Γ n hn) (k : Fin n),
      spec.cliffᴴ * pauliX ⟨Γ - n + k.1, by omega⟩ * spec.cliff =
        signedPauli (xImg spec k).1 (xImg spec k).2.1 (xImg spec k).2.2 := fun spec k ↦ by
    simpa only [xImg, pauliX_eq_hermPauli, signedPauli_eq_smul,
      Matrix.conjTranspose_conjTranspose] using
      ((isCliffordMatrix_conjTranspose spec.cliff_isClifford).2
        (boolSingle ⟨Γ - n + k.1, by omega⟩) (fun _ ↦ false)).choose_spec.choose_spec.choose_spec
  let toPair (spec : BCHKStateSpec Γ n hn) : Step2 × Step3 :=
    (⟨spec.obs, spec.first_nontrivial, spec.obs_comm⟩,
     ⟨(zImg spec, xImg spec), fun h0 ↦ by
      have hanti0 : pauliAnticomm (zImg spec ⟨0, h0⟩).2.1 (zImg spec ⟨0, h0⟩).2.2
          (xImg spec ⟨0, h0⟩).2.1 (xImg spec ⟨0, h0⟩).2.2 = true := by
        rw [hconj_comm spec.cliff_isClifford (hzSpec spec ⟨0, h0⟩) (hxSpec spec ⟨0, h0⟩)]
        simp only [pauliAnticomm_eq_decide, boolDot_eq_sum, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single ⟨Γ - n + 0, by omega⟩]
        · simp [boolSingle_apply]
        · intro j _ hj
          simp only [boolSingle_apply, eq_false hj, decide_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      refine ⟨?_, hanti0, fun k hk ↦ ⟨?_, ?_⟩⟩
      · by_contra hall; push Not at hall
        rw [hall.1, hall.2] at hanti0
        simp [pauliAnticomm_eq_decide, boolDot_eq_sum] at hanti0
      · rw [hconj_comm spec.cliff_isClifford (hzSpec spec ⟨0, h0⟩) (hzSpec spec k)]
        simp [pauliAnticomm_eq_decide, boolDot_eq_sum]
      · rw [hconj_comm spec.cliff_isClifford (hzSpec spec ⟨0, h0⟩) (hxSpec spec k)]
        simp only [pauliAnticomm_eq_decide, boolDot_eq_sum, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Finset.sum_const_zero, zero_add]
        have hzero : ∑ j : Fin Γ,
            (if boolSingle ⟨Γ - n + 0, by omega⟩ j && boolSingle ⟨Γ - n + k.1, by omega⟩ j
             then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            by_cases h1 : j = ⟨Γ - n + 0, by omega⟩
            · have hne : (⟨Γ - n + 0, by omega⟩ : Fin Γ) ≠ ⟨Γ - n + k.1, by omega⟩ := fun heq ↦
                hk (by have := congrArg Fin.val heq; dsimp only at this; omega)
              rw [h1]
              simp only [boolSingle_apply, eq_false hne, decide_false, Bool.and_false,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [boolSingle_apply, eq_false h1, decide_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
        rw [hzero]; rfl⟩)
  have hinj : Set.InjOn toPair S := by
    intro s₁ h1 s₂ h2 heq
    by_contra hne
    apply hdist s₁ h1 s₂ h2 hne
    have hobs : s₁.obs = s₂.obs := congrArg (fun p ↦ p.1.1) heq
    have hmid : bchkMidState s₁ = bchkMidState s₂ := by
      have hproj : bchkProjector s₁ = bchkProjector s₂ := by simp only [bchkProjector, hobs]
      simp only [bchkMidState, hproj]
    have hZeq : ∀ k : Fin n,
        s₁.cliffᴴ * pauliZ ⟨Γ - n + k.1, by omega⟩ * s₁.cliff =
        s₂.cliffᴴ * pauliZ ⟨Γ - n + k.1, by omega⟩ * s₂.cliff := fun k ↦ by
      have hk : zImg s₁ k = zImg s₂ k := congrFun (congrArg (fun p ↦ p.2.1.1) heq) k
      rw [hzSpec s₁ k, hzSpec s₂ k, hk]
    have hXeq : ∀ k : Fin n,
        s₁.cliffᴴ * pauliX ⟨Γ - n + k.1, by omega⟩ * s₁.cliff =
        s₂.cliffᴴ * pauliX ⟨Γ - n + k.1, by omega⟩ * s₂.cliff := fun k ↦ by
      have hk : xImg s₁ k = xImg s₂ k := congrFun (congrArg (fun p ↦ p.2.1.2) heq) k
      rw [hxSpec s₁ k, hxSpec s₂ k, hk]
    have hPeq : ∀ (a b : Fin n → Bool),
        let aExt : Fin Γ → Bool := fun j ↦
          if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩ else false
        let bExt : Fin Γ → Bool := fun j ↦
          if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩ else false
        s₁.cliffᴴ * hermPauli aExt bExt * s₁.cliff =
        s₂.cliffᴴ * hermPauli aExt bExt * s₂.cliff := by
      have hU1 : s₁.cliff * s₁.cliffᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp s₁.cliff_isClifford.1
      have hU1' : s₁.cliffᴴ * s₁.cliff = 1 := Matrix.mem_unitaryGroup_iff'.mp s₁.cliff_isClifford.1
      have hU2 : s₂.cliff * s₂.cliffᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp s₂.cliff_isClifford.1
      have hU2' : s₂.cliffᴴ * s₂.cliff = 1 := Matrix.mem_unitaryGroup_iff'.mp s₂.cliff_isClifford.1
      have hrec : ∀ (r : ℕ) (a b : Fin n → Bool),
          (Finset.univ.filter fun k : Fin n ↦ a k = true).card +
            (Finset.univ.filter fun k : Fin n ↦ b k = true).card = r →
          s₁.cliffᴴ * hermPauli
            (fun j : Fin Γ ↦ if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩ else false)
            (fun j : Fin Γ ↦ if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩ else false) *
            s₁.cliff =
          s₂.cliffᴴ * hermPauli
            (fun j : Fin Γ ↦ if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩ else false)
            (fun j : Fin Γ ↦ if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩ else false) *
            s₂.cliff := by
        intro r
        induction r with
        | zero =>
          intro a b hr
          have ha0 : ∀ k, a k = false := fun k ↦ by
            by_contra h
            have ht : a k = true := by cases h' : a k <;> simp_all
            have hpos : 0 < (Finset.univ.filter fun k : Fin n ↦ a k = true).card :=
              Finset.card_pos.mpr ⟨k, by simp [ht]⟩
            omega
          have hb0 : ∀ k, b k = false := fun k ↦ by
            by_contra h
            have ht : b k = true := by cases h' : b k <;> simp_all
            have hpos : 0 < (Finset.univ.filter fun k : Fin n ↦ b k = true).card :=
              Finset.card_pos.mpr ⟨k, by simp [ht]⟩
            omega
          have haE : (fun j : Fin Γ ↦ if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩
              else false) = fun _ ↦ false := funext fun j ↦ by split_ifs <;> simp [ha0]
          have hbE : (fun j : Fin Γ ↦ if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩
              else false) = fun _ ↦ false := funext fun j ↦ by split_ifs <;> simp [hb0]
          rw [haE, hbE, hermPauli_zero, Matrix.mul_one, Matrix.mul_one, hU1', hU2']
        | succ r ih =>
          intro a b hr
          by_cases ha_pos : 0 < (Finset.univ.filter fun k : Fin n ↦ a k = true).card
          · obtain ⟨k, hk⟩ := Finset.card_pos.mp ha_pos
            have hak : a k = true := (Finset.mem_filter.mp hk).2
            let a' : Fin n → Bool := boolXor a (boolSingle k)
            have hr' : (Finset.univ.filter fun j : Fin n ↦ a' j = true).card +
                (Finset.univ.filter fun j : Fin n ↦ b j = true).card = r := by
              have hset : (Finset.univ.filter fun j : Fin n ↦ a' j = true) =
                  (Finset.univ.filter fun j : Fin n ↦ a j = true).erase k := by
                ext j; by_cases hjk : j = k <;> simp [a', boolXor_apply, boolSingle_apply, hjk, hak]
              rw [hset, Finset.card_erase_of_mem hk]; omega
            have hih := ih a' b hr'
            set aExt := fun j : Fin Γ ↦
              if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩ else false
            set a'Ext := fun j : Fin Γ ↦
              if h : Γ - n ≤ j.1 then a' ⟨j.1 - (Γ - n), by omega⟩ else false
            set bExt := fun j : Fin Γ ↦
              if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩ else false
            have hx1 : boolXor (boolSingle ⟨Γ - n + k.1, by omega⟩) a'Ext = aExt := by
              funext j
              by_cases hge : Γ - n ≤ j.1
              · by_cases hjk : j = ⟨Γ - n + k.1, by omega⟩
                · rw [hjk]
                  have hge' : Γ - n ≤ Γ - n + k.1 := by omega
                  simp only [aExt, a'Ext, a', boolXor_apply, boolSingle_apply, eq_true hge',
                    ↓reduceDIte,
                    decide_true, Nat.add_sub_cancel_left]
                  simp
                · have hne : (⟨j.1 - (Γ - n), by have := j.2; omega⟩ : Fin n) ≠ k := fun heq ↦
                    hjk (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this ⊢; omega))
                  simp only [aExt, a'Ext, a', boolXor_apply, boolSingle_apply, eq_true hge,
                    eq_false hjk,
                    eq_false hne, ↓reduceDIte, decide_false, Bool.false_xor, Bool.xor_false]
              · have hne : j ≠ ⟨Γ - n + k.1, by omega⟩ := fun heq ↦ by
                  have := congrArg Fin.val heq; dsimp only at this; omega
                simp only [aExt, a'Ext, boolXor_apply, boolSingle_apply, eq_false hge, eq_false hne,
                  ↓reduceDIte, decide_false, Bool.false_xor]
            have hx2 : boolXor (fun _ : Fin Γ ↦ false) bExt = bExt := by
              funext j; simp [boolXor_apply]
            set kΓ : Fin Γ := ⟨Γ - n + k.1, by have := k.2; omega⟩
            have hmul : pauliX kΓ * hermPauli a'Ext bExt =
                ((-Complex.I) ^ (boolDot (boolSingle kΓ) (fun _ ↦ false) +
                  boolDot a'Ext bExt) * Complex.I ^ boolDot aExt bExt *
                  (-1 : ℂ) ^ boolDot bExt (boolSingle kΓ)) •
                hermPauli aExt bExt := by
              rw [pauliX_eq_hermPauli, hermPauli_mul, hx1, hx2]
            set c : ℂ := (-Complex.I) ^ (boolDot (boolSingle kΓ)
                (fun _ ↦ false) + boolDot a'Ext bExt) * Complex.I ^ boolDot aExt bExt *
                (-1 : ℂ) ^ boolDot bExt (boolSingle kΓ)
            have hcne : c ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp)))
                (pow_ne_zero _ (by simp))
            have heqc : c • (s₁.cliffᴴ * hermPauli aExt bExt * s₁.cliff) =
                c • (s₂.cliffᴴ * hermPauli aExt bExt * s₂.cliff) := by
              calc c • (s₁.cliffᴴ * hermPauli aExt bExt * s₁.cliff)
                  = s₁.cliffᴴ * (c • hermPauli aExt bExt) * s₁.cliff := by
                      rw [Matrix.mul_smul, Matrix.smul_mul]
                _ = s₁.cliffᴴ * (pauliX kΓ * (s₁.cliff * s₁.cliffᴴ) *
                      hermPauli a'Ext bExt) * s₁.cliff := by
                      rw [← hmul, hU1, Matrix.mul_one]
                _ = (s₁.cliffᴴ * pauliX kΓ * s₁.cliff) *
                    (s₁.cliffᴴ * hermPauli a'Ext bExt * s₁.cliff) := by
                      simp only [Matrix.mul_assoc]
                _ = (s₂.cliffᴴ * pauliX kΓ * s₂.cliff) *
                    (s₂.cliffᴴ * hermPauli a'Ext bExt * s₂.cliff) := by rw [hXeq k, hih]
                _ = s₂.cliffᴴ * (pauliX kΓ * (s₂.cliff * s₂.cliffᴴ) *
                      hermPauli a'Ext bExt) * s₂.cliff := by simp only [Matrix.mul_assoc]
                _ = s₂.cliffᴴ * (c • hermPauli aExt bExt) * s₂.cliff := by
                      rw [hU2, Matrix.mul_one, hmul]
                _ = c • (s₂.cliffᴴ * hermPauli aExt bExt * s₂.cliff) := by
                      rw [Matrix.mul_smul, Matrix.smul_mul]
            exact smul_right_injective _ hcne heqc
          · have hb_pos : 0 < (Finset.univ.filter fun k : Fin n ↦ b k = true).card := by omega
            obtain ⟨k, hk⟩ := Finset.card_pos.mp hb_pos
            have hbk : b k = true := (Finset.mem_filter.mp hk).2
            let b' : Fin n → Bool := boolXor b (boolSingle k)
            have hr' : (Finset.univ.filter fun j : Fin n ↦ a j = true).card +
                (Finset.univ.filter fun j : Fin n ↦ b' j = true).card = r := by
              have hset : (Finset.univ.filter fun j : Fin n ↦ b' j = true) =
                  (Finset.univ.filter fun j : Fin n ↦ b j = true).erase k := by
                ext j; by_cases hjk : j = k <;> simp [b', boolXor_apply, boolSingle_apply, hjk, hbk]
              rw [hset, Finset.card_erase_of_mem hk]; omega
            have hih := ih a b' hr'
            set aExt := fun j : Fin Γ ↦
              if h : Γ - n ≤ j.1 then a ⟨j.1 - (Γ - n), by omega⟩ else false
            set bExt := fun j : Fin Γ ↦
              if h : Γ - n ≤ j.1 then b ⟨j.1 - (Γ - n), by omega⟩ else false
            set b'Ext := fun j : Fin Γ ↦
              if h : Γ - n ≤ j.1 then b' ⟨j.1 - (Γ - n), by omega⟩ else false
            have hx1 : boolXor (fun _ : Fin Γ ↦ false) aExt = aExt := by
              funext j; simp [boolXor_apply]
            set kΓ : Fin Γ := ⟨Γ - n + k.1, by have := k.2; omega⟩
            have hx2 : boolXor (boolSingle kΓ) b'Ext = bExt := by
              funext j
              by_cases hge : Γ - n ≤ j.1
              · by_cases hjk : j = kΓ
                · rw [hjk]
                  have hge' : Γ - n ≤ Γ - n + k.1 := by omega
                  simp only [kΓ, bExt, b'Ext, b', boolXor_apply, boolSingle_apply, eq_true hge',
                    ↓reduceDIte,
                    decide_true]
                  simp
                · have hne : (⟨j.1 - (Γ - n), by have := j.2; omega⟩ : Fin n) ≠ k := fun heq ↦
                    hjk (Fin.ext (by
                      have := congrArg Fin.val heq; dsimp only [kΓ] at this ⊢; omega))
                  simp only [bExt, b'Ext, b', boolXor_apply, boolSingle_apply, eq_true hge,
                    eq_false hjk,
                    eq_false hne, ↓reduceDIte, decide_false, Bool.false_xor, Bool.xor_false]
              · have hne : j ≠ kΓ := fun heq ↦ by
                  have := congrArg Fin.val heq; dsimp only [kΓ] at this; omega
                simp only [bExt, b'Ext, boolXor_apply, boolSingle_apply, eq_false hge, eq_false hne,
                  ↓reduceDIte, decide_false, Bool.false_xor]
            have hmul : pauliZ kΓ * hermPauli aExt b'Ext =
                ((-Complex.I) ^ (boolDot (fun _ : Fin Γ ↦ false)
                    (boolSingle kΓ) + boolDot aExt b'Ext) *
                  Complex.I ^ boolDot aExt bExt *
                  (-1 : ℂ) ^ boolDot b'Ext (fun _ ↦ false)) •
                hermPauli aExt bExt := by
              rw [pauliZ_eq_hermPauli, hermPauli_mul, hx1, hx2]
            set c : ℂ := (-Complex.I) ^ (boolDot (fun _ : Fin Γ ↦ false)
                (boolSingle kΓ) + boolDot aExt b'Ext) *
                Complex.I ^ boolDot aExt bExt * (-1 : ℂ) ^ boolDot b'Ext (fun _ ↦ false)
            have hcne : c ≠ 0 :=
              mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ (by simp)))
                (pow_ne_zero _ (by simp))
            have heqc : c • (s₁.cliffᴴ * hermPauli aExt bExt * s₁.cliff) =
                c • (s₂.cliffᴴ * hermPauli aExt bExt * s₂.cliff) := by
              calc c • (s₁.cliffᴴ * hermPauli aExt bExt * s₁.cliff)
                  = s₁.cliffᴴ * (c • hermPauli aExt bExt) * s₁.cliff := by
                      rw [Matrix.mul_smul, Matrix.smul_mul]
                _ = s₁.cliffᴴ * (pauliZ kΓ * (s₁.cliff * s₁.cliffᴴ) *
                      hermPauli aExt b'Ext) * s₁.cliff := by
                      rw [← hmul, hU1, Matrix.mul_one]
                _ = (s₁.cliffᴴ * pauliZ kΓ * s₁.cliff) *
                    (s₁.cliffᴴ * hermPauli aExt b'Ext * s₁.cliff) := by
                      simp only [Matrix.mul_assoc]
                _ = (s₂.cliffᴴ * pauliZ kΓ * s₂.cliff) *
                    (s₂.cliffᴴ * hermPauli aExt b'Ext * s₂.cliff) := by rw [hZeq k, hih]
                _ = s₂.cliffᴴ * (pauliZ kΓ * (s₂.cliff * s₂.cliffᴴ) *
                      hermPauli aExt b'Ext) * s₂.cliff := by simp only [Matrix.mul_assoc]
                _ = s₂.cliffᴴ * (c • hermPauli aExt bExt) * s₂.cliff := by
                      rw [hU2, Matrix.mul_one, hmul]
                _ = c • (s₂.cliffᴴ * hermPauli aExt bExt * s₂.cliff) := by
                      rw [Matrix.mul_smul, Matrix.smul_mul]
            exact smul_right_injective _ hcne heqc
      exact fun a b ↦ hrec _ a b rfl
    rw [matrix_eq_pauli_expansion (bchkPrepState s₁), matrix_eq_pauli_expansion (bchkPrepState s₂)]
    refine congrArg (((2 ^ n : ℕ) : ℂ)⁻¹ • ·) ?_
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine congrArg (· • hermPauli a b) ?_
    simp only [bchkPrepState]
    rw [pauli_embed_last hn a b, pauli_embed_last hn a b]
    have hcyc : ∀ (C ρ P : Matrix (Fin Γ → Bool) (Fin Γ → Bool) ℂ),
        (C * ρ * Cᴴ * P).trace = (ρ * (Cᴴ * P * C)).trace := fun C ρ P ↦ by
      rw [Matrix.mul_assoc (C * ρ), Matrix.mul_assoc C, Matrix.trace_mul_comm C,
        Matrix.mul_assoc ρ, Matrix.mul_assoc Cᴴ]
    rw [hcyc, hcyc, hmid, hPeq a b]
  have hSP_card : Fintype.card SP = 2 * 4 ^ Γ := by
    simp only [SP, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    have h4 : (2 ^ Γ * 2 ^ Γ : ℕ) = 4 ^ Γ := by rw [← mul_pow]; norm_num
    rw [h4]
  have hCard2 : Fintype.card Step2 ≤ 2 * 4 ^ (Γ * (Γ - n)) := by
    by_cases h0 : 0 < Γ - n
    · let fst : Step2 → { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) } :=
        fun x ↦ ⟨x.1 ⟨0, h0⟩, x.2.1 h0⟩
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fst) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ p₀ : { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) },
          (Finset.univ.filter fun x : Step2 ↦ fst x = p₀).card ≤ (4 ^ Γ) ^ (Γ - n - 1) := by
        intro p₀
        let Cent := { p : SP // pauliAnticomm p₀.1.2.1 p₀.1.2.2 p.2.1 p.2.2 = false }
        let enc (x : { x : Step2 // fst x = p₀ }) : Fin (Γ - n - 1) → Cent := fun i ↦
          ⟨x.1.1 ⟨i.1 + 1, by omega⟩, by
            have h1 := x.1.2.2 ⟨0, h0⟩ ⟨i.1 + 1, by omega⟩
            have h0eq : x.1.1 ⟨0, h0⟩ = p₀.1 := congrArg Subtype.val x.2
            rwa [h0eq] at h1⟩
        have henc_inj : Function.Injective enc := fun x₁ x₂ h ↦ by
          apply Subtype.ext; apply Subtype.ext; funext j
          by_cases hj0 : j.1 = 0
          · have hj : j = ⟨0, h0⟩ := Fin.ext hj0
            rw [hj]
            exact (congrArg Subtype.val x₁.2).trans (congrArg Subtype.val x₂.2).symm
          · have hsub := congrArg Subtype.val (congrFun h ⟨j.1 - 1, by omega⟩)
            have hj : (⟨j.1 - 1 + 1, by omega⟩ : Fin (Γ - n)) = j := Fin.ext (by dsimp only; omega)
            simpa only [enc, hj] using hsub
        have hc1 : (Finset.univ.filter fun x : Step2 ↦ fst x = p₀).card =
            Fintype.card { x : Step2 // fst x = p₀ } := (Fintype.card_subtype _).symm
        rw [hc1]
        calc Fintype.card { x : Step2 // fst x = p₀ }
            ≤ Fintype.card (Fin (Γ - n - 1) → Cent) := Fintype.card_le_of_injective enc henc_inj
          _ = (Fintype.card Cent) ^ (Γ - n - 1) := by simp
          _ ≤ (4 ^ Γ) ^ (Γ - n - 1) := by
              refine Nat.pow_le_pow_left ?_ _
              rw [Fintype.card_subtype]
              exact signedPauli_centralizer_card_le p₀.2 false
      calc ∑ p₀, (Finset.univ.filter fun x : Step2 ↦ fst x = p₀).card
          ≤ ∑ _p₀ : { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) },
              (4 ^ Γ) ^ (Γ - n - 1) := Finset.sum_le_sum fun p₀ _ ↦ hfib p₀
        _ = Fintype.card { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) } *
              (4 ^ Γ) ^ (Γ - n - 1) := by simp
        _ ≤ Fintype.card SP * (4 ^ Γ) ^ (Γ - n - 1) :=
              Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
        _ = 2 * 4 ^ (Γ * (Γ - n)) := by
              rw [hSP_card, ← pow_mul, mul_assoc, ← pow_add]
              congr 2
              have h1 : Γ + Γ * (Γ - n - 1) = Γ * (1 + (Γ - n - 1)) := by ring
              rw [h1, show 1 + (Γ - n - 1) = Γ - n by omega]
    · have hcard1 : Fintype.card Step2 ≤ 1 := by
        refine Fintype.card_le_one_iff.mpr fun x₁ x₂ ↦ Subtype.ext (funext fun j ↦ ?_)
        have := j.2; omega
      have h1 : 1 ≤ 4 ^ (Γ * (Γ - n)) := Nat.one_le_pow _ 4 (by norm_num)
      omega
  have hCard3 : Fintype.card Step3 ≤ 2 * 4 ^ (2 * Γ * n) := by
    by_cases h0 : 0 < n
    · let fst : Step3 → { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) } :=
        fun x ↦ ⟨x.1.1 ⟨0, h0⟩, (x.2 h0).1⟩
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fst) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      have hfib : ∀ p₀ : { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) },
          (Finset.univ.filter fun x : Step3 ↦ fst x = p₀).card ≤ (4 ^ Γ) ^ (2 * n - 1) := by
        intro p₀
        let Anti := { p : SP // pauliAnticomm p₀.1.2.1 p₀.1.2.2 p.2.1 p.2.2 = true }
        let Comm := { p : SP // pauliAnticomm p₀.1.2.1 p₀.1.2.2 p.2.1 p.2.2 = false }
        let enc (x : { x : Step3 // fst x = p₀ }) :
            Anti × (Fin (n - 1) → Comm) × (Fin (n - 1) → Comm) :=
          (⟨x.1.1.2 ⟨0, h0⟩, by
              have h1 := (x.1.2 h0).2.1
              have h0eq : x.1.1.1 ⟨0, h0⟩ = p₀.1 := congrArg Subtype.val x.2
              rwa [h0eq] at h1⟩,
           fun i ↦ ⟨x.1.1.1 ⟨i.1 + 1, by have := i.2; omega⟩, by
              have h1 := ((x.1.2 h0).2.2 ⟨i.1 + 1, by have := i.2; omega⟩ (by dsimp only; omega)).1
              have h0eq : x.1.1.1 ⟨0, h0⟩ = p₀.1 := congrArg Subtype.val x.2
              rwa [h0eq] at h1⟩,
           fun i ↦ ⟨x.1.1.2 ⟨i.1 + 1, by have := i.2; omega⟩, by
              have h1 := ((x.1.2 h0).2.2 ⟨i.1 + 1, by have := i.2; omega⟩ (by dsimp only; omega)).2
              have h0eq : x.1.1.1 ⟨0, h0⟩ = p₀.1 := congrArg Subtype.val x.2
              rwa [h0eq] at h1⟩)
        have henc_inj : Function.Injective enc := fun x₁ x₂ h ↦ by
          apply Subtype.ext; apply Subtype.ext
          refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
          · by_cases hk0 : k.1 = 0
            · have hk : k = ⟨0, h0⟩ := Fin.ext hk0
              rw [hk]; exact (congrArg Subtype.val x₁.2).trans (congrArg Subtype.val x₂.2).symm
            · have hsub := congrArg Subtype.val
                (congrFun (congrArg
                  (fun p : Anti × (Fin (n - 1) → Comm) × (Fin (n - 1) → Comm) ↦ p.2.1) h)
                  ⟨k.1 - 1, by omega⟩)
              have hk : (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
              simpa only [enc, hk] using hsub
          · by_cases hk0 : k.1 = 0
            · have hk : k = ⟨0, h0⟩ := Fin.ext hk0
              rw [hk]; exact congrArg Subtype.val (congrArg Prod.fst h)
            · have hsub := congrArg Subtype.val
                (congrFun (congrArg
                  (fun p : Anti × (Fin (n - 1) → Comm) × (Fin (n - 1) → Comm) ↦ p.2.2) h)
                  ⟨k.1 - 1, by omega⟩)
              have hk : (⟨k.1 - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp only; omega)
              simpa only [enc, hk] using hsub
        have hA : Fintype.card Anti ≤ 4 ^ Γ := by
          rw [Fintype.card_subtype]; exact signedPauli_centralizer_card_le p₀.2 true
        have hC : Fintype.card Comm ≤ 4 ^ Γ := by
          rw [Fintype.card_subtype]; exact signedPauli_centralizer_card_le p₀.2 false
        have hcard_le : (Finset.univ.filter fun x : Step3 ↦ fst x = p₀).card ≤
            Fintype.card (Anti × (Fin (n - 1) → Comm) × (Fin (n - 1) → Comm)) := by
          rw [← Finset.card_attach (s := Finset.univ.filter fun x : Step3 ↦ fst x = p₀)]
          let g : { x : Step3 // x ∈ Finset.univ.filter fun x : Step3 ↦ fst x = p₀ } →
              Anti × (Fin (n - 1) → Comm) × (Fin (n - 1) → Comm) :=
            fun x ↦ enc ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          have hginj : Function.Injective g := fun x₁ x₂ h ↦
            Subtype.ext (congrArg (Subtype.val : { x : Step3 // fst x = p₀ } → Step3) (henc_inj h))
          calc (Finset.univ.filter fun x : Step3 ↦ fst x = p₀).attach.card
              = ((Finset.univ.filter fun x : Step3 ↦ fst x = p₀).attach.image g).card :=
                (Finset.card_image_of_injective _ hginj).symm
            _ ≤ Fintype.card _ := Finset.card_le_univ _
        calc (Finset.univ.filter fun x : Step3 ↦ fst x = p₀).card
            ≤ Fintype.card (Anti × (Fin (n - 1) → Comm) × (Fin (n - 1) → Comm)) := hcard_le
          _ = Fintype.card Anti * ((Fintype.card Comm) ^ (n - 1) * (Fintype.card Comm) ^ (n - 1)) :=
              by simp
          _ ≤ 4 ^ Γ * ((4 ^ Γ) ^ (n - 1) * (4 ^ Γ) ^ (n - 1)) :=
              Nat.mul_le_mul hA (Nat.mul_le_mul (Nat.pow_le_pow_left hC _)
                (Nat.pow_le_pow_left hC _))
          _ = (4 ^ Γ) ^ (2 * n - 1) := by
              rw [← pow_add, ← pow_succ']
              congr 1; omega
      calc ∑ p₀, (Finset.univ.filter fun x : Step3 ↦ fst x = p₀).card
          ≤ ∑ _p₀ : { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) },
              (4 ^ Γ) ^ (2 * n - 1) := Finset.sum_le_sum fun p₀ _ ↦ hfib p₀
        _ = Fintype.card { p : SP // p.2.1 ≠ (fun _ ↦ false) ∨ p.2.2 ≠ (fun _ ↦ false) } *
              (4 ^ Γ) ^ (2 * n - 1) := by simp
        _ ≤ Fintype.card SP * (4 ^ Γ) ^ (2 * n - 1) :=
              Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
        _ = 2 * 4 ^ (2 * Γ * n) := by
              rw [hSP_card, ← pow_mul, mul_assoc, ← pow_add]
              congr 2
              have h1 : Γ + Γ * (2 * n - 1) = Γ * (1 + (2 * n - 1)) := by ring
              rw [h1, show 1 + (2 * n - 1) = 2 * n by omega]; ring
    · have hcard1 : Fintype.card Step3 ≤ 1 := by
        refine Fintype.card_le_one_iff.mpr fun x₁ x₂ ↦ Subtype.ext (Prod.ext
          (funext fun k ↦ by have := k.2; omega) (funext fun k ↦ by have := k.2; omega))
      have h1 : 1 ≤ 4 ^ (2 * Γ * n) := Nat.one_le_pow _ 4 (by norm_num)
      omega
  calc S.card = (S.image toPair).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Step2 × Step3) := Finset.card_le_univ _
    _ = Fintype.card Step2 * Fintype.card Step3 := Fintype.card_prod _ _
    _ ≤ (2 * 4 ^ (Γ * (Γ - n))) * (2 * 4 ^ (2 * Γ * n)) := Nat.mul_le_mul hCard2 hCard3
    _ = 4 * 4 ^ (Γ * (Γ + n)) := by
        have hsum : Γ * (Γ - n) + 2 * Γ * n = Γ * (Γ + n) := by
          have h1 : Γ * (Γ - n) + Γ * n = Γ * Γ := by
            rw [← mul_add, Nat.sub_add_cancel hn]
          have h2 : 2 * Γ * n = Γ * n + Γ * n := by ring
          have h3 : Γ * (Γ + n) = Γ * Γ + Γ * n := by ring
          omega
        calc 2 * 4 ^ (Γ * (Γ - n)) * (2 * 4 ^ (2 * Γ * n))
            = 4 * (4 ^ (Γ * (Γ - n)) * 4 ^ (2 * Γ * n)) := by ring
          _ = 4 * 4 ^ (Γ * (Γ - n) + 2 * Γ * n) := by rw [← pow_add]
          _ = 4 * 4 ^ (Γ * (Γ + n)) := by rw [hsum]

end Papers.arxiv_1812_00954
