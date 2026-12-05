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

public import Papers.arxiv_1812_00954.CliffordT
public import Papers.arxiv_1812_00954.Gadgets
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Exact Two-Qubit Gaussian-Integer State Descent

This module provides exact Clifford+T synthesis of two-qubit unit vectors over `ℤ[i] / (√2)^k`
used to construct unconditional `O(log(1/ε))`-T single-qubit phase states and `Z`-rotations in
Appendix D of Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`).

## Main definitions

* `vecOfGauss`: the two-qubit state with amplitudes `z x / (√2)^k` for `z : (Fin 2 → Bool) → ℤ × ℤ`.

## Main results

* `gauss_vec_prep`: any unit-norm two-qubit state `vecOfGauss k z` is prepared from `|00⟩` up to a
  global phase by a Clifford+T circuit using at most `3 * k` T-gates.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex

/-! ### Exact two-qubit Gaussian-integer state descent -/

/-- Constructs a `2`-bit computational basis index `Fin 2 → Bool` from two Booleans `(a, b)`. -/
@[expose] def bit2 (a b : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then a else b

theorem bit2_apply (a b : Bool) (i : Fin 2) : bit2 a b i = if i = 0 then a else b := rfl
theorem bit2_zero (a b : Bool) : bit2 a b 0 = a := rfl
theorem bit2_one (a b : Bool) : bit2 a b 1 = b := rfl

private theorem update_bit2_one (a b c : Bool) :
    Function.update (bit2 a b) 1 c = bit2 a c := by
  funext i; fin_cases i <;> rfl

theorem fin2_bool_eq_bit2 (x : Fin 2 → Bool) : x = bit2 (x 0) (x 1) := by
  funext i; fin_cases i <;> rfl

theorem sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    (∑ x : Fin 2 → Bool, f x) =
      f (bit2 false false) + f (bit2 false true) + f (bit2 true false) + f (bit2 true true) := by
  have heq : (Finset.univ : Finset (Fin 2 → Bool)) =
      {bit2 false false, bit2 false true, bit2 true false, bit2 true true} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [fin2_bool_eq_bit2 x]
    cases x 0 <;> cases x 1 <;> simp
  rw [heq]
  have h1 : bit2 false false ∉
      ({bit2 false true, bit2 true false, bit2 true true} : Finset (Fin 2 → Bool)) := by
    simp [funext_iff, bit2]
  have h2 : bit2 false true ∉ ({bit2 true false, bit2 true true} : Finset (Fin 2 → Bool)) := by
    simp [funext_iff, bit2]
  have h3 : bit2 true false ∉ ({bit2 true true} : Finset (Fin 2 → Bool)) := by
    simp [funext_iff, bit2]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  abel

/-- Embeds a Gaussian integer `(a, b) : ℤ × ℤ` into `ℂ` as `a + b * i`. -/
@[expose] def gaussToComplex (p : ℤ × ℤ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem gaussToComplex_eq (p : ℤ × ℤ) :
    gaussToComplex p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := rfl

/-- Squared Euclidean norm `a^2 + b^2` of a Gaussian integer `(a, b) : ℤ × ℤ`. -/
@[expose] def gaussNorm (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.2 ^ 2

theorem gaussNorm_eq (p : ℤ × ℤ) : gaussNorm p = p.1 ^ 2 + p.2 ^ 2 := rfl

private def div1pI (p : ℤ × ℤ) : ℤ × ℤ := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)

private def div2 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 / 2, p.2 / 2)

private def mulI (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

private def addG (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 + q.1, p.2 + q.2)

private def subG (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

private theorem gaussNorm_nonneg (p : ℤ × ℤ) : 0 ≤ gaussNorm p := by
  unfold gaussNorm; positivity

theorem normSq_gaussToComplex (p : ℤ × ℤ) :
    ‖gaussToComplex p‖ ^ 2 = (gaussNorm p : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [gaussToComplex, gaussNorm, sq]

private theorem omega_eq_one_add_I_div_sqrt2 :
    Complex.exp (Complex.I * ((π : ℂ) / 4)) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  have hcos : Complex.cos ((π : ℂ) / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.cos_pi_div_four
  have hsin : Complex.sin ((π : ℂ) / 4) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.sin_pi_div_four
  rw [hcos, hsin]
  push_cast
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hne]
  linear_combination (1 + Complex.I) * hsq

private theorem norm_omega : ‖Complex.exp (Complex.I * ((π : ℂ) / 4))‖ = 1 := by
  have h : Complex.I * ((π : ℂ) / 4) = ((π / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem gaussToComplex_div1pI {p : ℤ × ℤ} (h : (p.1 + p.2) % 2 = 0) :
    gaussToComplex (div1pI p) * (1 + Complex.I) = gaussToComplex p := by
  have h1 : 2 * ((p.1 + p.2) / 2) = p.1 + p.2 := by omega
  have h2 : 2 * ((p.2 - p.1) / 2) = p.2 - p.1 := by omega
  have hc1 : (2 : ℂ) * (((p.1 + p.2) / 2 : ℤ) : ℂ) = (p.1 : ℂ) + (p.2 : ℂ) := by exact_mod_cast h1
  have hc2 : (2 : ℂ) * (((p.2 - p.1) / 2 : ℤ) : ℂ) = (p.2 : ℂ) - (p.1 : ℂ) := by exact_mod_cast h2
  simp only [gaussToComplex, div1pI]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (1 / 2 : ℂ) * hc1 - (1 / 2 : ℂ) * hc2 +
    (Complex.I / 2) * hc1 + (Complex.I / 2) * hc2 +
    (((p.2 - p.1) / 2 : ℤ) : ℂ) * hi2

private theorem gaussNorm_div1pI {p : ℤ × ℤ} (h : (p.1 + p.2) % 2 = 0) :
    2 * gaussNorm (div1pI p) = gaussNorm p := by
  have h1 : 2 * ((p.1 + p.2) / 2) = p.1 + p.2 := by omega
  have h2 : 2 * ((p.2 - p.1) / 2) = p.2 - p.1 := by omega
  suffices 4 * gaussNorm (div1pI p) = 2 * gaussNorm p by omega
  simp only [gaussNorm, div1pI]
  linear_combination h1 * (2 * ((p.1 + p.2) / 2) + (p.1 + p.2)) +
    h2 * (2 * ((p.2 - p.1) / 2) + (p.2 - p.1))

private theorem gaussToComplex_div2 {p : ℤ × ℤ} (h1 : p.1 % 2 = 0) (h2 : p.2 % 2 = 0) :
    (2 : ℂ) * gaussToComplex (div2 p) = gaussToComplex p := by
  have ha : 2 * (p.1 / 2) = p.1 := by omega
  have hb : 2 * (p.2 / 2) = p.2 := by omega
  have hca : (2 : ℂ) * ((p.1 / 2 : ℤ) : ℂ) = (p.1 : ℂ) := by exact_mod_cast ha
  have hcb : (2 : ℂ) * ((p.2 / 2 : ℤ) : ℂ) = (p.2 : ℂ) := by exact_mod_cast hb
  simp only [gaussToComplex, div2]
  linear_combination hca + Complex.I * hcb

private theorem gaussNorm_div2_pair {p q : ℤ × ℤ}
    (h1 : (p.1 + q.1) % 2 = 0) (h2 : (p.2 + q.2) % 2 = 0) :
    2 * (gaussNorm (div2 (addG p q)) + gaussNorm (div2 (subG p q))) =
      gaussNorm p + gaussNorm q := by
  have ha1 : 2 * ((p.1 + q.1) / 2) = p.1 + q.1 := by omega
  have ha2 : 2 * ((p.2 + q.2) / 2) = p.2 + q.2 := by omega
  have hs1 : 2 * ((p.1 - q.1) / 2) = p.1 - q.1 := by omega
  have hs2 : 2 * ((p.2 - q.2) / 2) = p.2 - q.2 := by omega
  suffices 4 * (gaussNorm (div2 (addG p q)) + gaussNorm (div2 (subG p q))) =
      2 * (gaussNorm p + gaussNorm q) by omega
  simp only [gaussNorm, div2, addG, subG]
  linear_combination ha1 * (2 * ((p.1 + q.1) / 2) + (p.1 + q.1)) +
    ha2 * (2 * ((p.2 + q.2) / 2) + (p.2 + q.2)) +
    hs1 * (2 * ((p.1 - q.1) / 2) + (p.1 - q.1)) +
    hs2 * (2 * ((p.2 - q.2) / 2) + (p.2 - q.2))

private theorem gaussNorm_parity (p : ℤ × ℤ) : gaussNorm p % 2 = (p.1 + p.2) % 2 := by
  unfold gaussNorm
  have h1 : p.1 ^ 2 % 2 = p.1 % 2 := by
    have : p.1 = 2 * (p.1 / 2) + p.1 % 2 := by omega
    have hm : p.1 % 2 = 0 ∨ p.1 % 2 = 1 := by omega
    rcases hm with h | h <;> rw [this, h] <;> ring_nf <;> omega
  have h2 : p.2 ^ 2 % 2 = p.2 % 2 := by
    have : p.2 = 2 * (p.2 / 2) + p.2 % 2 := by omega
    have hm : p.2 % 2 = 0 ∨ p.2 % 2 = 1 := by omega
    rcases hm with h | h <;> rw [this, h] <;> ring_nf <;> omega
  omega

/-- Quantum state on 2 qubits with amplitudes `z x / (√2)^k` for `z : (Fin 2 → Bool) → ℤ × ℤ`. -/
@[expose] noncomputable def vecOfGauss (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ) : Qubits 2 :=
  WithLp.toLp 2 fun x ↦ gaussToComplex (z x) / ((Real.sqrt 2 : ℂ) ^ k)

theorem vecOfGauss_apply (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ) (x : Fin 2 → Bool) :
    (vecOfGauss k z).ofLp x = gaussToComplex (z x) / ((Real.sqrt 2 : ℂ) ^ k) := rfl

private theorem vecOfGauss_eq_sum (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ) :
    vecOfGauss k z =
      ∑ x : Fin 2 → Bool, (gaussToComplex (z x) / ((Real.sqrt 2 : ℂ) ^ k)) • ket x := by
  ext y
  simp only [vecOfGauss, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ket_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hxy; simp [Ne.symm hxy]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem vecOfGauss_eval_perm (C : LayeredCircuit 2) (σ : Equiv.Perm (Fin 2 → Bool))
    (hC : ∀ x, C.eval (ket x) = ket (σ x)) (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ) :
    C.eval (vecOfGauss k z) = vecOfGauss k (fun x ↦ z (σ.symm x)) := by
  rw [vecOfGauss_eq_sum, map_sum]
  simp_rw [map_smul, hC]
  conv_rhs => rw [vecOfGauss_eq_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun x _ ↦ by rw [Equiv.symm_apply_apply]

private theorem gauss_eval_s1 (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ) :
    (LayeredCircuit.single (CliffordTGate.s 1)).eval (vecOfGauss k z) =
      vecOfGauss k (fun x ↦ if x 1 then mulI (z x) else z x) := by
  rw [vecOfGauss_eq_sum, vecOfGauss_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_s_ket, smul_smul]
  congr 1
  cases hx1 : x 1
  · simp
  · simp only [↓reduceIte, mulI, gaussToComplex]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    push_cast
    linear_combination ((z x).2 : ℂ) * hi2

private theorem gauss_eval_h1_div2 (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ)
    (h01_re : ((z (bit2 false false)).1 + (z (bit2 false true)).1) % 2 = 0)
    (h01_im : ((z (bit2 false false)).2 + (z (bit2 false true)).2) % 2 = 0)
    (h11_re : ((z (bit2 true false)).1 + (z (bit2 true true)).1) % 2 = 0)
    (h11_im : ((z (bit2 true false)).2 + (z (bit2 true true)).2) % 2 = 0) :
    (LayeredCircuit.single (CliffordTGate.h 1)).eval (vecOfGauss (k + 1) z) =
      vecOfGauss k (fun x ↦
        let p := z (Function.update x 1 false)
        let q := z (Function.update x 1 true)
        if x 1 then div2 (subG p q) else div2 (addG p q)) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [vecOfGauss_eq_sum, map_sum]
  simp_rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_h_ket]
  ext y
  simp only [vecOfGauss, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_add, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply]
  rw [sum_fin2_bool]
  rw [fin2_bool_eq_bit2 y]
  have hsub01_re : ((z (bit2 false false)).1 - (z (bit2 false true)).1) % 2 = 0 := by omega
  have hsub01_im : ((z (bit2 false false)).2 - (z (bit2 false true)).2) % 2 = 0 := by omega
  have hsub11_re : ((z (bit2 true false)).1 - (z (bit2 true true)).1) % 2 = 0 := by omega
  have hsub11_im : ((z (bit2 true false)).2 - (z (bit2 true true)).2) % 2 = 0 := by omega
  have hneq : ∀ a b c d : Bool, (bit2 a b = bit2 c d) ↔ (a = c ∧ b = d) := fun a b c d ↦ by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp only [update_bit2_one, hneq, bit2_one,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, pow_succ, Complex.ofReal_inv]
  · have hdiv := gaussToComplex_div2 (p := addG (z (bit2 false false)) (z (bit2 false true)))
      h01_re h01_im
    have h2eq :
        (2 : ℂ) * gaussToComplex (div2 (addG (z (bit2 false false)) (z (bit2 false true)))) =
        gaussToComplex (z (bit2 false false)) + gaussToComplex (z (bit2 false true)) := by
      simp only [gaussToComplex, addG] at hdiv ⊢; push_cast at hdiv; linear_combination hdiv
    field_simp [hne]
    linear_combination -h2eq -
      gaussToComplex (div2 (addG (z (bit2 false false)) (z (bit2 false true)))) * hsq
  · have hdiv := gaussToComplex_div2 (p := subG (z (bit2 false false)) (z (bit2 false true)))
      hsub01_re hsub01_im
    have h2eq :
        (2 : ℂ) * gaussToComplex (div2 (subG (z (bit2 false false)) (z (bit2 false true)))) =
        gaussToComplex (z (bit2 false false)) - gaussToComplex (z (bit2 false true)) := by
      simp only [gaussToComplex, subG] at hdiv ⊢; push_cast at hdiv; linear_combination hdiv
    field_simp [hne]
    linear_combination -h2eq -
      gaussToComplex (div2 (subG (z (bit2 false false)) (z (bit2 false true)))) * hsq
  · have hdiv := gaussToComplex_div2 (p := addG (z (bit2 true false)) (z (bit2 true true)))
      h11_re h11_im
    have h2eq : (2 : ℂ) * gaussToComplex (div2 (addG (z (bit2 true false)) (z (bit2 true true)))) =
        gaussToComplex (z (bit2 true false)) + gaussToComplex (z (bit2 true true)) := by
      simp only [gaussToComplex, addG] at hdiv ⊢; push_cast at hdiv; linear_combination hdiv
    field_simp [hne]
    linear_combination -h2eq -
      gaussToComplex (div2 (addG (z (bit2 true false)) (z (bit2 true true)))) * hsq
  · have hdiv := gaussToComplex_div2 (p := subG (z (bit2 true false)) (z (bit2 true true)))
      hsub11_re hsub11_im
    have h2eq : (2 : ℂ) * gaussToComplex (div2 (subG (z (bit2 true false)) (z (bit2 true true)))) =
        gaussToComplex (z (bit2 true false)) - gaussToComplex (z (bit2 true true)) := by
      simp only [gaussToComplex, subG] at hdiv ⊢; push_cast at hdiv; linear_combination hdiv
    field_simp [hne]
    linear_combination -h2eq -
      gaussToComplex (div2 (subG (z (bit2 true false)) (z (bit2 true true)))) * hsq

private theorem gauss_eval_h1_div1pI (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ)
    (h01 : ((z (bit2 false false)).1 + (z (bit2 false true)).1 +
      ((z (bit2 false false)).2 + (z (bit2 false true)).2)) % 2 = 0)
    (h11 : ((z (bit2 true false)).1 + (z (bit2 true true)).1 +
      ((z (bit2 true false)).2 + (z (bit2 true true)).2)) % 2 = 0) :
    (LayeredCircuit.single (CliffordTGate.h 1)).eval (vecOfGauss k z) =
      Complex.exp (Complex.I * ((π : ℂ) / 4)) •
        vecOfGauss k (fun x ↦
          let p := z (Function.update x 1 false)
          let q := z (Function.update x 1 true)
          if x 1 then div1pI (subG p q) else div1pI (addG p q)) := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [vecOfGauss_eq_sum, map_sum]
  simp_rw [map_smul, LayeredCircuit.eval_single, CliffordTGate.eval_h_ket]
  ext y
  simp only [vecOfGauss, WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_add, Finset.sum_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, omega_eq_one_add_I_div_sqrt2]
  rw [sum_fin2_bool, fin2_bool_eq_bit2 y]
  have hneq : ∀ a b c d : Bool, (bit2 a b = bit2 c d) ↔ (a = c ∧ b = d) := fun a b c d ↦ by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hsub01 : ((z (bit2 false false)).1 - (z (bit2 false true)).1 +
      ((z (bit2 false false)).2 - (z (bit2 false true)).2)) % 2 = 0 := by omega
  have hsub11 : ((z (bit2 true false)).1 - (z (bit2 true true)).1 +
      ((z (bit2 true false)).2 - (z (bit2 true true)).2)) % 2 = 0 := by omega
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp only [update_bit2_one, hneq, bit2_one,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, Complex.ofReal_inv]
  · have hd := gaussToComplex_div1pI (p := addG (z (bit2 false false)) (z (bit2 false true))) h01
    have hd' : gaussToComplex (div1pI (addG (z (bit2 false false)) (z (bit2 false true)))) *
        (1 + Complex.I) = gaussToComplex (z (bit2 false false)) +
        gaussToComplex (z (bit2 false true)) := by
      simp only [addG, gaussToComplex] at hd ⊢; push_cast at hd; linear_combination hd
    field_simp [hne]; linear_combination -hd'
  · have hd := gaussToComplex_div1pI (p := subG (z (bit2 false false)) (z (bit2 false true))) hsub01
    have hd' : gaussToComplex (div1pI (subG (z (bit2 false false)) (z (bit2 false true)))) *
        (1 + Complex.I) = gaussToComplex (z (bit2 false false)) -
        gaussToComplex (z (bit2 false true)) := by
      simp only [subG, gaussToComplex] at hd ⊢; push_cast at hd; linear_combination hd
    field_simp [hne]; linear_combination -hd'
  · have hd := gaussToComplex_div1pI (p := addG (z (bit2 true false)) (z (bit2 true true))) h11
    have hd' : gaussToComplex (div1pI (addG (z (bit2 true false)) (z (bit2 true true)))) *
        (1 + Complex.I) = gaussToComplex (z (bit2 true false)) +
        gaussToComplex (z (bit2 true true)) := by
      simp only [addG, gaussToComplex] at hd ⊢; push_cast at hd; linear_combination hd
    field_simp [hne]; linear_combination -hd'
  · have hd := gaussToComplex_div1pI (p := subG (z (bit2 true false)) (z (bit2 true true))) hsub11
    have hd' : gaussToComplex (div1pI (subG (z (bit2 true false)) (z (bit2 true true)))) *
        (1 + Complex.I) = gaussToComplex (z (bit2 true false)) -
        gaussToComplex (z (bit2 true true)) := by
      simp only [subG, gaussToComplex] at hd ⊢; push_cast at hd; linear_combination hd
    field_simp [hne]; linear_combination -hd'

/-- The 3-T step `(T 0) · cH` reducing a 2-even/2-odd Gaussian vector from `2^{k+1}` to `2^k`. -/
private theorem gauss_eval_cH_T0 (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ)
    (he00 : ((z (bit2 false false)).1 + (z (bit2 false false)).2) % 2 = 0)
    (he01 : ((z (bit2 false true)).1 + (z (bit2 false true)).2) % 2 = 0)
    (h11_re : ((z (bit2 true false)).1 + (z (bit2 true true)).1) % 2 = 0)
    (h11_im : ((z (bit2 true false)).2 + (z (bit2 true true)).2) % 2 = 0) :
    (controlledHCircuit.append (LayeredCircuit.single (CliffordTGate.t 0))).eval
        (vecOfGauss (k + 1) z) =
      Complex.exp (Complex.I * ((π : ℂ) / 4)) •
        vecOfGauss k (fun x ↦
          if x 0 then
            let p := z (bit2 true false)
            let q := z (bit2 true true)
            if x 1 then div2 (subG p q) else div2 (addG p q)
          else div1pI (z x)) := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [LayeredCircuit.eval_append, vecOfGauss_eq_sum, map_sum, map_sum]
  simp_rw [map_smul, controlledHCircuit_eval_ket]
  ext y
  simp only [vecOfGauss, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [sum_fin2_bool, fin2_bool_eq_bit2 y]
  have hneq : ∀ a b c d : Bool, (bit2 a b = bit2 c d) ↔ (a = c ∧ b = d) := fun a b c d ↦ by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hsub11_re : ((z (bit2 true false)).1 - (z (bit2 true true)).1) % 2 = 0 := by omega
  have hsub11_im : ((z (bit2 true false)).2 - (z (bit2 true true)).2) % 2 = 0 := by omega
  simp only [bit2_zero, bit2_one, Bool.false_eq_true, ↓reduceIte, update_bit2_one,
    map_smul, map_add, LayeredCircuit.eval_single, CliffordTGate.eval_t_ket,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply,
    pow_succ, Complex.ofReal_inv]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp only [hneq, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
      ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  · rw [omega_eq_one_add_I_div_sqrt2]
    have hd := gaussToComplex_div1pI he00
    field_simp [hne]; linear_combination -hd
  · rw [omega_eq_one_add_I_div_sqrt2]
    have hd := gaussToComplex_div1pI he01
    field_simp [hne]; linear_combination -hd
  · have hdiv := gaussToComplex_div2 (p := addG (z (bit2 true false)) (z (bit2 true true)))
      h11_re h11_im
    have h2eq : (2 : ℂ) * gaussToComplex (div2 (addG (z (bit2 true false)) (z (bit2 true true)))) =
        gaussToComplex (z (bit2 true false)) + gaussToComplex (z (bit2 true true)) := by
      simp only [gaussToComplex, addG] at hdiv ⊢; push_cast at hdiv; linear_combination hdiv
    field_simp [hne]
    linear_combination -h2eq -
      gaussToComplex (div2 (addG (z (bit2 true false)) (z (bit2 true true)))) * hsq
  · have hdiv := gaussToComplex_div2 (p := subG (z (bit2 true false)) (z (bit2 true true)))
      hsub11_re hsub11_im
    have h2eq : (2 : ℂ) * gaussToComplex (div2 (subG (z (bit2 true false)) (z (bit2 true true)))) =
        gaussToComplex (z (bit2 true false)) - gaussToComplex (z (bit2 true true)) := by
      simp only [gaussToComplex, subG] at hdiv ⊢; push_cast at hdiv; linear_combination hdiv
    field_simp [hne]
    linear_combination -h2eq -
      gaussToComplex (div2 (subG (z (bit2 true false)) (z (bit2 true true)))) * hsq

/-- Helper: 0-T 2-qubit Clifford circuit moving any 2-element subset of `{00,01,10,11}` to
`{10,11}`. -/
private theorem exists_clifford_perm_pair (p : (Fin 2 → Bool) → Bool)
    (hcnt : (if p (bit2 false false) then 1 else 0) + (if p (bit2 false true) then 1 else 0) +
      (if p (bit2 true false) then 1 else 0) + (if p (bit2 true true) then 1 else 0) = 2) :
    ∃ (C : LayeredCircuit 2) (σ : Equiv.Perm (Fin 2 → Bool)),
      C.tCount = 0 ∧ (∀ x, C.eval (ket x) = ket (σ x)) ∧
      p (σ.symm (bit2 false false)) = false ∧ p (σ.symm (bit2 false true)) = false ∧
      p (σ.symm (bit2 true false)) = true ∧ p (σ.symm (bit2 true true)) = true := by
  have hx0 : ∀ x : Fin 2 → Bool,
      (LayeredCircuit.single (CliffordTGate.x 0)).eval (ket x) =
        ket (fun i ↦ if i = 0 then !x 0 else x i) := fun x ↦ by
    rw [LayeredCircuit.eval_single, CliffordTGate.eval_x_ket]
    congr 1; funext i; fin_cases i <;> simp [Function.update]
  have hsw : ∀ x : Fin 2 → Bool,
      swapCircuit.eval (ket x) = ket (fun i ↦ if i = 0 then x 1 else x 0) := fun x ↦ by
    rw [swapCircuit_eval_ket]
  have hcn : ∀ x : Fin 2 → Bool,
      (LayeredCircuit.single (CliffordTGate.cnot 1 0 (by decide))).eval (ket x) =
        ket (fun i ↦ if i = 0 then x 0 ^^ x 1 else x 1) := fun x ↦ by
    rw [LayeredCircuit.eval_single, CliffordTGate.eval_cnot_ket]
    congr 1; funext i; fin_cases i <;> simp [Function.update]
  cases h00 : p (bit2 false false) <;> cases h01 : p (bit2 false true) <;>
    cases h10 : p (bit2 true false) <;> cases h11 : p (bit2 true true)
  all_goals simp only [h00, h01, h10, h11, Bool.false_eq_true, ↓reduceIte] at hcnt
  all_goals try omega
  · -- {10, 11}: identity
    exact ⟨LayeredCircuit.empty 2, Equiv.refl _, LayeredCircuit.tCount_empty,
      fun x ↦ LayeredCircuit.eval_empty (ket x), h00, h01, h10, h11⟩
  · -- {01, 11}: swap
    refine ⟨swapCircuit,
      ⟨fun x i ↦ if i = 0 then x 1 else x 0, fun x i ↦ if i = 0 then x 1 else x 0,
        fun x ↦ funext fun i ↦ by fin_cases i <;> rfl,
        fun x ↦ funext fun i ↦ by fin_cases i <;> rfl⟩,
      swapCircuit_tCount, hsw, ?_, ?_, ?_, ?_⟩
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 false false 1 else bit2 false false 0) =
        bit2 false false from funext fun i ↦ by fin_cases i <;> rfl] using h00
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 false true 1 else bit2 false true 0) =
        bit2 true false from funext fun i ↦ by fin_cases i <;> rfl] using h10
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 true false 1 else bit2 true false 0) =
        bit2 false true from funext fun i ↦ by fin_cases i <;> rfl] using h01
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 true true 1 else bit2 true true 0) =
        bit2 true true from funext fun i ↦ by fin_cases i <;> rfl] using h11
  · -- {01, 10}: CNOT(1, 0)
    refine ⟨LayeredCircuit.single (CliffordTGate.cnot 1 0 (by decide)),
      ⟨fun x i ↦ if i = 0 then x 0 ^^ x 1 else x 1, fun x i ↦ if i = 0 then x 0 ^^ x 1 else x 1,
        fun x ↦ funext fun i ↦ by fin_cases i <;> simp,
        fun x ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
      by simp, hcn, ?_, ?_, ?_, ?_⟩
    · convert h00 using 2; funext i; fin_cases i <;> rfl
    · convert h11 using 2; funext i; fin_cases i <;> rfl
    · convert h10 using 2; funext i; fin_cases i <;> rfl
    · convert h01 using 2; funext i; fin_cases i <;> rfl
  · -- {00, 11}: CNOT(1, 0) then X(0)
    refine ⟨(LayeredCircuit.single (CliffordTGate.cnot 1 0 (by decide))).append
        (LayeredCircuit.single (CliffordTGate.x 0)),
      ⟨fun x i ↦ if i = 0 then !(x 0 ^^ x 1) else x 1,
       fun x i ↦ if i = 0 then !(x 0 ^^ x 1) else x 1,
        fun x ↦ funext fun i ↦ by
          fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1],
        fun x ↦ funext fun i ↦ by
          fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]⟩,
      by simp, fun x ↦ by
        rw [LayeredCircuit.eval_append, hcn, hx0]; congr 1; funext i; fin_cases i <;> rfl,
      ?_, ?_, ?_, ?_⟩
    · convert h10 using 2; funext i; fin_cases i <;> rfl
    · convert h01 using 2; funext i; fin_cases i <;> rfl
    · convert h00 using 2; funext i; fin_cases i <;> rfl
    · convert h11 using 2; funext i; fin_cases i <;> rfl
  · -- {00, 10}: SWAP then X(0)
    refine ⟨swapCircuit.append (LayeredCircuit.single (CliffordTGate.x 0)),
      ⟨fun x i ↦ if i = 0 then !x 1 else x 0, fun x i ↦ if i = 0 then x 1 else !x 0,
        fun x ↦ funext fun i ↦ by fin_cases i <;> simp,
        fun x ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
      by simp [swapCircuit_tCount], fun x ↦ by
        rw [LayeredCircuit.eval_append, hsw, hx0]; congr 1; funext i; fin_cases i <;> rfl,
      ?_, ?_, ?_, ?_⟩
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 false false 1 else !bit2 false false 0) =
        bit2 false true from funext fun i ↦ by fin_cases i <;> rfl] using h01
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 false true 1 else !bit2 false true 0) =
        bit2 true true from funext fun i ↦ by fin_cases i <;> rfl] using h11
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 true false 1 else !bit2 true false 0) =
        bit2 false false from funext fun i ↦ by fin_cases i <;> rfl] using h00
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then bit2 true true 1 else !bit2 true true 0) =
        bit2 true false from funext fun i ↦ by fin_cases i <;> rfl] using h10
  · -- {00, 01}: X(0)
    refine ⟨LayeredCircuit.single (CliffordTGate.x 0),
      ⟨fun x i ↦ if i = 0 then !x 0 else x i, fun x i ↦ if i = 0 then !x 0 else x i,
        fun x ↦ funext fun i ↦ by fin_cases i <;> simp,
        fun x ↦ funext fun i ↦ by fin_cases i <;> simp⟩,
      by simp, hx0, ?_, ?_, ?_, ?_⟩
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then !bit2 false false 0 else bit2 false false i) =
        bit2 true false from funext fun i ↦ by fin_cases i <;> rfl] using h10
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then !bit2 false true 0 else bit2 false true i) =
        bit2 true true from funext fun i ↦ by fin_cases i <;> rfl] using h11
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then !bit2 true false 0 else bit2 true false i) =
        bit2 false false from funext fun i ↦ by fin_cases i <;> rfl] using h00
    · simpa [show (fun i : Fin 2 ↦ if i = 0 then !bit2 true true 0 else bit2 true true i) =
        bit2 false true from funext fun i ↦ by fin_cases i <;> rfl] using h01

/-- Core reduction step when `z 00, z 01` are even mod `1+i` and `z 10, z 11` are odd mod `1+i`:
reduces `∑ gaussNorm = 2^{k+1}` to `2^k` in `≤ 3` T-gates. -/
private theorem gauss_reduce_two_odd {k : ℕ} (z : (Fin 2 → Bool) → ℤ × ℤ)
    (hnorm : (∑ x : Fin 2 → Bool, gaussNorm (z x)) = 2 ^ (k + 1))
    (he00 : ((z (bit2 false false)).1 + (z (bit2 false false)).2) % 2 = 0)
    (he01 : ((z (bit2 false true)).1 + (z (bit2 false true)).2) % 2 = 0)
    (ho10 : ((z (bit2 true false)).1 + (z (bit2 true false)).2) % 2 = 1)
    (ho11 : ((z (bit2 true true)).1 + (z (bit2 true true)).2) % 2 = 1) :
    ∃ (C : LayeredCircuit 2) (z' : (Fin 2 → Bool) → ℤ × ℤ) (ph : ℂ),
      ‖ph‖ = 1 ∧ C.tCount ≤ 3 ∧
      (∑ x : Fin 2 → Bool, gaussNorm (z' x)) = 2 ^ k ∧
      C.eval (vecOfGauss (k + 1) z) = ph • vecOfGauss k z' := by
  have hstep : ∀ (w : (Fin 2 → Bool) → ℤ × ℤ),
      (∑ x, gaussNorm (w x)) = 2 ^ (k + 1) →
      ((w (bit2 false false)).1 + (w (bit2 false false)).2) % 2 = 0 →
      ((w (bit2 false true)).1 + (w (bit2 false true)).2) % 2 = 0 →
      ((w (bit2 true false)).1 + (w (bit2 true true)).1) % 2 = 0 →
      ((w (bit2 true false)).2 + (w (bit2 true true)).2) % 2 = 0 →
      ∃ (C : LayeredCircuit 2) (z' : (Fin 2 → Bool) → ℤ × ℤ) (ph : ℂ),
        ‖ph‖ = 1 ∧ C.tCount ≤ 3 ∧ (∑ x, gaussNorm (z' x)) = 2 ^ k ∧
        C.eval (vecOfGauss (k + 1) w) = ph • vecOfGauss k z' := by
    intro w hwn hwe00 hwe01 hw11_re hw11_im
    refine ⟨controlledHCircuit.append (LayeredCircuit.single (CliffordTGate.t 0)),
      fun x ↦ if x 0 then
        (if x 1 then div2 (subG (w (bit2 true false)) (w (bit2 true true)))
         else div2 (addG (w (bit2 true false)) (w (bit2 true true))))
      else div1pI (w x),
      Complex.exp (Complex.I * ((π : ℂ) / 4)), norm_omega, ?_, ?_,
      gauss_eval_cH_T0 k w hwe00 hwe01 hw11_re hw11_im⟩
    · simp [controlledHCircuit_tCount]
    · rw [sum_fin2_bool] at hwn ⊢
      simp only [bit2_zero, bit2_one, Bool.false_eq_true, ↓reduceIte]
      have h00 := gaussNorm_div1pI hwe00
      have h01 := gaussNorm_div1pI hwe01
      have h1 := gaussNorm_div2_pair hw11_re hw11_im
      have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  by_cases hre : ((z (bit2 true false)).1 + (z (bit2 true true)).1) % 2 = 0
  · exact hstep z hnorm he00 he01 hre (by omega)
  · let w : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦ if x 1 then mulI (z x) else z x
    have hwn : (∑ x, gaussNorm (w x)) = 2 ^ (k + 1) := by
      rw [← hnorm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases hx1 : x 1 <;> simp [w, hx1, mulI, gaussNorm, add_comm]
    have hwe00 : ((w (bit2 false false)).1 + (w (bit2 false false)).2) % 2 = 0 := by
      simpa [w, bit2] using he00
    have hwe01 : ((w (bit2 false true)).1 + (w (bit2 false true)).2) % 2 = 0 := by
      simp only [w, bit2_one, ↓reduceIte, mulI]; omega
    have hw11_re : ((w (bit2 true false)).1 + (w (bit2 true true)).1) % 2 = 0 := by
      simp only [w, bit2_one, Bool.false_eq_true, ↓reduceIte, mulI]; omega
    have hw11_im : ((w (bit2 true false)).2 + (w (bit2 true true)).2) % 2 = 0 := by
      simp only [w, bit2_one, Bool.false_eq_true, ↓reduceIte, mulI]; omega
    obtain ⟨C, z', ph, hph, ht, hzn, hev⟩ := hstep w hwn hwe00 hwe01 hw11_re hw11_im
    refine ⟨(LayeredCircuit.single (CliffordTGate.s 1)).append C, z', ph, hph, ?_, hzn, ?_⟩
    · simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_single, CliffordTGate.isT_s,
        Bool.false_eq_true, ↓reduceIte, zero_add]; exact ht
    · rw [LayeredCircuit.eval_append, gauss_eval_s1]; exact hev

/-- **Exact two-qubit Gaussian-integer state synthesis**: every 2-qubit unit vector with
amplitudes in `ℤ[i] / (√2)^k` is prepared from `|00⟩` (up to global phase `ph`, `‖ph‖ = 1`)
by a Clifford+T circuit using at most `3 * k` T-gates. -/
theorem gauss_vec_prep (k : ℕ) (z : (Fin 2 → Bool) → ℤ × ℤ)
    (hnorm : (∑ x : Fin 2 → Bool, gaussNorm (z x)) = 2 ^ k) :
    ∃ (C : LayeredCircuit 2) (ph : ℂ),
      ‖ph‖ = 1 ∧ C.tCount ≤ 3 * k ∧ C.eval (ket (fun _ ↦ false)) = ph • vecOfGauss k z := by
  suffices hinv : ∀ k (z : (Fin 2 → Bool) → ℤ × ℤ),
      (∑ x : Fin 2 → Bool, gaussNorm (z x)) = 2 ^ k →
      ∃ (C : LayeredCircuit 2) (ph : ℂ),
        ‖ph‖ = 1 ∧ C.tCount ≤ 3 * k ∧ C.eval (vecOfGauss k z) = ph • ket (fun _ ↦ false) by
    obtain ⟨C, ph, hph, ht, hev⟩ := hinv k z hnorm
    refine ⟨C.dagger, star ph, by simpa using hph, by simpa using ht, ?_⟩
    have hmul : star ph * ph = 1 := by
      have h1 : Complex.normSq ph = 1 := by rw [← Complex.sq_norm, hph, one_pow]
      rw [mul_comm]; change ph * (starRingEnd ℂ) ph = 1; rw [Complex.mul_conj, h1]; norm_num
    calc C.dagger.eval (ket (fun _ ↦ false))
        = (star ph * ph) • C.dagger.eval (ket (fun _ ↦ false)) := by rw [hmul, one_smul]
      _ = star ph • C.dagger.eval (ph • ket (fun _ ↦ false)) := by rw [map_smul, smul_smul]
      _ = star ph • C.dagger.eval (C.eval (vecOfGauss k z)) := by rw [hev]
      _ = star ph • vecOfGauss k z := by rw [LayeredCircuit.eval_dagger_eval]
  intro k
  induction k with
  | zero =>
    intro z hnorm
    have hnonneg : ∀ x, 0 ≤ gaussNorm (z x) := fun x ↦ gaussNorm_nonneg (z x)
    rw [sum_fin2_bool, pow_zero] at hnorm
    have hex : ∃ x₀ : Fin 2 → Bool, gaussNorm (z x₀) = 1 ∧ ∀ x ≠ x₀, z x = (0, 0) := by
      have hzero : ∀ p : ℤ × ℤ, gaussNorm p = 0 → p = (0, 0) := fun p hp ↦ by
        unfold gaussNorm at hp
        have h1 : p.1 = 0 := by nlinarith
        have h2 : p.2 = 0 := by nlinarith
        exact Prod.ext h1 h2
      have h0 := hnonneg (bit2 false false)
      have h1 := hnonneg (bit2 false true)
      have h2 := hnonneg (bit2 true false)
      have h3 := hnonneg (bit2 true true)
      have hcases : (gaussNorm (z (bit2 false false)) = 1 ∧ gaussNorm (z (bit2 false true)) = 0 ∧
          gaussNorm (z (bit2 true false)) = 0 ∧ gaussNorm (z (bit2 true true)) = 0) ∨
        (gaussNorm (z (bit2 false false)) = 0 ∧ gaussNorm (z (bit2 false true)) = 1 ∧
          gaussNorm (z (bit2 true false)) = 0 ∧ gaussNorm (z (bit2 true true)) = 0) ∨
        (gaussNorm (z (bit2 false false)) = 0 ∧ gaussNorm (z (bit2 false true)) = 0 ∧
          gaussNorm (z (bit2 true false)) = 1 ∧ gaussNorm (z (bit2 true true)) = 0) ∨
        (gaussNorm (z (bit2 false false)) = 0 ∧ gaussNorm (z (bit2 false true)) = 0 ∧
          gaussNorm (z (bit2 true false)) = 0 ∧ gaussNorm (z (bit2 true true)) = 1) := by omega
      rcases hcases with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
      · refine ⟨bit2 false false, ha, fun x hx ↦ hzero _ ?_⟩
        rw [fin2_bool_eq_bit2 x] at hx ⊢
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp only [hx0, hx1] at hx ⊢ <;>
          first | exact (hx rfl).elim | assumption
      · refine ⟨bit2 false true, hb, fun x hx ↦ hzero _ ?_⟩
        rw [fin2_bool_eq_bit2 x] at hx ⊢
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp only [hx0, hx1] at hx ⊢ <;>
          first | exact (hx rfl).elim | assumption
      · refine ⟨bit2 true false, hc, fun x hx ↦ hzero _ ?_⟩
        rw [fin2_bool_eq_bit2 x] at hx ⊢
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp only [hx0, hx1] at hx ⊢ <;>
          first | exact (hx rfl).elim | assumption
      · refine ⟨bit2 true true, hd, fun x hx ↦ hzero _ ?_⟩
        rw [fin2_bool_eq_bit2 x] at hx ⊢
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp only [hx0, hx1] at hx ⊢ <;>
          first | exact (hx rfl).elim | assumption
    obtain ⟨x₀, hx₀1, hx₀0⟩ := hex
    have hvec : vecOfGauss 0 z = gaussToComplex (z x₀) • ket x₀ := by
      rw [vecOfGauss_eq_sum, Finset.sum_eq_single x₀]
      · simp
      · intro x _ hne; simp [hx₀0 x hne, gaussToComplex]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hph : ‖gaussToComplex (z x₀)‖ = 1 := by
      have hsq : ‖gaussToComplex (z x₀)‖ ^ 2 = 1 := by
        rw [normSq_gaussToComplex, hx₀1]; norm_num
      nlinarith [norm_nonneg (gaussToComplex (z x₀))]
    let cx0 : LayeredCircuit 2 :=
      if x₀ 0 then LayeredCircuit.single (CliffordTGate.x 0) else LayeredCircuit.empty 2
    let cx1 : LayeredCircuit 2 :=
      if x₀ 1 then LayeredCircuit.single (CliffordTGate.x 1) else LayeredCircuit.empty 2
    refine ⟨cx0.append cx1, gaussToComplex (z x₀), hph, ?_, ?_⟩
    · simp only [cx0, cx1, LayeredCircuit.tCount_append]
      split_ifs <;> simp
    · rw [hvec, map_smul, LayeredCircuit.eval_append]
      congr 1
      have h1 : cx0.eval (ket x₀) = ket (Function.update x₀ 0 false) := by
        simp only [cx0]
        cases hx : x₀ 0
        · simp only [Bool.false_eq_true, ↓reduceIte, LayeredCircuit.eval_empty]
          congr 1; funext i; fin_cases i <;> simp [Function.update, hx]
        · simp only [↓reduceIte, LayeredCircuit.eval_single, CliffordTGate.eval_x_ket, hx,
            Bool.not_true]
      rw [h1]
      simp only [cx1]
      cases hx : x₀ 1
      · simp only [Bool.false_eq_true, ↓reduceIte, LayeredCircuit.eval_empty]
        congr 1; funext i; fin_cases i <;> simp [Function.update, hx]
      · simp only [↓reduceIte, LayeredCircuit.eval_single, CliffordTGate.eval_x_ket,
          Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), hx, Bool.not_true]
        congr 1; funext i; fin_cases i <;> simp [Function.update]
  | succ k ih =>
    intro z hnorm
    let odd (x : Fin 2 → Bool) : Bool := decide (((z x).1 + (z x).2) % 2 ≠ 0)
    have hsum_mod : (∑ x : Fin 2 → Bool, gaussNorm (z x)) % 2 = 0 := by
      rw [hnorm, pow_succ]; omega
    have hpar_eq : ∀ x, (if odd x then (1 : ℤ) else 0) = ((z x).1 + (z x).2) % 2 := fun x ↦ by
      simp only [odd, decide_eq_true_eq]; split_ifs with h <;> omega
    have hcnt_even : ((if odd (bit2 false false) then 1 else 0) +
        (if odd (bit2 false true) then 1 else 0) +
        (if odd (bit2 true false) then 1 else 0) +
        (if odd (bit2 true true) then 1 else 0)) % 2 = 0 := by
      rw [sum_fin2_bool] at hsum_mod
      have := gaussNorm_parity (z (bit2 false false))
      have := gaussNorm_parity (z (bit2 false true))
      have := gaussNorm_parity (z (bit2 true false))
      have := gaussNorm_parity (z (bit2 true true))
      have hp0 := hpar_eq (bit2 false false)
      have hp1 := hpar_eq (bit2 false true)
      have hp2 := hpar_eq (bit2 true false)
      have hp3 := hpar_eq (bit2 true true)
      cases ho0 : odd (bit2 false false) <;> cases ho1 : odd (bit2 false true) <;>
        cases ho2 : odd (bit2 true false) <;> cases ho3 : odd (bit2 true true) <;>
        simp only [ho0, ho1, ho2, ho3, Bool.false_eq_true, ↓reduceIte] at hp0 hp1 hp2 hp3 ⊢ <;>
        omega
    set c : ℕ := (if odd (bit2 false false) then 1 else 0) +
        (if odd (bit2 false true) then 1 else 0) +
        (if odd (bit2 true false) then 1 else 0) +
        (if odd (bit2 true true) then 1 else 0)
    have hc_cases : c = 0 ∨ c = 2 ∨ c = 4 := by
      have hle : c ≤ 4 := by simp only [c]; split_ifs <;> omega
      omega
    rcases hc_cases with hc0 | hc2 | hc4
    · -- All 4 are even mod (1+i): divide by (1+i) with 0 T-gates!
      have hev_all : ∀ x, ((z x).1 + (z x).2) % 2 = 0 := fun x ↦ by
        have h0 : odd x = false := by
          rw [fin2_bool_eq_bit2 x]
          cases x 0 <;> cases x 1 <;> simp only [c] at hc0 <;> split_ifs at hc0 <;> try omega
          all_goals simp_all
        have := hpar_eq x; rw [h0] at this; simp at this; omega
      let z' : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦ div1pI (z x)
      have hz'n : (∑ x, gaussNorm (z' x)) = 2 ^ k := by
        have h2 : 2 * (∑ x, gaussNorm (z' x)) = ∑ x, gaussNorm (z x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ gaussNorm_div1pI (hev_all x)
        have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      have hscale : vecOfGauss (k + 1) z =
          Complex.exp (Complex.I * ((π : ℂ) / 4)) • vecOfGauss k z' := by
        ext y
        simp only [vecOfGauss, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          omega_eq_one_add_I_div_sqrt2, z', pow_succ]
        have hd := gaussToComplex_div1pI (hev_all y)
        have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        field_simp [hne]; linear_combination -hd
      obtain ⟨C, ph, hph, ht, hev⟩ := ih z' hz'n
      refine ⟨C, Complex.exp (Complex.I * ((π : ℂ) / 4)) * ph, ?_, by omega, ?_⟩
      · rw [norm_mul, norm_omega, hph, one_mul]
      · rw [hscale, map_smul, hev, smul_smul]
    · -- Exactly 2 are odd: permute to {10, 11}, then `gauss_reduce_two_odd` (≤ 3 T)!
      obtain ⟨P, σ, hPt, hPev, hp00, hp01, hp10, hp11⟩ := exists_clifford_perm_pair odd hc2
      let w : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦ z (σ.symm x)
      have hwn : (∑ x, gaussNorm (w x)) = 2 ^ (k + 1) := by
        rw [← hnorm]; exact Equiv.sum_comp σ.symm (fun x ↦ gaussNorm (z x))
      have he00 : ((w (bit2 false false)).1 + (w (bit2 false false)).2) % 2 = 0 := by
        have := hpar_eq (σ.symm (bit2 false false)); rw [hp00] at this; simpa [w] using this.symm
      have he01 : ((w (bit2 false true)).1 + (w (bit2 false true)).2) % 2 = 0 := by
        have := hpar_eq (σ.symm (bit2 false true)); rw [hp01] at this; simpa [w] using this.symm
      have ho10 : ((w (bit2 true false)).1 + (w (bit2 true false)).2) % 2 = 1 := by
        have := hpar_eq (σ.symm (bit2 true false)); rw [hp10] at this; simpa [w] using this.symm
      have ho11 : ((w (bit2 true true)).1 + (w (bit2 true true)).2) % 2 = 1 := by
        have := hpar_eq (σ.symm (bit2 true true)); rw [hp11] at this; simpa [w] using this.symm
      obtain ⟨R, z', ph₁, hph₁, hRt, hz'n, hRev⟩ :=
        gauss_reduce_two_odd w hwn he00 he01 ho10 ho11
      obtain ⟨C, ph₂, hph₂, hCt, hCev⟩ := ih z' hz'n
      refine ⟨(P.append R).append C, ph₁ * ph₂, ?_, ?_, ?_⟩
      · rw [norm_mul, hph₁, hph₂, one_mul]
      · simp only [LayeredCircuit.tCount_append, hPt, zero_add]; omega
      · rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append,
          vecOfGauss_eval_perm P σ hPev, hRev, map_smul, hCev, smul_smul]
    · -- All 4 are odd: classify by `re % 2`!
      have hodd_all : ∀ x, ((z x).1 + (z x).2) % 2 = 1 := fun x ↦ by
        have h1 : odd x = true := by
          rw [fin2_bool_eq_bit2 x]
          cases x 0 <;> cases x 1 <;> simp only [c] at hc4 <;> split_ifs at hc4 <;> omega
        have := hpar_eq x; rw [h1] at this; simp at this; omega
      let reOdd (x : Fin 2 → Bool) : Bool := decide ((z x).1 % 2 ≠ 0)
      set r : ℕ := (if reOdd (bit2 false false) then 1 else 0) +
          (if reOdd (bit2 false true) then 1 else 0) +
          (if reOdd (bit2 true false) then 1 else 0) +
          (if reOdd (bit2 true true) then 1 else 0)
      have hr_le : r ≤ 4 := by simp only [r]; split_ifs <;> omega
      have hre_eq : ∀ x, (if reOdd x then (1 : ℤ) else 0) = (z x).1 % 2 := fun x ↦ by
        simp only [reOdd, decide_eq_true_eq]; split_ifs with h <;> omega
      by_cases hr04 : r = 0 ∨ r = 4
      · -- All 4 have the same real parity: `H 1` reduces `k + 1 → k` in 0 T-gates!
        have hsame : ∀ a b, ((z a).1 + (z b).1) % 2 = 0 := fun a b ↦ by
          have ha : reOdd a = reOdd b := by
            rcases hr04 with hr0 | hr4
            · have hfa : ∀ x, reOdd x = false := fun x ↦ by
                rw [fin2_bool_eq_bit2 x]
                cases h0 : reOdd (bit2 false false) <;> cases h1 : reOdd (bit2 false true) <;>
                  cases h2 : reOdd (bit2 true false) <;> cases h3 : reOdd (bit2 true true) <;>
                  simp only [r, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hr0 <;>
                  try omega
                cases x 0 <;> cases x 1 <;> assumption
              rw [hfa a, hfa b]
            · have hta : ∀ x, reOdd x = true := fun x ↦ by
                rw [fin2_bool_eq_bit2 x]
                cases h0 : reOdd (bit2 false false) <;> cases h1 : reOdd (bit2 false true) <;>
                  cases h2 : reOdd (bit2 true false) <;> cases h3 : reOdd (bit2 true true) <;>
                  simp only [r, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte] at hr4 <;>
                  try omega
                cases x 0 <;> cases x 1 <;> assumption
              rw [hta a, hta b]
          have := hre_eq a; have := hre_eq b; rw [ha] at *; omega
        have h01_re := hsame (bit2 false false) (bit2 false true)
        have h01_im : ((z (bit2 false false)).2 + (z (bit2 false true)).2) % 2 = 0 := by
          have := hodd_all (bit2 false false); have := hodd_all (bit2 false true); omega
        have h11_re := hsame (bit2 true false) (bit2 true true)
        have h11_im : ((z (bit2 true false)).2 + (z (bit2 true true)).2) % 2 = 0 := by
          have := hodd_all (bit2 true false); have := hodd_all (bit2 true true); omega
        let z' : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦
          if x 1 then div2 (subG (z (Function.update x 1 false)) (z (Function.update x 1 true)))
          else div2 (addG (z (Function.update x 1 false)) (z (Function.update x 1 true)))
        have hz'n : (∑ x, gaussNorm (z' x)) = 2 ^ k := by
          rw [sum_fin2_bool] at hnorm ⊢
          have h01 := gaussNorm_div2_pair h01_re h01_im
          have h11 := gaussNorm_div2_pair h11_re h11_im
          have hu0 : Function.update (bit2 false false) 1 false = bit2 false false := by
            funext i; fin_cases i <;> rfl
          have hu1 : Function.update (bit2 false false) 1 true = bit2 false true := by
            funext i; fin_cases i <;> rfl
          have hu2 : Function.update (bit2 false true) 1 false = bit2 false false := by
            funext i; fin_cases i <;> rfl
          have hu3 : Function.update (bit2 false true) 1 true = bit2 false true := by
            funext i; fin_cases i <;> rfl
          have hu4 : Function.update (bit2 true false) 1 false = bit2 true false := by
            funext i; fin_cases i <;> rfl
          have hu5 : Function.update (bit2 true false) 1 true = bit2 true true := by
            funext i; fin_cases i <;> rfl
          have hu6 : Function.update (bit2 true true) 1 false = bit2 true false := by
            funext i; fin_cases i <;> rfl
          have hu7 : Function.update (bit2 true true) 1 true = bit2 true true := by
            funext i; fin_cases i <;> rfl
          simp only [z', bit2_one, Bool.false_eq_true, ↓reduceIte,
            hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
          have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        obtain ⟨C, ph, hph, hCt, hCev⟩ := ih z' hz'n
        refine ⟨(LayeredCircuit.single (CliffordTGate.h 1)).append C, ph, hph, ?_, ?_⟩
        · simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_single,
            CliffordTGate.isT_h, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
        · rw [LayeredCircuit.eval_append, gauss_eval_h1_div2 k z h01_re h01_im h11_re h11_im]
          exact hCev
      · by_cases hr2 : r = 2
        · -- 2 with `re` odd, 2 with `re` even: permute to `{10,11}`, then `H 1` (0 T)!
          obtain ⟨P, σ, hPt, hPev, hp00, hp01, hp10, hp11⟩ := exists_clifford_perm_pair reOdd hr2
          let w : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦ z (σ.symm x)
          have hwn : (∑ x, gaussNorm (w x)) = 2 ^ (k + 1) := by
            rw [← hnorm]; exact Equiv.sum_comp σ.symm (fun x ↦ gaussNorm (z x))
          have h01_re : ((w (bit2 false false)).1 + (w (bit2 false true)).1) % 2 = 0 := by
            have h1 := hre_eq (σ.symm (bit2 false false)); rw [hp00] at h1
            have h2 := hre_eq (σ.symm (bit2 false true)); rw [hp01] at h2
            simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; simp only [w]; omega
          have h01_im : ((w (bit2 false false)).2 + (w (bit2 false true)).2) % 2 = 0 := by
            have := hodd_all (σ.symm (bit2 false false))
            have := hodd_all (σ.symm (bit2 false true))
            have := h01_re; simp only [w] at this ⊢; omega
          have h11_re : ((w (bit2 true false)).1 + (w (bit2 true true)).1) % 2 = 0 := by
            have h1 := hre_eq (σ.symm (bit2 true false)); rw [hp10] at h1
            have h2 := hre_eq (σ.symm (bit2 true true)); rw [hp11] at h2
            simp only [↓reduceIte] at h1 h2; simp only [w]; omega
          have h11_im : ((w (bit2 true false)).2 + (w (bit2 true true)).2) % 2 = 0 := by
            have := hodd_all (σ.symm (bit2 true false)); have := hodd_all (σ.symm (bit2 true true))
            have := h11_re; simp only [w] at this ⊢; omega
          let z' : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦
            if x 1 then div2 (subG (w (Function.update x 1 false)) (w (Function.update x 1 true)))
            else div2 (addG (w (Function.update x 1 false)) (w (Function.update x 1 true)))
          have hz'n : (∑ x, gaussNorm (z' x)) = 2 ^ k := by
            rw [sum_fin2_bool] at hwn ⊢
            have h01 := gaussNorm_div2_pair h01_re h01_im
            have h11 := gaussNorm_div2_pair h11_re h11_im
            have hu0 : Function.update (bit2 false false) 1 false = bit2 false false := by
              funext i; fin_cases i <;> rfl
            have hu1 : Function.update (bit2 false false) 1 true = bit2 false true := by
              funext i; fin_cases i <;> rfl
            have hu2 : Function.update (bit2 false true) 1 false = bit2 false false := by
              funext i; fin_cases i <;> rfl
            have hu3 : Function.update (bit2 false true) 1 true = bit2 false true := by
              funext i; fin_cases i <;> rfl
            have hu4 : Function.update (bit2 true false) 1 false = bit2 true false := by
              funext i; fin_cases i <;> rfl
            have hu5 : Function.update (bit2 true false) 1 true = bit2 true true := by
              funext i; fin_cases i <;> rfl
            have hu6 : Function.update (bit2 true true) 1 false = bit2 true false := by
              funext i; fin_cases i <;> rfl
            have hu7 : Function.update (bit2 true true) 1 true = bit2 true true := by
              funext i; fin_cases i <;> rfl
            simp only [z', bit2_one, Bool.false_eq_true, ↓reduceIte,
              hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
            have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
          obtain ⟨C, ph, hph, hCt, hCev⟩ := ih z' hz'n
          refine ⟨(P.append (LayeredCircuit.single (CliffordTGate.h 1))).append C, ph, hph, ?_, ?_⟩
          · simp only [LayeredCircuit.tCount_append, hPt, LayeredCircuit.tCount_single,
              CliffordTGate.isT_h, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
          · rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append,
              vecOfGauss_eval_perm P σ hPev, gauss_eval_h1_div2 k w h01_re h01_im h11_re h11_im]
            exact hCev
        · -- `r = 1` or `r = 3`: flip by `X 0 / X 1` so unique odd-one-out is at `11`, apply `H 1`
          -- (`0` T) to get 2-even/2-odd, then `gauss_reduce_two_odd` (`≤ 3` T)!
          have hr13 : r = 1 ∨ r = 3 := by omega
          have hex_uniq : ∃ (a b : Bool),
              reOdd (bit2 a b) ≠ reOdd (bit2 (!a) b) ∧
              reOdd (bit2 (!a) b) = reOdd (bit2 (!a) (!b)) ∧
              reOdd (bit2 (!a) b) = reOdd (bit2 a (!b)) := by
            cases h00 : reOdd (bit2 false false) <;> cases h01 : reOdd (bit2 false true) <;>
              cases h10 : reOdd (bit2 true false) <;> cases h11 : reOdd (bit2 true true)
            all_goals simp only [r, h00, h01, h10, h11, Bool.false_eq_true, ↓reduceIte] at hr13
            all_goals try omega
            · exact ⟨true, true, by simp [h11, h01], by simp [h01, h00], by simp [h01, h10]⟩
            · exact ⟨true, false, by simp [h10, h00], by simp [h00, h01], by simp [h00, h11]⟩
            · exact ⟨false, true, by simp [h01, h11], by simp [h11, h10], by simp [h11, h00]⟩
            · exact ⟨false, false, by simp [h00, h10], by simp [h10, h11], by simp [h10, h01]⟩
            · exact ⟨false, false, by simp [h00, h10], by simp [h10, h11], by simp [h10, h01]⟩
            · exact ⟨false, true, by simp [h01, h11], by simp [h11, h10], by simp [h11, h00]⟩
            · exact ⟨true, false, by simp [h10, h00], by simp [h00, h01], by simp [h00, h11]⟩
            · exact ⟨true, true, by simp [h11, h01], by simp [h01, h00], by simp [h01, h10]⟩
          obtain ⟨a, b, hne1, heq2, heq3⟩ := hex_uniq
          -- Apply `X 0` if `!a` and `X 1` if `!b` so `(a, b)` moves to `(true, true)`.
          let σ : Equiv.Perm (Fin 2 → Bool) :=
            ⟨fun x i ↦ if i = 0 then (if a then x 0 else !x 0) else (if b then x 1 else !x 1),
             fun x i ↦ if i = 0 then (if a then x 0 else !x 0) else (if b then x 1 else !x 1),
             fun x ↦ funext fun i ↦ by fin_cases i <;> cases a <;> cases b <;> simp,
             fun x ↦ funext fun i ↦ by fin_cases i <;> cases a <;> cases b <;> simp⟩
          let P : LayeredCircuit 2 :=
            LayeredCircuit.append
              (if !a then LayeredCircuit.single (CliffordTGate.x 0) else LayeredCircuit.empty 2)
              (if !b then LayeredCircuit.single (CliffordTGate.x 1) else LayeredCircuit.empty 2)
          have hPt : P.tCount = 0 := by
            simp only [P, LayeredCircuit.tCount_append]
            cases a <;> cases b <;> simp
          have hPev : ∀ x, P.eval (ket x) = ket (σ x) := fun x ↦ by
            simp only [P, LayeredCircuit.eval_append]
            cases a <;> cases b <;>
              simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                LayeredCircuit.eval_empty, LayeredCircuit.eval_single, CliffordTGate.eval_x_ket] <;>
              congr 1 <;> funext i <;> fin_cases i <;> simp [σ, Function.update]
          let u : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦ z (σ.symm x)
          have hun : (∑ x, gaussNorm (u x)) = 2 ^ (k + 1) := by
            rw [← hnorm]; exact Equiv.sum_comp σ.symm (fun x ↦ gaussNorm (z x))
          have h00_s : σ.symm (bit2 false false) = bit2 (!a) (!b) := by
            funext i; fin_cases i <;> cases a <;> cases b <;> rfl
          have h01_s : σ.symm (bit2 false true) = bit2 (!a) b := by
            funext i; fin_cases i <;> cases a <;> cases b <;> rfl
          have h10_s : σ.symm (bit2 true false) = bit2 a (!b) := by
            funext i; fin_cases i <;> cases a <;> cases b <;> rfl
          have h11_s : σ.symm (bit2 true true) = bit2 a b := by
            funext i; fin_cases i <;> cases a <;> cases b <;> rfl
          have hu_odd : ∀ x, ((u x).1 + (u x).2) % 2 = 1 := fun x ↦ hodd_all (σ.symm x)
          have hu01_re : ((u (bit2 false false)).1 + (u (bit2 false true)).1) % 2 = 0 := by
            have h1 := hre_eq (σ.symm (bit2 false false))
            have h2 := hre_eq (σ.symm (bit2 false true))
            rw [h00_s, ← heq2] at h1; rw [h01_s] at h2; simp only [u, h00_s, h01_s]; omega
          have hu11_re : ((u (bit2 true false)).1 + (u (bit2 true true)).1) % 2 = 1 := by
            have h1 := hre_eq (σ.symm (bit2 true false))
            have h2 := hre_eq (σ.symm (bit2 true true))
            rw [h10_s, ← heq3] at h1; rw [h11_s] at h2
            simp only [u, h10_s, h11_s]
            cases hA : reOdd (bit2 a b) <;> cases hB : reOdd (bit2 (!a) b)
            · exact absurd (hA.trans hB.symm) hne1
            · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
            · simp only [hA, hB, Bool.false_eq_true, ↓reduceIte] at h1 h2; omega
            · exact absurd (hA.trans hB.symm) hne1
          have hu01_sum : ((u (bit2 false false)).1 + (u (bit2 false true)).1 +
              ((u (bit2 false false)).2 + (u (bit2 false true)).2)) % 2 = 0 := by
            have := hu_odd (bit2 false false); have := hu_odd (bit2 false true); omega
          have hu11_sum : ((u (bit2 true false)).1 + (u (bit2 true true)).1 +
              ((u (bit2 true false)).2 + (u (bit2 true true)).2)) % 2 = 0 := by
            have := hu_odd (bit2 true false); have := hu_odd (bit2 true true); omega
          let w : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦
            if x 1 then div1pI (subG (u (Function.update x 1 false)) (u (Function.update x 1 true)))
            else div1pI (addG (u (Function.update x 1 false)) (u (Function.update x 1 true)))
          have hwn : (∑ x, gaussNorm (w x)) = 2 ^ (k + 1) := by
            rw [sum_fin2_bool] at hun ⊢
            have h01a := gaussNorm_div1pI (p := addG (u (bit2 false false)) (u (bit2 false true)))
              hu01_sum
            have h01s := gaussNorm_div1pI (p := subG (u (bit2 false false)) (u (bit2 false true)))
              (by simp only [subG]; omega)
            have h11a := gaussNorm_div1pI (p := addG (u (bit2 true false)) (u (bit2 true true)))
              hu11_sum
            have h11s := gaussNorm_div1pI (p := subG (u (bit2 true false)) (u (bit2 true true)))
              (by simp only [subG]; omega)
            have hpar0 : gaussNorm (addG (u (bit2 false false)) (u (bit2 false true))) +
                gaussNorm (subG (u (bit2 false false)) (u (bit2 false true))) =
                2 * (gaussNorm (u (bit2 false false)) + gaussNorm (u (bit2 false true))) := by
              simp only [gaussNorm, addG, subG]; ring
            have hpar1 : gaussNorm (addG (u (bit2 true false)) (u (bit2 true true))) +
                gaussNorm (subG (u (bit2 true false)) (u (bit2 true true))) =
                2 * (gaussNorm (u (bit2 true false)) + gaussNorm (u (bit2 true true))) := by
              simp only [gaussNorm, addG, subG]; ring
            have hu0 : Function.update (bit2 false false) 1 false = bit2 false false := by
              funext i; fin_cases i <;> rfl
            have hu1 : Function.update (bit2 false false) 1 true = bit2 false true := by
              funext i; fin_cases i <;> rfl
            have hu2 : Function.update (bit2 false true) 1 false = bit2 false false := by
              funext i; fin_cases i <;> rfl
            have hu3 : Function.update (bit2 false true) 1 true = bit2 false true := by
              funext i; fin_cases i <;> rfl
            have hu4 : Function.update (bit2 true false) 1 false = bit2 true false := by
              funext i; fin_cases i <;> rfl
            have hu5 : Function.update (bit2 true false) 1 true = bit2 true true := by
              funext i; fin_cases i <;> rfl
            have hu6 : Function.update (bit2 true true) 1 false = bit2 true false := by
              funext i; fin_cases i <;> rfl
            have hu7 : Function.update (bit2 true true) 1 true = bit2 true true := by
              funext i; fin_cases i <;> rfl
            simp only [w, bit2_one, Bool.false_eq_true, ↓reduceIte,
              hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7]
            omega
          have hwe00 : ((w (bit2 false false)).1 + (w (bit2 false false)).2) % 2 = 0 := by
            have hu0 : Function.update (bit2 false false) 1 false = bit2 false false := by
              funext i; fin_cases i <;> rfl
            have hu1 : Function.update (bit2 false false) 1 true = bit2 false true := by
              funext i; fin_cases i <;> rfl
            simp only [w, bit2_one, Bool.false_eq_true, ↓reduceIte, hu0, hu1, div1pI, addG]
            have := hu_odd (bit2 false false); have := hu_odd (bit2 false true); omega
          have hwe01 : ((w (bit2 false true)).1 + (w (bit2 false true)).2) % 2 = 0 := by
            have hu2 : Function.update (bit2 false true) 1 false = bit2 false false := by
              funext i; fin_cases i <;> rfl
            have hu3 : Function.update (bit2 false true) 1 true = bit2 false true := by
              funext i; fin_cases i <;> rfl
            simp only [w, bit2_one, ↓reduceIte, hu2, hu3, div1pI, subG]
            have := hu_odd (bit2 false false); have := hu_odd (bit2 false true); omega
          have hwo10 : ((w (bit2 true false)).1 + (w (bit2 true false)).2) % 2 = 1 := by
            have hu4 : Function.update (bit2 true false) 1 false = bit2 true false := by
              funext i; fin_cases i <;> rfl
            have hu5 : Function.update (bit2 true false) 1 true = bit2 true true := by
              funext i; fin_cases i <;> rfl
            simp only [w, bit2_one, Bool.false_eq_true, ↓reduceIte, hu4, hu5, div1pI, addG]
            have := hu_odd (bit2 true false); have := hu_odd (bit2 true true); omega
          have hwo11 : ((w (bit2 true true)).1 + (w (bit2 true true)).2) % 2 = 1 := by
            have hu6 : Function.update (bit2 true true) 1 false = bit2 true false := by
              funext i; fin_cases i <;> rfl
            have hu7 : Function.update (bit2 true true) 1 true = bit2 true true := by
              funext i; fin_cases i <;> rfl
            simp only [w, bit2_one, ↓reduceIte, hu6, hu7, div1pI, subG]
            have := hu_odd (bit2 true false); have := hu_odd (bit2 true true); omega
          obtain ⟨R, z', ph₁, hph₁, hRt, hz'n, hRev⟩ :=
            gauss_reduce_two_odd w hwn hwe00 hwe01 hwo10 hwo11
          obtain ⟨C, ph₂, hph₂, hCt, hCev⟩ := ih z' hz'n
          refine ⟨((P.append (LayeredCircuit.single (CliffordTGate.h 1))).append R).append C,
            Complex.exp (Complex.I * ((π : ℂ) / 4)) * (ph₁ * ph₂), ?_, ?_, ?_⟩
          · rw [norm_mul, norm_omega, norm_mul, hph₁, hph₂, one_mul, one_mul]
          · simp only [LayeredCircuit.tCount_append, hPt, LayeredCircuit.tCount_single,
              CliffordTGate.isT_h, Bool.false_eq_true, ↓reduceIte, zero_add]; omega
          · rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append,
              LayeredCircuit.eval_append, vecOfGauss_eval_perm P σ hPev,
              gauss_eval_h1_div1pI (k + 1) u hu01_sum hu11_sum,
              map_smul, map_smul, hRev, map_smul, hCev, smul_smul, smul_smul, mul_assoc]


end Papers.arxiv_1812_00954
