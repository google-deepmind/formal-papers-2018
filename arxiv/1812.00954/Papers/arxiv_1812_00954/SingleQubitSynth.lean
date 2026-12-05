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

public import Papers.arxiv_1812_00954.GaussSynth
public import Papers.arxiv_1812_00954.SwapNetwork
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Single-Qubit Phase Synthesis and Fourier Resource State Preparation

This module formalizes unconditional `O(log(1/ε))`-T single-qubit synthesis and Fourier resource
state preparation from Appendix D.1–D.2 of Low, Kliuchnikov, and Schaeffer (`arXiv:1812.00954`,
`main.tex:669-760`) under standard Lean axioms (zero megatheorems).

## Main definitions

* `phaseState`: the two-qubit phase state `((|0⟩ + e^{i φ} |1⟩) / √2) ⊗ |0⟩`.
* `fourierState`: the `b`-qubit phase-gradient Fourier resource state
  `|ℱ_b⟩ = 2^{-b/2} ∑_{k=0}^{2^b-1} e^{-2πi k / 2^b} |k⟩` (`main.tex:723`).

## Main results

* `phaseState_approx_synthesis`: unconditional `O(log(1/ε))`-T synthesis of `phaseState φ`
  via Lagrange's four-square theorem (`Nat.sum_four_squares`) and `gauss_vec_prep`.
* `zRot_approx_synthesis`: unconditional `O(log(1/ε))`-T synthesis of `e^{i φ Z}` on `|ψ⟩ ⊗ |0⟩`
  with zero global-phase error via reflection conjugation.
* `fourierState_approx_synthesis`: prepares `|ℱ_b⟩ ⊗ |0⟩` to error `ε` using `1` reusable clean
  ancilla and `≤ b * (12 ⌈log₂(8b/ε)⌉ + 36)` T-gates (`main.tex:757`).
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex

/-! ### Unconditional `O(log(1/ε))` single-qubit phase-state & `e^{i φ Z}` synthesis -/

/-- Two-qubit phase state `((|0⟩ + e^{i φ} |1⟩) / √2) ⊗ |0⟩` (data on wire `0`, ancilla on `1`). -/
noncomputable def phaseState (φ : ℝ) : Qubits 2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (bit2 false false) +
    Complex.exp (Complex.I * (φ : ℂ)) • ket (bit2 true false))

private noncomputable def truncTowardZero (r : ℝ) : ℤ :=
  if 0 ≤ r then Int.floor r else -Int.floor (-r)

private theorem truncTowardZero_sq_le (r : ℝ) : ((truncTowardZero r : ℝ) ^ 2) ≤ r ^ 2 := by
  unfold truncTowardZero
  split_ifs with h
  · have h1 : (0 : ℝ) ≤ (Int.floor r : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr h
    have h2 : (Int.floor r : ℝ) ≤ r := Int.floor_le r
    nlinarith
  · push Not at h
    have h1 : (0 : ℝ) ≤ (Int.floor (-r) : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (by linarith)
    have h2 : (Int.floor (-r) : ℝ) ≤ -r := Int.floor_le (-r)
    push_cast
    nlinarith

private theorem abs_sub_truncTowardZero_le_one (r : ℝ) : |r - (truncTowardZero r : ℝ)| ≤ 1 := by
  unfold truncTowardZero
  split_ifs with h
  · have h1 := Int.floor_le r
    have h2 := Int.lt_floor_add_one r
    rw [abs_le]; constructor <;> linarith
  · have h1 := Int.floor_le (-r)
    have h2 := Int.lt_floor_add_one (-r)
    push_cast
    rw [abs_le]; constructor <;> linarith

private theorem truncTowardZero_sq_ge (r : ℝ) :
    r ^ 2 - 2 * |r| ≤ (truncTowardZero r : ℝ) ^ 2 := by
  have h1 := abs_sub_truncTowardZero_le_one r
  have h2 : |r| - 1 ≤ |(truncTowardZero r : ℝ)| := by
    have := abs_sub_abs_le_abs_sub r (truncTowardZero r : ℝ)
    linarith
  by_cases hr : 1 ≤ |r|
  · have hsq : (|r| - 1) ^ 2 ≤ |(truncTowardZero r : ℝ)| ^ 2 := by nlinarith
    rw [sq_abs] at hsq
    nlinarith [sq_abs r]
  · have : r ^ 2 - 2 * |r| ≤ 0 := by rw [← sq_abs r]; nlinarith [abs_nonneg r]
    linarith [sq_nonneg (truncTowardZero r : ℝ)]

/-- **Unconditional `O(log(1/ε))`-T synthesis of `phaseState φ`** (1 clean ancilla, zero
megatheorems): prepares `ph • phaseState φ` (`‖ph‖ = 1`) to `L²` error `≤ ε` using at most
`12 * Nat.clog 2 (Nat.ceil (8 / ε)) + 36` T-gates. -/
theorem phaseState_approx_synthesis (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : LayeredCircuit 2) (ph : ℂ),
      ‖ph‖ = 1 ∧
      C.tCount ≤ 12 * Nat.clog 2 (Nat.ceil (8 / ε)) + 36 ∧
      ‖C.eval (ket (fun _ ↦ false)) - ph • phaseState φ‖ ≤ ε := by
  set t : ℕ := Nat.clog 2 (Nat.ceil (8 / ε))
  set m : ℕ := 2 * t + 6
  set M : ℝ := (2 : ℝ) ^ m
  have hMpos : 0 < M := by positivity
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let a0 : ℤ := truncTowardZero (M / Real.sqrt 2)
  let a1 : ℤ := truncTowardZero (M * Real.cos φ / Real.sqrt 2)
  let b1 : ℤ := truncTowardZero (M * Real.sin φ / Real.sqrt 2)
  have ha0_sq : (a0 : ℝ) ^ 2 ≤ M ^ 2 / 2 := by
    calc (a0 : ℝ) ^ 2 ≤ (M / Real.sqrt 2) ^ 2 := truncTowardZero_sq_le _
      _ = M ^ 2 / 2 := by rw [div_pow, hsq2_sq]
  have hab1_sq : (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2 ≤ M ^ 2 / 2 := by
    have h1 := truncTowardZero_sq_le (M * Real.cos φ / Real.sqrt 2)
    have h2 := truncTowardZero_sq_le (M * Real.sin φ / Real.sqrt 2)
    have hcs := Real.cos_sq_add_sin_sq φ
    calc (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2
        ≤ (M * Real.cos φ / Real.sqrt 2) ^ 2 + (M * Real.sin φ / Real.sqrt 2) ^ 2 := by linarith
      _ = (M ^ 2 / 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by rw [div_pow, div_pow, hsq2_sq]; ring
      _ = M ^ 2 / 2 := by rw [hcs, mul_one]
  have hle_int : a0 ^ 2 + (a1 ^ 2 + b1 ^ 2) ≤ (2 : ℤ) ^ (2 * m) := by
    have hr : ((a0 ^ 2 + (a1 ^ 2 + b1 ^ 2) : ℤ) : ℝ) ≤ (((2 : ℤ) ^ (2 * m) : ℤ) : ℝ) := by
      have hM2 : M ^ 2 = (2 : ℝ) ^ (2 * m) := by
        simp only [M]; rw [← pow_mul, mul_comm]
      push_cast; linarith
    exact_mod_cast hr
  set R : ℕ := ((2 : ℤ) ^ (2 * m) - (a0 ^ 2 + a1 ^ 2 + b1 ^ 2)).toNat
  have hR_eq : (R : ℤ) = (2 : ℤ) ^ (2 * m) - (a0 ^ 2 + a1 ^ 2 + b1 ^ 2) :=
    Int.toNat_of_nonneg (by omega)
  obtain ⟨c0, c1, d0, d1, h4sq⟩ := Nat.sum_four_squares R
  let z : (Fin 2 → Bool) → ℤ × ℤ := fun x ↦
    if x 0 then (if x 1 then ((d0 : ℤ), (d1 : ℤ)) else (a1, b1))
    else (if x 1 then ((c0 : ℤ), (c1 : ℤ)) else (a0, 0))
  have hznorm : (∑ x : Fin 2 → Bool, gaussNorm (z x)) = (2 : ℤ) ^ (2 * m) := by
    rw [sum_fin2_bool]
    simp only [z, bit2_zero, bit2_one, Bool.false_eq_true, ↓reduceIte, gaussNorm_eq]
    have h4z : (c0 : ℤ) ^ 2 + (c1 : ℤ) ^ 2 + (d0 : ℤ) ^ 2 + (d1 : ℤ) ^ 2 = (R : ℤ) := by
      exact_mod_cast h4sq
    linarith
  obtain ⟨C, ph, hph, hCt, hCev⟩ := gauss_vec_prep (2 * m) z hznorm
  refine ⟨C, ph, hph, by omega, ?_⟩
  rw [hCev, ← smul_sub, norm_smul, hph, one_mul]
  -- Bound `‖vecOfGauss (2 * m) z - phaseState φ‖ ^ 2 ≤ ε ^ 2`.
  have hsq2_pow : ((Real.sqrt 2 : ℂ) ^ (2 * m)) = (M : ℂ) := by
    rw [pow_mul]
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2_sq
    rw [h2]; simp [M]
  have herr_sq : ‖vecOfGauss (2 * m) z - phaseState φ‖ ^ 2 ≤ 16 / M := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [sum_fin2_bool]
    have h00_err :
        ‖(vecOfGauss (2 * m) z - phaseState φ).ofLp (bit2 false false)‖ ^ 2 ≤ 1 / M ^ 2 := by
      have hval : (vecOfGauss (2 * m) z - phaseState φ).ofLp (bit2 false false) =
          (((a0 : ℝ) - M / Real.sqrt 2) / M : ℝ) := by
        simp only [vecOfGauss_apply, phaseState, z, bit2_zero, bit2_one, Bool.false_eq_true,
          ↓reduceIte,
          hsq2_pow, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, gaussToComplex_eq]
        have hne_b : bit2 false false ≠ bit2 true false := fun h ↦ by
          have := congrFun h 0; simp [bit2_apply] at this
        simp only [hne_b, ↓reduceIte, mul_zero, add_zero, mul_one, Int.cast_zero, zero_mul]
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
        have hsqne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hsq2_pos.ne'
        push_cast; field_simp [hMne, hsqne]
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hMpos, div_pow]
      have habs : |(a0 : ℝ) - M / Real.sqrt 2| ≤ 1 := by
        rw [abs_sub_comm]; exact abs_sub_truncTowardZero_le_one _
      have hsq1 : |(a0 : ℝ) - M / Real.sqrt 2| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg ((a0 : ℝ) - M / Real.sqrt 2)]
      exact div_le_div_of_nonneg_right hsq1 (by positivity)
    have h10_err :
        ‖(vecOfGauss (2 * m) z - phaseState φ).ofLp (bit2 true false)‖ ^ 2 ≤ 2 / M ^ 2 := by
      have hval : (vecOfGauss (2 * m) z - phaseState φ).ofLp (bit2 true false) =
          (((a1 : ℝ) - M * Real.cos φ / Real.sqrt 2) / M : ℝ) +
          (((b1 : ℝ) - M * Real.sin φ / Real.sqrt 2) / M : ℝ) * Complex.I := by
        simp only [vecOfGauss_apply, phaseState, z, bit2_zero, bit2_one, Bool.false_eq_true,
          ↓reduceIte,
          hsq2_pow, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, gaussToComplex_eq]
        have hne_b : bit2 true false ≠ bit2 false false := fun h ↦ by
          have := congrFun h 0; simp [bit2_apply] at this
        simp only [hne_b, ↓reduceIte, zero_add, mul_one]
        have hexp : Complex.exp (Complex.I * (φ : ℂ)) =
            (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
          rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; rfl
        rw [hexp]
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
        have hsqne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hsq2_pos.ne'
        push_cast; field_simp [hMne, hsqne]; ring
      rw [hval, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      have ha1 : |(a1 : ℝ) - M * Real.cos φ / Real.sqrt 2| ≤ 1 := by
        rw [abs_sub_comm]; exact abs_sub_truncTowardZero_le_one _
      have hb1 : |(b1 : ℝ) - M * Real.sin φ / Real.sqrt 2| ≤ 1 := by
        rw [abs_sub_comm]; exact abs_sub_truncTowardZero_le_one _
      have ha1s : ((a1 : ℝ) - M * Real.cos φ / Real.sqrt 2) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((a1 : ℝ) - M * Real.cos φ / Real.sqrt 2)]
      have hb1s : ((b1 : ℝ) - M * Real.sin φ / Real.sqrt 2) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((b1 : ℝ) - M * Real.sin φ / Real.sqrt 2)]
      have hring : (((a1 : ℝ) - M * Real.cos φ / Real.sqrt 2) / M) *
            (((a1 : ℝ) - M * Real.cos φ / Real.sqrt 2) / M) +
            (((b1 : ℝ) - M * Real.sin φ / Real.sqrt 2) / M) *
            (((b1 : ℝ) - M * Real.sin φ / Real.sqrt 2) / M) =
            (((a1 : ℝ) - M * Real.cos φ / Real.sqrt 2) ^ 2 +
              ((b1 : ℝ) - M * Real.sin φ / Real.sqrt 2) ^ 2) / M ^ 2 := by ring
      rw [hring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h01_err : ‖(vecOfGauss (2 * m) z - phaseState φ).ofLp (bit2 false true)‖ ^ 2 =
        ((c0 : ℝ) ^ 2 + (c1 : ℝ) ^ 2) / M ^ 2 := by
      have hne1 : bit2 false true ≠ bit2 false false := fun h ↦ by
        have := congrFun h 1; simp [bit2_apply] at this
      have hne2 : bit2 false true ≠ bit2 true false := fun h ↦ by
        have := congrFun h 1; simp [bit2_apply] at this
      simp only [vecOfGauss_apply, phaseState, z, bit2_zero, bit2_one, Bool.false_eq_true,
        ↓reduceIte,
        hsq2_pow, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, hne1, hne2, mul_zero, add_zero,
        sub_zero, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
      rw [normSq_gaussToComplex]; simp [gaussNorm_eq]
    have h11_err : ‖(vecOfGauss (2 * m) z - phaseState φ).ofLp (bit2 true true)‖ ^ 2 =
        ((d0 : ℝ) ^ 2 + (d1 : ℝ) ^ 2) / M ^ 2 := by
      have hne1 : bit2 true true ≠ bit2 false false := fun h ↦ by
        have := congrFun h 1; simp [bit2_apply] at this
      have hne2 : bit2 true true ≠ bit2 true false := fun h ↦ by
        have := congrFun h 1; simp [bit2_apply] at this
      simp only [vecOfGauss_apply, phaseState, z, bit2_zero, bit2_one, ↓reduceIte,
        hsq2_pow, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.sub_apply,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, hne1, hne2, mul_zero, add_zero,
        sub_zero, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
      rw [normSq_gaussToComplex]; simp [gaussNorm_eq]
    have hR_le : (R : ℝ) ≤ 6 * M := by
      have hRr : (R : ℝ) = M ^ 2 - ((a0 : ℝ) ^ 2 + (a1 : ℝ) ^ 2 + (b1 : ℝ) ^ 2) := by
        have hM2 : M ^ 2 = (2 : ℝ) ^ (2 * m) := by simp only [M]; rw [← pow_mul, mul_comm]
        have hRz : (R : ℝ) = ((2 : ℤ) ^ (2 * m) - (a0 ^ 2 + a1 ^ 2 + b1 ^ 2) : ℤ) := by
          exact_mod_cast hR_eq
        push_cast at hRz; linarith
      have ha0_sq_lb : M ^ 2 / 2 - 2 * M ≤ (a0 : ℝ) ^ 2 := by
        have h0 := truncTowardZero_sq_ge (M / Real.sqrt 2)
        have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hdiv : |M / Real.sqrt 2| ≤ M := by
          rw [abs_of_pos (by positivity)]; exact div_le_self hMpos.le h1
        have hsq : (M / Real.sqrt 2) ^ 2 = M ^ 2 / 2 := by rw [div_pow, hsq2_sq]
        linarith
      have h1_lb := truncTowardZero_sq_ge (M * Real.cos φ / Real.sqrt 2)
      have h2_lb := truncTowardZero_sq_ge (M * Real.sin φ / Real.sqrt 2)
      have hcos_le : |M * Real.cos φ / Real.sqrt 2| ≤ M := by
        rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hsq2_pos]
        have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hc : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
        calc M * |Real.cos φ| / Real.sqrt 2 ≤ M * 1 / 1 :=
              div_le_div₀ (by positivity) (by nlinarith) (by norm_num) h1
          _ = M := by ring
      have hsin_le : |M * Real.sin φ / Real.sqrt 2| ≤ M := by
        rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hsq2_pos]
        have h1 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hs : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one φ
        calc M * |Real.sin φ| / Real.sqrt 2 ≤ M * 1 / 1 :=
              div_le_div₀ (by positivity) (by nlinarith) (by norm_num) h1
          _ = M := by ring
      have hcs : (M * Real.cos φ / Real.sqrt 2) ^ 2 + (M * Real.sin φ / Real.sqrt 2) ^ 2 =
          M ^ 2 / 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, hsq2_sq]
        have := Real.cos_sq_add_sin_sq φ
        calc M ^ 2 * Real.cos φ ^ 2 / 2 + M ^ 2 * Real.sin φ ^ 2 / 2
            = (M ^ 2 / 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = M ^ 2 / 2 := by rw [this, mul_one]
      linarith
    have h4r : (c0 : ℝ) ^ 2 + (c1 : ℝ) ^ 2 + (d0 : ℝ) ^ 2 + (d1 : ℝ) ^ 2 = (R : ℝ) := by
      exact_mod_cast h4sq
    rw [h01_err, h11_err]
    have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hcomb : ((c0 : ℝ) ^ 2 + (c1 : ℝ) ^ 2) / M ^ 2 + ((d0 : ℝ) ^ 2 + (d1 : ℝ) ^ 2) / M ^ 2 =
        (R : ℝ) / M ^ 2 := by rw [← add_div, ← h4r]; ring
    have hsum_le : 1 / M ^ 2 + 2 / M ^ 2 + (R : ℝ) / M ^ 2 ≤ 16 / M := by
      have hnum : 1 + 2 + (R : ℝ) ≤ 16 * M := by linarith
      calc 1 / M ^ 2 + 2 / M ^ 2 + (R : ℝ) / M ^ 2
          = (1 + 2 + (R : ℝ)) / M ^ 2 := by ring
        _ ≤ (16 * M) / M ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 16 / M := by field_simp [hMpos.ne']
    linarith
  have hM_ge : 16 / M ≤ ε ^ 2 := by
    have hceil : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil (8 / ε)
    have hpow_t : (Nat.ceil (8 / ε) : ℝ) ≤ (2 : ℝ) ^ t := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (Nat.ceil (8 / ε))
    have h2t : 8 / ε ≤ (2 : ℝ) ^ t := le_trans hceil hpow_t
    have hM_eq : M = 64 * ((2 : ℝ) ^ t) ^ 2 := by
      simp only [M, m]; rw [pow_add, mul_comm 2 t, pow_mul]; norm_num; ring
    have hM_lb : 64 * (8 / ε) ^ 2 ≤ M := by
      have hsq : (8 / ε) ^ 2 ≤ ((2 : ℝ) ^ t) ^ 2 := by
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hε.le]
      rw [hM_eq]; linarith
    rw [div_le_iff₀ hMpos]
    have hsq_pos : 64 * (8 / ε) ^ 2 * ε ^ 2 = 4096 := by field_simp [hε.ne']; ring
    nlinarith
  have hsq_le : ‖vecOfGauss (2 * m) z - phaseState φ‖ ^ 2 ≤ ε ^ 2 := le_trans herr_sq hM_ge
  nlinarith [norm_nonneg (vecOfGauss (2 * m) z - phaseState φ)]

/-- **Unconditional `O(log(1/ε))`-T single-qubit `e^{i φ Z}` synthesis** (`Kliuchnikov2013Ancilla`,
Appendix D.1 `main.tex:709`): using 1 clean ancilla and `≤ 24 ⌈log₂(32/ε)⌉ + 72` T-gates,
realizes `(e^{i φ Z} |ψ⟩) ⊗ |0⟩` with zero global phase error to precision `ε`. -/
theorem zRot_approx_synthesis (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : LayeredCircuit 2),
      C.tCount ≤ 24 * Nat.clog 2 (Nat.ceil (32 / ε)) + 72 ∧
      ∀ (a b : ℂ), ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ 1 →
        ‖C.eval (a • ket (bit2 false false) + b • ket (bit2 true false)) -
          ((a * Complex.exp (Complex.I * (φ : ℂ))) • ket (bit2 false false) +
           (b * Complex.exp (-(Complex.I * (φ : ℂ)))) • ket (bit2 true false))‖ ≤ ε := by
  obtain ⟨A, ph, hph, hAt, hAerr⟩ :=
    phaseState_approx_synthesis (φ + π) (show 0 < ε / 4 by linarith)
  have hdiv : 8 / (ε / 4) = 32 / ε := by ring
  rw [hdiv] at hAt
  -- Reflection about `|00⟩`: `R₀ = (X 0 · X 1) · CZ · (X 0 · X 1)` (`0` T-gates).
  let r0 : LayeredCircuit 2 :=
    LayeredCircuit.appendList
      [LayeredCircuit.single (CliffordTGate.x 0),
       LayeredCircuit.single (CliffordTGate.x 1),
       czCircuit,
       LayeredCircuit.single (CliffordTGate.x 0),
       LayeredCircuit.single (CliffordTGate.x 1)]
  let C : LayeredCircuit 2 :=
    LayeredCircuit.appendList [A.dagger, r0, A, LayeredCircuit.single (CliffordTGate.x 0)]
  refine ⟨C, ?_, ?_⟩
  · have hr0t : r0.tCount = 0 := by
      simp [r0, czCircuit_tCount]
    simp only [C, LayeredCircuit.tCount_appendList, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, LayeredCircuit.tCount_dagger, hr0t, LayeredCircuit.tCount_single,
      CliffordTGate.isT_x, Bool.false_eq_true, ↓reduceIte]
    omega
  · intro a b hab
    set ψ : Qubits 2 := a • ket (bit2 false false) + b • ket (bit2 true false)
    set w : Qubits 2 := ph • phaseState (φ + π)
    set v : Qubits 2 := A.eval (ket (fun _ ↦ false))
    have hψ_norm : ‖ψ‖ ≤ 1 := by
      have hsq : ‖ψ‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
        have hne : ∀ x y z t : Bool, (bit2 x y = bit2 z t) ↔ (x = z ∧ y = t) := fun x y z t ↦ by
          constructor
          · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp [ψ, ket_apply, hne]
      nlinarith [norm_nonneg ψ]
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, LinearIsometryEquiv.norm_map, norm_ket]
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, hph, one_mul]
      have hsq : ‖phaseState (φ + π)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, sum_fin2_bool]
        have hne : ∀ x y z t : Bool, (bit2 x y = bit2 z t) ↔ (x = z ∧ y = t) := fun x y z t ↦ by
          constructor
          · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        have hexp : ‖Complex.exp (Complex.I * ((φ + π : ℝ) : ℂ))‖ = 1 := by
          rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        simp only [phaseState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul, ket_apply, hne, Bool.false_eq_true, Bool.true_eq_false, and_self,
          and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt_pos,
          hexp, norm_zero, sq]
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hsqrt_pos.ne']
        linarith
      nlinarith [norm_nonneg (phaseState (φ + π))]
    have hr0_eval : ∀ u : Qubits 2,
        r0.eval u = u - (2 * inner ℂ (ket (fun _ ↦ false)) u) • ket (fun _ ↦ false) := by
      intro u
      have hket_action : ∀ x : Fin 2 → Bool,
          r0.eval (ket x) = (if x = fun _ ↦ false then (-1 : ℂ) else 1) • ket x := fun x ↦ by
        simp only [r0, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil,
          LayeredCircuit.eval_single, CliffordTGate.eval_x_ket, czCircuit_eval_ket, map_smul]
        have hupd : Function.update (Function.update (Function.update (Function.update x 0 (!x 0))
            1 (!x 1)) 0 (!Function.update (Function.update x 0 (!x 0)) 1 (!x 1) 0)) 1
            (!Function.update (Function.update (Function.update x 0 (!x 0)) 1 (!x 1)) 0
              (!Function.update (Function.update x 0 (!x 0)) 1 (!x 1) 0) 1) = x := by
          funext i; fin_cases i <;> simp [Function.update]
        have hcond : (Function.update (Function.update x 0 (!x 0)) 1 (!x 1) 0 &&
            Function.update (Function.update x 0 (!x 0)) 1 (!x 1) 1) =
            decide (x = fun _ ↦ false) := by
          rw [fin2_bool_eq_bit2 x]
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [Function.update, funext_iff, bit2_apply]
        have h1 : Function.update (Function.update x 0 (!x 0)) 1 (!x 1) =
            Function.update (Function.update x 0 (!x 0)) 1 (!Function.update x 0 (!x 0) 1) := by
          simp
        rw [← h1, hcond, hupd]
        by_cases hx : x = fun _ ↦ false <;> simp [hx]
      have hu_decomp : u = ∑ x : Fin 2 → Bool, u.ofLp x • ket x := by
        ext y; simp [ket_apply]
      conv_lhs => rw [hu_decomp]
      rw [map_sum]
      simp_rw [map_smul, hket_action]
      ext y
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_sub, Finset.sum_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ket_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [Finset.sum_eq_single y, Finset.sum_eq_single (fun _ : Fin 2 ↦ false)]
      · by_cases hy : y = fun _ ↦ false <;> simp [hy]; ring
      · intro x _ hx; simp [hx]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro x _ hxy; simp [Ne.symm hxy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrefl : (A.dagger.append (r0.append A)).eval ψ = ψ - (2 * inner ℂ v ψ) • v := by
      rw [LayeredCircuit.eval_append, LayeredCircuit.eval_append, hr0_eval, map_sub, map_smul,
        LayeredCircuit.eval_eval_dagger]
      have hinn : inner ℂ (ket (fun _ ↦ false)) (A.dagger.eval ψ) = inner ℂ v ψ := by
        have h1 := (A.eval).inner_map_map (ket (fun _ ↦ false)) (A.dagger.eval ψ)
        rw [LayeredCircuit.eval_eval_dagger] at h1
        exact h1.symm
      rw [hinn]
    have hexact_refl : (LayeredCircuit.single (CliffordTGate.x 0)).eval
        (ψ - (2 * inner ℂ w ψ) • w) =
        (a * Complex.exp (Complex.I * (φ : ℂ))) • ket (bit2 false false) +
        (b * Complex.exp (-(Complex.I * (φ : ℂ)))) • ket (bit2 true false) := by
      have hexp_pi : Complex.exp (Complex.I * ((φ + π : ℝ) : ℂ)) =
          -Complex.exp (Complex.I * (φ : ℂ)) := by
        push_cast; rw [mul_add, Complex.exp_add, mul_comm Complex.I (π : ℂ), Complex.exp_pi_mul_I]
        ring
      have hconj_exp : star (Complex.exp (Complex.I * (φ : ℂ))) =
          Complex.exp (-(Complex.I * (φ : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp [Complex.conj_I, Complex.conj_ofReal]
      have hph_mul : star ph * ph = 1 := by
        have h1 : Complex.normSq ph = 1 := by rw [← Complex.sq_norm, hph, one_pow]
        rw [mul_comm]; change ph * (starRingEnd ℂ) ph = 1; rw [Complex.mul_conj, h1]; norm_num
      have hinn_w : inner ℂ w ψ =
          star ph * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (a - b * Complex.exp (-(Complex.I * (φ : ℂ)))) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_fin2_bool]
        have hne : ∀ x y z t : Bool, (bit2 x y = bit2 z t) ↔ (x = z ∧ y = t) := fun x y z t ↦ by
          constructor
          · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        simp only [w, ψ, phaseState, Pi.star_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
          Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, hne, Bool.false_eq_true,
          Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add, hexp_pi, star_mul', star_neg, hconj_exp, Complex.star_def,
          Complex.conj_ofReal]
        ring
      have hsq2_inv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by field_simp [hne]; linarith
        have hc : (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
          congrArg ((↑) : ℝ → ℂ) hreal
        simpa using hc
      have hsub_eq : ψ - (2 * inner ℂ w ψ) • w =
          (b * Complex.exp (-(Complex.I * (φ : ℂ)))) • ket (bit2 false false) +
          (a * Complex.exp (Complex.I * (φ : ℂ))) • ket (bit2 true false) := by
        rw [hinn_w]
        ext y
        have hne : ∀ x y z t : Bool, (bit2 x y = bit2 z t) ↔ (x = z ∧ y = t) := fun x y z t ↦ by
          constructor
          · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        have hexp_inv :
            Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
          rw [← Complex.exp_add]; simp
        rw [fin2_bool_eq_bit2 y]
        cases y 0 <;> cases y 1 <;>
          simp only [ψ, w, phaseState, hexp_pi, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_add,
            Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ket_apply, hne,
            Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
            mul_one, mul_zero, add_zero, zero_add, sub_zero, mul_neg]
        · linear_combination -2 * a * (star ph * ph) * hsq2_inv +
            2 * b * Complex.exp (-(Complex.I * (φ : ℂ))) * (star ph * ph) * hsq2_inv -
            a * hph_mul + b * Complex.exp (-(Complex.I * (φ : ℂ))) * hph_mul
        · linear_combination 2 * a * Complex.exp (Complex.I * (φ : ℂ)) * (star ph * ph) * hsq2_inv -
            2 * b * (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) *
              (star ph * ph) * hsq2_inv +
            a * Complex.exp (Complex.I * (φ : ℂ)) * hph_mul -
            b * (Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) *
              hph_mul - b * hexp_inv
      rw [hsub_eq, map_add, map_smul, map_smul, LayeredCircuit.eval_single,
        LayeredCircuit.eval_single, CliffordTGate.eval_x_ket, CliffordTGate.eval_x_ket]
      have hu0 : Function.update (bit2 false false) 0 true = bit2 true false := by
        funext i; fin_cases i <;> rfl
      have hu1 : Function.update (bit2 true false) 0 false = bit2 false false := by
        funext i; fin_cases i <;> rfl
      simp only [bit2_zero, Bool.not_false, Bool.not_true, hu0, hu1, add_comm]
    have hC_eval : C.eval ψ = (LayeredCircuit.single (CliffordTGate.x 0)).eval
        (ψ - (2 * inner ℂ v ψ) • v) := by
      simp only [C, LayeredCircuit.eval_appendList, List.foldl_cons, List.foldl_nil]
      have h1 : (A.eval (r0.eval (A.dagger.eval ψ))) = (A.dagger.append (r0.append A)).eval ψ := by
        simp [LayeredCircuit.eval_append]
      rw [h1, hrefl]
    rw [hC_eval, ← hexact_refl, ← map_sub, LinearIsometryEquiv.norm_map]
    have hdiff : (ψ - (2 * inner ℂ v ψ) • v) - (ψ - (2 * inner ℂ w ψ) • w) =
        (2 * inner ℂ (w - v) ψ) • w + (2 * inner ℂ v ψ) • (w - v) := by
      rw [inner_sub_left]; module
    rw [hdiff]
    have hvw : ‖w - v‖ ≤ ε / 4 := by rw [norm_sub_rev]; exact hAerr
    have hcs1 : ‖inner ℂ (w - v) ψ‖ ≤ ‖w - v‖ * ‖ψ‖ := norm_inner_le_norm (w - v) ψ
    have hcs2 : ‖inner ℂ v ψ‖ ≤ ‖v‖ * ‖ψ‖ := norm_inner_le_norm v ψ
    calc ‖(2 * inner ℂ (w - v) ψ) • w + (2 * inner ℂ v ψ) • (w - v)‖
        ≤ ‖(2 * inner ℂ (w - v) ψ) • w‖ + ‖(2 * inner ℂ v ψ) • (w - v)‖ := norm_add_le _ _
      _ = 2 * ‖inner ℂ (w - v) ψ‖ * ‖w‖ + 2 * ‖inner ℂ v ψ‖ * ‖w - v‖ := by
          simp [norm_smul, mul_assoc]
      _ ≤ 2 * (‖w - v‖ * 1) * 1 + 2 * (1 * 1) * ‖w - v‖ := by
          rw [hw_norm]
          rw [hv_norm] at hcs2
          have h1 : ‖inner ℂ (w - v) ψ‖ ≤ ‖w - v‖ := by nlinarith [norm_nonneg (w - v)]
          have h2 : ‖inner ℂ v ψ‖ ≤ 1 := by nlinarith [norm_nonneg v]
          nlinarith [norm_nonneg (w - v)]
      _ = 4 * ‖w - v‖ := by ring
      _ ≤ ε := by linarith

/-! ### Fourier resource state `|ℱ_b⟩` preparation (`main.tex:723, 757`) -/

/-- The `b`-qubit phase-gradient Fourier state
`|ℱ_b⟩ = 2^{-b/2} ∑_{k=0}^{2^b-1} e^{-2πi k / 2^b} |k⟩` (`main.tex:723`). -/
noncomputable def fourierState (b : ℕ) : Qubits b :=
  WithLp.toLp 2 fun x ↦
    (((Real.sqrt (2 ^ b))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat x : ℂ) / (2 ^ b : ℂ)))

theorem fourierState_apply (b : ℕ) (x : Fin b → Bool) :
    (fourierState b).ofLp x =
      (((Real.sqrt (2 ^ b))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat x : ℂ) / (2 ^ b : ℂ))) := by rfl

theorem fourierState_norm (b : ℕ) : ‖fourierState b‖ = 1 := by
  have hsq : ‖fourierState b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin b → Bool, ‖(fourierState b).ofLp x‖ ^ 2 = (2 ^ b : ℝ)⁻¹ := fun x ↦ by
      rw [fourierState_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hexp :
          ‖Complex.exp (-(2 * (π : ℂ) * Complex.I * (bitsToNat x : ℂ) / (2 ^ b : ℂ)))‖ = 1 := by
        have heq : -(2 * (π : ℂ) * Complex.I * (bitsToNat x : ℂ) / (2 ^ b : ℂ)) =
            ((-(2 * π * (bitsToNat x : ℝ) / (2 ^ b : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one, inv_pow, Real.sq_sqrt (by positivity)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (fourierState b)]

/-- Tensor product of an `n`-qubit state `ψ` with one clean ancilla `|0⟩` on wire `n`. -/
noncomputable def appendZeroQubit {n : ℕ} (ψ : Qubits n) : Qubits (n + 1) :=
  WithLp.toLp 2 fun x ↦ if x ⟨n, Nat.lt_succ_self n⟩ then 0 else ψ.ofLp (fun j ↦ x j.castSucc)

theorem appendZeroQubit_apply {n : ℕ} (ψ : Qubits n) (x : Fin (n + 1) → Bool) :
    (appendZeroQubit ψ).ofLp x =
      if x ⟨n, Nat.lt_succ_self n⟩ then 0 else ψ.ofLp (fun j ↦ x j.castSucc) := by rfl

/-- Product of `r` single-qubit phase states on wires `0, ..., r-1`, `|0⟩` on wires `r, ..., b-1`,
and `|0⟩` on the reusable ancilla wire `b`. -/
private noncomputable def partialFourierState (b r : ℕ) (hr : r ≤ b) : Qubits (b + 1) :=
  WithLp.toLp 2 fun x ↦
    if x ⟨b, Nat.lt_succ_self b⟩ = false ∧ ∀ j : Fin b, r ≤ j.1 → x j.castSucc = false then
      (((Real.sqrt (2 ^ r))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-(2 * (π : ℂ) * Complex.I *
          ((Finset.univ : Finset (Fin r)).sum fun j ↦
            if x ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) / (2 ^ b : ℂ)))
    else 0

private theorem partialFourierState_apply (b r : ℕ) (hr : r ≤ b) (x : Fin (b + 1) → Bool) :
    (partialFourierState b r hr).ofLp x =
      if x ⟨b, Nat.lt_succ_self b⟩ = false ∧ ∀ j : Fin b, r ≤ j.1 → x j.castSucc = false then
        (((Real.sqrt (2 ^ r))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-(2 * (π : ℂ) * Complex.I *
            ((Finset.univ : Finset (Fin r)).sum fun j ↦
              if x ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) / (2 ^ b : ℂ)))
      else 0 := by rfl

/-- **Fourier state preparation (`main.tex:757`)**: prepares `ph • appendZeroQubit (fourierState b)`
(`‖ph‖ = 1`) from `|0⟩^{\otimes (b+1)}` using 1 reusable clean ancilla and
`≤ b * (12 ⌈log₂(8b/ε)⌉ + 36)` T-gates (`O(b log(b/ε))`). -/
theorem fourierState_approx_synthesis (b : ℕ) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : LayeredCircuit (b + 1)) (ph : ℂ),
      ‖ph‖ = 1 ∧
      C.tCount ≤ b * (12 * Nat.clog 2 (Nat.ceil (8 * (b : ℝ) / ε)) + 36) ∧
      ‖C.eval (ket (fun _ ↦ false)) - ph • appendZeroQubit (fourierState b)‖ ≤ ε := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hstep_eps : 0 < ε / (b : ℝ) := div_pos hε hbpos
  have hind : ∀ r (hr : r ≤ b),
      ∃ (C : LayeredCircuit (b + 1)) (ph : ℂ),
        ‖ph‖ = 1 ∧
        C.tCount ≤ r * (12 * Nat.clog 2 (Nat.ceil (8 * (b : ℝ) / ε)) + 36) ∧
        ‖C.eval (ket (fun _ ↦ false)) - ph • partialFourierState b r hr‖ ≤
          (r : ℝ) * (ε / (b : ℝ)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      refine ⟨LayeredCircuit.empty (b + 1), 1, by simp, by simp, ?_⟩
      have heq : ket (fun _ : Fin (b + 1) ↦ false) = partialFourierState b 0 hr := by
        ext x
        simp only [ket_apply, partialFourierState_apply, pow_zero, Real.sqrt_one, inv_one,
          Complex.ofReal_one, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
          zero_div, neg_zero, Complex.exp_zero]
        have hiff : (x = fun _ ↦ false) ↔
            (x ⟨b, Nat.lt_succ_self b⟩ = false ∧ ∀ j : Fin b, 0 ≤ j.1 → x j.castSucc = false) := by
          constructor
          · rintro rfl; exact ⟨rfl, fun _ _ ↦ rfl⟩
          · rintro ⟨hb0, hj0⟩; funext i
            by_cases hi : i.1 < b
            · exact hj0 ⟨i.1, hi⟩ (Nat.zero_le _)
            · have hi' : i.1 < b + 1 := i.2
              have : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp only; omega)
              rw [this]; exact hb0
        rw [if_congr hiff rfl rfl]
      rw [LayeredCircuit.eval_empty, one_smul, heq, sub_self, norm_zero]
      simp
    | succ r ih =>
      intro hr
      obtain ⟨C₀, ph₀, hph₀, hCt₀, hCerr₀⟩ := ih (Nat.le_of_succ_le hr)
      set φ : ℝ := -(2 * π * (2 : ℝ) ^ r / (2 : ℝ) ^ b)
      obtain ⟨A, ph₁, hph₁, hAt, hAerr⟩ := phaseState_approx_synthesis φ hstep_eps
      have hdiv_eq : 8 / (ε / (b : ℝ)) = 8 * (b : ℝ) / ε := by field_simp [hbpos.ne', hε.ne']
      rw [hdiv_eq] at hAt
      let e : Fin 2 ↪ Fin (b + 1) := emb2 ⟨r, by omega⟩ ⟨b, Nat.lt_succ_self b⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
      refine ⟨C₀.append (A.mapWires e), ph₀ * ph₁, ?_, ?_, ?_⟩
      · rw [norm_mul, hph₀, hph₁, one_mul]
      · simp only [LayeredCircuit.tCount_append, LayeredCircuit.tCount_mapWires]
        have : (r + 1) * (12 * Nat.clog 2 (Nat.ceil (8 * (b : ℝ) / ε)) + 36) =
            r * (12 * Nat.clog 2 (Nat.ceil (8 * (b : ℝ) / ε)) + 36) +
            (12 * Nat.clog 2 (Nat.ceil (8 * (b : ℝ) / ε)) + 36) := by ring
        omega
      · -- Triangle inequality for `‖A(C₀|0⟩) - ph₀ ph₁ |ℱ_{r+1}⟩‖`.
        rw [LayeredCircuit.eval_append]
        have hstep_norm : ‖(A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
            ph₁ • partialFourierState b (r + 1) hr‖ ≤ ε / (b : ℝ) := by
          -- Decompose `partialFourierState b r` over the prefix bits `0..r-1`: on each prefix
          -- basis state, wires `(r, b)` are in `|00⟩`, so `A.mapWires e` acts orthogonally on each!
          set S : Finset (Fin (b + 1) → Bool) :=
            Finset.univ.filter fun x ↦ x ⟨b, Nat.lt_succ_self b⟩ = false ∧
              ∀ j : Fin b, r ≤ j.1 → x j.castSucc = false
          have hdecomp : partialFourierState b r (Nat.le_of_succ_le hr) =
              ∑ x ∈ S, (partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x • ket x := by
            ext y
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, ket_apply]
            by_cases hy : y ∈ S
            · rw [Finset.sum_eq_single y]
              · simp
              · intro x _ hxy; simp [Ne.symm hxy]
              · intro h; exact (h hy).elim
            · rw [Finset.sum_eq_zero]
              · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
                simp [partialFourierState, hy]
              · intro x hx; have hne : y ≠ x := fun h ↦ hy (h ▸ hx)
                simp [hne]
          -- On each `x ∈ S`, `x ∘ e = fun _ ↦ false`, so `(A.mapWires e).eval (ket x)` puts
          -- `A.eval |00⟩` on wires `(r, b)` while preserving all other wires of `x`!
          have hlift : ∀ (x : Fin (b + 1) → Bool),
              x ∈ S →
              let lift (v : Qubits 2) (x : Fin (b + 1) → Bool) : Qubits (b + 1) :=
                WithLp.toLp 2 fun y ↦
                  if ∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q then v.ofLp (y ∘ e) else 0
              (A.mapWires e).eval (ket x) = lift (A.eval (ket (fun _ ↦ false))) x := by
            intro x hx lift
            have he0 : e 0 = ⟨r, by omega⟩ := emb2_zero ..
            have he1 : e 1 = ⟨b, Nat.lt_succ_self b⟩ := emb2_one ..
            have hxe : x ∘ e = fun _ ↦ false := by
              funext i; fin_cases i
              · change x (e 0) = false; rw [he0]
                exact (Finset.mem_filter.mp hx).2.2 ⟨r, hr⟩ le_rfl
              · change x (e 1) = false; rw [he1]
                exact (Finset.mem_filter.mp hx).2.1
            ext y
            rw [LayeredCircuit.eval_ket_apply, LayeredCircuit.matrix_mapWires]
            simp only [lift, LayeredCircuit.eval_ket_apply, hxe]
            have hiff : AgreeOff e y x ↔ (∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q) := by
              constructor
              · intro h q h0 h1
                exact h q fun i ↦ by fin_cases i <;> [exact h0.symm; exact h1.symm]
              · intro h q hq; exact h q (hq 0).symm (hq 1).symm
            rw [if_congr hiff rfl rfl]
          -- Express `partialFourierState b (r + 1) hr` as the same orthogonal sum with `phaseState
          -- φ`.
          let lift (v : Qubits 2) (x : Fin (b + 1) → Bool) : Qubits (b + 1) :=
            WithLp.toLp 2 fun y ↦
              if ∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q then v.ofLp (y ∘ e) else 0
          have hnext : partialFourierState b (r + 1) hr =
              ∑ x ∈ S, (partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x •
                lift (phaseState φ) x := by
            ext y
            simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
              smul_eq_mul, lift]
            by_cases hy : y ⟨b, Nat.lt_succ_self b⟩ = false ∧
                ∀ j : Fin b, r + 1 ≤ j.1 → y j.castSucc = false
            · let x₀ : Fin (b + 1) → Bool := Function.update y (e 0) false
              have hx₀S : x₀ ∈ S := by
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, fun j hj ↦ ?_⟩
                · have hne : (⟨b, Nat.lt_succ_self b⟩ : Fin (b + 1)) ≠ e 0 := by
                    simp only [e, emb2_zero]; intro h
                    have := congrArg Fin.val h; dsimp only at this; omega
                  simp only [x₀, Function.update_of_ne hne]; exact hy.1
                · by_cases hjr : j.1 = r
                  · have hje : j.castSucc = e 0 := Fin.ext (by simp [e, emb2_zero, hjr])
                    simp only [x₀, hje, Function.update_self]
                  · have hne : j.castSucc ≠ e 0 := fun h ↦ hjr (by
                      have := congrArg Fin.val h; simpa [e, emb2_zero] using this)
                    simp only [x₀, Function.update_of_ne hne]; exact hy.2 j (by omega)
              rw [Finset.sum_eq_single x₀]
              · have hcond : ∀ q, q ≠ e 0 → q ≠ e 1 → y q = x₀ q := fun q h0 _ ↦
                  (Function.update_of_ne h0 _ _).symm
                rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
                have hx₀_cond := (Finset.mem_filter.mp hx₀S).2
                rw [partialFourierState_apply, partialFourierState_apply,
                  ite_eq_left_of_eq_true _ _ (eq_true hy),
                  ite_eq_left_of_eq_true _ _ (eq_true hx₀_cond)]
                have hye1 : (y ∘ e) 1 = false := by simp [e, emb2_one, hy.1]
                have hye0 : (y ∘ e) 0 = y ⟨r, by omega⟩ := by simp [e, emb2_zero]
                have hsum_x₀ : (∑ j : Fin r, if x₀ ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) =
                    (∑ j : Fin r, if y ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  have hne : (⟨j.1, by omega⟩ : Fin (b + 1)) ≠ e 0 := by
                    simp only [e, emb2_zero]; intro h
                    have := congrArg Fin.val h; dsimp only at this; omega
                  simp only [x₀, Function.update_of_ne hne]
                have hsum_succ : (∑ j : Fin (r +
                  1), if y ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) =
                    (∑ j : Fin r, if y ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) +
                      if y ⟨r, by omega⟩ then (2 : ℂ) ^ r else 0 := by
                  rw [Fin.sum_univ_castSucc]; rfl
                have hsqrt : (((Real.sqrt (2 ^ (r + 1)))⁻¹ : ℝ) : ℂ) =
                    (((Real.sqrt (2 ^ r))⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
                  have h1 : Real.sqrt (2 ^ (r + 1)) = Real.sqrt (2 ^ r) * Real.sqrt 2 := by
                    rw [pow_succ, Real.sqrt_mul (by positivity)]
                  have h2 : (Real.sqrt (2 ^ (r + 1)))⁻¹ =
                    (Real.sqrt (2 ^ r))⁻¹ * (Real.sqrt 2)⁻¹ := by
                    rw [h1, mul_inv]
                  exact_mod_cast h2
                rw [hsum_x₀, hsum_succ, hsqrt]
                have hye_eq : y ∘ e = bit2 (y ⟨r, by omega⟩) false := by
                  funext i; fin_cases i <;> [exact hye0; exact hye1]
                rw [hye_eq]
                have hne_b : bit2 false false ≠ bit2 true false := fun h ↦ by
                  have := congrFun h 0; simp [bit2_apply] at this
                cases hyr : y ⟨r, by omega⟩
                · simp [phaseState, ket_apply, hne_b]; ring
                · simp only [phaseState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
                    Pi.add_apply, smul_eq_mul, ket_apply, hne_b.symm, ↓reduceIte, zero_add, mul_one]
                  have hexp_add : Complex.exp (-(2 * (π : ℂ) * Complex.I *
                      ((∑ j : Fin r, if y ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) +
                        (2 : ℂ) ^ r) / (2 ^ b : ℂ))) =
                      Complex.exp (-(2 * (π : ℂ) * Complex.I *
                        (∑ j : Fin r, if y ⟨j.1,
                          by omega⟩ then (2 : ℂ) ^ j.1 else 0) / (2 ^ b : ℂ))) *
                      Complex.exp (Complex.I * (φ : ℂ)) := by
                    rw [← Complex.exp_add]; congr 1; simp only [φ]; push_cast; ring
                  rw [hexp_add]; ring
              · intro x hx hne
                split_ifs with hcond
                · exfalso; apply hne; funext q
                  have he0 : e 0 = ⟨r, by omega⟩ := emb2_zero ..
                  have he1 : e 1 = ⟨b, Nat.lt_succ_self b⟩ := emb2_one ..
                  by_cases hq0 : q = e 0
                  · subst hq0; simp only [x₀, Function.update_self]; rw [he0]
                    exact (Finset.mem_filter.mp hx).2.2 ⟨r, hr⟩ le_rfl
                  · by_cases hq1 : q = e 1
                    · subst hq1; simp only [x₀, Function.update_of_ne hq0]; rw [he1]
                      have h1 : x ⟨b, Nat.lt_succ_self b⟩ = false := (Finset.mem_filter.mp hx).2.1
                      have h2 : y ⟨b, Nat.lt_succ_self b⟩ = false := hy.1
                      rw [h1, h2]
                    · simp only [x₀, Function.update_of_ne hq0]; exact (hcond q hq0 hq1).symm
                · simp
              · intro h; exact (h hx₀S).elim
            · rw [partialFourierState_apply, ite_eq_right_of_eq_false _ _ (eq_false hy)]
              symm; refine Finset.sum_eq_zero fun x hx ↦ ?_
              split_ifs with hcond
              · by_cases hyb : y ⟨b, Nat.lt_succ_self b⟩ = false
                · exfalso; apply hy; refine ⟨hyb, fun j hj ↦ ?_⟩
                  have hne0 : j.castSucc ≠ e 0 := fun h ↦ by
                    have := congrArg Fin.val h; simp [e, emb2_zero] at this; omega
                  have hne1 : j.castSucc ≠ e 1 := fun h ↦ by
                    have := congrArg Fin.val h; simp [e, emb2_one] at this; omega
                  rw [hcond j.castSucc hne0 hne1]
                  exact (Finset.mem_filter.mp hx).2.2 j (by omega)
                · have hye1 : (y ∘ e) 1 = true := by
                    simp only [Function.comp_apply, e, emb2_one]
                    cases hb' : y ⟨b, Nat.lt_succ_self b⟩
                    · exact absurd hb' hyb
                    · rfl
                  have hne1 : y ∘ e ≠ bit2 false false := fun h ↦ by
                    have := congrFun h 1; rw [hye1] at this; simp [bit2_apply] at this
                  have hne2 : y ∘ e ≠ bit2 true false := fun h ↦ by
                    have := congrFun h 1; rw [hye1] at this; simp [bit2_apply] at this
                  simp [phaseState, ket_apply, hne1, hne2]
              · simp
          -- Combine orthogonal sum for `‖(A.mapWires e).eval |ℱ_r⟩ - ph₁ |ℱ_{r+1}⟩‖^2 ≤ (ε/b)^2`.
          have hdiff_eq : (A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
              ph₁ • partialFourierState b (r + 1) hr =
              ∑ x ∈ S, (partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x •
                lift (A.eval (ket (fun _ ↦ false)) - ph₁ • phaseState φ) x := by
            nth_rw 1 [hdecomp]
            rw [map_sum, hnext, Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [map_smul, hlift x hx, smul_comm, ← smul_sub]
            congr 1; ext y
            simp only [lift, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul]
            split_ifs <;> simp
          set d : Qubits 2 := A.eval (ket (fun _ ↦ false)) - ph₁ • phaseState φ
          have hsq : ‖(A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
              ph₁ • partialFourierState b (r + 1) hr‖ ^ 2 ≤ (ε / (b : ℝ)) ^ 2 := by
            rw [hdiff_eq, EuclideanSpace.norm_sq_eq]
            have hpoint : ∀ y : Fin (b + 1) → Bool,
                ‖(∑ x ∈ S, (partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x •
                  lift d x).ofLp y‖ ^ 2 =
                ∑ x ∈ S, if ∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q then
                  ‖(partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x‖ ^ 2 *
                    ‖d.ofLp (y ∘ e)‖ ^ 2
                else 0 := fun y ↦ by
              simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
                smul_eq_mul, lift]
              by_cases hex : ∃ x ∈ S, ∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q
              · obtain ⟨x₀, hx₀S, hcond₀⟩ := hex
                have huniq : ∀ x ∈ S, (∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q) → x = x₀ :=
                  fun x hx hc ↦ by
                  funext q
                  by_cases hq0 : q = e 0
                  · subst hq0
                    have h1 := (Finset.mem_filter.mp hx).2.2 ⟨r, hr⟩ le_rfl
                    have h2 := (Finset.mem_filter.mp hx₀S).2.2 ⟨r, hr⟩ le_rfl
                    simpa [e, emb2_zero] using h1.trans h2.symm
                  · by_cases hq1 : q = e 1
                    · subst hq1
                      have h1 := (Finset.mem_filter.mp hx).2.1
                      have h2 := (Finset.mem_filter.mp hx₀S).2.1
                      simpa [e, emb2_one] using h1.trans h2.symm
                    · exact (hc q hq0 hq1).symm.trans (hcond₀ q hq0 hq1)
                rw [Finset.sum_eq_single x₀, Finset.sum_eq_single x₀]
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond₀),
                    ite_eq_left_of_eq_true _ _ (eq_true hcond₀), norm_mul, mul_pow]
                · intro x hx hne
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc ↦ hne (huniq x hx hc)))]
                · intro h; exact (h hx₀S).elim
                · intro x hx hne
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc ↦ hne (huniq x hx hc))),
                    mul_zero]
                · intro h; exact (h hx₀S).elim
              · push Not at hex
                rw [Finset.sum_eq_zero, Finset.sum_eq_zero, norm_zero, zero_pow (by norm_num)]
                · intro x hx; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc ↦ by
                    obtain ⟨q, h0, h1, hne⟩ := hex x hx; exact hne (hc q h0 h1)))]
                · intro x hx; rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc ↦ by
                    obtain ⟨q, h0, h1, hne⟩ := hex x hx; exact hne (hc q h0 h1))), mul_zero]
            simp_rw [hpoint]
            rw [Finset.sum_comm]
            have hinner : ∀ x ∈ S, (∑ y : Fin (b + 1) → Bool,
                if ∀ q, q ≠ e 0 → q ≠ e 1 → y q = x q then
                  ‖(partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x‖ ^ 2 *
                    ‖d.ofLp (y ∘ e)‖ ^ 2
                else 0) =
                ‖(partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x‖ ^ 2 * ‖d‖ ^ 2 :=
                  fun x _ ↦ by
              rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
              rw [← Finset.sum_filter]
              refine Finset.sum_bij (fun y _ ↦ y ∘ e) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
              · intro y₁ hy₁ y₂ hy₂ heq
                have hc1 := (Finset.mem_filter.mp hy₁).2
                have hc2 := (Finset.mem_filter.mp hy₂).2
                funext q
                by_cases hq0 : q = e 0
                · subst hq0; exact congrFun heq 0
                · by_cases hq1 : q = e 1
                  · subst hq1; exact congrFun heq 1
                  · exact (hc1 q hq0 hq1).trans (hc2 q hq0 hq1).symm
              · intro w _
                refine ⟨Function.update (Function.update x (e 0) (w 0)) (e 1) (w 1), ?_, ?_⟩
                · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  intro q h0 h1; rw [Function.update_of_ne h1, Function.update_of_ne h0]
                · funext i; fin_cases i
                  · have h01 : e 0 ≠ e 1 := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
                    change Function.update (Function.update x (e 0) (w 0)) (e 1) (w 1) (e 0) = w 0
                    rw [Function.update_of_ne h01, Function.update_self]
                  · change Function.update (Function.update x (e 0) (w 0)) (e 1) (w 1) (e 1) = w 1
                    rw [Function.update_self]
              · intro _ _; rfl
            rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
            have hnorm_S : ∑ x ∈ S, ‖(partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x‖ ^ 2 =
              1 := by
              have hterm : ∀ x ∈ S,
                  ‖(partialFourierState b r (Nat.le_of_succ_le hr)).ofLp x‖ ^ 2 =
                    (2 ^ r : ℝ)⁻¹ := by
                intro x hx
                have hcond := (Finset.mem_filter.mp hx).2
                rw [partialFourierState_apply, ite_eq_left_of_eq_true _ _ (eq_true hcond), norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, abs_inv,
                  abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
                have hexp : ‖Complex.exp (-(2 * (π : ℂ) * Complex.I *
                    ((Finset.univ : Finset (Fin r)).sum fun j ↦
                      if x ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) / (2 ^ b : ℂ)))‖ = 1 := by
                  have hsumR : ((Finset.univ : Finset (Fin r)).sum fun j ↦
                      if x ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) =
                      (((Finset.univ : Finset (Fin r)).sum fun j ↦
                        if x ⟨j.1, by omega⟩ then (2 : ℝ) ^ j.1 else 0 : ℝ) : ℂ) := by
                    push_cast; refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
                  rw [hsumR]
                  have heq : -(2 * (π : ℂ) * Complex.I *
                      (((Finset.univ : Finset (Fin r)).sum fun j ↦
                        if x ⟨j.1, by omega⟩ then (2 : ℝ) ^ j.1 else 0 : ℝ) : ℂ) / (2 ^ b : ℂ)) =
                      ((-(2 * π * ((Finset.univ : Finset (Fin r)).sum fun j ↦
                        if x ⟨j.1, by omega⟩ then (2 : ℝ) ^ j.1 else 0) / (2 ^ b : ℝ)) : ℝ) : ℂ) *
                      Complex.I := by push_cast; ring
                  rw [heq, Complex.norm_exp_ofReal_mul_I]
                rw [hexp, mul_one, inv_pow, Real.sq_sqrt (by positivity)]
              have hcardS : S.card = 2 ^ r := by
                have hbij : S.card = (Finset.univ : Finset (Fin r → Bool)).card := by
                  refine Finset.card_bij (fun x _ j ↦ x ⟨j.1, by omega⟩)
                    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
                  · intro x₁ hx₁ x₂ hx₂ heq
                    funext i
                    by_cases hi : i.1 < r
                    · exact congrFun heq ⟨i.1, hi⟩
                    · by_cases hib : i.1 < b
                      · exact ((Finset.mem_filter.mp hx₁).2.2 ⟨i.1,
                        hib⟩ (by dsimp only; omega)).trans
                          ((Finset.mem_filter.mp hx₂).2.2 ⟨i.1, hib⟩ (by dsimp only; omega)).symm
                      · have hi' : i.1 < b + 1 := i.2
                        have : i = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext (by dsimp only; omega)
                        rw [this]
                        exact (Finset.mem_filter.mp hx₁).2.1.trans
                          (Finset.mem_filter.mp hx₂).2.1.symm
                  · intro w _
                    refine ⟨fun i ↦ if h : i.1 < r then w ⟨i.1, h⟩ else false, ?_, ?_⟩
                    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                      refine ⟨by simp [show ¬(b < r) by omega], fun j hj ↦ by
                        simp [show ¬(j.1 < r) by omega]⟩
                    · funext j; simp [j.2]
                rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcardS, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
              exact mul_inv_cancel₀ (by positivity)
            rw [hnorm_S, one_mul]
            nlinarith [norm_nonneg d, hAerr]
          nlinarith [norm_nonneg ((A.mapWires e).eval
            (partialFourierState b r (Nat.le_of_succ_le hr)) -
            ph₁ • partialFourierState b (r + 1) hr)]
        have htri : (A.mapWires e).eval (C₀.eval (ket (fun _ ↦ false))) -
            (ph₀ * ph₁) • partialFourierState b (r + 1) hr =
            (A.mapWires e).eval (C₀.eval (ket (fun _ ↦ false)) -
              ph₀ • partialFourierState b r (Nat.le_of_succ_le hr)) +
            ph₀ • ((A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
              ph₁ • partialFourierState b (r + 1) hr) := by
          rw [map_sub, map_smul, smul_sub, smul_smul]; abel
        rw [htri]
        calc ‖(A.mapWires e).eval (C₀.eval (ket (fun _ ↦ false)) -
                ph₀ • partialFourierState b r (Nat.le_of_succ_le hr)) +
              ph₀ • ((A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
                ph₁ • partialFourierState b (r + 1) hr)‖
            ≤ ‖(A.mapWires e).eval (C₀.eval (ket (fun _ ↦ false)) -
                ph₀ • partialFourierState b r (Nat.le_of_succ_le hr))‖ +
              ‖ph₀ • ((A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
                ph₁ • partialFourierState b (r + 1) hr)‖ := norm_add_le _ _
          _ = ‖C₀.eval (ket (fun _ ↦ false)) -
            ph₀ • partialFourierState b r (Nat.le_of_succ_le hr)‖ +
              ‖(A.mapWires e).eval (partialFourierState b r (Nat.le_of_succ_le hr)) -
                ph₁ • partialFourierState b (r + 1) hr‖ := by
              rw [LinearIsometryEquiv.norm_map, norm_smul, hph₀, one_mul]
          _ ≤ (r : ℝ) * (ε / (b : ℝ)) + ε / (b : ℝ) := add_le_add hCerr₀ hstep_norm
          _ = ((r + 1 : ℕ) : ℝ) * (ε / (b : ℝ)) := by push_cast; ring
  obtain ⟨C, ph, hph, hCt, hCerr⟩ := hind b le_rfl
  have hfull : partialFourierState b b le_rfl = appendZeroQubit (fourierState b) := by
    ext x
    rw [partialFourierState_apply, appendZeroQubit_apply, fourierState_apply]
    cases hxb : x ⟨b, Nat.lt_succ_self b⟩
    · have hcond : false = false ∧ ∀ j : Fin b, b ≤ j.1 → x j.castSucc = false :=
        ⟨rfl, fun j hj ↦ absurd hj (not_le_of_gt j.2)⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 2
      have hsum : ((Finset.univ : Finset (Fin b)).sum fun j ↦
          if x ⟨j.1, by omega⟩ then (2 : ℂ) ^ j.1 else 0) =
          (bitsToNat (fun j : Fin b ↦ x j.castSucc) : ℂ) := by
        simp only [bitsToNat_eq_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (⟨j.1, by omega⟩ : Fin (b + 1)) = j.castSucc := Fin.ext rfl
        rw [hj]; split_ifs <;> simp
      rw [hsum]
    · have hcond : ¬(true = false ∧ ∀ j : Fin b, b ≤ j.1 → x j.castSucc = false) := fun h ↦ by
        cases h.1
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
      simp
  rw [hfull] at hCerr
  have hmul_div : (b : ℝ) * (ε / (b : ℝ)) = ε := mul_div_cancel₀ ε hbpos.ne'
  rw [hmul_div] at hCerr
  exact ⟨C, ph, hph, hCt, hCerr⟩


end Papers.arxiv_1812_00954
