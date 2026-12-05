module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kayal, Chandan Saha, Sébastien
   Tavenas, "On the Size of Homogeneous and of Depth-Four Formulas with Low Individual Degree",
   toc-v014a016, DOI: https://doi.org/10.4086/toc.2018.v014a016. Original paper copyright (c)
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.toc_v014a016.Defs
public import Papers.toc_v014a016.Circuits
public import Papers.toc_v014a016.IMMProjection
public import Papers.toc_v014a016.LowSupportBounds
public import Papers.toc_v014a016.RandomRestrictions
public import Papers.toc_v014a016.HomogeneousLowerBound
public import Papers.toc_v014a016.DepthFourABP
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Depth-Four Multi-r-ic Lower Bounds (Section 8: Theorem 1.4, Corollary 1.5, Theorem 1.6)

This module formalizes Section 8 and the headline depth-four theorems (Theorem 1.4, Corollary 1.5,
and Theorem 1.6) of Kayal, Saha, and Tavenas, *On the Size of Homogeneous and of Depth-Four
Formulas with Low Individual Degree* (`toc-v014a016`, `doi:10.4086/toc.2018.v014a016`), together
with the explicit `poly(N * r)`-sized multi-`r`-ic ABP for `IMMP` and joint non-vacuity witnesses
over `ℚ`.

## Main definitions

* `Papers.toc_v014a016.immPowABP`: explicit `poly(n * d' * r)`-sized multi-`r`-ic ABP computing
  `immPow K n α k r` (Theorem 1.6).

## Main results

* `Papers.toc_v014a016.theorem_1_4`: **Theorem 1.4** (`(n / r^1.1)^Ω(√(d / r))` lower bound for
  multi-`r`-ic `ΣΠΣΠ` circuits computing `IMM_{n, d}`).
* `Papers.toc_v014a016.corollary_1_5`: **Corollary 1.5** (`2^Ω(√n / r^1.1)` lower bound for
  multi-`r`-ic `ΣΠΣΠ` circuits computing `Det_n`).
* `Papers.toc_v014a016.immPowABP_polynomial`, `Papers.toc_v014a016.immPowABP_isMultiR`:
  correctness and multi-`r`-icity of the ABP for `IMMP`.
* `Papers.toc_v014a016.theorem_1_6`: **Theorem 1.6** (`2^Ω(√N)` multi-`r`-ic `ΣΠΣΠ` lower bound
  and `O(N * r)` multi-`r`-ic ABP upper bound for `G_{N, r}`).
-/

public section

namespace Papers.toc_v014a016

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Theorem 1.4: Multi-r-ic Depth-Four Lower Bound for `IMM_{n, d}` -/

section Theorem14

variable {K : Type*}

/-- **Theorem 1.4** (explicit form): for `3 ≤ n`, `1 ≤ r`, `1 ≤ d / r` (so `τ = √(d / r) ≥ 1`),
and `Real.log n ≤ 25 * r * Nat.sqrt (d / r)` (in particular whenever `d ≥ (Real.log n)^2`),
any multi-`r`-ic `ΣΠΣΠ` circuit `C` computing `IMM_{n, d}` has size at least
`(1 / 2) * (n ^ (23 / 25) / (20000 * e * r)) ^ (d / (5000 * r * Nat.sqrt (d / r) + 3))`. -/
theorem theorem_1_4 [Field K] {n d r : ℕ} [NeZero n] (hn : 3 ≤ n) (hr : 1 ≤ r)
    (hdr : 1 ≤ d / r) (hlog : Real.log (n : ℝ) ≤ 25 * (r : ℝ) * (Nat.sqrt (d / r) : ℝ))
    (C : DepthFourCircuit K (Fin d × Fin n × Fin n)) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = imm K n d) :
    let τ := Nat.sqrt (d / r)
    let k := d / (5000 * r * τ + 3)
    (1 / 2 : ℝ) * ((n : ℝ) ^ ((23 : ℝ) / 25) / (20000 * Real.exp 1 * (r : ℝ))) ^ k ≤
      (C.size : ℝ) := by
  classical
  intro τ k
  have hτ : 1 ≤ τ := Nat.le_sqrt.mpr (by simpa using hdr)
  set α : ℕ := 2500 * r * τ
  have hL : 2 * α + 3 = 5000 * r * τ + 3 := by simp [α]; ring
  have hdk : (2 * α + 3) * k ≤ d := by
    rw [hL]
    exact Nat.mul_div_le d (5000 * r * τ + 3)
  -- Restrict `IMM_{n, d}` to `IMM_{n, (2α + 3) * k}` preserving size and multi-`r`-icity.
  obtain ⟨ρ_le, hinj_le, himm_le⟩ := imm_restrict_le (K := K) (n := n) hdk
  let C1 := C.restrict01 ρ_le
  have hC1_mr : C1.IsMultiR r := hC.restrict01 hinj_le
  have hC1_poly : C1.polynomial = imm K n ((2 * α + 3) * k) := by
    rw [DepthFourCircuit.polynomial_restrict01, hpoly, himm_le]
  have hC1_size : C1.size = C.size := rfl
  -- Compare `C.size * (e / n)^τ` against `1`.
  by_cases hsmall : (C1.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ < 1
  · obtain ⟨π, hsupp⟩ := exists_low_support_restriction hn C1 hsmall
    let C2 := C1.restrict01 (immRestriction π)
    have hC2_mr : C2.IsMultiR r := hC1_mr.restrict01 (immRestriction_inj π)
    have hC2_poly : C2.polynomial = sspHardPoly K n α k 1 := by
      rw [DepthFourCircuit.polynomial_restrict01, hC1_poly, ← immPow_one,
        projection_immPow_immRestriction le_rfl π]
    have hlb := theorem_7_6 hn hr hτ hlog C2 hC2_mr hsupp hC2_poly
    have htop_le : (C2.top : ℝ) ≤ (C.size : ℝ) := by
      exact_mod_cast (show C2.top ≤ C.size from C.top_le_size)
    exact hlb.trans htop_le
  · push Not at hsmall
    -- In this case `C.size ≥ (n / e)^τ ≥ (1/2) * (n^(23/25) / (20000 * e * r))^k` since `k ≤ τ`!
    have hne_pos : (0 : ℝ) < (n : ℝ) / Real.exp 1 := by positivity
    have hC_ge : ((n : ℝ) / Real.exp 1) ^ τ ≤ (C.size : ℝ) := by
      rw [hC1_size] at hsmall
      have hpos : (0 : ℝ) < (Real.exp 1 / (n : ℝ)) ^ τ := by positivity
      have h1 : 1 / (Real.exp 1 / (n : ℝ)) ^ τ ≤ (C.size : ℝ) :=
        (div_le_iff₀ hpos).mpr (by linarith)
      have heq : 1 / (Real.exp 1 / (n : ℝ)) ^ τ = ((n : ℝ) / Real.exp 1) ^ τ := by
        rw [div_pow, one_div_div, div_pow]
      rwa [heq] at h1
    have hk_le_τ : k ≤ τ := by
      have hdt : d / r < (τ + 1) * (τ + 1) := Nat.lt_succ_sqrt (d / r)
      have hd_lt : d < r * ((τ + 1) * (τ + 1)) + r := by
        have hdm := Nat.div_add_mod d r
        have hmod : d % r < r := Nat.mod_lt d hr
        nlinarith
      have h1 : d ≤ τ * (5000 * r * τ + 3) := by
        have hsq : (τ + 1) * (τ + 1) ≤ 4 * τ * τ := by nlinarith
        nlinarith
      exact Nat.div_le_of_le_mul (by linarith)
    have hbase_le : (n : ℝ) ^ ((23 : ℝ) / 25) / (20000 * Real.exp 1 * (r : ℝ)) ≤
        (n : ℝ) / Real.exp 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpow : (n : ℝ) ^ ((23 : ℝ) / 25) ≤ (n : ℝ) := by
        calc
          (n : ℝ) ^ ((23 : ℝ) / 25) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hden : Real.exp 1 ≤ 20000 * Real.exp 1 * (r : ℝ) := by
        have := Real.exp_pos 1; nlinarith
      exact div_le_div₀ (by positivity) hpow (Real.exp_pos 1) hden
    have hge1 : (1 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
      rw [one_le_div (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc
      (1 / 2 : ℝ) * ((n : ℝ) ^ ((23 : ℝ) / 25) / (20000 * Real.exp 1 * (r : ℝ))) ^ k
          ≤ 1 * ((n : ℝ) / Real.exp 1) ^ k :=
            mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hbase_le k)
              (by positivity) (by norm_num)
      _ = ((n : ℝ) / Real.exp 1) ^ k := one_mul _
      _ ≤ ((n : ℝ) / Real.exp 1) ^ τ := pow_le_pow_right₀ hge1 hk_le_τ
      _ ≤ (C.size : ℝ) := hC_ge

/-- **Theorem 1.4** (`(n / r^(11/10))^Ω(√(d / r))` form): whenever `n ≥ (20000 * e)^(275/3)`,
`r ≥ 1`, `d ≥ 5003 * r`, and `Real.log n ≤ 25 * r * Nat.sqrt (d / r)`, every multi-`r`-ic `ΣΠΣΠ`
circuit computing `IMM_{n, d}` has size at least
`(1 / 2) * ((n / r^(11/10))^(10/11)) ^ (d / (5000 * r * Nat.sqrt (d / r) + 3))`. -/
theorem theorem_1_4_asymptotic [Field K] {n d r : ℕ} [NeZero n] (hr : 1 ≤ r)
    (hn_big : (20000 * Real.exp 1) ^ ((275 : ℝ) / 3) ≤ (n : ℝ))
    (hdr : 1 ≤ d / r) (hlog : Real.log (n : ℝ) ≤ 25 * (r : ℝ) * (Nat.sqrt (d / r) : ℝ))
    (C : DepthFourCircuit K (Fin d × Fin n × Fin n)) (hC : C.IsMultiR r)
    (hpoly : C.polynomial = imm K n d) :
    let τ := Nat.sqrt (d / r)
    let k := d / (5000 * r * τ + 3)
    (1 / 2 : ℝ) * (((n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10)) ^ ((10 : ℝ) / 11)) ^ k ≤
      (C.size : ℝ) := by
  intro τ k
  have hn3 : 3 ≤ n := by
    have h1 : (3 : ℝ) ≤ (20000 * Real.exp 1) ^ ((275 : ℝ) / 3) := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc
        (3 : ℝ) ≤ (20000 * Real.exp 1) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
        _ ≤ (20000 * Real.exp 1) ^ ((275 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact_mod_cast (h1.trans hn_big)
  have h14 := theorem_1_4 hn3 hr hdr hlog C hC hpoly
  refine le_trans ?_ h14
  gcongr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hbase_rpow : ((n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10)) ^ ((10 : ℝ) / 11) =
      (n : ℝ) ^ ((10 : ℝ) / 11) / (r : ℝ) := by
    rw [Real.div_rpow hn_pos.le (by positivity), ← Real.rpow_mul hr_pos.le]
    norm_num
  have h20k : 20000 * Real.exp 1 ≤ (n : ℝ) ^ ((3 : ℝ) / 275) := by
    have h1 := Real.rpow_le_rpow (by positivity) hn_big (by norm_num : (0 : ℝ) ≤ 3 / 275)
    rw [← Real.rpow_mul (by positivity)] at h1
    norm_num at h1
    exact h1
  rw [hbase_rpow, div_le_div_iff₀ hr_pos (by positivity)]
  have hsplit : (n : ℝ) ^ ((10 : ℝ) / 11) * (n : ℝ) ^ ((3 : ℝ) / 275) =
      (n : ℝ) ^ ((23 : ℝ) / 25) := by
    rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hmul : (n : ℝ) ^ ((10 : ℝ) / 11) * (20000 * Real.exp 1) ≤ (n : ℝ) ^ ((23 : ℝ) / 25) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left h20k (by positivity)
  nlinarith

end Theorem14

/-! ### Corollary 1.5: Multi-r-ic Depth-Four Lower Bound for `Det_n` -/

section Corollary15

variable {K : Type*}

/-- **Corollary 1.5**: there exists an absolute constant `c > 0` (explicitly `c = 1 / 10^9`) such
that for all `1 ≤ n`, `1 ≤ r`, any multi-`r`-ic `ΣΠΣΠ` circuit `C` computing the `n × n`
determinant `Det_n` satisfies `(1 / 2) * 2 ^ (c * Real.sqrt n / (r : ℝ) ^ (11 / 10) - 1) ≤ C.size`
(i.e. `C.size ≥ 2 ^ Ω(√n / r^1.1)`). -/
theorem corollary_1_5 [Field K] :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n r : ℕ}, 1 ≤ n → 1 ≤ r →
        ∀ C : DepthFourCircuit K (Fin (n * n)),
          C.IsMultiR r →
          C.polynomial = (genericMatrix K n).det →
          (1 / 2 : ℝ) * (2 : ℝ) ^ (c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) - 1) ≤
            (C.size : ℝ) := by
  classical
  -- Choose `c = 1 / 10^10` so all constant factors absorb cleanly.
  refine ⟨1 / 10 ^ 10, by norm_num, fun {n r} hn hr C hC hpoly ↦ ?_⟩
  set c : ℝ := 1 / 10 ^ 10
  set m : ℕ := Nat.ceil ((40000 * Real.exp 1 * (r : ℝ)) ^ ((25 : ℝ) / 23))
  have hm_ge_real : (40000 * Real.exp 1 * (r : ℝ)) ^ ((25 : ℝ) / 23) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge3 : 3 ≤ m := by
    have h1 : (3 : ℝ) ≤ (40000 * Real.exp 1 * (r : ℝ)) ^ ((25 : ℝ) / 23) := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      calc
        (3 : ℝ) ≤ (40000 * Real.exp 1 * (r : ℝ)) ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith
        _ ≤ (40000 * Real.exp 1 * (r : ℝ)) ^ ((25 : ℝ) / 23) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num)
    exact_mod_cast (h1.trans hm_ge_real)
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  set d : ℕ := n / m
  -- Upper bound `m ≤ 2 * (40000 * 3 * r)^(25/23) ≤ 10^6 * r^(25/23)`.
  have hm_upper : (m : ℝ) ≤ 10 ^ 6 * (r : ℝ) ^ ((25 : ℝ) / 23) := by
    have hlt : (m : ℝ) < (40000 * Real.exp 1 * (r : ℝ)) ^ ((25 : ℝ) / 23) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : (40000 * Real.exp 1 * (r : ℝ)) ^ ((25 : ℝ) / 23) ≤
        (120000 : ℝ) ^ ((25 : ℝ) / 23) * (r : ℝ) ^ ((25 : ℝ) / 23) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith)
        (by norm_num)
    have h120k : (120000 : ℝ) ^ ((25 : ℝ) / 23) ≤ 9 * 10 ^ 5 := by
      -- Raise both sides to the 23rd power!
      have hp : ((120000 : ℝ) ^ ((25 : ℝ) / 23)) ^ (23 : ℕ) ≤ (9 * 10 ^ 5 : ℝ) ^ (23 : ℕ) := by
        rw [← Real.rpow_natCast _ 23, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 23 ≠ 0) (by norm_num) hp
    have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ ((25 : ℝ) / 23) :=
      Real.one_le_rpow (by exact_mod_cast hr) (by norm_num)
    nlinarith
  -- Bound `log m`: `log m ≤ m^(1/46)`? Even simpler: `log x ≤ x` and `log m ≤ 100 * r^(1/100)`!
  -- Actually `log x ≤ x / a`? Using `log (x^(1/50)) ≤ x^(1/50)` gives `log x ≤ 50 * x^(1/50)`!
  have hlogm_le : Real.log (m : ℝ) ≤ 50 * (m : ℝ) ^ ((1 : ℝ) / 50) := by
    have h1 : Real.log ((m : ℝ) ^ ((1 : ℝ) / 50)) ≤ (m : ℝ) ^ ((1 : ℝ) / 50) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_rpow (by positivity)] at h1
    linarith
  -- Case split on whether `d` is large enough to invoke Theorem 1.4.
  by_cases hlarge : 1 ≤ d / r ∧ Real.log (m : ℝ) ≤ 25 * (r : ℝ) * (Nat.sqrt (d / r) : ℝ) ∧
      10000 * r * Nat.sqrt (d / r) ≤ d
  · rcases hlarge with ⟨hdr, hlog, hd_big⟩
    have hd1 : 1 ≤ d := le_trans hr (by simpa using (Nat.le_div_iff_mul_le hr).mp hdr)
    have hM : (d - 1) * m + 1 ≤ n := by
      have hdm : d * m ≤ n := Nat.div_mul_le_self n m
      have heq : (d - 1) * m + m = d * m := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hd1]
      omega
    obtain ⟨ρ, hinj, hdet_imm⟩ := imm_is_injective_projection_det (K := K) (n := m) (d := d)
      (M := n) hd1 hM
    let C' := C.restrict ρ
    have hC'_mr : C'.IsMultiR r := hC.restrict hinj
    have hC'_poly : C'.polynomial = imm K m d := by
      rw [DepthFourCircuit.polynomial_restrict, hpoly, hdet_imm]
    have h14 := theorem_1_4 hm_ge3 hr hdr hlog C' hC'_mr hC'_poly
    have hbase2 : (2 : ℝ) ≤ (m : ℝ) ^ ((23 : ℝ) / 25) / (20000 * Real.exp 1 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := Real.rpow_le_rpow (by positivity) hm_ge_real (by norm_num : (0 : ℝ) ≤ 23 / 25)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      linarith
    set τ := Nat.sqrt (d / r)
    set k := d / (5000 * r * τ + 3)
    have hC'_size : C'.size = C.size := rfl
    have hpow2 : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ (C.size : ℝ) := by
      rw [← hC'_size]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase2 k)
        (by norm_num)).trans h14
    -- Show `c * √n / r^(11/10) - 1 ≤ k`.
    have hk_ge : c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) - 1 ≤ (k : ℝ) := by
      -- Since `n < (d + 1) * m ≤ 2 * d * m`, `√n ≤ √(2 * d * m) ≤ 2 * √d * √m`.
      -- Also `k ≥ d / (5003 * r * τ) - 1` and `τ ≤ √(d / r)`.
      have hτ_pos : 1 ≤ τ := Nat.le_sqrt.mpr (by simpa using hdr)
      have hτ_le : (τ : ℝ) ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) := by
        rw [Real.le_sqrt (Nat.cast_nonneg τ) (by positivity)]
        have hsq : τ * τ ≤ d / r := Nat.sqrt_le (d / r)
        have h1 : (τ * τ : ℝ) ≤ ((d / r : ℕ) : ℝ) := by exact_mod_cast hsq
        have h2 : ((d / r : ℕ) : ℝ) ≤ (d : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self d r
        linarith
      have hdiv_ge : (d : ℝ) / (5003 * (r : ℝ) * (τ : ℝ)) - 1 ≤ (k : ℝ) := by
        have hden : (5000 * r * τ + 3 : ℕ) ≤ 5003 * r * τ := by
          have : 1 ≤ r * τ := by nlinarith
          nlinarith
        have h1 : (d : ℝ) / (5003 * (r : ℝ) * (τ : ℝ)) ≤ (d : ℝ) / ((5000 * r * τ + 3 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) (by exact_mod_cast hden)
        have h2 : (d : ℝ) / ((5000 * r * τ + 3 : ℕ) : ℝ) - 1 < (k : ℝ) := by
          have hlt : d < (k + 1) * (5000 * r * τ + 3) := by
            rw [mul_comm]
            exact Nat.lt_mul_div_succ d (by omega)
          have hlt_r : (d : ℝ) < ((k : ℝ) + 1) * ((5000 * r * τ + 3 : ℕ) : ℝ) := by
            exact_mod_cast hlt
          have hdiv_lt :=
            (div_lt_iff₀ (by positivity : (0 : ℝ) < ((5000 * r * τ + 3 : ℕ) : ℝ))).mpr hlt_r
          linarith
        linarith
      have hsqrt_dr :
          Real.sqrt ((d : ℝ) / (r : ℝ)) / 5003 ≤ (d : ℝ) / (5003 * (r : ℝ) * (τ : ℝ)) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hsr_pos : (0 : ℝ) < Real.sqrt ((d : ℝ) / (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
        have heq : Real.sqrt ((d : ℝ) / (r : ℝ)) / 5003 =
            (d : ℝ) / (5003 * (r : ℝ) * Real.sqrt ((d : ℝ) / (r : ℝ))) := by
          rw [div_eq_div_iff (by norm_num) (by positivity)]
          have hsq : Real.sqrt ((d : ℝ) / (r : ℝ)) * Real.sqrt ((d : ℝ) / (r : ℝ)) =
              (d : ℝ) / (r : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          have hr0 : (r : ℝ) ≠ 0 := by positivity
          calc
            Real.sqrt ((d : ℝ) / (r : ℝ)) * (5003 * (r : ℝ) * Real.sqrt ((d : ℝ) / (r : ℝ)))
                = 5003 * (r : ℝ) *
                    (Real.sqrt ((d : ℝ) / (r : ℝ)) * Real.sqrt ((d : ℝ) / (r : ℝ))) := by ring
            _ = 5003 * (r : ℝ) * ((d : ℝ) / (r : ℝ)) := by rw [hsq]
            _ = (d : ℝ) * 5003 := by field_simp [hr0]
        rw [heq]
        exact div_le_div_of_nonneg_left hd_pos.le (by positivity)
          (mul_le_mul_of_nonneg_left hτ_le (by positivity))
      -- Compare `c * √n / r^(11/10)` with `√(d / r) / 5003`.
      have hn_le_2dm : (n : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := by
        have hlt : n < (d + 1) * m := by
          rw [mul_comm]
          exact Nat.lt_mul_div_succ n hm_pos
        have hle : n ≤ 2 * d * m := by nlinarith
        exact_mod_cast hle
      have hsqrtn : Real.sqrt (n : ℝ) ≤ 2000 * Real.sqrt (d : ℝ) * (r : ℝ) ^ ((25 : ℝ) / 46) := by
        have h1 : (n : ℝ) ≤ (2 * 10 ^ 6) * (d : ℝ) * (r : ℝ) ^ ((25 : ℝ) / 23) := by
          calc
            (n : ℝ) ≤ 2 * (d : ℝ) * (m : ℝ) := hn_le_2dm
            _ ≤ 2 * (d : ℝ) * (10 ^ 6 * (r : ℝ) ^ ((25 : ℝ) / 23)) :=
                mul_le_mul_of_nonneg_left hm_upper (by positivity)
            _ = (2 * 10 ^ 6) * (d : ℝ) * (r : ℝ) ^ ((25 : ℝ) / 23) := by ring
        have hsq := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)] at hsq
        have h2m : Real.sqrt (2 * 10 ^ 6 : ℝ) ≤ 2000 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hrpow_sq : Real.sqrt ((r : ℝ) ^ ((25 : ℝ) / 23)) = (r : ℝ) ^ ((25 : ℝ) / 46) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
        rw [hrpow_sq] at hsq
        exact hsq.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h2m (Real.sqrt_nonneg _)) (by positivity))
      have hr_exp : (r : ℝ) ^ ((25 : ℝ) / 46) * Real.sqrt (r : ℝ) ≤ (r : ℝ) ^ ((11 : ℝ) / 10) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by norm_num)
      have hmain : c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) ≤
          Real.sqrt ((d : ℝ) / (r : ℝ)) / 5003 := by
        rw [Real.sqrt_div (Nat.cast_nonneg d), div_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep1 : c * Real.sqrt (n : ℝ) * (Real.sqrt (r : ℝ) * 5003) ≤
            (c * 2000 * 5003) * Real.sqrt (d : ℝ) *
              ((r : ℝ) ^ ((25 : ℝ) / 46) * Real.sqrt (r : ℝ)) := by
          have hmul :=
            mul_le_mul_of_nonneg_right hsqrtn (by positivity : 0 ≤ Real.sqrt (r : ℝ) * 5003)
          have hc0 : 0 ≤ c := by norm_num [c]
          nlinarith
        have hstep2 : (c * 2000 * 5003) * Real.sqrt (d : ℝ) *
              ((r : ℝ) ^ ((25 : ℝ) / 46) * Real.sqrt (r : ℝ)) ≤
            1 * Real.sqrt (d : ℝ) * (r : ℝ) ^ ((11 : ℝ) / 10) := by
          have hc_le : c * 2000 * 5003 ≤ 1 := by norm_num [c]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _))
            hr_exp (by positivity) (by positivity)
        linarith
      linarith
    have hrpow_le :
        (2 : ℝ) ^ (c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) - 1) ≤ (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
    exact (mul_le_mul_of_nonneg_left hrpow_le (by norm_num)).trans hpow2
  · -- Small-`n` regime: show `c * √n / r^(11/10) ≤ 1`, so LHS `≤ (1/2) * 2^0 = 1/2 < 1 ≤ C.size`!
    have hC_ge1 : (1 : ℝ) ≤ (C.size : ℝ) := by
      have htop_ne : C.top ≠ 0 := by
        intro h0
        have hp0 : C.polynomial = 0 := by
          rw [DepthFourCircuit.polynomial_eq]
          have : IsEmpty (Fin C.top) := by rw [h0]; infer_instance
          exact Fintype.sum_empty _
        exact det_genericMatrix_ne_zero (K := K) n (hpoly.symm.trans hp0)
      have h1 : 1 ≤ C.size := le_trans (Nat.pos_of_ne_zero htop_ne) C.top_le_size
      exact_mod_cast h1
    suffices hsmall_exp : c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) ≤ 1 by
      have hpow : (2 : ℝ) ^ (c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) - 1) ≤ 1 := by
        calc
          (2 : ℝ) ^ (c * Real.sqrt (n : ℝ) / (r : ℝ) ^ ((11 : ℝ) / 10) - 1)
              ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 := Real.rpow_zero 2
      linarith
    -- In ANY of the three failure cases of `hlarge`, `d ≤ 10^8 * r * m^(1/25)`.
    have hd_small : (d : ℝ) ≤ 10 ^ 8 * (r : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 25) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 25) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
      by_cases h1 : 1 ≤ d / r
      · by_cases h2 : Real.log (m : ℝ) ≤ 25 * (r : ℝ) * (Nat.sqrt (d / r) : ℝ)
        · have h3 : ¬ (10000 * r * Nat.sqrt (d / r) ≤ d) := fun h ↦ hlarge ⟨h1, h2, h⟩
          push Not at h3
          set τ := Nat.sqrt (d / r)
          have hτ_le : (τ : ℝ) ≤ Real.sqrt ((d : ℝ) / (r : ℝ)) := by
            rw [Real.le_sqrt (Nat.cast_nonneg τ) (by positivity)]
            have hsq : τ * τ ≤ d / r := Nat.sqrt_le (d / r)
            have ha : (τ * τ : ℝ) ≤ ((d / r : ℕ) : ℝ) := by exact_mod_cast hsq
            have hb : ((d / r : ℕ) : ℝ) ≤ (d : ℝ) / (r : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self d r
            linarith
          have hd_lt : (d : ℝ) < 10000 * (r : ℝ) * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
            have h3r : (d : ℝ) < 10000 * (r : ℝ) * (τ : ℝ) := by exact_mod_cast h3
            nlinarith
          have hd_sq : (d : ℝ) ^ 2 ≤ (10 ^ 8 * (r : ℝ)) * (d : ℝ) := by
            have hsq := sq_le_sq' (by nlinarith) hd_lt.le
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
            have hr0 : (r : ℝ) ≠ 0 := by positivity
            have hrw : (10000 : ℝ) ^ 2 * (r : ℝ) ^ 2 * ((d : ℝ) / (r : ℝ)) =
                (10 ^ 8 * (r : ℝ)) * (d : ℝ) := by
              field_simp [hr0]; ring
            linarith
          have hd_pos : 0 < (d : ℝ) := by
            have hd1 : 1 ≤ d := le_trans hr (by simpa using (Nat.le_div_iff_mul_le hr).mp h1)
            exact_mod_cast hd1
          have hd_le_r : (d : ℝ) ≤ 10 ^ 8 * (r : ℝ) := by nlinarith
          calc
            (d : ℝ) ≤ 10 ^ 8 * (r : ℝ) * 1 := by linarith
            _ ≤ 10 ^ 8 * (r : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 25) :=
                mul_le_mul_of_nonneg_left hm1 (by positivity)
        · push Not at h2
          -- `25 * r * √(d/r) < log m ≤ 50 * m^(1/50)` implies `d ≤ 10 * r * m^(1/25)`.
          have hτ_lt : (Nat.sqrt (d / r) : ℝ) < 2 * (m : ℝ) ^ ((1 : ℝ) / 50) := by
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            nlinarith
          have hsucc : ((Nat.sqrt (d / r) + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) ^ ((1 : ℝ) / 50) := by
            have hm50 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 50) :=
              Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
            push_cast; linarith
          have hd_div : ((d / r : ℕ) : ℝ) ≤ 9 * (m : ℝ) ^ ((1 : ℝ) / 25) := by
            have hlt : d / r < (Nat.sqrt (d / r) + 1) ^ 2 := by
              simpa [sq] using Nat.lt_succ_sqrt (d / r)
            have hltr : ((d / r : ℕ) : ℝ) ≤ ((Nat.sqrt (d / r) + 1 : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast hlt.le
            have hsq : ((Nat.sqrt (d / r) + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (m : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hsucc 2
            have heq : (3 * (m : ℝ) ^ ((1 : ℝ) / 50)) ^ 2 = 9 * (m : ℝ) ^ ((1 : ℝ) / 25) := by
              rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 50)) 2,
                ← Real.rpow_mul (by positivity)]
              norm_num
            linarith
          have hd_le : (d : ℝ) ≤ ((d / r : ℕ) : ℝ) * (r : ℝ) + (r : ℝ) := by
            have hdm := Nat.div_add_mod d r
            have hmod : d % r < r := Nat.mod_lt d hr
            have hnat : d ≤ (d / r) * r + r := by nlinarith
            exact_mod_cast hnat
          nlinarith
      · push Not at h1
        have hd_lt : d < r := by
          by_contra hge; push Not at hge
          have hle1 : 1 ≤ d / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hge : 1 * r ≤ d)
          omega
        have hd_r : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd_lt.le
        nlinarith
    -- Now `n ≤ (d + 1) * m ≤ 2 * 10^8 * r * m^(26/25) ≤ 2 * 10^8 * (10^6)^(26/25) * r^(1 + 26/23)`!
    have hn_bound : (n : ℝ) ≤ 10 ^ 16 * (r : ℝ) ^ ((11 : ℝ) / 5) := by
      have hdm : (n : ℝ) ≤ ((d : ℝ) + 1) * (m : ℝ) := by
        have hnat : n ≤ (d + 1) * m := by
          rw [mul_comm]
          exact (Nat.lt_mul_div_succ n hm_pos).le
        exact_mod_cast hnat
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 25) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hd1 : (d : ℝ) + 1 ≤ 2 * 10 ^ 8 * (r : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 25) := by nlinarith
      have hprod : ((d : ℝ) + 1) * (m : ℝ) ≤ 2 * 10 ^ 8 * (r : ℝ) * (m : ℝ) ^ ((26 : ℝ) / 25) := by
        have hmul := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg m)
        have hpow : (m : ℝ) ^ ((1 : ℝ) / 25) * (m : ℝ) = (m : ℝ) ^ ((26 : ℝ) / 25) := by
          conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add (by positivity)]; norm_num
        rw [mul_assoc, hpow] at hmul
        exact hmul
      have hm26 : (m : ℝ) ^ ((26 : ℝ) / 25) ≤
          (10 ^ 6 : ℝ) ^ ((26 : ℝ) / 25) * (r : ℝ) ^ ((26 : ℝ) / 23) := by
        have h1 := Real.rpow_le_rpow (by positivity) hm_upper (by norm_num : (0 : ℝ) ≤ 26 / 25)
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)] at h1
        have hexp : ((25 : ℝ) / 23) * ((26 : ℝ) / 25) = 26 / 23 := by norm_num
        rwa [hexp] at h1
      have h10_6 : (10 ^ 6 : ℝ) ^ ((26 : ℝ) / 25) ≤ 10 ^ 7 := by
        have hp : ((10 ^ 6 : ℝ) ^ ((26 : ℝ) / 25)) ^ (25 : ℕ) ≤ (10 ^ 7 : ℝ) ^ (25 : ℕ) := by
          rw [← Real.rpow_natCast _ 25, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 25 ≠ 0) (by norm_num) hp
      have hrexp : (r : ℝ) * (r : ℝ) ^ ((26 : ℝ) / 23) ≤ (r : ℝ) ^ ((11 : ℝ) / 5) := by
        conv_lhs => lhs; rw [← Real.rpow_one (r : ℝ)]
        rw [← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      calc
        (n : ℝ) ≤ 2 * 10 ^ 8 * (r : ℝ) * (m : ℝ) ^ ((26 : ℝ) / 25) := hdm.trans hprod
        _ ≤ 2 * 10 ^ 8 * (r : ℝ) * (10 ^ 7 * (r : ℝ) ^ ((26 : ℝ) / 23)) :=
            mul_le_mul_of_nonneg_left
              (hm26.trans (mul_le_mul_of_nonneg_right h10_6 (by positivity))) (by positivity)
        _ = 2 * 10 ^ 15 * ((r : ℝ) * (r : ℝ) ^ ((26 : ℝ) / 23)) := by ring
        _ ≤ 2 * 10 ^ 15 * (r : ℝ) ^ ((11 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hrexp (by norm_num)
        _ ≤ 10 ^ 16 * (r : ℝ) ^ ((11 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hsqrtn : Real.sqrt (n : ℝ) ≤ 10 ^ 8 * (r : ℝ) ^ ((11 : ℝ) / 10) := by
      have hsq := Real.sqrt_le_sqrt hn_bound
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((r : ℝ) ^ ((11 : ℝ) / 5)),
        ← Real.rpow_mul (by positivity)] at hsq
      have h10 : Real.sqrt (10 ^ 16 : ℝ) = 10 ^ 8 := by
        rw [show (10 ^ 16 : ℝ) = (10 ^ 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hexp : ((11 : ℝ) / 5) * (1 / 2) = 11 / 10 := by norm_num
      rwa [h10, hexp] at hsq
    rw [div_le_one (by positivity)]
    have hmul : c * Real.sqrt (n : ℝ) ≤ (c * 10 ^ 8) * (r : ℝ) ^ ((11 : ℝ) / 10) := by
      have := mul_le_mul_of_nonneg_left hsqrtn (by norm_num [c] : (0 : ℝ) ≤ c)
      linarith
    have hc10 : c * 10 ^ 8 ≤ 1 := by norm_num [c]
    have hrp : 0 ≤ (r : ℝ) ^ ((11 : ℝ) / 10) := by positivity
    exact hmul.trans (by simpa using mul_le_mul_of_nonneg_right hc10 hrp)

end Corollary15


/-! ### Theorem 1.6: Separation of Multi-r-ic ABPs and Depth-Four Circuits -/

section Theorem16

variable {K : Type*}

/-- **Theorem 1.6**: for every `r ≥ 1` and scale parameter `τ ≥ 2`, the explicit multi-`r`-ic
polynomial `G_{N, r} = immPow K (2^17) (380 * τ) τ r` on `N = (760 * τ + 3) * τ * (2^17)^2`
variables (`τ = Θ(√N)`):
1. is computed by a multi-`r`-ic ABP (`immPowABP`) of vertex size at most `N * r + N + 1`,
2. requires every multi-`r`-ic depth-four (`ΣΠΣΠ`) circuit computing it to have size at least
   `(1 / 2) * 2 ^ (τ / 2) = 2 ^ Ω(√N)`. -/
theorem theorem_1_6 [Field K] {τ r : ℕ} (hτ : 2 ≤ τ) (hr : 1 ≤ r) :
    let n : ℕ := 2 ^ 17
    let α : ℕ := 380 * τ
    let N : ℕ := Fintype.card (Fin ((2 * α + 3) * τ) × Fin n × Fin n)
    (∃ P : MultiRABP K (Fin ((2 * α + 3) * τ) × Fin n × Fin n),
      P.polynomial = immPow K n α τ r ∧ P.IsMultiR r ∧ P.size ≤ N * r + N + 1) ∧
    (∀ C : DepthFourCircuit K (Fin ((2 * α + 3) * τ) × Fin n × Fin n),
      C.IsMultiR r →
      C.polynomial = immPow K n α τ r →
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((τ : ℝ) / 2) ≤ (C.size : ℝ)) := by
  classical
  intro n α N
  have : NeZero n := ⟨by norm_num [n]⟩
  have hτ1 : 1 ≤ τ := by omega
  constructor
  · refine ⟨immPowABP K n α τ r hτ1 hr, immPowABP_polynomial n α τ r hτ1 hr,
      immPowABP_isMultiR K n α τ r hτ1 hr, ?_⟩
    rw [immPowABP_size]
    have hN : N = (2 * α + 3) * τ * (n * n) := by
      simp only [N, Fintype.card_prod, Fintype.card_fin]
    rw [hN]
    have hn_le : n ≤ n * n := Nat.le_mul_self n
    have hstep : n + (r - 1) * n * n ≤ (r + 1) * (n * n) := by
      have h1 : (r - 1) * n * n = (r - 1) * (n * n) := by ring
      have h2 : 1 * (n * n) + (r - 1) * (n * n) = r * (n * n) := by
        rw [← add_mul]; congr 1; omega
      nlinarith
    have hmul := Nat.mul_le_mul_left ((2 * α + 3) * τ) hstep
    nlinarith
  · intro C hC hpoly
    by_cases hsmall : (C.size : ℝ) * (Real.exp 1 / (n : ℝ)) ^ τ < 1
    · obtain ⟨π, hsupp⟩ := exists_low_support_restriction (n := n) (α := α) (k := τ) (τ := τ)
        (by norm_num [n]) C hsmall
      let C' := C.restrict01 (immRestriction π)
      have hC'_mr : C'.IsMultiR r := hC.restrict01 (immRestriction_inj π)
      have hC'_poly : C'.polynomial = sspHardPoly K n α τ r := by
        rw [DepthFourCircuit.polynomial_restrict01, hpoly,
          projection_immPow_immRestriction hr π]
      have hlb := (theorem_7_8 (K := K) (k := τ) (r := r) (τ := τ) hr hτ).2 C' hC'_mr hsupp hC'_poly
      have htop_le : (C'.top : ℝ) ≤ (C.size : ℝ) := by
        exact_mod_cast (show C'.top ≤ C.size from C.top_le_size)
      exact hlb.trans htop_le
    · push Not at hsmall
      have hC_ge : ((n : ℝ) / Real.exp 1) ^ τ ≤ (C.size : ℝ) := by
        have hpos : (0 : ℝ) < (Real.exp 1 / (n : ℝ)) ^ τ := by positivity
        have h1 : 1 / (Real.exp 1 / (n : ℝ)) ^ τ ≤ (C.size : ℝ) :=
        (div_le_iff₀ hpos).mpr (by linarith)
        have heq : 1 / (Real.exp 1 / (n : ℝ)) ^ τ = ((n : ℝ) / Real.exp 1) ^ τ := by
          rw [div_pow, one_div_div, div_pow]
        rwa [heq] at h1
      have hbase : (2 : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
        rw [le_div_iff₀ (Real.exp_pos 1)]
        have := Real.exp_one_lt_d9
        norm_num [n]; linarith
      have hpow : (2 : ℝ) ^ ((τ : ℝ) / 2) ≤ ((n : ℝ) / Real.exp 1) ^ τ := by
        calc
          (2 : ℝ) ^ ((τ : ℝ) / 2) ≤ (2 : ℝ) ^ (τ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [Nat.cast_nonneg (α := ℝ) τ])
          _ = (2 : ℝ) ^ τ := Real.rpow_natCast 2 τ
          _ ≤ ((n : ℝ) / Real.exp 1) ^ τ := pow_le_pow_left₀ (by norm_num) hbase τ
      linarith

end Theorem16

/-! ### Joint Non-Vacuity Witnesses on Intended-Domain Objects -/

section NonVacuity

/-- Joint non-vacuity witness for **Theorem 1.2**: over `ℚ`, `N = 2`, `r = 2`, the homogeneous
multi-`2`-ic polynomial `P_{2, 2}` has a certified homogeneous multi-`2`-ic formula witnessing
non-vacuity of the parameter and model hypotheses. -/
theorem witness_theorem_1_2 :
    ∃ (N r : ℕ) (F : SPFormula ℚ N),
      1 ≤ N ∧ 1 ≤ r ∧
      IsHomogeneousFormula F ∧
      IsMultiScalarFormula r F ∧
      F.polynomial = targetPolyP ℚ N r ∧
      1 ≤ treeLeaves F := by
  -- For `N = 2, r = 2`: `P_{2, 2} = X_0^2 + X_1^2`, computed by a 4-leaf homogeneous multi-2-ic
  -- formula.
  let sq0 : SPFormula ℚ 2 := SPFormula.mul ![.input 0, .input 0]
  let sq1 : SPFormula ℚ 2 := SPFormula.mul ![.input 1, .input 1]
  let F : SPFormula ℚ 2 := SPFormula.add ![1, 1] ![sq0, sq1]
  refine ⟨2, 2, F, by omega, by omega, ?_, ?_, ?_, one_le_treeLeaves F⟩
  · -- Homogeneity of `F`
    have hpoly : F.polynomial = (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2 := by
      simp [F, sq0, sq1, Fin.sum_univ_two, Fin.prod_univ_two, sq]
    refine isHomogeneousFormula_add _ _ ⟨2, ?_⟩ fun j ↦ ?_
    · rw [hpoly]
      exact MvPolynomial.IsHomogeneous.add
        (by simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2)
        (by simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2)
    · fin_cases j
      · refine isHomogeneousFormula_mul _ ⟨2, ?_⟩ (fun k ↦ ?_)
        · simp only [SPFormula.polynomial_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, SPFormula.polynomial_input, ← sq]
          simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
        · fin_cases k <;> exact isHomogeneousFormula_input _
      · refine isHomogeneousFormula_mul _ ⟨2, ?_⟩ (fun k ↦ ?_)
        · simp only [SPFormula.polynomial_mul, Fin.prod_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, SPFormula.polynomial_input, ← sq]
          simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2
        · fin_cases k <;> exact isHomogeneousFormula_input _
  · -- `IsMultiScalarFormula 2 F`
    rw [isMultiScalarFormula_iff]
    intro i
    fin_cases i <;> simp [F, sq0, sq1, Fin.sum_univ_two]
  · -- `F.polynomial = targetPolyP ℚ 2 2`
    rw [targetPolyP_eq]
    have hpow : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [hpow, Finset.sum_pair (by decide)]
    simp [F, sq0, sq1, Fin.sum_univ_two, Fin.prod_univ_two, sq]

/-- Joint non-vacuity witness for **Theorem 1.7 / Corollary 1.8 / Theorem 1.4 / Corollary 1.5**:
over `ℚ`, `IMM_{3, 5}` and `Det_2` have concrete multi-`1`-ic depth-three and depth-four circuits
witnessing that all circuit hypotheses are jointly satisfiable. -/
theorem witness_det_depthThree_and_depthFour :
    (∃ C : DepthThreeCircuit ℚ (Fin (2 * 2)),
      C.IsMultiR 1 ∧ C.polynomial = (genericMatrix ℚ 2).det) ∧
    (∃ C : DepthFourCircuit ℚ (Fin (2 * 2)),
      C.IsMultiR 1 ∧ C.polynomial = (genericMatrix ℚ 2).det) := by
  -- `Det_2 = X_0 * X_3 - X_1 * X_2` is a 2-term multilinear `ΣΠΣ` circuit!
  let mkVar (v : Fin 4) : AffineForm ℚ (Fin 4) :=
    { coeffs := fun u ↦ if u = v then 1 else 0, constTerm := 0 }
  let t0 : DepthThreeTerm ℚ (Fin (2 * 2)) :=
    { fanIn := 2, factors := fun j ↦ if j = 0 then mkVar 0 else mkVar 3 }
  let t1 : DepthThreeTerm ℚ (Fin (2 * 2)) :=
    { fanIn := 2, factors := fun j ↦ if j = 0 then mkVar 1 else mkVar 2 }
  let C3 : DepthThreeCircuit ℚ (Fin (2 * 2)) :=
    { topFanIn := 2
      outCoeff := fun i ↦ if i = 0 then 1 else -1
      terms := fun i ↦ if i = 0 then t0 else t1 }
  have hC3_mr : C3.IsMultiR 1 := by
    intro v
    rw [DepthThreeCircuit.formalDeg_eq, Finset.sup_le_iff]
    intro i _
    have ht0 : t0.formalDeg v ≤ 1 := by
      rw [DepthThreeTerm.formalDeg_eq, Fin.sum_univ_two]
      fin_cases v <;> simp [t0, AffineForm.formalDeg_eq_ite, mkVar]
    have ht1 : t1.formalDeg v ≤ 1 := by
      rw [DepthThreeTerm.formalDeg_eq, Fin.sum_univ_two]
      fin_cases v <;> simp [t1, AffineForm.formalDeg_eq_ite, mkVar]
    fin_cases i
    · exact ht0
    · exact ht1
  have hC3_poly : C3.polynomial = (genericMatrix ℚ 2).det := by
    have hmk : ∀ v : Fin 4, (mkVar v).polynomial = X v := fun v ↦ by
      simp only [AffineForm.polynomial_eq, mkVar, map_zero, add_zero]
      rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; simp [huv]
      · intro h; exact absurd (Finset.mem_univ v) h
    have ht0_poly : t0.polynomial = X (0 : Fin 4) * X 3 := by
      rw [DepthThreeTerm.polynomial_eq, Fin.prod_univ_two]
      simp [t0, hmk]
    have ht1_poly : t1.polynomial = X (1 : Fin 4) * X 2 := by
      rw [DepthThreeTerm.polynomial_eq, Fin.prod_univ_two]
      simp [t1, hmk]
    have h10_fin : (1 : Fin 2) ≠ 0 := by decide
    rw [DepthThreeCircuit.polynomial_eq, Fin.sum_univ_two]
    simp only [C3, ↓reduceIte, h10_fin, ht0_poly, ht1_poly, map_one, one_mul, map_neg, neg_mul]
    rw [Matrix.det_fin_two]
    simp only [genericMatrix_eq_map_rename, Matrix.map_apply, Matrix.mvPolynomialX,
      Matrix.of_apply, rename_X]
    change X (0 : Fin 4) * X 3 + -(X 1 * X 2) =
      X (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) *
        X (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) -
      X (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))) *
        X (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))
    have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = (0 : Fin 4) := by decide
    have h01 : finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = (1 : Fin 4) := by decide
    have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = (2 : Fin 4) := by decide
    have h11 : finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = (3 : Fin 4) := by decide
    rw [h00, h01, h10, h11]; ring
  exact ⟨⟨C3, hC3_mr, hC3_poly⟩,
    ⟨DepthFourCircuit.ofDepthThree C3, DepthFourCircuit.isMultiR_ofDepthThree hC3_mr,
      (DepthFourCircuit.polynomial_ofDepthThree C3).trans hC3_poly⟩⟩

end NonVacuity

end Papers.toc_v014a016
