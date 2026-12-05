module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongwan Haah, "Product Decomposition of
   Periodic Functions in Quantum Signal Processing", arXiv:1806.10236,
   https://arxiv.org/abs/1806.10236, DOI: https://doi.org/10.22331/q-2019-10-07-190. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_10236.Complementing
public import Papers.arxiv_1806_10236.JacobiAnger

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Root Separation and Steps 1–3 Analysis (Lemma 5 & Section 4.2 of `arXiv:1806.10236`)

This module formalizes Lemma 5 (, `main.tex:789–830`) and Steps 1–3
of Section 4 (`main.tex:594–786`) of Jeongwan Haah, *Product Decomposition of Periodic Functions
in Quantum Signal Processing* (`arXiv:1806.10236`):

- `discrete_fourier_coeff_eq` and `norm_coeff_le_of_bound_on_circle`: exact $D$-point discrete
  Fourier recovery and $|a_j| \le M$ from $|f(z)| \le M$ on $U(1)$;
- `root_separation`: Lemma 5 (`lem:root-separation`), proving every root of a real-on-circle
  Laurent polynomial of degree $d \ge 1$ with $0 < m \le f(z) \le M$ on $U(1)$ is at distance
  at least $m / (4 M d^2)$ from $U(1)$;
- `step1_rational_approx`: Step 1 dyadic-rational approximation satisfying conditions (i)–(iv)
  (`main.tex:692–703`);
- `step2_root_modulus_bound`: Step 2 Cauchy root-modulus bound (`main.tex:728–747`);
- `step3_linear_product_perturbation` and `step3_eval_perturbation`: Step 3 factorized
  evaluation perturbation via Lemma 5 (`main.tex:753–786`).
-/

public section

namespace Papers.arxiv_1806_10236

open LaurentPolynomial


/-! ## Discrete Fourier Coefficient Recovery and Lemma 5 (Root Separation) -/

/-- Exact $D$-point discrete Fourier recovery of coefficients of a scalar Laurent polynomial of
degree $\le d$ whenever $D \ge 2d + 1$ (`main.tex:621–625, 805–808`). -/
theorem discrete_fourier_coeff_eq {d D : ℕ} (hD : 2 * d + 1 ≤ D) {f : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe d f) {j : ℤ} (hj : |j| ≤ (d : ℤ)) :
    f.coeff j = (D : ℂ)⁻¹ * ∑ k ∈ Finset.range D,
      Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (-j) *
        evalC (Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)) f := by
  have hD_pos : 0 < D := by omega
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k ∈ Finset.range D,
      Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (-j) *
        evalC (Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)) f =
      ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), f.coeff m *
        Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (m - j) := by
    intro k _
    rw [evalC_eq_sum_Icc hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set u : ℂ := Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)
    have hu0 : u ≠ 0 := Complex.exp_ne_zero _
    rw [zpow_sub₀ hu0, zpow_neg, div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      (∑ k ∈ Finset.range D, f.coeff m *
        Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (m - j)) =
      if m = j then (D : ℂ) * f.coeff m else 0 := by
    intro m hm
    rw [← Finset.mul_sum, sum_root_of_unity_eq hD_pos (m - j)]
    have hm_abs : |m| ≤ (d : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
    have hdiff_lt : |m - j| < (D : ℤ) := by
      have htri : |m - j| ≤ |m| + |j| := abs_sub m j
      omega
    have hdvd_iff : (D : ℤ) ∣ (m - j) ↔ m = j := by
      constructor
      · intro hdvd
        by_contra hne
        have hpos : 0 < (m - j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
        have hle : D ≤ (m - j).natAbs := Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdvd)
        have hle' : (D : ℤ) ≤ |m - j| := by
          have : (D : ℤ) ≤ ((m - j).natAbs : ℤ) := Int.ofNat_le.mpr hle
          simpa [Int.natCast_natAbs] using this
        linarith
      · rintro rfl; simp
    by_cases hmj : m = j
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdvd_iff.mpr hmj) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmj h), mul_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdvd_iff.mp h) hmj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmj), mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mpr (abs_le.mp hj)) h)]
  field_simp [hD0]

/-- Fourier coefficient bound (`main.tex:730–731, 805–808`): if $f$ has degree $\le d$ and
$|f(z)| \le M$ on $U(1)$, then $|f_j| \le M$ for every $j \in \mathbb{Z}$. -/
theorem norm_coeff_le_of_bound_on_circle {d : ℕ} {f : ℂ[T;T⁻¹]}
    (hf : HasLaurentDegreeLe d f) {M : ℝ} (hM : 0 ≤ M)
    (hbnd : ∀ z : ℂ, ‖z‖ = 1 → ‖evalC z f‖ ≤ M) (j : ℤ) :
    ‖f.coeff j‖ ≤ M := by
  by_cases hj : |j| ≤ (d : ℤ)
  · set D : ℕ := 2 * d + 1
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    rw [discrete_fourier_coeff_eq (D := D) le_rfl hf hj, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ k ∈ Finset.range D,
        Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (-j) *
          evalC (Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)) f‖ ≤
        (D : ℝ) * M := by
      calc
        _ ≤ ∑ k ∈ Finset.range D,
            ‖Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I) ^ (-j) *
              evalC (Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)) f‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range D, M := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hu : ‖Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)‖ = 1 :=
              Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, norm_zpow, hu, one_zpow, one_mul]
            exact hbnd _ hu
        _ = (D : ℝ) * M := by simp
    calc
      (D : ℝ)⁻¹ * ‖_‖ ≤ (D : ℝ)⁻¹ * ((D : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD_pos.le)
      _ = M := by field_simp [ne_of_gt hD_pos]
  · push Not at hj
    rw [hf.coeff_eq_zero hj, norm_zero]
    exact hM

/-- Helper: elementary bound `‖(1 + w)^r - 1‖ ≤ (1 + ‖w‖)^r - 1` for $r \in \mathbb{N}$. -/
private theorem norm_one_add_pow_sub_one_le (w : ℂ) (r : ℕ) :
    ‖(1 + w) ^ r - 1‖ ≤ (1 + ‖w‖) ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hid : (1 + w) ^ (r + 1) - 1 = ((1 + w) ^ r - 1) * (1 + w) + w := by
      rw [pow_succ]; ring
    rw [hid]
    have h1w : ‖1 + w‖ ≤ 1 + ‖w‖ := by
      simpa [norm_one] using norm_add_le (1 : ℂ) w
    have hsub_nonneg : 0 ≤ (1 + ‖w‖) ^ r - 1 := by
      have : (1 : ℝ) ≤ (1 + ‖w‖) ^ r := one_le_pow₀ (by linarith [norm_nonneg w])
      linarith
    calc
      ‖((1 + w) ^ r - 1) * (1 + w) + w‖
          ≤ ‖((1 + w) ^ r - 1) * (1 + w)‖ + ‖w‖ := norm_add_le _ _
      _ = ‖(1 + w) ^ r - 1‖ * ‖1 + w‖ + ‖w‖ := by rw [norm_mul]
      _ ≤ ((1 + ‖w‖) ^ r - 1) * (1 + ‖w‖) + ‖w‖ := by
            gcongr
      _ = (1 + ‖w‖) ^ (r + 1) - 1 := by rw [pow_succ]; ring

/-- Helper: elementary bound `‖(1 + w)⁻¹^r - 1‖ ≤ (1 - ‖w‖)⁻¹^r - 1` for `‖w‖ < 1`. -/
private theorem norm_one_add_inv_pow_sub_one_le {w : ℂ} (hw : ‖w‖ < 1) (r : ℕ) :
    ‖((1 + w)⁻¹) ^ r - 1‖ ≤ ((1 - ‖w‖)⁻¹) ^ r - 1 := by
  have h1sub_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have hnorm_ge : 1 - ‖w‖ ≤ ‖1 + w‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + w‖ + ‖w‖ := by
      have := norm_sub_le (1 + w) w
      simpa using this
    rw [norm_one] at htri
    linarith
  have h1w_pos : 0 < ‖1 + w‖ := lt_of_lt_of_le h1sub_pos hnorm_ge
  have h1w_ne : 1 + w ≠ 0 := norm_pos_iff.mp h1w_pos
  have hinv_le : ‖(1 + w)⁻¹‖ ≤ (1 - ‖w‖)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ h1sub_pos hnorm_ge
  have hstep1 : ‖(1 + w)⁻¹ - 1‖ ≤ (1 - ‖w‖)⁻¹ - 1 := by
    have hsub : (1 + w)⁻¹ - 1 = -w * (1 + w)⁻¹ := by
      field_simp [h1w_ne]; ring
    rw [hsub, norm_mul, norm_neg, norm_inv]
    have hdiv : ‖w‖ * ‖1 + w‖⁻¹ ≤ ‖w‖ * (1 - ‖w‖)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ h1sub_pos hnorm_ge) (norm_nonneg w)
    have heq : ‖w‖ * (1 - ‖w‖)⁻¹ = (1 - ‖w‖)⁻¹ - 1 := by
      field_simp [ne_of_gt h1sub_pos]; ring
    linarith
  induction r with
  | zero => simp
  | succ r ih =>
    have hid : ((1 + w)⁻¹) ^ (r + 1) - 1 =
        (((1 + w)⁻¹) ^ r - 1) * (1 + w)⁻¹ + ((1 + w)⁻¹ - 1) := by
      rw [pow_succ]; ring
    rw [hid]
    have hinv_ge1 : 1 ≤ (1 - ‖w‖)⁻¹ := one_le_inv₀ h1sub_pos |>.mpr (by linarith [norm_nonneg w])
    have hsub_nonneg : 0 ≤ ((1 - ‖w‖)⁻¹) ^ r - 1 := by
      linarith [one_le_pow₀ hinv_ge1 (n := r)]
    calc
      ‖(((1 + w)⁻¹) ^ r - 1) * (1 + w)⁻¹ + ((1 + w)⁻¹ - 1)‖
          ≤ ‖(((1 + w)⁻¹) ^ r - 1) * (1 + w)⁻¹‖ + ‖(1 + w)⁻¹ - 1‖ := norm_add_le _ _
      _ = ‖((1 + w)⁻¹) ^ r - 1‖ * ‖(1 + w)⁻¹‖ + ‖(1 + w)⁻¹ - 1‖ := by rw [norm_mul]
      _ ≤ (((1 - ‖w‖)⁻¹) ^ r - 1) * (1 - ‖w‖)⁻¹ + ((1 - ‖w‖)⁻¹ - 1) := by
            have hmul := mul_le_mul ih hinv_le (norm_nonneg _) hsub_nonneg
            linarith
      _ = ((1 - ‖w‖)⁻¹) ^ (r + 1) - 1 := by rw [pow_succ]; ring

/-- Helper: Bernoulli's inequality `1 - d * x ≤ (1 - x) ^ d` for `x ≤ 1`. -/
private theorem bernoulli_sub_le_pow {x : ℝ} (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (d : ℝ) * x) * (1 - x) ≤ (1 - x) ^ d * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- **Lemma 5 (, `main.tex:789–830`)**:
If a real-on-circle Laurent polynomial $f$ of degree $d \ge 1$ satisfies
$0 < m \le f(z) \le M$ for all $z \in U(1)$, then every nonzero root $z_0$ of $f$ is at
distance at least $m / (4 M d^2)$ from every point $u \in U(1)$. -/
theorem root_separation {d : ℕ} (hd : 1 ≤ d) {f : ℂ[T;T⁻¹]}
    (hreal : IsRealOnCircle f) (hdeg : HasLaurentDegree d f)
    {m M : ℝ} (hm : 0 < m)
    (hbnd : ∀ z : ℂ, ‖z‖ = 1 → m ≤ (evalC z f).re ∧ (evalC z f).re ≤ M)
    {z₀ : ℂ} (hz₀_ne : z₀ ≠ 0) (hroot : evalC z₀ f = 0)
    {u : ℂ} (hu : ‖u‖ = 1) :
    m / (4 * M * (d : ℝ) ^ 2) ≤ ‖z₀ - u‖ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hm_le_M : m ≤ M := by
    have h1 := hbnd 1 (by simp)
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hm hm_le_M
  set x : ℝ := ‖z₀ - u‖
  by_cases hx_big : 1 / (2 * (d : ℝ)) ≤ x
  · have hstep1 : m / (4 * M * (d : ℝ) ^ 2) ≤ 1 / (4 * (d : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hstep2 : 1 / (4 * (d : ℝ) ^ 2) ≤ 1 / (2 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      nlinarith
    exact (hstep1.trans hstep2).trans hx_big
  · push Not at hx_big
    have hx_lt1 : x < 1 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      have hhalf : 1 / (2 * (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hcoeff_le : ∀ j : ℤ, ‖f.coeff j‖ ≤ M := by
      refine norm_coeff_le_of_bound_on_circle hdeg.degreeLe hM_pos.le fun z hz ↦ ?_
      have hz_im := hreal.im_evalC hz
      have hz_re := hbnd z hz
      have hz_eq : evalC z f = ((evalC z f).re : ℂ) := by
        apply Complex.ext <;> simp [hz_im]
      rw [hz_eq, Complex.norm_of_nonneg (le_trans hm.le hz_re.1)]
      exact hz_re.2
    have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
    set w : ℂ := (z₀ - u) / u
    have hw_norm : ‖w‖ = x := by
      rw [norm_div, hu, div_one]
    have hz0_eq : z₀ = u * (1 + w) := by
      dsimp only [w]
      field_simp [hu0]; ring
    have h1w_ne : 1 + w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hz0_eq
      exact hz₀_ne hz0_eq
    -- Write `evalC u f = evalC u f - evalC z₀ f = ∑_{j ≠ 0} f_j u^j (1 - (1 + w)^j)`
    have hdiff_eval : evalC u f =
        ∑ j ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
          f.coeff j * u ^ j * (1 - (1 + w) ^ j) := by
      have h0 : evalC u f = evalC u f - evalC z₀ f := by rw [hroot, sub_zero]
      rw [h0, evalC_eq_sum_Icc hdeg.degreeLe u, evalC_eq_sum_Icc hdeg.degreeLe z₀,
        ← Finset.sum_sub_distrib]
      have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.add_sum_erase _ _ hmem0]
      simp only [zpow_zero, mul_one, sub_self, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz0_eq, mul_zpow]
      ring
    -- Every nonzero term `|j| ≤ d` satisfies `‖1 - (1 + w)^j‖ ≤ (1 - x)⁻¹^d - 1`
    have h1sub_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
    have hinv_ge1 : 1 ≤ (1 - x)⁻¹ :=
      (one_le_inv₀ h1sub_pos).mpr (by linarith [norm_nonneg (z₀ - u)])
    have hterm_le : ∀ j ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
        ‖f.coeff j * u ^ j * (1 - (1 + w) ^ j)‖ ≤ M * (((1 - x)⁻¹) ^ d - 1) := by
      intro j hj
      have hj_icc := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj)
      rw [norm_mul, norm_mul, norm_zpow, hu, one_zpow, mul_one, norm_sub_rev]
      have hpow_le : ‖(1 + w) ^ j - 1‖ ≤ ((1 - x)⁻¹) ^ d - 1 := by
        cases j with
        | ofNat r =>
          rw [Int.ofNat_eq_natCast, zpow_natCast]
          have hr_le : r ≤ d := by rw [Int.ofNat_eq_natCast] at hj_icc; omega
          have h1x_le : 1 + x ≤ (1 - x)⁻¹ := by
            rw [← one_div, le_div_iff₀ h1sub_pos]
            nlinarith [sq_nonneg x]
          calc
            ‖(1 + w) ^ r - 1‖ ≤ (1 + ‖w‖) ^ r - 1 := norm_one_add_pow_sub_one_le w r
            _ = (1 + x) ^ r - 1 := by rw [hw_norm]
            _ ≤ ((1 - x)⁻¹) ^ r - 1 := by
                  linarith [pow_le_pow_left₀ (by linarith [norm_nonneg (z₀ - u)]) h1x_le r]
            _ ≤ ((1 - x)⁻¹) ^ d - 1 := by
                  linarith [pow_le_pow_right₀ hinv_ge1 hr_le]
        | negSucc r =>
          set q : ℕ := r + 1
          have hq_le : q ≤ d := by rw [Int.negSucc_eq] at hj_icc; omega
          have hzp : (1 + w) ^ Int.negSucc r = ((1 + w)⁻¹) ^ q := by
            rw [Int.negSucc_eq, show -((r : ℤ) + 1) = -(q : ℤ) by omega, zpow_neg,
              zpow_natCast, inv_pow]
          rw [hzp]
          calc
            ‖((1 + w)⁻¹) ^ q - 1‖ ≤ ((1 - ‖w‖)⁻¹) ^ q - 1 :=
              norm_one_add_inv_pow_sub_one_le (by rwa [hw_norm]) q
            _ = ((1 - x)⁻¹) ^ q - 1 := by rw [hw_norm]
            _ ≤ ((1 - x)⁻¹) ^ d - 1 := by linarith [pow_le_pow_right₀ hinv_ge1 hq_le]
      have hsub_nonneg : 0 ≤ ((1 - x)⁻¹) ^ d - 1 := by linarith [one_le_pow₀ hinv_ge1 (n := d)]
      exact mul_le_mul (hcoeff_le j) hpow_le (norm_nonneg _) hM_pos.le
    -- Card of `(Icc (-d) d).erase 0` is `2 * d`
    have hcard : ((Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0).card = 2 * d := by
      have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.card_erase_of_mem hmem0, Int.card_Icc]
      omega
    have hm_le_norm : m ≤ ‖evalC u f‖ := by
      have hu_im := hreal.im_evalC hu
      have hu_re := (hbnd u hu).1
      have hu_eq : evalC u f = ((evalC u f).re : ℂ) := by
        apply Complex.ext <;> simp [hu_im]
      rw [hu_eq, Complex.norm_of_nonneg (le_trans hm.le hu_re)]
      exact hu_re
    -- Apply Bernoulli to bound `(1 - x)⁻¹^d - 1 ≤ 2 * d * x`
    have hbern_bound : ((1 - x)⁻¹) ^ d - 1 ≤ 2 * (d : ℝ) * x := by
      have hbern := bernoulli_sub_le_pow hx_lt1.le d
      have hdx : (d : ℝ) * x ≤ 1 / 2 := by
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hx_big
        linarith
      have hpow_ge : (1 / 2 : ℝ) ≤ (1 - x) ^ d := by linarith
      have hpow_pos : 0 < (1 - x) ^ d := by linarith
      rw [inv_pow]
      have hsub : ((1 - x) ^ d)⁻¹ - 1 = (1 - (1 - x) ^ d) / (1 - x) ^ d := by
        field_simp [ne_of_gt hpow_pos]
      rw [hsub, div_le_iff₀ hpow_pos]
      have hnum : 1 - (1 - x) ^ d ≤ (d : ℝ) * x := by linarith
      have hdx0 : 0 ≤ (d : ℝ) * x := mul_nonneg hd_pos.le (norm_nonneg _)
      nlinarith
    have hmain : m ≤ 4 * M * (d : ℝ) ^ 2 * x := by
      calc
        m ≤ ‖evalC u f‖ := hm_le_norm
        _ = ‖∑ j ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
              f.coeff j * u ^ j * (1 - (1 + w) ^ j)‖ := by rw [hdiff_eval]
        _ ≤ ∑ j ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
              ‖f.coeff j * u ^ j * (1 - (1 + w) ^ j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
              (M * (((1 - x)⁻¹) ^ d - 1)) := Finset.sum_le_sum hterm_le
        _ = (2 * (d : ℝ)) * (M * (((1 - x)⁻¹) ^ d - 1)) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
        _ ≤ (2 * (d : ℝ)) * (M * (2 * (d : ℝ) * x)) := by
              have := mul_le_mul_of_nonneg_left hbern_bound hM_pos.le
              exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 4 * M * (d : ℝ) ^ 2 * x := by ring
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-! ## Section 4, Step 1: Dyadic-Rational Approximation -/

/-- Rounding a real number $r$ onto the dyadic grid $2^{-k}\mathbb{Z}$ with threshold $\tau$:
values with $|r| < \tau$ are zeroed out, and values with $|r| \ge \tau$ are rounded away from $0$
to an integer multiple of $2^{-k}$, keeping magnitude $\ge \tau$ with error $\le 2^{-k}$. -/
private noncomputable def dyadicThresholdRound (τ : ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  if |r| < τ then 0
  else if 0 ≤ r then (⌈r * (2 : ℝ) ^ k⌉ : ℤ) / (2 : ℝ) ^ k
  else (⌊r * (2 : ℝ) ^ k⌋ : ℤ) / (2 : ℝ) ^ k

private theorem dyadicThresholdRound_props {τ : ℝ} (hτ : 0 < τ) (k : ℕ)
    (hstep : ((2 : ℝ) ^ k)⁻¹ ≤ τ) (r : ℝ) :
    |dyadicThresholdRound τ k r - r| ≤ τ ∧
    (dyadicThresholdRound τ k r ≠ 0 → τ ≤ |dyadicThresholdRound τ k r|) ∧
    ∃ m : ℤ, (2 : ℝ) ^ k * dyadicThresholdRound τ k r = (m : ℝ) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  unfold dyadicThresholdRound
  split_ifs with hlt hnonneg
  · refine ⟨by simpa using hlt.le, fun h ↦ absurd rfl h, 0, by simp⟩
  · push Not at hlt
    have hceil_ge : r * (2 : ℝ) ^ k ≤ (⌈r * (2 : ℝ) ^ k⌉ : ℤ) := Int.le_ceil _
    have hceil_lt : ((⌈r * (2 : ℝ) ^ k⌉ : ℤ) : ℝ) < r * (2 : ℝ) ^ k + 1 := Int.ceil_lt_add_one _
    have hval_ge : r ≤ ((⌈r * (2 : ℝ) ^ k⌉ : ℤ) : ℝ) / (2 : ℝ) ^ k :=
      (le_div_iff₀ h2k_pos).mpr hceil_ge
    have hval_le : ((⌈r * (2 : ℝ) ^ k⌉ : ℤ) : ℝ) / (2 : ℝ) ^ k ≤ r + ((2 : ℝ) ^ k)⁻¹ := by
      rw [div_le_iff₀ h2k_pos]
      have : (r + ((2 : ℝ) ^ k)⁻¹) * (2 : ℝ) ^ k = r * (2 : ℝ) ^ k + 1 := by
        field_simp [ne_of_gt h2k_pos]
      linarith
    have hr_ge : τ ≤ r := by rwa [abs_of_nonneg hnonneg] at hlt
    refine ⟨?_, ?_, ⌈r * (2 : ℝ) ^ k⌉, by field_simp [ne_of_gt h2k_pos]⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · intro _; rw [abs_of_nonneg (by linarith)]; linarith
  · push Not at hlt hnonneg
    have hfl_le : ((⌊r * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) ≤ r * (2 : ℝ) ^ k := Int.floor_le _
    have hfl_gt : r * (2 : ℝ) ^ k - 1 < ((⌊r * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) := Int.sub_one_lt_floor _
    have hval_le : ((⌊r * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k ≤ r :=
      (div_le_iff₀ h2k_pos).mpr hfl_le
    have hval_ge : r - ((2 : ℝ) ^ k)⁻¹ ≤ ((⌊r * (2 : ℝ) ^ k⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k := by
      rw [le_div_iff₀ h2k_pos]
      have : (r - ((2 : ℝ) ^ k)⁻¹) * (2 : ℝ) ^ k = r * (2 : ℝ) ^ k - 1 := by
        field_simp [ne_of_gt h2k_pos]
      linarith
    have hr_le : r ≤ -τ := by rw [abs_of_neg hnonneg] at hlt; linarith
    refine ⟨?_, ?_, ⌊r * (2 : ℝ) ^ k⌋, by field_simp [ne_of_gt h2k_pos]⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · intro _; rw [abs_of_neg (by linarith)]; linarith

/-- Helper: rounding a single pure real-on-circle Laurent polynomial $f$ of degree $\le N$
while preserving purity, degree, and keeping error $\le (2N + 1)\tau$ on $U(1)$. -/
private theorem round_pure_laurent {N : ℕ} {f : ℂ[T;T⁻¹]}
    (hf_deg : HasLaurentDegreeLe N f) (hf_pure : IsPureLaurent f)
    {τ : ℝ} (hτ : 0 < τ) {k : ℕ} (hstep : ((2 : ℝ) ^ k)⁻¹ ≤ τ) :
    ∃ g : ℂ[T;T⁻¹],
      HasLaurentDegreeLe N g ∧ IsPureLaurent g ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalC z g - evalC z f‖ ≤ (2 * (N : ℝ) + 1) * τ) ∧
      (∀ j : ℤ, g.coeff j ≠ 0 → τ ≤ ‖g.coeff j‖) ∧
      (∀ j : ℤ, ∃ m : ℤ, (2 : ℂ) ^ k * g.coeff j = (m : ℂ) ∨
        (2 : ℂ) ^ k * (Complex.I * g.coeff j) = (m : ℂ)) := by
  have hsum_coeff : ∀ (s : Finset ℤ) (c : ℤ → ℂ) (j : ℤ),
      (∑ i ∈ s, LaurentPolynomial.C (c i) * LaurentPolynomial.T i).coeff j =
        if j ∈ s then c j else 0 := by
    intro s c j
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      change (LaurentPolynomial.C (c a) * LaurentPolynomial.T a).coeff j +
        (∑ i ∈ s, LaurentPolynomial.C (c i) * LaurentPolynomial.T i).coeff j = _
      rw [ih, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [Ne.symm hja, hja]
  rcases hf_pure.parity with ⟨hreal, hrec⟩ | ⟨hIreal, hIanti⟩
  · -- Case 1: real reciprocal
    let c : ℤ → ℝ := fun j ↦ dyadicThresholdRound τ k (f.coeff (|j|)).re
    let g : ℂ[T;T⁻¹] := ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      LaurentPolynomial.C (c j : ℂ) * LaurentPolynomial.T j
    have hg_coeff : ∀ j : ℤ, g.coeff j =
        if j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (c j : ℂ) else 0 :=
      hsum_coeff _ _
    have hf_symm : ∀ j : ℤ, f.coeff j = ((f.coeff |j|).re : ℂ) := by
      intro j
      have heq_abs : f.coeff j = f.coeff |j| := by
        rcases le_or_gt 0 j with hj0 | hj0
        · rw [abs_of_nonneg hj0]
        · rw [abs_of_neg hj0]
          have h := congr_arg (fun q : ℂ[T;T⁻¹] ↦ q.coeff j) hrec.invert_eq
          rw [LaurentPolynomial.invert_apply] at h
          exact h.symm
      rw [heq_abs]
      apply Complex.ext <;> simp [hreal.im_coeff |j|]
    have hg_deg : HasLaurentDegreeLe N g := by
      rw [hasLaurentDegreeLe_iff]
      intro j hj
      rw [hg_coeff]
      refine ite_eq_right_iff.mpr fun hmem ↦ ?_
      have : |j| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hmem)
      linarith
    have hg_real : IsRealLaurent g := by
      rw [isRealLaurent_iff]; intro j; rw [hg_coeff]; split_ifs <;> simp
    have hg_rec : IsReciprocal g := by
      rw [isReciprocal_iff]; ext j; rw [LaurentPolynomial.invert_apply, hg_coeff, hg_coeff]
      have hmem : -j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      by_cases hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem.mpr hj) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
        simp [c]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem.mp h) hj),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    refine ⟨g, hg_deg, ⟨isRealOnCircle_of_isReal_of_isReciprocal hg_real hg_rec,
      Or.inl ⟨hg_real, hg_rec⟩⟩, ?_, ?_, ?_⟩
    · intro z hz
      rw [evalC_eq_sum_Icc hg_deg z, evalC_eq_sum_Icc hf_deg z, ← Finset.sum_sub_distrib]
      have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
        rw [Int.card_Icc]; omega
      calc
        ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g.coeff j * z ^ j - f.coeff j * z ^ j)‖
            ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖g.coeff j * z ^ j - f.coeff j * z ^ j‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), τ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [← sub_mul, norm_mul, norm_zpow, hz, one_zpow, mul_one,
                hg_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), hf_symm j,
                ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact (dyadicThresholdRound_props hτ k hstep _).1
        _ = (2 * (N : ℝ) + 1) * τ := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    · intro j hj
      rw [hg_coeff] at hj ⊢
      split_ifs at hj ⊢ with hmem
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact (dyadicThresholdRound_props hτ k hstep _).2.1 (Complex.ofReal_ne_zero.mp hj)
      · exact absurd rfl hj
    · intro j
      rw [hg_coeff]
      split_ifs with hmem
      · obtain ⟨m, hm⟩ := (dyadicThresholdRound_props hτ k hstep (f.coeff |j|).re).2.2
        exact ⟨m, Or.inl (by exact_mod_cast hm)⟩
      · exact ⟨0, Or.inl (by simp)⟩
  · -- Case 2: `C I * f` is real and anti-reciprocal
    let h_poly : ℂ[T;T⁻¹] := LaurentPolynomial.C Complex.I * f
    have hh_coeff : ∀ j : ℤ, h_poly.coeff j = Complex.I * f.coeff j :=
      fun j ↦ LaurentPolynomial.coeff_C_mul Complex.I f j
    have hh_anti : ∀ j : ℤ, h_poly.coeff (-j) = -h_poly.coeff j := fun j ↦ by
      have h := congr_arg (fun q : ℂ[T;T⁻¹] ↦ q.coeff j) hIanti.invert_eq
      rw [LaurentPolynomial.invert_apply] at h
      exact h
    have hh_zero : h_poly.coeff 0 = 0 := by
      have h := hh_anti 0
      rw [neg_zero] at h
      have h2 : (2 : ℂ) * h_poly.coeff 0 = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    let c : ℤ → ℝ := fun j ↦
      if 0 < j then dyadicThresholdRound τ k (h_poly.coeff j).re
      else if j < 0 then -dyadicThresholdRound τ k (h_poly.coeff (-j)).re
      else 0
    let S : ℂ[T;T⁻¹] := ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      LaurentPolynomial.C (c j : ℂ) * LaurentPolynomial.T j
    let g : ℂ[T;T⁻¹] := LaurentPolynomial.C (-Complex.I) * S
    have hS_coeff : ∀ j : ℤ, S.coeff j =
        if j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (c j : ℂ) else 0 :=
      hsum_coeff _ _
    have hIg : LaurentPolynomial.C Complex.I * g = S := by
      dsimp only [g]
      rw [← mul_assoc, ← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one, one_mul]
    have hg_coeff : ∀ j : ℤ, g.coeff j = -Complex.I * S.coeff j :=
      fun j ↦ LaurentPolynomial.coeff_C_mul (-Complex.I) S j
    have hS_deg : HasLaurentDegreeLe N S := by
      rw [hasLaurentDegreeLe_iff]; intro j hj; rw [hS_coeff]
      refine ite_eq_right_iff.mpr fun hmem ↦ ?_
      have : |j| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hmem)
      linarith
    have hg_deg : HasLaurentDegreeLe N g := hasLaurentDegreeLe_C_mul _ hS_deg
    have hS_real : IsRealLaurent S := by
      rw [isRealLaurent_iff]; intro j; rw [hS_coeff]; split_ifs <;> simp
    have hS_anti : IsAntiReciprocal S := by
      rw [isAntiReciprocal_iff]; ext j; rw [LaurentPolynomial.invert_apply]
      change S.coeff (-j) = -(S.coeff j)
      rw [hS_coeff, hS_coeff]
      have hmem : -j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      by_cases hj : j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem.mpr hj) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
        dsimp only [c]
        rcases lt_trichotomy j 0 with hlt | rfl | hgt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 0 < -j) h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          simp
        · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : -j < 0) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hgt h), neg_neg]
          simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hmem.mp h) hj),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hj), neg_zero]
    have hdiff_j : ∀ j : ℤ, |c j - (h_poly.coeff j).re| ≤ τ := by
      intro j
      dsimp only [c]
      rcases lt_trichotomy j 0 with hlt | rfl | hgt
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        have hj_neg : (h_poly.coeff j).re = -(h_poly.coeff (-j)).re := by
          have h := hh_anti (-j)
          rw [neg_neg] at h
          have hre := congr_arg Complex.re h
          simpa using hre
        rw [hj_neg,
          show -dyadicThresholdRound τ k (h_poly.coeff (-j)).re - -(h_poly.coeff (-j)).re =
            -(dyadicThresholdRound τ k (h_poly.coeff (-j)).re - (h_poly.coeff (-j)).re) by ring,
          abs_neg]
        exact (dyadicThresholdRound_props hτ k hstep _).1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hh_zero]
        simp [hτ.le]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
        exact (dyadicThresholdRound_props hτ k hstep _).1
    refine ⟨g, hg_deg, ⟨isRealOnCircle_of_I_mul_real_antiReciprocal (by rwa [hIg]) (by rwa [hIg]),
      Or.inr ⟨by rwa [hIg], by rwa [hIg]⟩⟩, ?_, ?_, ?_⟩
    · intro z hz
      rw [evalC_eq_sum_Icc hg_deg z, evalC_eq_sum_Icc hf_deg z, ← Finset.sum_sub_distrib]
      have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
        rw [Int.card_Icc]; omega
      calc
        ‖∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (g.coeff j * z ^ j - f.coeff j * z ^ j)‖
            ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖g.coeff j * z ^ j - f.coeff j * z ^ j‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), τ := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              rw [← sub_mul, norm_mul, norm_zpow, hz, one_zpow, mul_one]
              have hmulI : ‖g.coeff j - f.coeff j‖ = ‖S.coeff j - h_poly.coeff j‖ := by
                have h1 : Complex.I * (g.coeff j - f.coeff j) = S.coeff j - h_poly.coeff j := by
                  rw [hg_coeff, hh_coeff]
                  linear_combination -(S.coeff j) * Complex.I_sq
                rw [← h1, norm_mul, Complex.norm_I, one_mul]
              have hh_im : (h_poly.coeff j).im = 0 := hIreal.im_coeff j
              have hh_eq : h_poly.coeff j = ((h_poly.coeff j).re : ℂ) := by
                apply Complex.ext <;> simp [hh_im]
              rw [hmulI, hS_coeff, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), hh_eq,
                ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact hdiff_j j
        _ = (2 * (N : ℝ) + 1) * τ := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    · intro j hj
      rw [hg_coeff, hS_coeff] at hj ⊢
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
      split_ifs at hj ⊢ with hmem
      · have hne : c j ≠ 0 := by
          intro h0; apply hj; simp [h0]
        rw [Complex.norm_real, Real.norm_eq_abs]
        dsimp only [c] at hne ⊢
        split_ifs at hne ⊢
        · exact (dyadicThresholdRound_props hτ k hstep _).2.1 hne
        · rw [abs_neg]
          exact (dyadicThresholdRound_props hτ k hstep _).2.1 (neg_ne_zero.mp hne)
        · exact absurd rfl hne
      · exact absurd (by simp) hj
    · intro j
      have hmulI : Complex.I * g.coeff j = S.coeff j := by
        rw [hg_coeff]
        linear_combination -(S.coeff j) * Complex.I_sq
      rw [hmulI, hS_coeff]
      split_ifs with hmem
      · dsimp only [c]
        split_ifs
        · obtain ⟨m, hm⟩ := (dyadicThresholdRound_props hτ k hstep _).2.2
          exact ⟨m, Or.inr (by exact_mod_cast hm)⟩
        · obtain ⟨m, hm⟩ := (dyadicThresholdRound_props hτ k hstep _).2.2
          refine ⟨-m, Or.inr ?_⟩
          push_cast; rw [mul_neg, neg_inj]; exact_mod_cast hm
        · exact ⟨0, Or.inr (by simp)⟩
      · exact ⟨0, Or.inr (by simp)⟩

/-- **Section 4, Step 1 (`main.tex:594–600, 689–703`)**:
For any degree $N \ge 1$, accuracy $0 < \varepsilon \le 1/100$, and pure real-on-circle Laurent
polynomials $A, B$ of degree $\le N$ with $A(z)^2 + B(z)^2 \le 1$ on $U(1)$, there exist a
dyadic precision exponent $k \in \mathbb{N}$ ($2N/\varepsilon \le 2^k \le 4N/\varepsilon$) and
pure real-on-circle Laurent polynomials $a, b$ of degree $\le N$ satisfying conditions (i)–(iv):
- (i) $a, b$ are pure and $a^2 + b^2$ is reciprocal;
- (ii) $|(a(z) + i b(z)) - (A(z) + i B(z))| \le 26 \varepsilon$ for all $z \in U(1)$;
- (iii) $a(z)^2 + b(z)^2 \le 1 - \varepsilon$ for all $z \in U(1)$;
- (iv) every nonzero coefficient of $a$ or $b$ has magnitude $\ge \varepsilon / N$ and is a
  dyadic rational (or $i$ times one) with denominator $2^k$. -/
theorem step1_rational_approx {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 100)
    {A B : ℂ[T;T⁻¹]} (hA_deg : HasLaurentDegreeLe N A) (hB_deg : HasLaurentDegreeLe N B)
    (hA_pure : IsPureLaurent A) (hB_pure : IsPureLaurent B)
    (hbnd : ∀ z : ℂ, ‖z‖ = 1 → (evalC z A).re ^ 2 + (evalC z B).re ^ 2 ≤ 1) :
    ∃ (k : ℕ) (a b : ℂ[T;T⁻¹]),
      2 * (N : ℝ) / ε ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 4 * (N : ℝ) / ε ∧
      HasLaurentDegreeLe N a ∧ HasLaurentDegreeLe N b ∧
      IsPureLaurent a ∧ IsPureLaurent b ∧ IsReciprocal (a ^ 2 + b ^ 2) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(evalC z a + Complex.I * evalC z b) - (evalC z A + Complex.I * evalC z B)‖ ≤ 26 * ε) ∧
      (∀ z : ℂ, ‖z‖ = 1 → (evalC z a).re ^ 2 + (evalC z b).re ^ 2 ≤ 1 - ε) ∧
      (∀ j : ℤ, (a.coeff j ≠ 0 → ε / (N : ℝ) ≤ ‖a.coeff j‖) ∧
        (b.coeff j ≠ 0 → ε / (N : ℝ) ≤ ‖b.coeff j‖)) ∧
      (∀ j : ℤ, (∃ m : ℤ, (2 : ℂ) ^ k * a.coeff j = (m : ℂ) ∨
          (2 : ℂ) ^ k * (Complex.I * a.coeff j) = (m : ℂ)) ∧
        (∃ m : ℤ, (2 : ℂ) ^ k * b.coeff j = (m : ℂ) ∨
          (2 : ℂ) ^ k * (Complex.I * b.coeff j) = (m : ℂ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hratio_gt1 : 1 < 2 * (N : ℝ) / ε := by
    rw [one_lt_div hε]; have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; linarith
  set k : ℕ := ⌈Real.logb 2 (2 * (N : ℝ) / ε)⌉₊
  have hlog_pos : 0 < Real.logb 2 (2 * (N : ℝ) / ε) :=
    Real.logb_pos one_lt_two hratio_gt1
  have h2k_ge : 2 * (N : ℝ) / ε ≤ (2 : ℝ) ^ k := by
    have hle : Real.logb 2 (2 * (N : ℝ) / ε) ≤ (k : ℝ) := Nat.le_ceil _
    calc
      2 * (N : ℝ) / ε = (2 : ℝ) ^ (Real.logb 2 (2 * (N : ℝ) / ε)) :=
        (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hle
      _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
  have h2k_le : (2 : ℝ) ^ k ≤ 4 * (N : ℝ) / ε := by
    have hlt : (k : ℝ) < Real.logb 2 (2 * (N : ℝ) / ε) + 1 := Nat.ceil_lt_add_one hlog_pos.le
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (2 * (N : ℝ) / ε) + 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hlt.le
      _ = (2 : ℝ) ^ (Real.logb 2 (2 * (N : ℝ) / ε)) * (2 : ℝ) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      _ = 2 * (N : ℝ) / ε * 2 := by
        rw [Real.rpow_logb zero_lt_two (by norm_num) (by positivity)]
      _ = 4 * (N : ℝ) / ε := by ring
  have hstep : ((2 : ℝ) ^ k)⁻¹ ≤ ε / (N : ℝ) := by
    have h1 : ((2 : ℝ) ^ k)⁻¹ ≤ (2 * (N : ℝ) / ε)⁻¹ :=
      inv_anti₀ (by positivity) h2k_ge
    have h2 : (2 * (N : ℝ) / ε)⁻¹ = ε / (2 * (N : ℝ)) := by field_simp
    have h3 : ε / (2 * (N : ℝ)) ≤ ε / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]; nlinarith
    linarith
  set s : ℝ := 1 - 10 * ε
  have hs_pos : 0 < s := by linarith
  have hscale_pure : ∀ {f : ℂ[T;T⁻¹]}, IsPureLaurent f →
      IsPureLaurent (LaurentPolynomial.C (s : ℂ) * f) := by
    intro f hf
    refine ⟨isRealOnCircle_smul_real s hf.realOnCircle, ?_⟩
    rcases hf.parity with ⟨hr, hrec⟩ | ⟨hIr, hIanti⟩
    · left
      refine ⟨?_, ?_⟩
      · rw [isRealLaurent_iff]; intro j
        rw [LaurentPolynomial.coeff_C_mul, Complex.im_ofReal_mul, hr.im_coeff j, mul_zero]
      · rw [isReciprocal_iff, map_mul, LaurentPolynomial.invert_C, hrec.invert_eq]
    · right
      have hcomm : LaurentPolynomial.C Complex.I * (LaurentPolynomial.C (s : ℂ) * f) =
          LaurentPolynomial.C (s : ℂ) * (LaurentPolynomial.C Complex.I * f) := by ring
      rw [hcomm]
      refine ⟨?_, ?_⟩
      · rw [isRealLaurent_iff]; intro j
        rw [LaurentPolynomial.coeff_C_mul, Complex.im_ofReal_mul, hIr.im_coeff j, mul_zero]
      · rw [isAntiReciprocal_iff, map_mul, LaurentPolynomial.invert_C, hIanti.invert_eq, mul_neg]
  obtain ⟨a, ha_deg, ha_pure, ha_err, ha_min, ha_dyad⟩ :=
    round_pure_laurent (hasLaurentDegreeLe_C_mul (s : ℂ) hA_deg) (hscale_pure hA_pure)
      (div_pos hε hN_pos) hstep
  obtain ⟨b, hb_deg, hb_pure, hb_err, hb_min, hb_dyad⟩ :=
    round_pure_laurent (hasLaurentDegreeLe_C_mul (s : ℂ) hB_deg) (hscale_pure hB_pure)
      (div_pos hε hN_pos) hstep
  have h2N1_le : (2 * (N : ℝ) + 1) * (ε / (N : ℝ)) ≤ 3 * ε := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    rw [mul_div_assoc', div_le_iff₀ hN_pos]
    nlinarith
  have hrec_sq : IsReciprocal (a ^ 2 + b ^ 2) := by
    rw [isReciprocal_iff, map_add, (isReciprocal_sq_of_isPure ha_pure).invert_eq,
      (isReciprocal_sq_of_isPure hb_pure).invert_eq]
  refine ⟨k, a, b, h2k_ge, h2k_le, ha_deg, hb_deg, ha_pure, hb_pure, hrec_sq, ?_, ?_,
    fun j ↦ ⟨ha_min j, hb_min j⟩, fun j ↦ ⟨ha_dyad j, hb_dyad j⟩⟩
  · intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have hA_norm : ‖evalC z A‖ ≤ 1 := by
      have hre := hbnd z hz
      have hAeq : evalC z A = ((evalC z A).re : ℂ) := by
        apply Complex.ext <;> simp [hA_pure.realOnCircle.im_evalC hz]
      rw [hAeq, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (evalC z B).re, sq_abs (evalC z A).re]
    have hB_norm : ‖evalC z B‖ ≤ 1 := by
      have hre := hbnd z hz
      have hBeq : evalC z B = ((evalC z B).re : ℂ) := by
        apply Complex.ext <;> simp [hB_pure.realOnCircle.im_evalC hz]
      rw [hBeq, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [sq_nonneg (evalC z A).re, sq_abs (evalC z B).re]
    have hda : ‖evalC z a - evalC z A‖ ≤ 13 * ε := by
      have h1 := (ha_err z hz).trans h2N1_le
      rw [evalC_mul hz0, evalC_C] at h1
      have hsplit : evalC z a - evalC z A =
          (evalC z a - (s : ℂ) * evalC z A) + (-(10 * ε : ℝ) : ℂ) * evalC z A := by
        dsimp only [s]; push_cast; ring
      rw [hsplit]
      have htri := norm_add_le (evalC z a - (s : ℂ) * evalC z A)
        ((-(10 * ε : ℝ) : ℂ) * evalC z A)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 * ε)] at htri
      nlinarith
    have hdb : ‖evalC z b - evalC z B‖ ≤ 13 * ε := by
      have h1 := (hb_err z hz).trans h2N1_le
      rw [evalC_mul hz0, evalC_C] at h1
      have hsplit : evalC z b - evalC z B =
          (evalC z b - (s : ℂ) * evalC z B) + (-(10 * ε : ℝ) : ℂ) * evalC z B := by
        dsimp only [s]; push_cast; ring
      rw [hsplit]
      have htri := norm_add_le (evalC z b - (s : ℂ) * evalC z B)
        ((-(10 * ε : ℝ) : ℂ) * evalC z B)
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 10 * ε)] at htri
      nlinarith
    have hsplit_ab : (evalC z a + Complex.I * evalC z b) - (evalC z A + Complex.I * evalC z B) =
        (evalC z a - evalC z A) + Complex.I * (evalC z b - evalC z B) := by ring
    rw [hsplit_ab]
    have htri := norm_add_le (evalC z a - evalC z A) (Complex.I * (evalC z b - evalC z B))
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    linarith
  · intro z hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    have h1a := (ha_err z hz).trans h2N1_le
    have h1b := (hb_err z hz).trans h2N1_le
    rw [evalC_mul hz0, evalC_C] at h1a h1b
    have hAB_norm : ‖evalC z A + Complex.I * evalC z B‖ ≤ 1 := by
      have hAeq : evalC z A = ((evalC z A).re : ℂ) := by
        apply Complex.ext <;> simp [hA_pure.realOnCircle.im_evalC hz]
      have hBeq : evalC z B = ((evalC z B).re : ℂ) := by
        apply Complex.ext <;> simp [hB_pure.realOnCircle.im_evalC hz]
      have hsq : ‖evalC z A + Complex.I * evalC z B‖ ^ 2 =
          (evalC z A).re ^ 2 + (evalC z B).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hAeq, hBeq]
        simp [sq]
      nlinarith [hbnd z hz, norm_nonneg (evalC z A + Complex.I * evalC z B)]
    have hab_norm : ‖evalC z a + Complex.I * evalC z b‖ ≤ 1 - 4 * ε := by
      have hsplit : evalC z a + Complex.I * evalC z b =
          (s : ℂ) * (evalC z A + Complex.I * evalC z B) +
            ((evalC z a - (s : ℂ) * evalC z A) +
              Complex.I * (evalC z b - (s : ℂ) * evalC z B)) := by
        ring
      rw [hsplit]
      have htri1 := norm_add_le ((s : ℂ) * (evalC z A + Complex.I * evalC z B))
        ((evalC z a - (s : ℂ) * evalC z A) + Complex.I * (evalC z b - (s : ℂ) * evalC z B))
      have htri2 := norm_add_le (evalC z a - (s : ℂ) * evalC z A)
        (Complex.I * (evalC z b - (s : ℂ) * evalC z B))
      rw [norm_mul, Complex.norm_I, one_mul] at htri2
      rw [norm_mul, Complex.norm_of_nonneg hs_pos.le] at htri1
      nlinarith
    have hsq_eq : (evalC z a).re ^ 2 + (evalC z b).re ^ 2 =
        ‖evalC z a + Complex.I * evalC z b‖ ^ 2 := by
      have haeq : evalC z a = ((evalC z a).re : ℂ) := by
        apply Complex.ext <;> simp [ha_pure.realOnCircle.im_evalC hz]
      have hbeq : evalC z b = ((evalC z b).re : ℂ) := by
        apply Complex.ext <;> simp [hb_pure.realOnCircle.im_evalC hz]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, haeq, hbeq]
      simp [sq]
    rw [hsq_eq]
    have hsq_le : ‖evalC z a + Complex.I * evalC z b‖ ^ 2 ≤ (1 - 4 * ε) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hab_norm 2
    nlinarith [sq_nonneg ε]

/-! ## Section 4, Steps 2–4: Root Modulus, Product Evaluation, and Matrix DFT -/

/-- **Section 4, Step 2 (`main.tex:728–747`)**: Cauchy root-modulus bound for `shiftPoly n' p`:
if every coefficient of $p$ has norm $\le 1$ and the leading coefficient satisfies
$c \le |p_{n'}|$ ($c > 0$), then every root $z_0$ of `shiftPoly n' p` satisfies
$|z_0| \le \max(1, 2n' / c)$ (giving $O(N^3 / \varepsilon^2)$ under Step 1). -/
theorem step2_root_modulus_bound {n' : ℕ} {p : ℂ[T;T⁻¹]}
    (hcoeff : ∀ j : ℤ, ‖p.coeff j‖ ≤ 1) {c : ℝ} (hc : 0 < c) (hlead : c ≤ ‖p.coeff n'‖)
    {z₀ : ℂ} (hroot : (shiftPoly n' p).eval z₀ = 0) :
    ‖z₀‖ ≤ max 1 (2 * (n' : ℝ) / c) := by
  by_cases h1 : ‖z₀‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hz_pos : 0 < ‖z₀‖ := lt_trans zero_lt_one h1
    have hshift_eq : shiftPoly n' p =
        ∑ k ∈ Finset.range (2 * n' + 1),
          Polynomial.C (p.coeff ((k : ℤ) - n')) * Polynomial.X ^ k := by
      ext k
      rw [coeff_shiftPoly, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbk
        · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
      · symm
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        refine ite_eq_right_iff.mpr fun hkb ↦ ?_
        subst hkb; exact absurd (Finset.mem_range.mp hb) hk
    change (Polynomial.evalRingHom z₀) (shiftPoly n' p) = 0 at hroot
    rw [hshift_eq, map_sum, Finset.sum_range_succ] at hroot
    simp only [Polynomial.coe_evalRingHom] at hroot
    have hlead_term : Polynomial.eval z₀
        (Polynomial.C (p.coeff (((2 * n' : ℕ) : ℤ) - (n' : ℤ))) * Polynomial.X ^ (2 * n')) =
        p.coeff n' * z₀ ^ (2 * n') := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      congr 2; omega
    have hneg : p.coeff n' * z₀ ^ (2 * n') =
        -∑ k ∈ Finset.range (2 * n'),
          Polynomial.eval z₀ (Polynomial.C (p.coeff ((k : ℤ) - n')) * Polynomial.X ^ k) := by
      rw [hlead_term] at hroot
      exact eq_neg_of_add_eq_zero_right hroot
    have hnorm_le : ‖p.coeff n'‖ * ‖z₀‖ ^ (2 * n') ≤ (2 * (n' : ℝ)) * ‖z₀‖ ^ (2 * n' - 1) := by
      have h1' : ‖p.coeff n' * z₀ ^ (2 * n')‖ ≤
          ∑ k ∈ Finset.range (2 * n'), ‖p.coeff ((k : ℤ) - n') * z₀ ^ k‖ := by
        rw [hneg, norm_neg]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ ↦ by simp
      rw [norm_mul, norm_pow] at h1'
      calc
        ‖p.coeff n'‖ * ‖z₀‖ ^ (2 * n')
            ≤ ∑ k ∈ Finset.range (2 * n'), ‖p.coeff ((k : ℤ) - n') * z₀ ^ k‖ := h1'
        _ ≤ ∑ _k ∈ Finset.range (2 * n'), ‖z₀‖ ^ (2 * n' - 1) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le : k ≤ 2 * n' - 1 := by
                have := Finset.mem_range.mp hk; omega
              rw [norm_mul, norm_pow]
              calc
                ‖p.coeff ((k : ℤ) - n')‖ * ‖z₀‖ ^ k
                    ≤ 1 * ‖z₀‖ ^ k := mul_le_mul_of_nonneg_right (hcoeff _) (by positivity)
                _ = ‖z₀‖ ^ k := one_mul _
                _ ≤ ‖z₀‖ ^ (2 * n' - 1) := pow_le_pow_right₀ h1.le hk_le
        _ = (2 * (n' : ℝ)) * ‖z₀‖ ^ (2 * n' - 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    cases hn' : n' with
    | zero =>
      rw [hn'] at hnorm_le hlead
      simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_mul] at hnorm_le hlead
      linarith
    | succ m =>
      have hexp : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
      rw [hn'] at hnorm_le
      rw [hexp, pow_succ, Nat.add_sub_cancel] at hnorm_le
      have hpow_pos : 0 < ‖z₀‖ ^ (2 * (m + 1) - 1) := pow_pos hz_pos _
      have hmul_le : ‖p.coeff ((m + 1 : ℕ) : ℤ)‖ * ‖z₀‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have h' : (‖p.coeff ((m + 1 : ℕ) : ℤ)‖ * ‖z₀‖) * ‖z₀‖ ^ (2 * (m + 1) - 1) ≤
            (2 * ((m + 1 : ℕ) : ℝ)) * ‖z₀‖ ^ (2 * (m + 1) - 1) := by linarith
        exact le_of_mul_le_mul_right h' hpow_pos
      have hc_le : c * ‖z₀‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
        have : c * ‖z₀‖ ≤ ‖p.coeff ((m + 1 : ℕ) : ℤ)‖ * ‖z₀‖ :=
          mul_le_mul_of_nonneg_right (by rwa [← hn']) hz_pos.le
        linarith
      exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_right _ _)

/-- **Section 4, Step 3 (`main.tex:765–786`)**: relative error propagation across a finite product:
if each factor $\tilde{a}_i$ satisfies $|\tilde{a}_i - a_i| \le \rho |a_i|$, then
$|\prod_i \tilde{a}_i - \prod_i a_i| \le ((1 + \rho)^{|s|} - 1) |\prod_i a_i|$. -/
theorem step3_linear_product_perturbation {ι : Type*} (s : Finset ι) (a a' : ι → ℂ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hf : ∀ i ∈ s, ‖a' i - a i‖ ≤ ρ * ‖a i‖) :
    ‖(∏ i ∈ s, a' i) - (∏ i ∈ s, a i)‖ ≤
      ((1 + ρ) ^ s.card - 1) * ‖∏ i ∈ s, a i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hx_err := hf x (Finset.mem_insert_self x s)
    have hs_ih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hsplit : a' x * (∏ i ∈ s, a' i) - a x * (∏ i ∈ s, a i) =
        (a' x - a x) * (∏ i ∈ s, a i) + a' x * ((∏ i ∈ s, a' i) - (∏ i ∈ s, a i)) := by ring
    have ha'_le : ‖a' x‖ ≤ (1 + ρ) * ‖a x‖ := by
      have htri := norm_add_le (a x) (a' x - a x)
      rw [add_sub_cancel] at htri
      linarith
    have hsub_nonneg : 0 ≤ (1 + ρ) ^ s.card - 1 := by
      linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ρ) (n := s.card)]
    rw [hsplit, norm_mul]
    calc
      ‖(a' x - a x) * (∏ i ∈ s, a i) + a' x * ((∏ i ∈ s, a' i) - (∏ i ∈ s, a i))‖
          ≤ ‖(a' x - a x) * (∏ i ∈ s, a i)‖ + ‖a' x * ((∏ i ∈ s, a' i) - (∏ i ∈ s, a i))‖ :=
            norm_add_le _ _
      _ = ‖a' x - a x‖ * ‖∏ i ∈ s, a i‖ + ‖a' x‖ * ‖(∏ i ∈ s, a' i) - (∏ i ∈ s, a i)‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ (ρ * ‖a x‖) * ‖∏ i ∈ s, a i‖ +
            ((1 + ρ) * ‖a x‖) * (((1 + ρ) ^ s.card - 1) * ‖∏ i ∈ s, a i‖) := by
            have h1 := mul_le_mul_of_nonneg_right hx_err (norm_nonneg (∏ i ∈ s, a i))
            have h2 := mul_le_mul ha'_le hs_ih (norm_nonneg _) (by positivity)
            linarith
      _ = ((1 + ρ) ^ (s.card + 1) - 1) * (‖a x‖ * ‖∏ i ∈ s, a i‖) := by rw [pow_succ]; ring

/-- **Section 4, Step 3 Factorized Evaluation Perturbation** (`main.tex:754–786`):
combining Lemma 5 (`root_separation`) with `step3_linear_product_perturbation` for a product of
$n'$ linear factors $z - r_i$ where every $r_i$ is a root of $p$ ($0 < \varepsilon \le p \le 1$ on
$U(1)$, exact degree $n' \ge 1$): perturbing $z$ and each $r_i$ by at most $\eta$ yields
relative error at most $(1 + 8 n'^2 \eta / \varepsilon)^{n'} - 1$. -/
theorem step3_eval_perturbation {n' : ℕ} (hn' : 1 ≤ n') {p : ℂ[T;T⁻¹]}
    (hreal : IsRealOnCircle p) (hdeg : HasLaurentDegree n' p) {ε : ℝ} (hε : 0 < ε)
    (hbnd : ∀ z : ℂ, ‖z‖ = 1 → ε ≤ (evalC z p).re ∧ (evalC z p).re ≤ 1)
    {r r' : Fin n' → ℂ} (hroots : ∀ i, r i ≠ 0 ∧ evalC (r i) p = 0)
    {z z' : ℂ} (hz : ‖z‖ = 1) {η : ℝ} (hη : 0 ≤ η)
    (hdz : ‖z' - z‖ ≤ η) (hdr : ∀ i, ‖r' i - r i‖ ≤ η) :
    ‖(∏ i : Fin n', (z' - r' i)) - (∏ i : Fin n', (z - r i))‖ ≤
      ((1 + 8 * (n' : ℝ) ^ 2 * η / ε) ^ n' - 1) * ‖∏ i : Fin n', (z - r i)‖ := by
  have hsep : ∀ i : Fin n', ε / (4 * (n' : ℝ) ^ 2) ≤ ‖z - r i‖ := fun i ↦ by
    rw [norm_sub_rev]
    simpa [mul_one] using root_separation hn' hreal hdeg hε hbnd (hroots i).1 (hroots i).2 hz
  have hprod := step3_linear_product_perturbation Finset.univ (fun i : Fin n' ↦ z - r i)
    (fun i : Fin n' ↦ z' - r' i) (ρ := 8 * (n' : ℝ) ^ 2 * η / ε) (by positivity) fun i _ ↦ by
      have hdiff : ‖(z' - r' i) - (z - r i)‖ ≤ 2 * η := by
        have hsplit : (z' - r' i) - (z - r i) = (z' - z) - (r' i - r i) := by ring
        rw [hsplit]
        exact (norm_sub_le _ _).trans (by linarith [hdr i])
      have h1 : 2 * η ≤ (8 * (n' : ℝ) ^ 2 * η / ε) * (ε / (4 * (n' : ℝ) ^ 2)) := by
        have hn'0 : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hε0 : ε ≠ 0 := ne_of_gt hε
        have heq : (8 * (n' : ℝ) ^ 2 * η / ε) * (ε / (4 * (n' : ℝ) ^ 2)) = 2 * η := by
          field_simp [hn'0, hε0]; ring
        linarith
      exact hdiff.trans (h1.trans (mul_le_mul_of_nonneg_left (hsep i) (by positivity)))
  simpa only [Finset.card_fin] using hprod


end Papers.arxiv_1806_10236
