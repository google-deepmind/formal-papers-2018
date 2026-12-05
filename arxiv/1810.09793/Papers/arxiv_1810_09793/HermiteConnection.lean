module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Behr, Giuseppe Dattoli, Gérard H.
   E. Duchamp, Silvia Licciardi, Karol A. Penson, "Operational Methods in the Study of
   Sobolev-Jacobi Polynomials", arXiv:1810.09793 (v2), https://arxiv.org/abs/1810.09793, DOI:
   https://doi.org/10.3390/math7020124. Original paper copyright (c) 2019 by the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_09793.UmbralIntegral
public import Papers.arxiv_1810_09793.UmbralExamples
public import Papers.arxiv_1810_09793.SobolevJacobi
public import Papers.arxiv_1810_09793.HermiteAndLacunary
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Hermite Connection Coefficients and Planar Gaussian Integrals

First part of Section 5.6 (Eqs. (99)–(104)) and the quadratic planar Gaussian integral from
Appendix D (Eq. (A15)) of *Operational Methods in the Study of Sobolev-Jacobi
Polynomials* (`arXiv:1810.09793v2`, `umbral-SJ-BDDLP-arXivV2.tex`), proved under standard Lean
axioms.

## Main declarations

- `hermiteConnCoeff`, `hermiteConnCoeff_sub_two_mul`, `hermiteConnCoeff_eq_field`,
  `iterate_derivative_bivHermitePoly`, `sum_hermiteConnCoeff_mul_coeff_bivHermitePoly`,
  `X_pow_eq_sum_hermiteConnCoeff`, `X_pow_eq_exp_neg_deriv_sq_bivHermitePoly`,
  `sum_pow_mul_hermiteConnCoeff`, `hasSum_bivHermite_egf`, `hermiteConnGenA`,
  `hermiteConnGenA_eq_exp`, `hermiteConnGenB`, `hermiteConnGenB_eq_exp`: Hermite connection
  coefficients and generating functions (Section 5.6, Eqs. (99)–(104)).
- `integral_gaussianPlanarMeasure_one`, `integrable_gaussianPlanarMeasure_one_iff`,
  `planar_gaussian_monomial_integral`, `integrable_exp_mul_norm_gaussianPlanarMeasure`,
  `integrable_planar_gaussian_exp`, `planar_gaussian_exp_integral`,
  `planar_gaussian_hermiteConnGen_integral`: normalized planar Gaussian integral identities.

## Source correspondence

- `umbral-SJ-BDDLP-arXivV2.tex`: Section 5.6 (L1157–1208) and Appendix D (L1635–1638).
-/

public section

namespace Papers.arxiv_1810_09793

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ### Hermite Connection Coefficients (Section 5.6, Eqs. (99)–(101), (104)) -/

/-- Connection coefficients `a_{M, n}(y)` expanding `x^M = ∑_n a_{M, n}(y) H_n(x, y)`
(L1164–1165). -/
def hermiteConnCoeff {R : Type*} [CommRing R] (M n : ℕ) (y : R) : R :=
  if n ≤ M ∧ 2 ∣ (M - n) then
    (hermiteMatchingCoeff M ((M - n) / 2) : R) * (-y) ^ ((M - n) / 2)
  else 0

theorem hermiteConnCoeff_def {R : Type*} [CommRing R] (M n : ℕ) (y : R) :
    hermiteConnCoeff M n y =
      if n ≤ M ∧ 2 ∣ (M - n) then
        (hermiteMatchingCoeff M ((M - n) / 2) : R) * (-y) ^ ((M - n) / 2)
      else 0 := by rfl

theorem hermiteConnCoeff_sub_two_mul {R : Type*} [CommRing R] {M k : ℕ} (hk : 2 * k ≤ M)
    (y : R) :
    hermiteConnCoeff M (M - 2 * k) y = (hermiteMatchingCoeff M k : R) * (-y) ^ k := by
  rw [hermiteConnCoeff_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, ⟨k, by omega⟩⟩).elim,
    show (M - (M - 2 * k)) / 2 = k by omega]

theorem hermiteConnCoeff_eq_field {K : Type*} [Field K] [CharZero K] {M n : ℕ}
    (h : n ≤ M ∧ 2 ∣ (M - n)) (y : K) :
    hermiteConnCoeff M n y =
      (-y) ^ ((M - n) / 2) * (M.factorial : K) /
        ((((M - n) / 2).factorial : K) * (n.factorial : K)) := by
  rw [hermiteConnCoeff_def, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
    hermiteMatchingCoeff_cast (by omega), show M - 2 * ((M - n) / 2) = n by omega]; ring

theorem hermiteMatchingCoeff_zero (M : ℕ) : hermiteMatchingCoeff M 0 = 1 := by
  rw [hermiteMatchingCoeff_of_le (by omega)]; simp [Nat.div_self (Nat.factorial_pos _)]

/-- Parity-step reindexing of `∑ n ∈ range (M + 1), f n` via `n = M - 2k`. -/
theorem sum_range_step_two {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α)
    (hf : ∀ n ∈ range (M + 1), ¬ 2 ∣ (M - n) → f n = 0) :
    ∑ n ∈ range (M + 1), f n = ∑ k ∈ range (M / 2 + 1), f (M - 2 * k) := by
  rw [← Finset.sum_filter_of_ne (p := fun n ↦ 2 ∣ (M - n)) fun n hn hne ↦ by
    by_contra hdvd; exact hne (hf n hn hdvd)]
  refine (Finset.sum_bij (fun k _ ↦ M - 2 * k)
    (fun k hk ↦ by
      rw [mem_range] at hk; exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨k, by omega⟩⟩)
    (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [mem_range] at hk₁ hk₂; omega)
    (fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hnr, ⟨k, hk⟩⟩; rw [mem_range] at hnr
      exact ⟨k, mem_range.mpr (by omega), by omega⟩)
    fun _ _ ↦ rfl).symm

private lemma bivHermitePoly_eq_sum {K : Type*} [Field K] [CharZero K] (n : ℕ) (y : K) :
    bivHermitePoly n y =
      ∑ m ∈ range (n / 2 + 1),
        Polynomial.C ((hermiteMatchingCoeff n m : K) * y ^ m) * Polynomial.X ^ (n - 2 * m) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply Polynomial.funext; intro x
  rw [bivHermitePoly_eval, bivHermite_eq_sum_matchingCoeff, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; ring

private lemma coeff_sum_step_two {R : Type*} [CommSemiring R] (n : ℕ) (c : ℕ → R) (d : ℕ) :
    (∑ m ∈ range (n / 2 + 1), Polynomial.C (c m) * Polynomial.X ^ (n - 2 * m)).coeff d =
      if d ≤ n ∧ 2 ∣ (n - d) then c ((n - d) / 2) else 0 := by
  rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ((n - d) / 2)
      (fun m hm hne ↦ by rw [mem_range] at hm; exact ite_eq_right_iff.mpr fun _ ↦ by omega)
      (fun hn ↦ (hn (mem_range.mpr (by omega))).elim)]
    exact ite_eq_left_iff.mpr fun hc ↦ (hc (by omega)).elim
  · exact Finset.sum_eq_zero fun m hm ↦ by
      rw [mem_range] at hm
      exact ite_eq_right_iff.mpr fun heq ↦ (h ⟨by omega, ⟨m, by omega⟩⟩).elim

private lemma coeff_bivHermitePoly_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) (y : K) (d : ℕ) :
    (bivHermitePoly n y).coeff d =
      if d ≤ n ∧ 2 ∣ (n - d) then
        (hermiteMatchingCoeff n ((n - d) / 2) : K) * y ^ ((n - d) / 2)
      else 0 := by
  rw [bivHermitePoly_eq_sum, coeff_sum_step_two]

/-- Iterated `x`-derivative of `H_M(X, y)`: `∂_x^k H_M(X, y) = (M)_k H_{M-k}(X, y)` (L1163). -/
theorem iterate_derivative_bivHermitePoly {R : Type*} [CommRing R] (M k : ℕ) (y : R) :
    Polynomial.derivative^[k] (bivHermitePoly M y) =
      (M.descFactorial k) • bivHermitePoly (M - k) y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, derivative_bivHermitePoly,
      smul_smul, Nat.sub_sub, Nat.descFactorial_succ, mul_comm]

private lemma matchingCoeff_mul_matchingCoeff_choose {M r k : ℕ} (hr : 2 * r ≤ M) (hk : k ≤ r) :
    hermiteMatchingCoeff M k * hermiteMatchingCoeff (M - 2 * k) (r - k) =
      hermiteMatchingCoeff M r * r.choose k := by
  refine Nat.cast_injective (R := ℚ) ?_; push_cast
  rw [hermiteMatchingCoeff_cast (by omega), hermiteMatchingCoeff_cast (by omega),
    hermiteMatchingCoeff_cast hr, Nat.cast_choose (K := ℚ) hk,
    show M - 2 * k - 2 * (r - k) = M - 2 * r by omega]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- Inverse matrix relation `∑_n a_{M, n}(y) b_{n, L}(y) = δ_{M, L}` (L1206). -/
theorem sum_hermiteConnCoeff_mul_coeff_bivHermitePoly {K : Type*} [Field K] [CharZero K]
    (M L : ℕ) (y : K) :
    ∑ n ∈ range (M + 1), hermiteConnCoeff M n y * (bivHermitePoly n y).coeff L =
      if M = L then 1 else 0 := by
  by_cases hML : L ≤ M ∧ 2 ∣ (M - L)
  · rcases hML with ⟨hLM, ⟨r, hr⟩⟩
    rw [sum_range_step_two M _ fun n _ hnd ↦ by
        rw [hermiteConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, zero_mul],
      (Finset.sum_subset (range_mono (by omega : r + 1 ≤ M / 2 + 1)) fun k hk hnot ↦ by
        rw [mem_range] at hk hnot
        rw [coeff_bivHermitePoly_eq, ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]).symm]
    rw [show (∑ k ∈ range (r + 1),
          hermiteConnCoeff M (M - 2 * k) y * (bivHermitePoly (M - 2 * k) y).coeff L) =
        (hermiteMatchingCoeff M r : K) * y ^ r *
          ∑ k ∈ range (r + 1), (-1 : K) ^ k * (1 : K) ^ (r - k) * (r.choose k : K) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
      rw [hermiteConnCoeff_sub_two_mul (by omega), coeff_bivHermitePoly_eq,
        ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, ⟨r - k, by omega⟩⟩).elim,
        show (M - 2 * k - L) / 2 = r - k by omega, one_pow, mul_one]
      have hmc := congrArg (Nat.cast (R := K))
        (matchingCoeff_mul_matchingCoeff_choose (M := M) (r := r) (k := k) (by omega) (by omega))
      push_cast at hmc
      have hpow : (-y) ^ k * y ^ (r - k) = (-1 : K) ^ k * y ^ r := by
        rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add,
          Nat.add_sub_cancel' (by omega)]
      calc (hermiteMatchingCoeff M k : K) * (-y) ^ k *
            ((hermiteMatchingCoeff (M - 2 * k) (r - k) : K) * y ^ (r - k))
          = ((hermiteMatchingCoeff M k : K) * (hermiteMatchingCoeff (M - 2 * k) (r - k) : K)) *
              ((-y) ^ k * y ^ (r - k)) := by ring
        _ = ((hermiteMatchingCoeff M r : K) * (r.choose k : K)) * ((-1 : K) ^ k * y ^ r) := by
              rw [hmc, hpow]
        _ = (hermiteMatchingCoeff M r : K) * y ^ r * ((-1 : K) ^ k * (r.choose k : K)) := by ring]
    rw [← add_pow (-1 : K) 1 r, neg_add_cancel]
    cases r with
    | zero =>
      rw [ite_eq_left_iff.mpr fun h ↦ (h (by omega)).elim, hermiteMatchingCoeff_zero]; simp
    | succ r =>
      rw [ite_eq_right_iff.mpr fun _ ↦ by omega, zero_pow (Nat.succ_ne_zero r), mul_zero]
  · rw [ite_eq_right_iff.mpr fun _ ↦ (hML ⟨by omega, ⟨0, by omega⟩⟩).elim]
    refine Finset.sum_eq_zero fun n _ ↦ ?_; rw [hermiteConnCoeff_def, coeff_bivHermitePoly_eq]
    split_ifs with h1 h2
    · rcases h1.2 with ⟨a, _⟩; rcases h2.2 with ⟨b, _⟩
      exact (hML ⟨by omega, ⟨a + b, by omega⟩⟩).elim
    all_goals simp

/-- Hermite connection expansion `x^M = ∑_{n=0}^M a_{M, n}(y) H_n(x, y)` (L1164–1165). -/
theorem X_pow_eq_sum_hermiteConnCoeff {K : Type*} [Field K] [CharZero K] (M : ℕ) (y : K) :
    (Polynomial.X : Polynomial K) ^ M =
      ∑ n ∈ range (M + 1), Polynomial.C (hermiteConnCoeff M n y) * bivHermitePoly n y := by
  ext L; rw [Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  rw [sum_hermiteConnCoeff_mul_coeff_bivHermitePoly]; split_ifs <;> first | rfl | omega

/-- Operational derivation `x^M = e^{-y ∂_x^2} H_M(x, y)` (L1162–1164). -/
theorem X_pow_eq_exp_neg_deriv_sq_bivHermitePoly {K : Type*} [Field K] [CharZero K]
    (M : ℕ) (y : K) :
    (Polynomial.X : Polynomial K) ^ M =
      ∑ k ∈ range (M / 2 + 1),
        ((-y) ^ k / (k.factorial : K)) •
          (Polynomial.derivative^[2 * k] (bivHermitePoly M y)) := by
  rw [X_pow_eq_sum_hermiteConnCoeff M y, sum_range_step_two M _ fun n _ hnd ↦ by
    rw [hermiteConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, map_zero, zero_mul]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  have hle : 2 * k ≤ M := by omega
  rw [hermiteConnCoeff_sub_two_mul hle, iterate_derivative_bivHermitePoly,
    Polynomial.smul_eq_C_mul, nsmul_eq_mul, ← mul_assoc, ← Polynomial.C_eq_natCast,
    ← Polynomial.C_mul, hermiteMatchingCoeff_cast hle]
  congr 2
  have hdesc : ((M - 2 * k).factorial : K) * (M.descFactorial (2 * k) : K) =
      (M.factorial : K) := by exact_mod_cast Nat.factorial_mul_descFactorial hle
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (M - 2 * k).factorial_ne_zero]
  linear_combination -(-y) ^ k * hdesc

/-- Row generating sum `∑_{n=0}^M μ^n a_{M, n}(y) = H_M(μ, -y)` (L1173–1176). -/
theorem sum_pow_mul_hermiteConnCoeff {R : Type*} [CommRing R] (M : ℕ) (mu y : R) :
    ∑ n ∈ range (M + 1), mu ^ n * hermiteConnCoeff M n y = bivHermite M mu (-y) := by
  rw [bivHermite_eq_sum_matchingCoeff, sum_range_step_two M _ fun n _ hnd ↦ by
    rw [hermiteConnCoeff_def, ite_eq_right_iff.mpr fun h ↦ (hnd h.2).elim, mul_zero]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [mem_range] at hk
  rw [hermiteConnCoeff_sub_two_mul (by omega)]; ring

/-- Analytic exponential generating function of `H_n(μ, y)`:
`∑_{n≥0} (λ^n / n!) H_n(μ, y) = exp(λ μ + λ^2 y)` (L1177–1178, L1185–1186). -/
theorem hasSum_bivHermite_egf (lam mu y : ℂ) :
    HasSum (fun n : ℕ ↦ (lam ^ n / (n.factorial : ℂ)) * bivHermite n mu y)
      (Complex.exp (lam * mu + lam ^ 2 * y)) := by
  let f : ℕ → ℂ := fun k ↦ (lam * mu) ^ k / (k.factorial : ℂ)
  let g : ℕ → ℂ := fun j ↦ if 2 ∣ j then (lam ^ 2 * y) ^ (j / 2) / ((j / 2).factorial : ℂ) else 0
  have h2inj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp at h; omega
  have hgnz : ∀ j ∉ Set.range (fun m : ℕ ↦ 2 * m), g j = 0 := fun j hj ↦ by
    simp only [Set.mem_range, not_exists] at hj
    exact ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ (hj m hm.symm).elim
  have hf_norm : Summable fun k ↦ ‖f k‖ :=
    (NormedSpace.expSeries_div_hasSum_exp ‖lam * mu‖).summable.congr fun k ↦ by
      simp only [f, norm_div, norm_pow, Complex.norm_natCast]
  have hg_norm : Summable fun j ↦ ‖g j‖ :=
    (Function.Injective.summable_iff h2inj fun j hj ↦ norm_eq_zero.mpr (hgnz j hj)).mp
      ((NormedSpace.expSeries_div_hasSum_exp ‖lam ^ 2 * y‖).summable.congr fun m ↦ by
        simp only [Function.comp_def, g, dvd_mul_right, ↓reduceIte,
          Nat.mul_div_right _ two_pos, norm_div, norm_pow, Complex.norm_natCast])
  have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [(by simpa [f, Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (lam * mu) : HasSum f _).tsum_eq,
      ((Function.Injective.hasSum_iff h2inj hgnz).mp (by
        simpa [Function.comp_def, g, Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (lam ^ 2 * y))).tsum_eq,
      ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [sum_range_step_two n (fun k ↦ f k * g (n - k)) fun k _ hnd ↦ by
    simp only [g, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, mul_zero],
    bivHermite_eq_field, mul_comm (lam ^ n / (n.factorial : ℂ)), mul_assoc,
    mul_comm (Finset.sum ..), ← mul_assoc,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [mem_range] at hm
  simp only [f, g, show n - (n - 2 * m) = 2 * m by omega, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_right _ two_pos, mul_pow, ← pow_mul]
  rw [← show lam ^ (n - 2 * m) * lam ^ (2 * m) = lam ^ n by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- Generating function `A_H(λ, μ; y) = ∑_{M, n ≥ 0} (λ^M / M!) μ^n a_{M, n}(y)` (L1172). -/
noncomputable def hermiteConnGenA (lam mu y : ℂ) : ℂ :=
  ∑' M : ℕ, (lam ^ M / (M.factorial : ℂ)) * ∑ n ∈ range (M + 1), mu ^ n * hermiteConnCoeff M n y

theorem hermiteConnGenA_def (lam mu y : ℂ) :
    hermiteConnGenA lam mu y = ∑' M : ℕ, (lam ^ M / (M.factorial : ℂ)) *
      ∑ n ∈ range (M + 1), mu ^ n * hermiteConnCoeff M n y := by rfl

/-- Closed form `A_H(λ, μ; y) = exp(λ μ - λ^2 y)` (L1172–1179). -/
theorem hermiteConnGenA_eq_exp (lam mu y : ℂ) :
    hermiteConnGenA lam mu y = Complex.exp (lam * mu - lam ^ 2 * y) := by
  rw [hermiteConnGenA_def]; simp_rw [sum_pow_mul_hermiteConnCoeff]
  simpa [sub_eq_add_neg, mul_neg] using (hasSum_bivHermite_egf lam mu (-y)).tsum_eq

/-- Generating function `B_H(λ, μ; y) = ∑_{n ≥ 0} (λ^n / n!) H_n(μ, y)` (Eq. (101)). -/
noncomputable def hermiteConnGenB (lam mu y : ℂ) : ℂ :=
  ∑' n : ℕ, (lam ^ n / (n.factorial : ℂ)) * bivHermite n mu y

theorem hermiteConnGenB_def (lam mu y : ℂ) :
    hermiteConnGenB lam mu y =
      ∑' n : ℕ, (lam ^ n / (n.factorial : ℂ)) * bivHermite n mu y := by rfl

/-- Closed form `B_H(λ, μ; y) = exp(λ μ + λ^2 y)` (Eq. (101)). -/
theorem hermiteConnGenB_eq_exp (lam mu y : ℂ) :
    hermiteConnGenB lam mu y = Complex.exp (lam * mu + lam ^ 2 * y) :=
  (hasSum_bivHermite_egf lam mu y).tsum_eq

/-! ### Planar Gaussian Integrals (Section 5.6, Eqs. (102)–(103); Appendix D, Eq. (A15)) -/

/-- Bridge between the normalized planar Gaussian integral and
`Complex.gaussianPlanarMeasure 1`. -/
theorem integral_gaussianPlanarMeasure_one (f : ℂ → ℂ) :
    ∫ w : ℂ, f w ∂Complex.gaussianPlanarMeasure 1 =
      (Real.pi : ℂ)⁻¹ * ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) • f w := by
  rw [Complex.integral_gaussianPlanarMeasure (α := 1) zero_le_one]
  simp_rw [one_div, neg_one_mul, ← smul_smul, integral_smul, Complex.real_smul,
    Complex.ofReal_inv]

/-- Equivalence of integrability wrt `Complex.gaussianPlanarMeasure 1` and weighted Lebesgue
measure on `ℂ`. -/
theorem integrable_gaussianPlanarMeasure_one_iff {f : ℂ → ℂ} :
    Integrable f (Complex.gaussianPlanarMeasure 1) ↔
      Integrable (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) • f w) volume := by
  rw [Complex.integrable_gaussianPlanarMeasure_iff (α := 1) zero_le_one]
  simp_rw [one_div, neg_one_mul, ← smul_smul]
  exact integrable_smul_iff (inv_ne_zero Real.pi_ne_zero) _

/-- Monomial orthogonality `(1/π) ∫ e^{-|w|^2} w^r \bar{w}^s d^2w = r! δ_{r, s}` (L1192). -/
theorem planar_gaussian_monomial_integral (r s : ℕ) :
    (Real.pi : ℂ)⁻¹ * ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) • (w ^ r * (starRingEnd ℂ w) ^ s) =
      if r = s then (r.factorial : ℂ) else 0 := by
  rw [← integral_gaussianPlanarMeasure_one]; simp_rw [mul_comm (_ ^ r)]
  rw [Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure zero_lt_one s r]
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hrs h.symm).elim, ite_eq_right_iff.mpr fun h ↦ (hrs h).elim]

private lemma integrable_complex_gaussian_bound {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Integrable (fun w : ℂ ↦
      (K * Real.exp (-c * w.re ^ 2)) * Real.exp (-c * w.im ^ 2)) volume :=
  (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (g := fun p : ℝ × ℝ ↦ (K * Real.exp (-c * p.1 ^ 2)) * Real.exp (-c * p.2 ^ 2))).mpr (by
      rw [Measure.volume_eq_prod]
      exact ((integrable_exp_neg_mul_sq hc).const_mul K).mul_prod (integrable_exp_neg_mul_sq hc))

/-- Exponential-order growth `w ↦ exp(C ‖w‖)` is integrable against `gaussianPlanarMeasure 1`. -/
theorem integrable_exp_mul_norm_gaussianPlanarMeasure (C : ℝ) :
    Integrable (fun w : ℂ ↦ Real.exp (C * ‖w‖)) (Complex.gaussianPlanarMeasure 1) := by
  rw [Complex.integrable_gaussianPlanarMeasure_iff (α := 1) zero_le_one]
  refine (integrable_complex_gaussian_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (Real.pi⁻¹ * Real.exp (C ^ 2 / 2))).mono'
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_norm.pow 2)))).smul (Real.continuous_exp.comp (continuous_const.mul
      continuous_norm))).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity), one_div, mul_assoc, ← Real.exp_add,
    mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖z‖ - C)])) (by positivity)

/-- Integrability of the quadratic planar Gaussian exponential for `‖ρ‖ < 1` (L1637). -/
theorem integrable_planar_gaussian_exp (μ ν : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    Integrable (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) •
      Complex.exp (w * μ + starRingEnd ℂ w * ν + (starRingEnd ℂ w) ^ 2 * ρ)) volume := by
  set c : ℝ := (1 - ‖ρ‖) / 2; set B : ℝ := ‖μ‖ + ‖ν‖
  have hc : 0 < c := by simp [c]; linarith
  refine (integrable_complex_gaussian_bound hc (Real.exp (B ^ 2 / (4 * c)))).mono'
    ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).smul
      (Complex.continuous_exp.comp (((continuous_id.mul continuous_const).add
        (Complex.continuous_conj.mul continuous_const)).add
        ((Complex.continuous_conj.pow 2).mul continuous_const)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp,
    ← Real.exp_add, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  have hre : (w * μ + starRingEnd ℂ w * ν + (starRingEnd ℂ w) ^ 2 * ρ).re ≤
      B * ‖w‖ + ‖ρ‖ * ‖w‖ ^ 2 := by
    calc _ ≤ ‖w * μ + starRingEnd ℂ w * ν + (starRingEnd ℂ w) ^ 2 * ρ‖ := Complex.re_le_norm _
      _ ≤ ‖w * μ‖ + ‖starRingEnd ℂ w * ν‖ + ‖(starRingEnd ℂ w) ^ 2 * ρ‖ := by
          grw [norm_add_le, norm_add_le]
      _ = B * ‖w‖ + ‖ρ‖ * ‖w‖ ^ 2 := by simp [norm_pow, B]; ring
  have hnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq : 0 ≤ c * ‖w‖ ^ 2 - B * ‖w‖ + B ^ 2 / (4 * c) :=
    (mul_nonneg hc.le (sq_nonneg (‖w‖ - B / (2 * c)))).trans_eq (by field_simp [hc.ne']; ring)
  exact Real.exp_le_exp.mpr (by nlinarith [show 2 * c = 1 - ‖ρ‖ by simp [c]; ring])

/-- Auxiliary planar Gaussian exponential integral (L1637): for `‖ρ‖ < 1`,
`(1/π) ∫ e^{-|w|^2} e^{w μ + \bar{w} ν + \bar{w}^2 ρ} d^2w = exp(μ ν + μ^2 ρ)`. -/
theorem planar_gaussian_exp_integral (μ ν : ℂ) {ρ : ℂ} (hρ : ‖ρ‖ < 1) :
    (Real.pi : ℂ)⁻¹ *
        ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) •
          Complex.exp (w * μ + starRingEnd ℂ w * ν + (starRingEnd ℂ w) ^ 2 * ρ) =
      Complex.exp (μ * ν + μ ^ 2 * ρ) := by
  have hρr := Complex.re_le_norm ρ
  have h1ρ_re : 0 < (1 - ρ).re := by simp; linarith
  have h1ρ_ne : 1 - ρ ≠ 0 := fun h ↦ by simp [h] at h1ρ_re
  let F : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp ((ρ - 1) * (p.1 : ℂ) ^ 2 +
      (μ + ν - 2 * Complex.I * ρ * (p.2 : ℂ)) * (p.1 : ℂ) +
      (-(1 + ρ) * (p.2 : ℂ) ^ 2 + Complex.I * (μ - ν) * (p.2 : ℂ)))
  have hF_eq : (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) •
        Complex.exp (w * μ + starRingEnd ℂ w * ν + (starRingEnd ℂ w) ^ 2 * ρ)) =
      F ∘ Complex.measurableEquivRealProd := by
    ext w
    simp only [Function.comp_def, F, Complex.measurableEquivRealProd_apply, Complex.real_smul]
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    set x := w.re; set y := w.im
    rw [show ((-‖w‖ ^ 2 : ℝ) : ℂ) = -((x : ℂ) ^ 2 + (y : ℂ) ^ 2) by
        rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring,
      show starRingEnd ℂ w = (x : ℂ) - (y : ℂ) * Complex.I by apply Complex.ext <;> simp [x, y],
      show w = (x : ℂ) + (y : ℂ) * Complex.I from (Complex.re_add_im w).symm]
    ring_nf; simp only [Complex.I_sq]; ring
  have hinner : ∀ y : ℝ, ∫ x : ℝ, F (x, y) = ((Real.pi : ℂ) / (1 - ρ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(1 - ρ)⁻¹ * (y : ℂ) ^ 2 +
        (Complex.I * (μ * (1 - 2 * ρ) - ν) / (1 - ρ)) * (y : ℂ) +
        (μ + ν) ^ 2 / (4 * (1 - ρ))) := fun y ↦ by
    have hq := integral_cexp_quadratic (show (ρ - 1).re < 0 by simp; linarith)
      (μ + ν - 2 * Complex.I * ρ * (y : ℂ))
      (-(1 + ρ) * (y : ℂ) ^ 2 + Complex.I * (μ - ν) * (y : ℂ))
    rw [show -(ρ - 1) = 1 - ρ by ring] at hq; rw [hq]; congr 2
    field_simp [h1ρ_ne, show ρ - 1 ≠ 0 from fun h ↦ h1ρ_ne (by linear_combination -h)]
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hF_eq,
    show (∫ w : ℂ, (F ∘ Complex.measurableEquivRealProd) w) = ∫ y : ℝ, ∫ x : ℝ, F (x, y) by
      simp only [Function.comp_def]
      rw [Complex.volume_preserving_equiv_real_prod.integral_comp
        Complex.measurableEquivRealProd.measurableEmbedding, Measure.volume_eq_prod,
        integral_prod_symm _ (by
          rw [← Measure.volume_eq_prod]
          exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
            Complex.measurableEquivRealProd.measurableEmbedding).mp
            (hF_eq ▸ integrable_planar_gaussian_exp μ ν hρ))]]
  simp_rw [hinner, integral_const_mul]
  have hq2 := integral_cexp_quadratic (show (-(1 - ρ)⁻¹).re < 0 by
      rw [Complex.neg_re, Complex.inv_re]
      linarith [div_pos h1ρ_re (Complex.normSq_pos.mpr h1ρ_ne)])
    (Complex.I * (μ * (1 - 2 * ρ) - ν) / (1 - ρ)) ((μ + ν) ^ 2 / (4 * (1 - ρ)))
  rw [neg_neg, div_inv_eq_mul] at hq2; rw [hq2]
  have hpref : ((Real.pi : ℂ) / (1 - ρ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) * (1 - ρ)) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [← TauCeti.mul_cpow_of_re_pos (by
        rw [div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
        exact mul_pos Real.pi_pos (div_pos h1ρ_re (Complex.normSq_pos.mpr h1ρ_ne)))
        (by rw [Complex.re_ofReal_mul]; exact mul_pos Real.pi_pos h1ρ_re),
      show (Real.pi : ℂ) / (1 - ρ) * ((Real.pi : ℂ) * (1 - ρ)) = ((Real.pi ^ 2 : ℝ) : ℂ) by
        push_cast; field_simp [h1ρ_ne],
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (sq_nonneg Real.pi)]
    congr 1; rw [← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.pi : ℂ)⁻¹, hpref,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul,
    show (μ + ν) ^ 2 / (4 * (1 - ρ)) -
        (Complex.I * (μ * (1 - 2 * ρ) - ν) / (1 - ρ)) ^ 2 / (4 * -(1 - ρ)⁻¹) =
      μ * ν + μ ^ 2 * ρ by field_simp [h1ρ_ne]; ring_nf; simp only [Complex.I_sq]; ring]

/-- Hermite generating function orthogonality (L1197): for `‖y‖ < 1`,
`(1/π) ∫ e^{-|w|^2} A_H(α, w; y) B_H(\bar{w}, β; y) d^2w = exp(α β)`. -/
theorem planar_gaussian_hermiteConnGen_integral (α β : ℂ) {y : ℂ} (hy : ‖y‖ < 1) :
    (Real.pi : ℂ)⁻¹ *
        ∫ w : ℂ, Real.exp (-‖w‖ ^ 2) •
          (hermiteConnGenA α w y * hermiteConnGenB (starRingEnd ℂ w) β y) =
      Complex.exp (α * β) := by
  rw [show (fun w : ℂ ↦ Real.exp (-‖w‖ ^ 2) •
        (hermiteConnGenA α w y * hermiteConnGenB (starRingEnd ℂ w) β y)) =
      fun w : ℂ ↦ Complex.exp (-(α ^ 2 * y)) * (Real.exp (-‖w‖ ^ 2) •
        Complex.exp (w * α + starRingEnd ℂ w * β + (starRingEnd ℂ w) ^ 2 * y)) by
      ext w
      rw [hermiteConnGenA_eq_exp, hermiteConnGenB_eq_exp, Complex.real_smul, Complex.real_smul,
        ← Complex.exp_add, ← mul_assoc, mul_comm (Complex.exp (-(α ^ 2 * y))), mul_assoc,
        ← Complex.exp_add]; congr 2; ring,
    integral_const_mul, ← mul_assoc, mul_comm (Real.pi : ℂ)⁻¹, mul_assoc,
    planar_gaussian_exp_integral α β hy, ← Complex.exp_add]; congr 1; ring

end Papers.arxiv_1810_09793
