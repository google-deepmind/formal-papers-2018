module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.RandomModelBase
public import Papers.arxiv_1804_09847.RandomModelEuler
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Complex Moments and Local Euler Factors for the Random Model

This module develops the generalized divisor function $d_z(f)$, the local Euler expectation factors
$E_P(z) = \mathbb{E}[(1 - \mathbb{X}(P)/|P|)^{-z}]$, their power-series expansion and quadratic
decay $\|E_P(z) - 1\| \ll_z |P|^{-2}$, uniform $L^p$ and integrability bounds for
$L(1, \mathbb{X})^z$, and the Euler product identity
$\mathbb{E}[L(1, \mathbb{X})^z] = \prod_P E_P(z)$.

## Main declarations

* `Papers.arxiv_1804_09847.divPowPoly`: generalized divisor function $d_z(f)$ over
  $\mathbb{F}_q[X]$.
* `Papers.arxiv_1804_09847.EP`, `Papers.arxiv_1804_09847.EP_hasSum`,
  `Papers.arxiv_1804_09847.norm_EP_sub_one_le`, `Papers.arxiv_1804_09847.multipliable_EP`:
  local Euler factor, local power series, quadratic error bound, and product convergence.
* `Papers.arxiv_1804_09847.memLp_L1Model_cpow`,
  `Papers.arxiv_1804_09847.integrable_L1Model_cpow`,
  `Papers.arxiv_1804_09847.integral_L1Model_cpow_eq_tprod`: complex moments and Euler product.

## Source correspondence

* Section 1 (`Eq. (1.6)`): `divPowPoly`.
* Section 3.2 (`Eq. (3.10)`): `EP`, `EP_hasSum`, `integral_L1Model_cpow_eq_tprod`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

section DivPowPoly

variable {Fq : Type*} [Field Fq]

private lemma finset_prod_count_eq_of_decidableEq {α : Type*} (d1 d2 : DecidableEq α)
    (M : Multiset α) (g : α → ℕ → ℂ) :
    (let _ := d1; ∏ x ∈ M.toFinset, g x (M.count x)) =
    (let _ := d2; ∏ x ∈ M.toFinset, g x (M.count x)) := by
  obtain rfl : d1 = d2 := Subsingleton.elim d1 d2
  rfl

/-- The generalized divisor function `d_z(f)` on `Fq[X]`, defined on monic polynomials by
`∏ P ∈ (normalizedFactors f).toFinset, multichoose z ((normalizedFactors f).count P)` and `0`
otherwise. -/
noncomputable def divPowPoly (z : ℂ) (f : Fq[X]) : ℂ :=
  @ite _ f.Monic (Classical.propDecidable _)
    (let _ : DecidableEq Fq := Classical.decEq Fq
     ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
       Ring.multichoose z ((UniqueFactorizationMonoid.normalizedFactors f).count P))
    0

/-- Definitional unfolding of `divPowPoly` when `[DecidableEq Fq]` is in scope. -/
theorem divPowPoly_def [DecidableEq Fq] (z : ℂ) (f : Fq[X]) :
    divPowPoly z f = @ite _ f.Monic (Classical.propDecidable _)
      (∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        Ring.multichoose z ((UniqueFactorizationMonoid.normalizedFactors f).count P))
      0 := by
  unfold divPowPoly
  dsimp only
  congr 1
  rw [normalizedFactors_eq_of_decidableEq]
  exact finset_prod_count_eq_of_decidableEq _ _ _ (fun _ n => Ring.multichoose z n)

/-- Outside monic polynomials, `divPowPoly z f = 0`. -/
theorem divPowPoly_of_not_monic (z : ℂ) {f : Fq[X]} (hf : ¬ f.Monic) :
    divPowPoly z f = 0 := by
  let _ : DecidableEq Fq := Classical.decEq Fq
  rw [divPowPoly_def, ite_eq_right hf]

/-- At `1`, `divPowPoly z 1 = 1`. -/
@[simp, grind =]
theorem divPowPoly_one (z : ℂ) : divPowPoly (Fq := Fq) z 1 = 1 := by
  let _ : DecidableEq Fq := Classical.decEq Fq
  rw [divPowPoly_def, ite_eq_left monic_one, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.toFinset_zero, Finset.prod_empty]

/-- On prime powers `P ^ k` (`P : MonicIrred Fq`),
`divPowPoly z (P.1 ^ k) = Ring.multichoose z k`. -/
@[simp, grind =]
theorem divPowPoly_prime_pow (z : ℂ) (P : MonicIrred Fq) (k : ℕ) :
    divPowPoly z (P.1 ^ k) = Ring.multichoose z k := by
  let _ : DecidableEq Fq := Classical.decEq Fq
  cases k with
  | zero => rw [pow_zero, divPowPoly_one, Ring.multichoose_zero_right]
  | succ k =>
    have hmon : (P.1 ^ (k + 1)).Monic := P.2.1.pow (k + 1)
    have hnf : UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1)) =
        (k + 1) • ({P.1} : Multiset Fq[X]) := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self]
    have hfin : (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1))).toFinset = {P.1} := by
      rw [hnf, Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k), Multiset.toFinset_singleton]
    have hcnt :
        (UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1))).count P.1 = k + 1 := by
      rw [hnf, Multiset.count_nsmul, Multiset.count_singleton_self, mul_one]
    rw [divPowPoly_def, ite_eq_left hmon, hfin, Finset.prod_singleton, hcnt]

/-- At a monic irreducible `P : MonicIrred Fq`, `divPowPoly z P.1 = z`. -/
@[simp, grind =]
theorem divPowPoly_monicIrred (z : ℂ) (P : MonicIrred Fq) :
    divPowPoly z P.1 = z := by
  simpa using divPowPoly_prime_pow z P 1

/-- Multiplicativity of `divPowPoly` on monic polynomials with disjoint prime supports. -/
theorem divPowPoly_mul_of_disjoint [DecidableEq Fq] (z : ℂ) {f g : Fq[X]}
    (hf : f.Monic) (hg : g.Monic)
    (hdisj : Disjoint (UniqueFactorizationMonoid.normalizedFactors f).toFinset
      (UniqueFactorizationMonoid.normalizedFactors g).toFinset) :
    divPowPoly z (f * g) = divPowPoly z f * divPowPoly z g := by
  set Mf := UniqueFactorizationMonoid.normalizedFactors f
  set Mg := UniqueFactorizationMonoid.normalizedFactors g
  have hM : UniqueFactorizationMonoid.normalizedFactors (f * g) = Mf + Mg :=
    UniqueFactorizationMonoid.normalizedFactors_mul hf.ne_zero hg.ne_zero
  have hfin : (Mf + Mg).toFinset = Mf.toFinset ∪ Mg.toFinset := Multiset.toFinset_add Mf Mg
  rw [divPowPoly_def, ite_eq_left (hf.mul hg), divPowPoly_def, ite_eq_left hf,
    divPowPoly_def, ite_eq_left hg, hM, hfin, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_congr rfl fun P hP => ?_
    have hPn : P ∉ Mg := by
      rw [← Multiset.mem_toFinset]
      exact Finset.disjoint_left.mp hdisj hP
    simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hPn, add_zero]
    rfl
  · refine Finset.prod_congr rfl fun P hP => ?_
    have hPn : P ∉ Mf := by
      rw [← Multiset.mem_toFinset]
      exact Finset.disjoint_right.mp hdisj hP
    simp only [Multiset.count_add, Multiset.count_eq_zero.mpr hPn, zero_add]
    rfl

/-- Splitting `divPowPoly z (P.1 ^ k * g)` when `P` does not divide `g`. -/
theorem divPowPoly_mul_prime_pow [DecidableEq Fq] (z : ℂ) (P : MonicIrred Fq) (k : ℕ)
    {g : Fq[X]} (hg : g.Monic)
    (hPg : P.1 ∉ (UniqueFactorizationMonoid.normalizedFactors g).toFinset) :
    divPowPoly z (P.1 ^ k * g) = divPowPoly z (P.1 ^ k) * divPowPoly z g := by
  cases k with
  | zero => simp
  | succ k =>
    refine divPowPoly_mul_of_disjoint z (P.2.1.pow (k + 1)) hg ?_
    have hnf : UniqueFactorizationMonoid.normalizedFactors (P.1 ^ (k + 1)) =
        (k + 1) • ({P.1} : Multiset Fq[X]) := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self]
    rw [hnf, Multiset.toFinset_nsmul _ (k + 1) (Nat.succ_ne_zero k), Multiset.toFinset_singleton]
    exact Finset.disjoint_singleton_left.mpr hPg

end DivPowPoly

section LocalEulerFactor

variable {Fq : Type*} [Field Fq]

private lemma multichoose_succ (z : ℂ) (k : ℕ) :
    Ring.multichoose z (k + 1) = Ring.multichoose z k * ((z + k) / (k + 1)) := by
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer z (k + 1)
  have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer z k
  rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc] at h1
  rw [nsmul_eq_mul] at h0
  have hpoch : (ascPochhammer ℕ (k + 1)).smeval z =
      (ascPochhammer ℕ k).smeval z * (z + k) := by
    rw [ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_one]
  rw [hpoch, ← h0] at h1
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hmul : ((k : ℂ) + 1) * Ring.multichoose z (k + 1) =
      Ring.multichoose z k * (z + k) := by
    apply mul_left_cancel₀ hk0
    calc (k.factorial : ℂ) * (((k : ℂ) + 1) * Ring.multichoose z (k + 1))
        = (k.factorial : ℂ) * Ring.multichoose z k * (z + k) := by
            rw [mul_comm (k.factorial : ℂ) (((k : ℂ) + 1) * Ring.multichoose z (k + 1))]
            simpa [mul_assoc, mul_comm, mul_left_comm] using h1
      _ = (k.factorial : ℂ) * (Ring.multichoose z k * (z + k)) := by ring
  apply mul_left_cancel₀ hk1
  calc ((k : ℂ) + 1) * Ring.multichoose z (k + 1) = Ring.multichoose z k * (z + k) := hmul
    _ = ((k : ℂ) + 1) * (Ring.multichoose z k * ((z + k) / (k + 1))) := by field_simp [hk1]

private lemma norm_multichoose_le_aux (z : ℂ) :
    ∀ k : ℕ, ‖Ring.multichoose z k‖ ≤
      (‖z‖ + 1) ^ min k (2 * Nat.ceil ‖z‖ + 2) * (3 / 2 : ℝ) ^ k := by
  set J : ℕ := 2 * Nat.ceil ‖z‖ + 2
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [multichoose_succ, norm_mul, norm_div]
    have hnum : ‖z + (k : ℂ)‖ ≤ ‖z‖ + k := by
      simpa using norm_add_le z (k : ℂ)
    have hden : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by norm_cast
    have hratio_le : ‖z + (k : ℂ)‖ / ‖((k : ℂ) + 1)‖ ≤ (‖z‖ + k) / ((k : ℝ) + 1) := by
      rw [hden]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hbase : (1 : ℝ) ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
    by_cases hkJ : k < J
    · have hmin : min (k + 1) J = min k J + 1 := by omega
      have hstep1 : (‖z‖ + k) / ((k : ℝ) + 1) ≤ ‖z‖ + 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg z, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hfac : (‖z‖ + k) / ((k : ℝ) + 1) ≤ (‖z‖ + 1) * (3 / 2 : ℝ) :=
        hstep1.trans (le_mul_of_one_le_right (by positivity) (by norm_num))
      calc ‖Ring.multichoose z k‖ * (‖z + (k : ℂ)‖ / ‖((k : ℂ) + 1)‖)
          ≤ ((‖z‖ + 1) ^ min k J * (3 / 2 : ℝ) ^ k) * ((‖z‖ + 1) * (3 / 2 : ℝ)) :=
            mul_le_mul ih (hratio_le.trans hfac) (by positivity) (by positivity)
        _ = (‖z‖ + 1) ^ (min k J + 1) * (3 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ = (‖z‖ + 1) ^ min (k + 1) J * (3 / 2 : ℝ) ^ (k + 1) := by rw [hmin]
    · have hkJ_ge : J ≤ k := Nat.le_of_not_lt hkJ
      have hmin : min (k + 1) J = min k J := by omega
      have hceil : ‖z‖ ≤ (Nat.ceil ‖z‖ : ℝ) := Nat.le_ceil ‖z‖
      have hk_real : (2 * Nat.ceil ‖z‖ + 2 : ℝ) ≤ k := by exact_mod_cast hkJ_ge
      have hfac : (‖z‖ + k) / ((k : ℝ) + 1) ≤ (3 / 2 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc ‖Ring.multichoose z k‖ * (‖z + (k : ℂ)‖ / ‖((k : ℂ) + 1)‖)
          ≤ ((‖z‖ + 1) ^ min k J * (3 / 2 : ℝ) ^ k) * (3 / 2 : ℝ) :=
            mul_le_mul ih (hratio_le.trans hfac) (by positivity) (by positivity)
        _ = (‖z‖ + 1) ^ min (k + 1) J * (3 / 2 : ℝ) ^ (k + 1) := by
            rw [hmin, pow_succ]; ring

/-- Explicit geometric-growth bound on `‖Ring.multichoose z k‖`. -/
theorem norm_multichoose_le (z : ℂ) (k : ℕ) :
    ‖Ring.multichoose z k‖ ≤ (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * (3 / 2 : ℝ) ^ k := by
  refine (norm_multichoose_le_aux z k).trans ?_
  have hbase : (1 : ℝ) ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
  gcongr
  exact Nat.min_le_right _ _

variable (Fq)

/-- The local Euler expectation factor `E_P(z) = \mathbb{E}[(1 - \mathbb{X}(P)/|P|)^{-z}]`. -/
@[expose] noncomputable def EP (z : ℂ) (P : MonicIrred Fq) : ℂ :=
  ((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) +
    ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
      (((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z)) + ((1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z)))

variable {Fq}

/-- Definitional unfolding of `EP`. -/
theorem EP_def (z : ℂ) (P : MonicIrred Fq) :
    EP Fq z P =
      ((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) +
        ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
          (((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z)) + ((1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-z))) := rfl

private lemma measurable_ofReal_cpow_const (z : ℂ) :
    Measurable (fun x : ℝ => (x : ℂ) ^ z) :=
  measurable_of_continuousOn_compl_singleton (0 : ℝ) fun x (hx : x ≠ 0) =>
    (Complex.continuousAt_ofReal_cpow_const x z (Or.inr hx)).continuousWithinAt

/-- Expectation interpretation of `EP`:
`E_P(z) = \int ((1 - \mathbb{X}(P)/|P| : ℝ) : ℂ)^{-z} d\mathbb{P}`. -/
theorem EP_eq_integral_cpow (z : ℂ) (P : MonicIrred Fq) :
    EP Fq z P =
      ∫ ω, ((1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) : ℝ) : ℂ) ^ (-z)
        ∂(randSpaceMeasure Fq) := by
  have hm : AEStronglyMeasurable
      (fun x : ℝ => ((1 - x / (polyNorm P.1 : ℝ) : ℝ) : ℂ) ^ (-z))
      ((randSpaceMeasure Fq).map (randPrimeVar P)) :=
    ((measurable_ofReal_cpow_const (-z)).comp
      (measurable_const.sub (measurable_id.div_const _))).aestronglyMeasurable
  have hmap := integral_map (aemeasurable_randPrimeVar P) hm
  rw [randSpaceMeasure_map_randPrimeVar, integral_randPrimeMeasure] at hmap
  rw [← hmap, EP_def]
  simp only [zero_div, sub_zero, Complex.ofReal_one, Complex.one_cpow, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_one, Complex.ofReal_sub, Complex.ofReal_neg]
  simp only [one_div, neg_div, sub_neg_eq_add]
  ring

/-- The `k`-th Taylor term `d_z(P^k) E[X(P)^k] |P|^{-k}` of the local factor `EP Fq z P`. -/
@[expose] noncomputable def epTerm (z : ℂ) (P : MonicIrred Fq) (k : ℕ) : ℂ :=
  divPowPoly z (P.1 ^ k) *
    Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
    (polyNorm P.1 : ℂ)⁻¹ ^ k

theorem epTerm_def (z : ℂ) (P : MonicIrred Fq) (k : ℕ) :
    epTerm z P k =
      divPowPoly z (P.1 ^ k) *
        Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
        (polyNorm P.1 : ℂ)⁻¹ ^ k := rfl

section EPAnalytic

variable [Finite Fq]

/-- Local power-series representation of `EP Fq z P` in terms of `divPowPoly z (P.1 ^ k)` and
`E[\mathbb{X}(P)^k]`. -/
theorem EP_hasSum (z : ℂ) (P : MonicIrred Fq) :
    HasSum (fun k : ℕ =>
      divPowPoly z (P.1 ^ k) *
        Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
        (polyNorm P.1 : ℂ)⁻¹ ^ k) (EP Fq z P) := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hnorm : ‖(polyNorm P.1 : ℂ)⁻¹‖ < 1 := by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hball₁ : (polyNorm P.1 : ℂ)⁻¹ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact hnorm
  have hball₂ : -(polyNorm P.1 : ℂ)⁻¹ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_neg]
    exact hnorm
  have hs₁ := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero z).hasSum hball₁
  have hs₂ := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero z).hasSum hball₂
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_div, ← Complex.cpow_neg] at hs₁ hs₂
  rw [zero_add] at hs₁ hs₂
  have hs0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℂ) else 0) 1 := by
    convert hasSum_single (0 : ℕ) (fun k hk => ite_eq_right hk)
    simp
  have hs0' := hs0.mul_left ((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1))
  have hs₁₂ := (hs₁.add hs₂).mul_left ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1)))
  have hsum := hs0'.add hs₁₂
  have hEP_rhs :
      ((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1)) * 1 +
        ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
          ((1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-z) + (1 - -(polyNorm P.1 : ℂ)⁻¹) ^ (-z)) =
        EP Fq z P := by
    rw [EP_def, sub_neg_eq_add]
    ring
  rw [hEP_rhs] at hsum
  rwa [show (fun k : ℕ =>
      divPowPoly z (P.1 ^ k) *
        Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
        (polyNorm P.1 : ℂ)⁻¹ ^ k) =
      (fun k : ℕ =>
        (1 / ((polyNorm P.1 : ℂ) + 1)) * (if k = 0 then 1 else 0) +
          ((polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1))) *
            (Ring.choose (z + k - 1) k • (polyNorm P.1 : ℂ)⁻¹ ^ k +
              Ring.choose (z + k - 1) k • (-(polyNorm P.1 : ℂ)⁻¹) ^ k)) from by
    ext k
    rw [smul_eq_mul, smul_eq_mul, divPowPoly_prime_pow, integral_randPrimeVar_pow]
    have hP_ne : ((polyNorm P.1 : ℂ) + 1) ≠ 0 := by
      have : (0 : ℝ) < (polyNorm P.1 : ℝ) + 1 := by linarith
      exact_mod_cast this.ne'
    rw [← Ring.multichoose_eq z k]
    cases k with
    | zero =>
      simp only [↓reduceIte, mul_one, pow_zero, Ring.multichoose_zero_right, Complex.ofReal_one]
      field_simp [hP_ne]
      ring
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, zero_add]
      rw [neg_pow]
      rcases Nat.even_or_odd (k + 1) with hev | hodd
      · have h1 : (-1 : ℂ) ^ (k + 1) = 1 := hev.neg_one_pow
        rw [ite_eq_left hev, h1]
        push_cast
        field_simp [hP_ne]
        ring
      · have h1 : (-1 : ℂ) ^ (k + 1) = -1 := hodd.neg_one_pow
        rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), h1]
        simp]

/-- Series formula `EP Fq z P = ∑' k, divPowPoly z (P.1 ^ k) * E[\mathbb{X}(P)^k] * |P|^{-k}`. -/
theorem EP_eq_tsum (z : ℂ) (P : MonicIrred Fq) :
    EP Fq z P = ∑' k : ℕ,
      divPowPoly z (P.1 ^ k) *
        Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
        (polyNorm P.1 : ℂ)⁻¹ ^ k :=
  (EP_hasSum z P).tsum_eq.symm

theorem norm_epTerm_le (z : ℂ) (P : MonicIrred Fq) (k : ℕ) :
    ‖epTerm z P k‖ ≤
      (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k := by
  have hint_bd : ‖Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq))‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, integral_randPrimeVar_pow]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [ite_eq_right hk]
      split_ifs
      · have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
        rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]
        linarith
      · simp
  have hPnorm : ‖(polyNorm P.1 : ℂ)⁻¹ ^ k‖ = (polyNorm P.1 : ℝ)⁻¹ ^ k := by
    rw [norm_pow, norm_inv, Complex.norm_natCast]
  calc ‖epTerm z P k‖
      = ‖divPowPoly z (P.1 ^ k)‖ *
          ‖Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq))‖ *
          ‖(polyNorm P.1 : ℂ)⁻¹ ^ k‖ := by
        simp only [epTerm_def, norm_mul]
    _ ≤ ((‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * (3 / 2 : ℝ) ^ k) * 1 *
          (polyNorm P.1 : ℝ)⁻¹ ^ k := by
        rw [divPowPoly_prime_pow, hPnorm]
        refine mul_le_mul (mul_le_mul (norm_multichoose_le z k) hint_bd (norm_nonneg _)
          (by positivity)) le_rfl (by positivity) (by positivity)
    _ = (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k := by
        rw [mul_one, mul_pow]; ring

/-- Absolute summability of the local prime-power series defining `EP Fq z P`. -/
theorem summable_norm_epTerm (z : ℂ) (P : MonicIrred Fq) :
    Summable (fun k : ℕ =>
      ‖divPowPoly z (P.1 ^ k) *
        Complex.ofReal (∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq)) *
        (polyNorm P.1 : ℂ)⁻¹ ^ k‖) := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hinv_le : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hP2
  have hr : (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹ < 1 := by linarith
  have hgeom : Summable (fun k : ℕ =>
      (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_epTerm_le z P) hgeom

/-- Quadratic decay bound `‖EP Fq z P - 1‖ ≤ 9 * (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * |P|⁻²`. -/
theorem norm_EP_sub_one_le (z : ℂ) (P : MonicIrred Fq) :
    ‖EP Fq z P - 1‖ ≤
      9 * (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hinv_le : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hP2
  have hr_le : (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹ ≤ 3 / 4 := by linarith
  have hr_lt : (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹ < 1 := by linarith
  have hs := EP_hasSum z P
  have hs_shift : HasSum (fun k : ℕ => epTerm z P (k + 2))
      (EP Fq z P - (epTerm z P 0 + epTerm z P 1)) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hs
    simpa [Finset.sum_range_succ, epTerm_def] using h1
  have ht0 : epTerm z P 0 = 1 := by simp [epTerm_def]
  have ht1 : epTerm z P 1 = 0 := by simp [epTerm_def, integral_randPrimeVar]
  rw [ht0, ht1, add_zero] at hs_shift
  have hnorm_sum : Summable (fun k : ℕ => ‖epTerm z P (k + 2)‖) :=
    (summable_norm_epTerm z P).comp_injective (fun _ _ h => by omega)
  have hgeom : HasSum (fun k : ℕ =>
      (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) *
        ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
        ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k)
      ((‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) *
        ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
        (1 - (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hr_lt).mul_left _
  have hle : ∀ k : ℕ, ‖epTerm z P (k + 2)‖ ≤
      (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) *
        ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
        ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k := fun k => by
    refine (norm_epTerm_le z P (k + 2)).trans_eq ?_
    rw [pow_add, mul_assoc]
    ring
  calc ‖EP Fq z P - 1‖
      = ‖∑' k : ℕ, epTerm z P (k + 2)‖ := by rw [hs_shift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖epTerm z P (k + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) *
          ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
          ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ k :=
        hnorm_sum.tsum_le_tsum hle hgeom.summable
    _ = (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) *
          ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 *
          (1 - (3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹)⁻¹ := hgeom.tsum_eq
    _ ≤ (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) *
          ((3 / 2 : ℝ) * (polyNorm P.1 : ℝ)⁻¹) ^ 2 * 4 := by
        gcongr
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
    _ = 9 * (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2) * (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by ring

/-- Summability of `‖EP Fq z P - 1‖` over all monic irreducible polynomials `P`. -/
theorem summable_norm_EP_sub_one (z : ℂ) :
    Summable (fun P : MonicIrred Fq => ‖EP Fq z P - 1‖) := by
  have hsum := (summable_polyNorm_inv_sq_monicIrred (Fq := Fq)).mul_left
    (9 * (‖z‖ + 1) ^ (2 * Nat.ceil ‖z‖ + 2))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun P => ?_) hsum
  exact (norm_EP_sub_one_le z P).trans_eq (by ring)

/-- Convergence of the Euler product `∏' P : MonicIrred Fq, EP Fq z P` for every `z : ℂ`. -/
theorem multipliable_EP (z : ℂ) : Multipliable (EP Fq z) := by
  have h : EP Fq z = fun P => 1 + (EP Fq z P - 1) := funext fun P => by ring
  rw [h]
  exact multipliable_one_add_of_summable (summable_norm_EP_sub_one z)

/-- The finite partial Euler products `∏_{deg P ≤ M} EP Fq z P` converge to
`∏' P, EP Fq z P`. -/
theorem tendsto_prod_monicIrredUpTo_EP (z : ℂ) :
    Tendsto (fun M => ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P) atTop
      (𝓝 (∏' P : MonicIrred Fq, EP Fq z P)) :=
  (multipliable_EP z).hasProd.comp tendsto_monicIrredUpTo

end EPAnalytic

end LocalEulerFactor

section ComplexMoments

variable {Fq : Type*} [Field Fq] [Finite Fq]

private noncomputable def factorC (z : ℂ) (P : MonicIrred Fq) (ω : RandOmega Fq) : ℂ :=
  ((1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) : ℝ) : ℂ) ^ (-z)

omit [Finite Fq] in
private lemma measurable_factorC (z : ℂ) (P : MonicIrred Fq) :
    Measurable (factorC (Fq := Fq) z P) :=
  (measurable_ofReal_cpow_const (-z)).comp
    (measurable_const.sub ((measurable_randPrimeVar P).div_const _))

private lemma ae_norm_factorC_le (z : ℂ) (P : MonicIrred Fq) :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), ‖factorC z P ω‖ ≤ 2 ^ |z.re| := by
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
  filter_upwards [ae_abs_randPrimeVar_le_one P] with ω hω
  have habs : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hPpos]
    calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by gcongr
  have ht1 : 1 / 2 ≤ 1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) := by
    linarith [le_abs_self (randPrimeVar P ω / (polyNorm P.1 : ℝ))]
  have ht2 : 1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) ≤ 2 := by
    linarith [neg_abs_le (randPrimeVar P ω / (polyNorm P.1 : ℝ))]
  have ht_pos : 0 < 1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) := by linarith
  rw [factorC, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, Complex.neg_re]
  by_cases hz : 0 ≤ -z.re
  · exact (Real.rpow_le_rpow ht_pos.le ht2 hz).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_abs z.re))
  · have hz_neg : -z.re ≤ 0 := le_of_not_ge hz
    have hinv : (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) ^ (-z.re) ≤ (1 / 2 : ℝ) ^ (-z.re) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) ht1 hz_neg
    refine hinv.trans ?_
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_abs_self z.re)

private lemma ae_L1ModelPartial_pos (M : ℕ) :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), 0 < L1ModelPartial (Fq := Fq) M ω := by
  filter_upwards [ae_forall_abs_randPrimeVar_le_one] with ω hbd
  rw [L1ModelPartial_def]
  refine Finset.prod_pos fun P _ => inv_pos.mpr ?_
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
  have habs : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hPpos]
    calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by
          gcongr; exact hbd P
      _ ≤ 1 / 2 := by gcongr
  linarith [le_abs_self (randPrimeVar P ω / (polyNorm P.1 : ℝ))]

omit [Finite Fq] in
private lemma ofReal_prod_cpow (z : ℂ) (ω : RandOmega Fq)
    (T : Finset (MonicIrred Fq))
    (hT : ∀ P ∈ T, 0 < 1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) :
    ((∏ P ∈ T, (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ))⁻¹ : ℝ) : ℂ) ^ z =
      ∏ P ∈ T, factorC z P ω := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert P T hPT ih =>
    rw [Finset.prod_insert hPT, Finset.prod_insert hPT, Complex.ofReal_mul]
    have hPpos := hT P (Finset.mem_insert_self P T)
    have hTpos : ∀ Q ∈ T, 0 < 1 - randPrimeVar Q ω / (polyNorm Q.1 : ℝ) :=
      fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
    have hprod_nonneg : 0 ≤ ∏ Q ∈ T, (1 - randPrimeVar Q ω / (polyNorm Q.1 : ℝ))⁻¹ :=
      Finset.prod_nonneg fun Q hQ => inv_nonneg.mpr (hTpos Q hQ).le
    rw [Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hPpos.le) hprod_nonneg,
      ih hTpos, factorC, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hPpos.le,
      Complex.cpow_neg]

private lemma ae_L1ModelPartial_cpow_eq_prod (z : ℂ) (M : ℕ) :
    (fun ω : RandOmega Fq => (L1ModelPartial M ω : ℂ) ^ z) =ᵐ[randSpaceMeasure Fq]
      fun ω => ∏ P ∈ monicIrredUpTo Fq M, factorC z P ω := by
  filter_upwards [ae_forall_abs_randPrimeVar_le_one] with ω hbd
  rw [L1ModelPartial_def]
  refine ofReal_prod_cpow z ω (monicIrredUpTo Fq M) fun P _ => ?_
  have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
  have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
  have habs : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hPpos]
    calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by
          gcongr; exact hbd P
      _ ≤ 1 / 2 := by gcongr
  linarith [le_abs_self (randPrimeVar P ω / (polyNorm P.1 : ℝ))]

private lemma integral_L1ModelPartial_cpow_eq_prod (z : ℂ) (M : ℕ) :
    ∫ ω, (L1ModelPartial M ω : ℂ) ^ z ∂(randSpaceMeasure Fq) =
      ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P := by
  let S := monicIrredUpTo Fq M
  have hae : (fun ω : RandOmega Fq => (L1ModelPartial M ω : ℂ) ^ z) =ᵐ[randSpaceMeasure Fq]
      fun ω => ∏ P : S, factorC z P.1 ω := by
    filter_upwards [ae_L1ModelPartial_cpow_eq_prod z M] with ω hω
    exact hω.trans (Finset.prod_coe_sort S (fun P => factorC z P ω)).symm
  rw [integral_congr_ae hae]
  have hind : iIndepFun (fun P : S => factorC (Fq := Fq) z P.1) (randSpaceMeasure Fq) :=
    (iIndepFun_randPrimeVar.precomp Subtype.val_injective).comp
      (fun P x => ((1 - x / (polyNorm P.1.1 : ℝ) : ℝ) : ℂ) ^ (-z))
      fun P => (measurable_ofReal_cpow_const (-z)).comp
        (measurable_const.sub (measurable_id.div_const _))
  have hmeas : ∀ P : S, AEStronglyMeasurable (factorC (Fq := Fq) z P.1) (randSpaceMeasure Fq) :=
    fun P => (measurable_factorC z P.1).aestronglyMeasurable
  rw [hind.integral_fun_prod_eq_prod_integral hmeas,
    ← Finset.prod_coe_sort S (fun P => EP Fq z P)]
  refine Finset.prod_congr rfl fun P _ => (EP_eq_integral_cpow z P.1).symm

private lemma memLp_L1ModelPartial_cpow (z : ℂ) (M : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω => (L1ModelPartial (Fq := Fq) M ω : ℂ) ^ z) p (randSpaceMeasure Fq) := by
  let S := monicIrredUpTo Fq M
  have hmeas : AEStronglyMeasurable (fun ω => (L1ModelPartial (Fq := Fq) M ω : ℂ) ^ z)
      (randSpaceMeasure Fq) :=
    ((measurable_ofReal_cpow_const z).comp (measurable_L1ModelPartial M)).aestronglyMeasurable
  have hbd : ∀ᵐ ω ∂(randSpaceMeasure Fq),
      ‖(L1ModelPartial (Fq := Fq) M ω : ℂ) ^ z‖ ≤ (2 ^ |z.re|) ^ S.card := by
    have hall : ∀ᵐ ω ∂(randSpaceMeasure Fq), ∀ P : S, ‖factorC z P.1 ω‖ ≤ 2 ^ |z.re| :=
      ae_all_iff.mpr fun P => ae_norm_factorC_le z P.1
    filter_upwards [ae_L1ModelPartial_cpow_eq_prod z M, hall] with ω hω hPbd
    rw [hω]
    calc ‖∏ P ∈ S, factorC z P ω‖ ≤ ∏ P ∈ S, ‖factorC z P ω‖ := Finset.norm_prod_le S _
      _ ≤ ∏ P ∈ S, (2 ^ |z.re|) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun P hP => hPbd ⟨P, hP⟩
      _ = (2 ^ |z.re|) ^ S.card := by simp
  exact MemLp.of_bound hmeas ((2 ^ |z.re|) ^ S.card) hbd

private lemma integral_L1ModelPartial_rpow_le (r : ℝ) (M : ℕ) :
    ∫ ω, L1ModelPartial M ω ^ r ∂(randSpaceMeasure Fq) ≤
      Real.exp (∑' P : MonicIrred Fq, ‖EP Fq (r : ℂ) P - 1‖) := by
  have heq : (fun ω => ((L1ModelPartial (Fq := Fq) M ω ^ r : ℝ) : ℂ)) =ᵐ[randSpaceMeasure Fq]
      fun ω => (L1ModelPartial (Fq := Fq) M ω : ℂ) ^ (r : ℂ) := by
    filter_upwards [ae_L1ModelPartial_pos M] with ω hLpos
    rw [← Complex.ofReal_cpow hLpos.le]
  have hint_c : Integrable (fun ω => (L1ModelPartial (Fq := Fq) M ω : ℂ) ^ (r : ℂ))
      (randSpaceMeasure Fq) :=
    (memLp_L1ModelPartial_cpow (r : ℂ) M 1).integrable le_rfl
  have hre : (fun ω => L1ModelPartial (Fq := Fq) M ω ^ r) =ᵐ[randSpaceMeasure Fq]
      fun ω => ((L1ModelPartial (Fq := Fq) M ω : ℂ) ^ (r : ℂ)).re := by
    filter_upwards [heq] with ω hω
    simpa using congrArg Complex.re hω
  have hint_re : (∫ ω, L1ModelPartial M ω ^ r ∂(randSpaceMeasure Fq)) =
      (∫ ω, (L1ModelPartial M ω : ℂ) ^ (r : ℂ) ∂(randSpaceMeasure Fq)).re := by
    rw [integral_congr_ae hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    rfl
  have hEP_re : ∀ P : MonicIrred Fq,
      (EP Fq (r : ℂ) P).re =
        ∫ ω, (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) ^ (-r) ∂(randSpaceMeasure Fq) ∧
      0 ≤ (EP Fq (r : ℂ) P).re := fun P => by
    have hEP_c : EP Fq (r : ℂ) P =
        ∫ ω, factorC (Fq := Fq) (r : ℂ) P ω ∂(randSpaceMeasure Fq) :=
      EP_eq_integral_cpow (r : ℂ) P
    have hfc_int : Integrable (factorC (Fq := Fq) (r : ℂ) P) (randSpaceMeasure Fq) :=
      (MemLp.of_bound (measurable_factorC (r : ℂ) P).aestronglyMeasurable
        (2 ^ |(r : ℂ).re|) (ae_norm_factorC_le (r : ℂ) P)).integrable le_rfl
    have hre_ae : (fun ω => (factorC (Fq := Fq) (r : ℂ) P ω).re) =ᵐ[randSpaceMeasure Fq]
        fun ω => (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) ^ (-r) := by
      filter_upwards [ae_abs_randPrimeVar_le_one P] with ω hω
      have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
      have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
      have ht_pos : 0 < 1 - randPrimeVar P ω / (polyNorm P.1 : ℝ) := by
        have habs : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hPpos]
          calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by gcongr
            _ ≤ 1 / 2 := by gcongr
        linarith [le_abs_self (randPrimeVar P ω / (polyNorm P.1 : ℝ))]
      rw [factorC, show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht_pos.le, Complex.ofReal_re]
    have hre_eq : (EP Fq (r : ℂ) P).re =
        ∫ ω, (1 - randPrimeVar P ω / (polyNorm P.1 : ℝ)) ^ (-r) ∂(randSpaceMeasure Fq) := by
      rw [hEP_c]
      change Complex.reCLM (∫ ω, factorC (Fq := Fq) (r : ℂ) P ω ∂(randSpaceMeasure Fq)) = _
      rw [← Complex.reCLM.integral_comp_comm hfc_int]
      exact integral_congr_ae hre_ae
    refine ⟨hre_eq, ?_⟩
    rw [hre_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_abs_randPrimeVar_le_one P] with ω hω
    have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
    have hPpos : 0 < (polyNorm P.1 : ℝ) := by linarith
    have habs : |randPrimeVar P ω / (polyNorm P.1 : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hPpos]
      calc |randPrimeVar P ω| / (polyNorm P.1 : ℝ) ≤ 1 / (polyNorm P.1 : ℝ) := by gcongr
        _ ≤ 1 / 2 := by gcongr
    exact Real.rpow_nonneg (by linarith [le_abs_self (randPrimeVar P ω / (polyNorm P.1 : ℝ))]) (-r)
  have hprod_re : (∏ P ∈ monicIrredUpTo Fq M, EP Fq (r : ℂ) P).re =
      ∏ P ∈ monicIrredUpTo Fq M, (EP Fq (r : ℂ) P).re := by
    have him : ∀ P : MonicIrred Fq, (EP Fq (r : ℂ) P).im = 0 := fun P => by
      rw [EP_def]
      have hP2 : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := two_le_polyNorm_monicIrred_real P
      have hinv_le : (polyNorm P.1 : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hP2
      have h1m : 0 < 1 - (polyNorm P.1 : ℝ)⁻¹ := by linarith
      have h1p : 0 < 1 + (polyNorm P.1 : ℝ)⁻¹ := by positivity
      have h1 : (1 - (polyNorm P.1 : ℂ)⁻¹) ^ (-(r : ℂ)) =
          (((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) := by
        rw [show (1 - (polyNorm P.1 : ℂ)⁻¹) = ((1 - (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) by
          push_cast; rfl,
          show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow h1m.le]
      have h2 : (1 + (polyNorm P.1 : ℂ)⁻¹) ^ (-(r : ℂ)) =
          (((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r) : ℝ) : ℂ) := by
        rw [show (1 + (polyNorm P.1 : ℂ)⁻¹) = ((1 + (polyNorm P.1 : ℝ)⁻¹ : ℝ) : ℂ) by
          push_cast; rfl,
          show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow h1p.le]
      rw [h1, h2]
      have hsum_im :
          ((1 : ℂ) / ((polyNorm P.1 : ℂ) + 1) +
            (polyNorm P.1 : ℂ) / (2 * ((polyNorm P.1 : ℂ) + 1)) *
              (↑((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r)) + ↑((1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r)))) =
            Complex.ofReal ((1 : ℝ) / ((polyNorm P.1 : ℝ) + 1) +
              (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) *
                ((1 - (polyNorm P.1 : ℝ)⁻¹) ^ (-r) + (1 + (polyNorm P.1 : ℝ)⁻¹) ^ (-r))) := by
        push_cast; rfl
      rw [hsum_im, Complex.ofReal_im]
    classical
    induction (monicIrredUpTo Fq M) using Finset.induction_on with
    | empty => simp
    | @insert P T hPT ih =>
      rw [Finset.prod_insert hPT, Finset.prod_insert hPT, Complex.mul_re, him P, zero_mul,
        sub_zero, ih]
  rw [hint_re, integral_L1ModelPartial_cpow_eq_prod, hprod_re]
  calc ∏ P ∈ monicIrredUpTo Fq M, (EP Fq (r : ℂ) P).re
      ≤ ∏ P ∈ monicIrredUpTo Fq M, Real.exp ‖EP Fq (r : ℂ) P - 1‖ := by
        refine Finset.prod_le_prod₀ (fun P _ => (hEP_re P).2) fun P _ => ?_
        have h1 : (EP Fq (r : ℂ) P).re ≤ 1 + ‖EP Fq (r : ℂ) P - 1‖ := by
          have hsub : (EP Fq (r : ℂ) P).re - 1 = (EP Fq (r : ℂ) P - 1).re := by simp
          linarith [Complex.re_le_norm (EP Fq (r : ℂ) P - 1)]
        exact h1.trans (by simpa [add_comm] using Real.add_one_le_exp ‖EP Fq (r : ℂ) P - 1‖)
    _ = Real.exp (∑ P ∈ monicIrredUpTo Fq M, ‖EP Fq (r : ℂ) P - 1‖) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' P : MonicIrred Fq, ‖EP Fq (r : ℂ) P - 1‖) := by
        gcongr
        exact (summable_norm_EP_sub_one (r : ℂ)).sum_le_tsum _ fun _ _ => norm_nonneg _

/-- Moments of `L1Model ^ r` are bounded by `exp (∑' P, ‖EP Fq r P - 1‖)` for every `r : ℝ`. -/
theorem lintegral_L1Model_rpow_le (r : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (L1Model (Fq := Fq) ω ^ r) ∂(randSpaceMeasure Fq) ≤
      ENNReal.ofReal (Real.exp (∑' P : MonicIrred Fq, ‖EP Fq (r : ℂ) P - 1‖)) := by
  let f : ℕ → RandOmega Fq → ℝ≥0∞ := fun M ω => ENNReal.ofReal (L1ModelPartial M ω ^ r)
  have hf_meas : ∀ M, AEMeasurable (f M) (randSpaceMeasure Fq) := fun M =>
    (ENNReal.continuous_ofReal.measurable.comp
      ((measurable_L1ModelPartial M).pow_const r)).aemeasurable
  have hliminf : (fun ω => ENNReal.ofReal (L1Model (Fq := Fq) ω ^ r)) ≤ᵐ[randSpaceMeasure Fq]
      fun ω => liminf (fun M => f M ω) atTop := by
    filter_upwards [ae_tendsto_L1ModelPartial] with ω hω
    have hr_cont : ContinuousAt (fun x : ℝ => ENNReal.ofReal (x ^ r)) (L1Model ω) :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_rpow_const _ _ (Or.inl (L1Model_pos ω).ne'))
    have ht : Tendsto (fun M => f M ω) atTop (𝓝 (ENNReal.ofReal (L1Model ω ^ r))) :=
      hr_cont.tendsto.comp hω
    exact ht.liminf_eq.ge
  calc ∫⁻ ω, ENNReal.ofReal (L1Model (Fq := Fq) ω ^ r) ∂(randSpaceMeasure Fq)
      ≤ ∫⁻ ω, liminf (fun M => f M ω) atTop ∂(randSpaceMeasure Fq) := lintegral_mono_ae hliminf
    _ ≤ liminf (fun M => ∫⁻ ω, f M ω ∂(randSpaceMeasure Fq)) atTop :=
        lintegral_liminf_le' hf_meas
    _ ≤ ENNReal.ofReal (Real.exp (∑' P : MonicIrred Fq, ‖EP Fq (r : ℂ) P - 1‖)) := by
        refine liminf_le_of_le (by isBoundedDefault) ?_
        intro b hb
        obtain ⟨M, hM⟩ := hb.exists
        refine le_trans hM ?_
        have hint : Integrable (fun ω => L1ModelPartial (Fq := Fq) M ω ^ r)
            (randSpaceMeasure Fq) := by
          have heq : (fun ω => L1ModelPartial (Fq := Fq) M ω ^ r) =ᵐ[randSpaceMeasure Fq]
              fun ω => ((L1ModelPartial (Fq := Fq) M ω : ℂ) ^ (r : ℂ)).re := by
            filter_upwards [ae_L1ModelPartial_pos M] with ω hLpos
            rw [← Complex.ofReal_cpow hLpos.le, Complex.ofReal_re]
          exact (Complex.reCLM.integrable_comp
            ((memLp_L1ModelPartial_cpow (r : ℂ) M 1).integrable le_rfl)).congr heq.symm
        have hnn : 0 ≤ᵐ[randSpaceMeasure Fq] fun ω => L1ModelPartial (Fq := Fq) M ω ^ r := by
          filter_upwards [ae_L1ModelPartial_pos M] with ω hLpos
          exact Real.rpow_nonneg hLpos.le r
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        exact ENNReal.ofReal_le_ofReal (integral_L1ModelPartial_rpow_le r M)

/-- For every `z : ℂ` and finite `p : ℝ≥0∞` (`p ≠ ⊤`), `L1Model ^ z` belongs to
`ℒ^p(randSpaceMeasure Fq)`. -/
theorem memLp_L1Model_cpow (z : ℂ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp (fun ω => (L1Model (Fq := Fq) ω : ℂ) ^ z) p (randSpaceMeasure Fq) := by
  have hm : AEStronglyMeasurable (fun ω => (L1Model (Fq := Fq) ω : ℂ) ^ z)
      (randSpaceMeasure Fq) :=
    ((measurable_ofReal_cpow_const z).comp measurable_L1Model).aestronglyMeasurable
  by_cases hp0 : p = 0
  · subst hp0; exact memLp_zero_iff_aestronglyMeasurable.mpr hm
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp hm]
    have hfun : (fun ω => ‖(L1Model (Fq := Fq) ω : ℂ) ^ z‖ₑ ^ p.toReal) =
        fun ω => ENNReal.ofReal (L1Model (Fq := Fq) ω ^ (p.toReal * z.re)) := by
      ext ω
      rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos (L1Model_pos ω),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (L1Model_pos ω) z.re),
        ← Real.rpow_mul (L1Model_pos ω).le, mul_comm z.re p.toReal]
    rw [hfun]
    exact (lintegral_L1Model_rpow_le (p.toReal * z.re)).trans_lt ENNReal.ofReal_lt_top

/-- For every `z : ℂ`, `L1Model ^ z` is integrable under `randSpaceMeasure Fq`. -/
theorem integrable_L1Model_cpow (z : ℂ) :
    Integrable (fun ω => (L1Model (Fq := Fq) ω : ℂ) ^ z) (randSpaceMeasure Fq) :=
  (memLp_L1Model_cpow z ENNReal.one_ne_top).integrable le_rfl

/-- For every `r : ℝ`, `L1Model ^ r` is integrable under `randSpaceMeasure Fq`. -/
theorem integrable_L1Model_rpow (r : ℝ) :
    Integrable (fun ω => L1Model (Fq := Fq) ω ^ r) (randSpaceMeasure Fq) := by
  have h := Complex.reCLM.integrable_comp (integrable_L1Model_cpow (Fq := Fq) (r : ℂ))
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp [← Complex.ofReal_cpow (L1Model_pos ω).le]

private lemma tendsto_integral_L1ModelPartial_cpow (z : ℂ) :
    Tendsto (fun M => ∫ ω, (L1ModelPartial (Fq := Fq) M ω : ℂ) ^ z ∂(randSpaceMeasure Fq))
      atTop (𝓝 (∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq))) := by
  let μ := randSpaceMeasure Fq
  let f : ℕ → RandOmega Fq → ℂ := fun M ω => (L1ModelPartial M ω : ℂ) ^ z
  let g : RandOmega Fq → ℂ := fun ω => (L1Model ω : ℂ) ^ z
  let K : ℝ := Real.exp (∑' P : MonicIrred Fq, ‖EP Fq ((2 * z.re : ℝ) : ℂ) P - 1‖)
  have hK_pos : 0 < K := Real.exp_pos _
  have hf_Lp : ∀ M, MemLp (f M) 2 μ := fun M => memLp_L1ModelPartial_cpow z M 2
  have hg_Lp : MemLp g 2 μ := memLp_L1Model_cpow z (by simp)
  have hf_sq : ∀ M, ∫ ω, ‖f M ω‖ ^ 2 ∂μ ≤ K := fun M => by
    have heq : (fun ω => ‖f M ω‖ ^ 2) =ᵐ[μ] fun ω => L1ModelPartial M ω ^ (2 * z.re) := by
      filter_upwards [ae_L1ModelPartial_pos M] with ω hLpos
      dsimp only [f]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hLpos, ← Real.rpow_natCast,
        ← Real.rpow_mul hLpos.le, mul_comm z.re]
      norm_cast
    rw [integral_congr_ae heq]
    exact integral_L1ModelPartial_rpow_le (2 * z.re) M
  have hg_sq : ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ K := by
    have heq : (fun ω => ‖g ω‖ ^ 2) = fun ω => L1Model ω ^ (2 * z.re) := funext fun ω => by
      dsimp only [g]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (L1Model_pos ω), ← Real.rpow_natCast,
        ← Real.rpow_mul (L1Model_pos ω).le, mul_comm z.re]
      norm_cast
    have hint_g : Integrable (fun ω => L1Model ω ^ (2 * z.re)) μ :=
      integrable_L1Model_rpow (2 * z.re)
    have hnn : 0 ≤ᵐ[μ] fun ω => L1Model ω ^ (2 * z.re) :=
      ae_of_all _ fun ω => Real.rpow_nonneg (L1Model_pos ω).le _
    have hlin := lintegral_L1Model_rpow_le (Fq := Fq) (2 * z.re)
    rw [heq, integral_eq_lintegral_of_nonneg_ae hnn hint_g.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hK_pos.le hlin
  have hae : ∀ᵐ ω ∂μ, Tendsto (fun M => f M ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_tendsto_L1ModelPartial] with ω hω
    have hcont : ContinuousAt (fun x : ℝ => (x : ℂ) ^ z) (L1Model ω) :=
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (L1Model_pos ω).ne')
    exact hcont.tendsto.comp hω
  have hmeas_in : TendstoInMeasure μ f atTop g :=
    tendstoInMeasure_of_tendsto_ae (fun M => (hf_Lp M).aestronglyMeasurable) hae
  rw [Metric.tendsto_atTop]
  intro η hη
  set ε : ℝ := η / 3
  set δ : ℝ := η / (3 * (4 * K + 1))
  have hε : 0 < ε := by positivity
  have hδ : 0 < δ := by positivity
  have hprob : Tendsto (fun M => μ {ω | ENNReal.ofReal ε ≤ edist (f M ω) (g ω)}) atTop (𝓝 0) :=
    hmeas_in (ENNReal.ofReal ε) (by positivity)
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hprob
    (ENNReal.ofReal (δ * η / 3)) (by positivity)
  refine ⟨N, fun M hM => ?_⟩
  let d : RandOmega Fq → ℝ := fun ω => ‖f M ω - g ω‖
  let E : Set (RandOmega Fq) := {ω | ε ≤ d ω}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (((measurable_ofReal_cpow_const z).comp (measurable_L1ModelPartial M)).sub
        ((measurable_ofReal_cpow_const z).comp measurable_L1Model)).norm
  have hdiff_int : Integrable (fun ω => f M ω - g ω) μ :=
    ((hf_Lp M).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).sub
      (hg_Lp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hd_int : Integrable d μ := hdiff_int.norm
  have hd_sq_int : Integrable (fun ω => d ω ^ 2) μ := by
    simpa [d] using ((hf_Lp M).sub hg_Lp).norm.integrable_sq
  have hd_sq_le : ∫ ω, d ω ^ 2 ∂μ ≤ 4 * K := by
    have hpt : ∀ ω, d ω ^ 2 ≤ 2 * ‖f M ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2 := fun ω => by
      have htri : d ω ≤ ‖f M ω‖ + ‖g ω‖ := norm_sub_le _ _
      have hd0 : 0 ≤ d ω := norm_nonneg _
      have hsq : d ω ^ 2 ≤ (‖f M ω‖ + ‖g ω‖) ^ 2 := sq_le_sq' (by linarith) htri
      nlinarith [sq_nonneg (‖f M ω‖ - ‖g ω‖)]
    have hf2 : Integrable (fun ω => 2 * ‖f M ω‖ ^ 2) μ := (hf_Lp M).norm.integrable_sq.const_mul 2
    have hg2 : Integrable (fun ω => 2 * ‖g ω‖ ^ 2) μ := hg_Lp.norm.integrable_sq.const_mul 2
    calc ∫ ω, d ω ^ 2 ∂μ
        ≤ ∫ ω, 2 * ‖f M ω‖ ^ 2 + 2 * ‖g ω‖ ^ 2 ∂μ := integral_mono hd_sq_int (hf2.add hg2) hpt
      _ = 2 * ∫ ω, ‖f M ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
          rw [integral_add hf2 hg2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * K + 2 * K := by gcongr; exact hf_sq M
      _ = 4 * K := by ring
  have hpt_amgm : ∀ ω, d ω ≤ ε + δ * d ω ^ 2 + (4 * δ)⁻¹ * E.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · have hind : E.indicator (fun _ => (1 : ℝ)) ω = 1 := Set.indicator_of_mem hω _
      rw [hind, mul_one]
      have h0 : 0 ≤ (2 * δ * d ω - 1) ^ 2 := sq_nonneg _
      have h1 : d ω ≤ δ * d ω ^ 2 + (4 * δ)⁻¹ := by
        rw [← sub_nonneg]
        have : δ * d ω ^ 2 + (4 * δ)⁻¹ - d ω = (2 * δ * d ω - 1) ^ 2 / (4 * δ) := by
          field_simp [hδ.ne']; ring
        rw [this]
        exact div_nonneg h0 (by positivity)
      linarith
    · have hind : E.indicator (fun _ => (1 : ℝ)) ω = 0 := Set.indicator_of_notMem hω _
      have hd_lt : d ω < ε := lt_of_not_ge hω
      have hδd : 0 ≤ δ * d ω ^ 2 := mul_nonneg hδ.le (sq_nonneg _)
      rw [hind, mul_zero, add_zero]
      linarith
  have hE_real : μ.real E ≤ δ * η / 3 := by
    have hμM := hN M hM
    have hE_eq : E = {ω | ENNReal.ofReal ε ≤ edist (f M ω) (g ω)} := by
      ext ω
      simp only [E, d, Set.mem_ofPred_eq, edist_dist, dist_eq_norm]
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).symm
    rw [hE_eq, Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hμM
  have hint_ind : Integrable (fun ω => (4 * δ)⁻¹ * E.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul _
  have hint_rhs : Integrable (fun ω => ε + δ * d ω ^ 2 +
      (4 * δ)⁻¹ * E.indicator (fun _ => (1 : ℝ)) ω) μ :=
    ((integrable_const ε).add (hd_sq_int.const_mul δ)).add hint_ind
  have hdist : dist (∫ ω, f M ω ∂μ) (∫ ω, g ω ∂μ) ≤ ∫ ω, d ω ∂μ := by
    rw [dist_eq_norm, ← integral_sub ((hf_Lp M).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (hg_Lp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))]
    exact norm_integral_le_integral_norm _
  have hint_d_le : ∫ ω, d ω ∂μ ≤ ε + δ * (4 * K) + (4 * δ)⁻¹ * μ.real E := by
    have hint_add1 : ∫ ω, (ε + δ * d ω ^ 2) +
          (4 * δ)⁻¹ * E.indicator (fun _ => (1 : ℝ)) ω ∂μ =
        (∫ ω, ε + δ * d ω ^ 2 ∂μ) +
          ∫ ω, (4 * δ)⁻¹ * E.indicator (fun _ => (1 : ℝ)) ω ∂μ :=
      integral_add ((integrable_const ε).add (hd_sq_int.const_mul δ)) hint_ind
    have hint_add2 : ∫ ω, ε + δ * d ω ^ 2 ∂μ =
        (∫ _, ε ∂μ) + ∫ ω, δ * d ω ^ 2 ∂μ :=
      integral_add (integrable_const ε) (hd_sq_int.const_mul δ)
    calc ∫ ω, d ω ∂μ
        ≤ ∫ ω, ε + δ * d ω ^ 2 + (4 * δ)⁻¹ * E.indicator (fun _ => (1 : ℝ)) ω ∂μ :=
          integral_mono hd_int hint_rhs hpt_amgm
      _ = (∫ _, ε ∂μ) + δ * (∫ ω, d ω ^ 2 ∂μ) +
            (4 * δ)⁻¹ * (∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂μ) := by
          rw [hint_add1, hint_add2, integral_const_mul, integral_const_mul]
      _ = ε + δ * (∫ ω, d ω ^ 2 ∂μ) + (4 * δ)⁻¹ * μ.real E := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ ε + δ * (4 * K) + (4 * δ)⁻¹ * μ.real E := by gcongr
  have hfin1 : δ * (4 * K) < η / 3 := by
    dsimp only [δ]
    have hlt1 : (4 * K) / (4 * K + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    calc (η / (3 * (4 * K + 1))) * (4 * K)
        = (η / 3) * ((4 * K) / (4 * K + 1)) := by field_simp
      _ < (η / 3) * 1 := by gcongr
      _ = η / 3 := mul_one _
  have hfin2 : (4 * δ)⁻¹ * μ.real E ≤ η / 12 := by
    calc (4 * δ)⁻¹ * μ.real E ≤ (4 * δ)⁻¹ * (δ * η / 3) := by gcongr
      _ = η / 12 := by field_simp [hδ.ne']; ring
  dsimp only [ε] at hint_d_le
  linarith

/-- **Complex moment Euler product identity**: for every `z : ℂ`,
`E[L(1, \mathbb{X})^z] = ∏' P : MonicIrred Fq, EP Fq z P`. -/
theorem integral_L1Model_cpow_eq_tprod (z : ℂ) :
    ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq) =
      ∏' P : MonicIrred Fq, EP Fq z P := by
  have h1 := tendsto_integral_L1ModelPartial_cpow (Fq := Fq) z
  have h2 := tendsto_prod_monicIrredUpTo_EP (Fq := Fq) z
  have heq : (fun M => ∫ ω, (L1ModelPartial (Fq := Fq) M ω : ℂ) ^ z ∂(randSpaceMeasure Fq)) =
      fun M => ∏ P ∈ monicIrredUpTo Fq M, EP Fq z P :=
    funext fun M => integral_L1ModelPartial_cpow_eq_prod z M
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end ComplexMoments

end Papers.arxiv_1804_09847
