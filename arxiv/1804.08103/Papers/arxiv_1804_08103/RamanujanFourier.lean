module

public import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-!
# Ramanujan Sums, Dual Divisor Orthogonality, and Ramanujan–Fourier Expansions

This module develops the arithmetic and Fourier theory of Ramanujan sums and even functions
$(\bmod\, d)$ from `arXiv:1804.08103v1` (Sections 1 and 3): bridges between the primitive
root-of-unity sum $c_n(j) = \sum_{1 \le k \le n,\, \gcd(k, n) = 1} \varepsilon_n^{j k}$,
`Complex.ramanujanExpSum`, `Nat.ramanujanSum`, `ZMod.ramanujanSum`, and `ZMod.intRamanujanSum`,
dual divisor-sum orthogonality for $\sum_{r \mid d} c_\delta(d / r)\, c_r(n)$ and its coprime
specialization $\sum_{r \mid n} c_n(n / r)\, c_r(k) = n\,\mathbf{1}_{\gcd(k, n) = 1}$, even
functions `ArithmeticFunction.IsEvenMod`, `ArithmeticFunction.ramanujanTransform`,
`ArithmeticFunction.ramanujanCoeff`, Ramanujan–Fourier inversion and uniqueness, and the $d = 2$
normalization benchmark for the unnormalized transform.

## Main declarations

- `ArithmeticFunction.IsEvenMod`, `ArithmeticFunction.ramanujanArithFun`,
  `ArithmeticFunction.ramanujanTransform`, `ArithmeticFunction.ramanujanCoeff`.
- `Nat.ramanujanSum_eq_intRamanujanSum`, `Complex.sum_Icc_coprime_exp_pow_eq_intRamanujanSum`,
  `ZMod.sum_divisors_intRamanujanSum_div_eq_ite`, `ZMod.sum_divisors_intRamanujanSum_div_mul`,
  `ArithmeticFunction.IsEvenMod.eq_sum_ramanujanCoeff`,
  `ArithmeticFunction.isEvenMod_and_eq_ramanujanCoeff_of_expansion`.

## Source correspondence

- `arXiv:1804.08103v1`, Section 1 & Section 3 (eq. (3.1)):
  `Nat.ramanujanSum_eq_intRamanujanSum`, `Complex.ramanujanExpSum_eq_intRamanujanSum`,
  `Complex.ramanujanExpSum_eq_zmodRamanujanSum`,
  `Complex.sum_Icc_coprime_exp_pow_eq_intRamanujanSum`,
  `Complex.sum_Icc_coprime_exp_zpow_eq_intRamanujanSum`, `ZMod.intRamanujanSum_self`,
  `ZMod.intRamanujanSum_add_right`, `ZMod.intRamanujanSum_periodic`,
  `ZMod.intRamanujanSum_gcd_right`.
- `arXiv:1804.08103v1`, Section 3 (eqs. (3.11) and (3.16)):
  `ZMod.sum_divisors_intRamanujanSum_div_eq_ite_int`,
  `ZMod.sum_divisors_intRamanujanSum_div_eq_ite`, `ZMod.sum_divisors_intRamanujanSum_div_mul`,
  `ZMod.sum_divisors_complex_intRamanujanSum_div_mul`,
  `ZMod.sum_divisors_intRamanujanSum_div_mul_nat`,
  `ZMod.sum_divisors_complex_intRamanujanSum_div_mul_nat`.
- `arXiv:1804.08103v1`, Section 3 (even functions $(\bmod\, d)$ & Ramanujan–Fourier expansion):
  `ArithmeticFunction.IsEvenMod`, `ArithmeticFunction.IsEvenMod.ext_divisors`,
  `ArithmeticFunction.ramanujanTransform`, `ArithmeticFunction.ramanujanCoeff`,
  `ArithmeticFunction.IsEvenMod.eq_inv_mul_sum_ramanujanTransform`,
  `ArithmeticFunction.IsEvenMod.eq_sum_ramanujanCoeff`,
  `ArithmeticFunction.isEvenMod_and_eq_ramanujanCoeff_of_expansion`,
  `ArithmeticFunction.isEvenMod_iff_exists_ramanujan_expansion`.

## Formalization Notes

- **Section 3 (`arXiv:1804.08103v1`, lines 390–395)**: With $(\mathcal{R}_\alpha)(r) =
  \sum_{\delta \mid d} \alpha(d / \delta)\, c_\delta(d / r)$, the scalar expansion needs a $1 / d$
  factor ($\alpha(n) = \frac{1}{d} \sum_{r \mid d} (\mathcal{R}_\alpha)(r)\, c_r(n)$ for $n \ge 1$);
  at $d = 2$ and $\alpha = \zeta$, the unnormalized sum at $n = 1$ equals $2 \ne 1 = \alpha(1)$
  (`ArithmeticFunction.sum_divisors_ramanujanTransform_two_zeta_one_ne_apply`).
-/
public section
open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Real
namespace Papers.arxiv_1804_08103
namespace Nat
open _root_.Nat
/-- `Nat.ramanujanSum` agrees with `ZMod.intRamanujanSum` at every pair of natural numbers. -/
theorem ramanujanSum_eq_intRamanujanSum (n j : ℕ) :
    Nat.ramanujanSum n j = ZMod.intRamanujanSum n j := by
  simp [Nat.ramanujanSum_def, ZMod.intRamanujanSum_def, Int.gcd_natCast_natCast, Nat.gcd_comm]
end Nat
namespace ZMod
open _root_.ZMod
/-! ### Periodicity, totient evaluation, and gcd-invariance of `ZMod.intRamanujanSum` -/
/-- Whenever `n` divides `j` in `ℤ`, `ZMod.intRamanujanSum n j` equals Euler's totient `φ(n)`. -/
theorem intRamanujanSum_of_dvd {n : ℕ} {j : ℤ} (h : (n : ℤ) ∣ j) :
    intRamanujanSum n j = n.totient := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, ← zero_add (k * (n : ℤ)), intRamanujanSum_add_mul_right, intRamanujanSum_zero_right]
/-- At shift `j = n`, `ZMod.intRamanujanSum n n` evaluates to Euler's totient `φ(n)`. -/
@[simp, grind =] theorem intRamanujanSum_self (n : ℕ) : intRamanujanSum n n = n.totient :=
  intRamanujanSum_of_dvd (dvd_refl (n : ℤ))
/-- Adding the modulus `n` to the integer argument leaves `ZMod.intRamanujanSum n` unchanged. -/
@[simp, grind =] theorem intRamanujanSum_add_right (n : ℕ) (j : ℤ) :
    intRamanujanSum n (j + n) = intRamanujanSum n j := by
  simpa using intRamanujanSum_add_mul_right n j 1
/-- As a function of its integer shift, `ZMod.intRamanujanSum n` is periodic with period `n`. -/
theorem intRamanujanSum_periodic (n : ℕ) : Function.Periodic (intRamanujanSum n) n :=
  intRamanujanSum_add_right n
/-- Whenever `r ∣ d`, replacing `j : ℤ` by `Int.gcd j d` preserves `ZMod.intRamanujanSum r`. -/
theorem intRamanujanSum_gcd_of_dvd {r d : ℕ} (hrd : r ∣ d) (j : ℤ) :
    intRamanujanSum r (Int.gcd j d) = intRamanujanSum r j := by
  simp only [intRamanujanSum_def]; congr 2
  simp only [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_assoc, Nat.gcd_eq_right hrd]
/-- `ZMod.intRamanujanSum n j` depends only on `Int.gcd j n`. -/
@[simp, grind =] theorem intRamanujanSum_gcd_right (n : ℕ) (j : ℤ) :
    intRamanujanSum n (Int.gcd j n) = intRamanujanSum n j :=
  intRamanujanSum_gcd_of_dvd (dvd_refl n) j
/-- Whenever `r ∣ d`, replacing `j : ℕ` by `j.gcd d` preserves `ZMod.intRamanujanSum r`. -/
theorem intRamanujanSum_natGcd_of_dvd {r d : ℕ} (hrd : r ∣ d) (j : ℕ) :
    intRamanujanSum r (j.gcd d) = intRamanujanSum r j := by
  simpa [Int.gcd_natCast_natCast] using intRamanujanSum_gcd_of_dvd hrd (j : ℤ)
@[simp, grind =] theorem intRamanujanSum_natGcd_right (n j : ℕ) :
    intRamanujanSum n (j.gcd n) = intRamanujanSum n j :=
  intRamanujanSum_natGcd_of_dvd (dvd_refl n) j
end ZMod
namespace Complex
open _root_.Complex
/-! ### Exponential Ramanujan-sum bridges -/
/-- `Complex.ramanujanExpSum n j` equals `(ZMod.intRamanujanSum n j : ℂ)` for all `n, j : ℕ`. -/
theorem ramanujanExpSum_eq_intRamanujanSum (n j : ℕ) :
    ramanujanExpSum n j = (ZMod.intRamanujanSum n j : ℂ) := by
  rw [ramanujanExpSum_eq_ramanujanSum, Nat.ramanujanSum_eq_intRamanujanSum]
/-- For `[NeZero n]`, `Complex.ramanujanExpSum n j = ZMod.ramanujanSum n (j : ZMod n)`. -/
theorem ramanujanExpSum_eq_zmodRamanujanSum (n : ℕ) [NeZero n] (j : ℕ) :
    ramanujanExpSum n j = ZMod.ramanujanSum n (j : ZMod n) := by
  rw [ramanujanExpSum_eq_intRamanujanSum, ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
/-- Rewriting $\sum_{1 \le k \le n,\, \gcd(k, n) = 1} (e^{2\pi i / n})^{j k}$ as
`Complex.ramanujanExpSum n j`. -/
theorem sum_Icc_coprime_exp_pow_eq_ramanujanExpSum (n j : ℕ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j * k) = ramanujanExpSum n j := by
  rw [ramanujanExpSum_def]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm j k]
/-- For `n, j : ℕ`, $\sum_{1 \le k \le n,\, \gcd(k, n) = 1} (e^{2\pi i / n})^{j k} =
(ZMod.intRamanujanSum n j : ℂ)`. -/
theorem sum_Icc_coprime_exp_pow_eq_intRamanujanSum (n j : ℕ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j * k) = (ZMod.intRamanujanSum n j : ℂ) := by
  rw [sum_Icc_coprime_exp_pow_eq_ramanujanExpSum, ramanujanExpSum_eq_intRamanujanSum]
/-- For `[NeZero n]`, the coprime exponential sum equals `ZMod.ramanujanSum n (j : ZMod n)`. -/
theorem sum_Icc_coprime_exp_pow_eq_zmodRamanujanSum (n : ℕ) [NeZero n] (j : ℕ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j * k) = ZMod.ramanujanSum n (j : ZMod n) := by
  rw [sum_Icc_coprime_exp_pow_eq_ramanujanExpSum, ramanujanExpSum_eq_zmodRamanujanSum]
/-- For `0 < n` and `j : ℤ`, $\sum_{1 \le k \le n,\, \gcd(k, n) = 1} (e^{2\pi i / n})^{j k} =
(ZMod.intRamanujanSum n j : ℂ)`. -/
theorem sum_Icc_coprime_exp_zpow_eq_intRamanujanSum {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j * (k : ℤ)) =
        (ZMod.intRamanujanSum n j : ℂ) := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hw_pow : w ^ (n : ℤ) = 1 := by rw [zpow_natCast]; exact exp_two_pi_I_div_pow_self hn
  set m : ℕ := (j % (n : ℤ)).toNat
  have hm : (m : ℤ) = j % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg j (Int.natCast_pos.mpr hn).ne')
  have hterm : ∀ k : ℕ, w ^ (j * (k : ℤ)) = w ^ (m * k) := fun k ↦ by
    conv_lhs => rw [(Int.emod_add_mul_ediv j (n : ℤ)).symm]
    rw [add_mul, zpow_add₀ (Complex.exp_ne_zero _), mul_assoc (n : ℤ), zpow_mul w (n : ℤ), hw_pow,
      one_zpow, mul_one, ← hm, ← Nat.cast_mul, zpow_natCast]
  refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans ?_
  rw [sum_Icc_coprime_exp_pow_eq_intRamanujanSum, hm, ZMod.intRamanujanSum_emod]
end Complex

namespace ZMod
open _root_.ZMod
/-! ### Dual Ramanujan–Fourier orthogonality and coprime divisor-sum identity -/
private def moebiusDivKernel (δ : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ if m = 0 then 0 else if m ∣ δ then (m : ℤ) * μ (δ / m) else 0, rfl⟩
private def dvdIdKernel (n : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ if m = 0 then 0 else if (m : ℤ) ∣ n then (m : ℤ) else 0, rfl⟩
private def rightIntRamanujanFun (δ : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ if m = 0 then 0 else intRamanujanSum δ m, rfl⟩
private def leftIntRamanujanFun (n : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun r ↦ intRamanujanSum r n, intRamanujanSum_zero_left n⟩

private lemma rightIntRamanujanFun_eq_mul_zeta {δ : ℕ} (hδ : 0 < δ) :
    rightIntRamanujanFun δ = moebiusDivKernel δ * (ζ : ArithmeticFunction ℤ) := by
  ext m; rcases eq_or_ne m 0 with rfl | hm0; · simp [rightIntRamanujanFun]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f := fun x y ↦ moebiusDivKernel δ x * (ζ : ArithmeticFunction ℤ) y)]
  simp only [rightIntRamanujanFun, moebiusDivKernel, ArithmeticFunction.coe_mk,
    ite_eq_right hm0, intRamanujanSum_def, Int.gcd_natCast_natCast]
  have hcongr : ∑ x ∈ m.divisors,
      (if x = 0 then 0 else if x ∣ δ then (x : ℤ) * μ (δ / x) else 0) *
        (ζ : ArithmeticFunction ℤ) (m / x) =
      ∑ x ∈ m.divisors, if x ∣ δ then (x : ℤ) * μ (δ / x) else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by
      have hx0 : x ≠ 0 := (Nat.pos_of_mem_divisors hx).ne'
      have hmx0 : m / x ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
        (Nat.dvd_of_mem_divisors hx)) (Nat.pos_of_mem_divisors hx)).ne'
      simp [hx0, hmx0]
  rw [hcongr, ← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext x
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hm0,
    Nat.gcd_ne_zero_right hδ.ne', ne_eq, not_false_eq_true, and_true]

private lemma leftIntRamanujanFun_eq_mul_moebius (n : ℤ) :
    leftIntRamanujanFun n = dvdIdKernel n * μ := by
  ext r; rcases eq_or_ne r 0 with rfl | hr0; · simp [leftIntRamanujanFun]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ dvdIdKernel n x * μ y)]
  simp only [leftIntRamanujanFun, dvdIdKernel, ArithmeticFunction.coe_mk, intRamanujanSum_def]
  have hgcd_ne : n.natAbs.gcd r ≠ 0 := Nat.gcd_ne_zero_right hr0
  have hfilter : r.divisors.filter (fun x : ℕ ↦ (x : ℤ) ∣ n) = (Int.gcd n r).divisors := by
    ext x; simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_def, Int.natAbs_natCast,
      Nat.dvd_gcd_iff, Int.ofNat_dvd_left, hr0, hgcd_ne, ne_eq, not_false_eq_true, and_true]; tauto
  rw [← hfilter, Finset.sum_filter]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx0 : x ≠ 0 := (Nat.pos_of_mem_divisors hx).ne'
  by_cases hxn : (x : ℤ) ∣ n <;> simp [hx0, hxn]

/-- **Dual Ramanujan–Fourier orthogonality** (`ℤ`-argument form): for `0 < d`, `δ ∈ d.divisors`,
and `n : ℤ`, summing `c_δ(d / r) * c_r(n)` over `r ∈ d.divisors` yields `d` when
`Int.gcd n d = d / δ` and `0` otherwise. -/
theorem sum_divisors_intRamanujanSum_div_eq_ite_int {d δ : ℕ} (hd : 0 < d)
    (hδ : δ ∈ d.divisors) (n : ℤ) :
    ∑ r ∈ d.divisors, intRamanujanSum δ (d / r) * intRamanujanSum r n =
      if Int.gcd n d = d / δ then (d : ℤ) else 0 := by
  have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
  have hδ_dvd : δ ∣ d := Nat.dvd_of_mem_divisors hδ
  have hconv : ∑ r ∈ d.divisors, intRamanujanSum δ (d / r) * intRamanujanSum r n =
      (rightIntRamanujanFun δ * leftIntRamanujanFun n) d := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
      (f := fun x r ↦ rightIntRamanujanFun δ x * leftIntRamanujanFun n r)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hdr0 : d / r ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hr))
      (Nat.pos_of_mem_divisors hr)).ne'
    rw [← Int.natCast_ediv]; simp [rightIntRamanujanFun, leftIntRamanujanFun, hdr0]
  have hcancel : rightIntRamanujanFun δ * leftIntRamanujanFun n =
      moebiusDivKernel δ * dvdIdKernel n := by
    calc rightIntRamanujanFun δ * leftIntRamanujanFun n
        = (moebiusDivKernel δ * (ζ : ArithmeticFunction ℤ)) * (dvdIdKernel n * μ) := by
          rw [rightIntRamanujanFun_eq_mul_zeta hδ_pos, leftIntRamanujanFun_eq_mul_moebius]
      _ = (moebiusDivKernel δ * dvdIdKernel n) * ((ζ : ArithmeticFunction ℤ) * μ) := by ring
      _ = moebiusDivKernel δ * dvdIdKernel n := by
          rw [ArithmeticFunction.coe_zeta_mul_moebius, mul_one]
  rw [hconv, hcancel, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ moebiusDivKernel δ x * dvdIdKernel n y)]
  have hsub : δ.divisors ⊆ d.divisors := Nat.divisors_subset_of_dvd hd.ne' hδ_dvd
  have hred_δ : ∑ x ∈ d.divisors, moebiusDivKernel δ x * dvdIdKernel n (d / x) =
      ∑ x ∈ δ.divisors, moebiusDivKernel δ x * dvdIdKernel n (d / x) :=
    (Finset.sum_subset hsub fun x _ hnot ↦ by
      have hx_ndvd : ¬ x ∣ δ := fun h ↦ hnot (Nat.mem_divisors.mpr ⟨h, hδ_pos.ne'⟩)
      simp [moebiusDivKernel, hx_ndvd]).symm
  set q := d / δ
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd hδ_dvd) hδ_pos
  have hqd : q * δ = d := Nat.div_mul_cancel hδ_dvd
  have hδq : δ * q = d := by rw [mul_comm, hqd]
  have hswap : ∑ x ∈ δ.divisors, moebiusDivKernel δ x * dvdIdKernel n (d / x) =
      ∑ k ∈ δ.divisors, if ((k * q : ℕ) : ℤ) ∣ n then (d : ℤ) * μ k else 0 := by
    rw [(Nat.sum_divisorsAntidiagonal
        (f := fun x _ ↦ moebiusDivKernel δ x * dvdIdKernel n (d / x))).symm,
      Nat.sum_divisorsAntidiagonal'
        (f := fun x k ↦ moebiusDivKernel δ x * dvdIdKernel n (d / x)) (n := δ)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
    have hk_dvd : k ∣ δ := Nat.dvd_of_mem_divisors hk
    have hδk_pos : 0 < δ / k := Nat.div_pos (Nat.le_of_dvd hδ_pos hk_dvd) hk_pos
    have hmul : (k * q) * (δ / k) = d := by
      calc (k * q) * (δ / k) = q * (k * (δ / k)) := by ring
        _ = d := by rw [Nat.mul_div_cancel' hk_dvd, hqd]
    have hd_div : d / (δ / k) = k * q := by rw [← hmul, Nat.mul_div_cancel _ hδk_pos]
    have hprod : ((δ / k : ℕ) : ℤ) * ((k * q : ℕ) : ℤ) = (d : ℤ) := by
      exact_mod_cast (mul_comm (δ / k) (k * q)).trans hmul
    simp only [moebiusDivKernel, dvdIdKernel, ArithmeticFunction.coe_mk,
      ite_eq_right hδk_pos.ne', ite_eq_left (Nat.div_dvd_of_dvd hk_dvd),
      Nat.div_div_self hk_dvd hδ_pos.ne', hd_div, ite_eq_right (Nat.mul_pos hk_pos hq_pos).ne']
    by_cases hkn : ((k * q : ℕ) : ℤ) ∣ n
    · rw [ite_eq_left hkn, ite_eq_left hkn, mul_right_comm, hprod]
    · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero]
  set g := n.natAbs.gcd d
  have hg_eq : Int.gcd n d = g := by rw [Int.gcd_def, Int.natAbs_natCast]
  rw [hred_δ, hswap, hg_eq]
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hdvd_iff : ∀ k ∈ δ.divisors, (((k * q : ℕ) : ℤ) ∣ n ↔ k * q ∣ g) := fun k hk ↦ by
    have hkq_d : k * q ∣ d := hδq ▸ Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hk) q
    rw [Nat.dvd_gcd_iff, ← Int.ofNat_dvd_left]; exact ⟨fun h ↦ ⟨h, hkq_d⟩, fun h ↦ h.1⟩
  by_cases hqg : q ∣ g
  · set m := g / q
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hg_pos hqg) hq_pos
    have hmq : m * q = g := Nat.div_mul_cancel hqg
    have hm_dvd_δ : m ∣ δ :=
      (Nat.mul_dvd_mul_iff_right hq_pos).mp (by rw [hmq, hδq]; exact hg_dvd_d)
    have hsub_m : m.divisors ⊆ δ.divisors := Nat.divisors_subset_of_dvd hδ_pos.ne' hm_dvd_δ
    have hsum_m : (∑ k ∈ δ.divisors, if ((k * q : ℕ) : ℤ) ∣ n then (d : ℤ) * μ k else 0) =
        (d : ℤ) * ∑ k ∈ m.divisors, μ k := by
      have hred_m : (∑ k ∈ δ.divisors, if ((k * q : ℕ) : ℤ) ∣ n then (d : ℤ) * μ k else 0) =
          ∑ k ∈ m.divisors, if ((k * q : ℕ) : ℤ) ∣ n then (d : ℤ) * μ k else 0 :=
        (Finset.sum_subset hsub_m fun k hk hnot ↦ by
          have hndvd_m : ¬ k ∣ m := fun hkm ↦ hnot (Nat.mem_divisors.mpr ⟨hkm, hm_pos.ne'⟩)
          have hndvd_g : ¬ k * q ∣ g := hmq ▸ mt (Nat.mul_dvd_mul_iff_right hq_pos).mp hndvd_m
          rw [ite_eq_right (mt (hdvd_iff k hk).mp hndvd_g)]).symm
      rw [hred_m, mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkq_g : k * q ∣ g := hmq ▸ Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hk) q
      rw [ite_eq_left ((hdvd_iff k (hsub_m hk)).mpr hkq_g)]
    have hmu_sum : ∑ k ∈ m.divisors, μ k = if m = 1 then 1 else 0 := by
      have h1 : ((μ : ArithmeticFunction ℤ) * ζ) m = (1 : ArithmeticFunction ℤ) m := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    have hm1_iff : m = 1 ↔ g = q := ⟨fun hm1 ↦ by rw [← hmq, hm1, one_mul],
      fun hgq ↦ (Nat.mul_eq_right hg_pos.ne').mp (hgq ▸ hmq)⟩
    rw [hsum_m, hmu_sum]
    by_cases hgq : g = q
    · rw [ite_eq_left (hm1_iff.mpr hgq), ite_eq_left hgq, mul_one]
    · rw [ite_eq_right (mt hm1_iff.mp hgq), ite_eq_right hgq, mul_zero]
  · rw [ite_eq_right (fun h : g = q ↦ hqg (h ▸ dvd_refl q))]
    exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right (mt (hdvd_iff k hk).mp fun h ↦ hqg ((dvd_mul_left q k).trans h))
/-- **Dual Ramanujan–Fourier orthogonality** (`ℕ`-argument form). -/
theorem sum_divisors_intRamanujanSum_div_eq_ite {d δ : ℕ} (hd : 0 < d) (hδ : δ ∈ d.divisors)
    (n : ℕ) : ∑ r ∈ d.divisors, intRamanujanSum δ (d / r) * intRamanujanSum r n =
      if n.gcd d = d / δ then (d : ℤ) else 0 := by
  simpa [Int.gcd_natCast_natCast] using sum_divisors_intRamanujanSum_div_eq_ite_int hd hδ (n : ℤ)
/-- Complex-cast dual Ramanujan–Fourier orthogonality for `n : ℕ`. -/
theorem sum_divisors_complex_intRamanujanSum_div_eq_ite {d δ : ℕ} (hd : 0 < d)
    (hδ : δ ∈ d.divisors) (n : ℕ) :
    ∑ r ∈ d.divisors, (intRamanujanSum δ (d / r) : ℂ) * (intRamanujanSum r n : ℂ) =
      if n.gcd d = d / δ then (d : ℂ) else 0 := by
  simpa only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ)), Int.cast_natCast,
    Int.cast_zero] using
    congrArg (Int.cast (R := ℂ)) (sum_divisors_intRamanujanSum_div_eq_ite hd hδ n)
/-- **Coprime divisor-sum orthogonality** (`ℤ`-argument form): for `0 < n` and `k : ℤ`,
`∑ r ∈ n.divisors, c_n(n / r) * c_r(k)` equals `n` when `Int.gcd k n = 1` and `0` otherwise. -/
theorem sum_divisors_intRamanujanSum_div_mul {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ r ∈ n.divisors, intRamanujanSum n (n / r) * intRamanujanSum r k =
      if Int.gcd k n = 1 then (n : ℤ) else 0 := by
  simpa [Nat.div_self hn] using
    sum_divisors_intRamanujanSum_div_eq_ite_int hn (Nat.mem_divisors_self n hn.ne') k
/-- Complex-cast form of coprime divisor-sum orthogonality for `k : ℤ`. -/
theorem sum_divisors_complex_intRamanujanSum_div_mul {n : ℕ} (hn : 0 < n) (k : ℤ) :
    ∑ r ∈ n.divisors, (intRamanujanSum n (n / r) : ℂ) * (intRamanujanSum r k : ℂ) =
      if Int.gcd k n = 1 then (n : ℂ) else 0 := by
  simpa only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ)), Int.cast_natCast,
    Int.cast_zero] using congrArg (Int.cast (R := ℂ)) (sum_divisors_intRamanujanSum_div_mul hn k)
/-- Natural-number form of coprime divisor-sum orthogonality (`k.Coprime n`). -/
theorem sum_divisors_intRamanujanSum_div_mul_nat {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ r ∈ n.divisors, intRamanujanSum n (n / r) * intRamanujanSum r k =
      if k.Coprime n then (n : ℤ) else 0 := by
  simpa [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using
    sum_divisors_intRamanujanSum_div_mul hn (k : ℤ)
/-- Complex-cast natural-number form of coprime divisor-sum orthogonality. -/
theorem sum_divisors_complex_intRamanujanSum_div_mul_nat {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∑ r ∈ n.divisors, (intRamanujanSum n (n / r) : ℂ) * (intRamanujanSum r k : ℂ) =
      if k.Coprime n then (n : ℂ) else 0 := by
  simpa only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℂ)), Int.cast_natCast,
    Int.cast_zero] using
    congrArg (Int.cast (R := ℂ)) (sum_divisors_intRamanujanSum_div_mul_nat hn k)
end ZMod

namespace ArithmeticFunction
open _root_.ArithmeticFunction
/-! ### Even functions $(\bmod\, d)$ -/
section IsEvenMod
/-- An arithmetic function `α` is **even $(\bmod\, d)$** if `α n = α (n.gcd d)` for all `n ≥ 1`. -/
def IsEvenMod {R : Type*} [Zero R] (d : ℕ) (α : ArithmeticFunction R) : Prop :=
  ∀ ⦃n : ℕ⦄, 0 < n → α n = α (n.gcd d)
theorem isEvenMod_def {R : Type*} [Zero R] (d : ℕ) (α : ArithmeticFunction R) :
    IsEvenMod d α = ∀ ⦃n : ℕ⦄, 0 < n → α n = α (n.gcd d) := by rfl
@[simp, grind =] theorem isEvenMod_iff {R : Type*} [Zero R] {d : ℕ} {α : ArithmeticFunction R} :
    IsEvenMod d α ↔ ∀ ⦃n : ℕ⦄, 0 < n → α n = α (n.gcd d) := by rfl
/-- Applying `IsEvenMod` at `0 < n`. -/
theorem IsEvenMod.apply_eq_gcd {R : Type*} [Zero R] {d : ℕ} {α : ArithmeticFunction R}
    (hα : IsEvenMod d α) {n : ℕ} (hn : 0 < n) : α n = α (n.gcd d) := hα hn
/-- Every arithmetic function is trivially even $(\bmod\, 0)$. -/
theorem isEvenMod_zero_left {R : Type*} [Zero R] (α : ArithmeticFunction R) :
    IsEvenMod 0 α := fun n _ ↦ by rw [Nat.gcd_zero_right]
/-- The zero arithmetic function is even $(\bmod\, d)$ for every `d`. -/
theorem isEvenMod_zero {R : Type*} [Zero R] (d : ℕ) :
    IsEvenMod d (0 : ArithmeticFunction R) := fun _ _ ↦ by simp
/-- `α` is even $(\bmod\, 1)$ iff `α` is constant on positive integers. -/
theorem isEvenMod_one_left_iff {R : Type*} [Zero R] {α : ArithmeticFunction R} :
    IsEvenMod 1 α ↔ ∀ ⦃n : ℕ⦄, 0 < n → α n = α 1 := by simp [isEvenMod_iff]
/-- If `d₁ ∣ d₂` and `α` is even $(\bmod\, d_1)$, then `α` is even $(\bmod\, d_2)$. -/
theorem IsEvenMod.mono_dvd {R : Type*} [Zero R] {d₁ d₂ : ℕ} (hd : d₁ ∣ d₂)
    {α : ArithmeticFunction R} (hα : IsEvenMod d₁ α) : IsEvenMod d₂ α := by
  rcases eq_or_ne d₂ 0 with rfl | _; · exact isEvenMod_zero_left α
  intro n hn; rw [hα hn, hα (Nat.gcd_pos_of_pos_left d₂ hn), Nat.gcd_assoc, Nat.gcd_eq_right hd]
/-- Two even functions $(\bmod\, d)$ with `0 < d` agreeing on `d.divisors` are equal. -/
theorem IsEvenMod.ext_divisors {R : Type*} [Zero R] {d : ℕ} (hd : 0 < d)
    {α β : ArithmeticFunction R} (hα : IsEvenMod d α) (hβ : IsEvenMod d β)
    (h : ∀ r ∈ d.divisors, α r = β r) : α = β := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [hα (Nat.pos_of_ne_zero hn), hβ (Nat.pos_of_ne_zero hn)]
  exact h (n.gcd d) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n d, hd.ne'⟩)
/-- Pointwise sum of even functions $(\bmod\, d)$ is even $(\bmod\, d)$. -/
theorem IsEvenMod.add {R : Type*} [AddMonoid R] {d : ℕ} {α β : ArithmeticFunction R}
    (hα : IsEvenMod d α) (hβ : IsEvenMod d β) : IsEvenMod d (α + β) := fun n hn ↦ by
  rw [add_apply, add_apply, hα hn, hβ hn]
/-- Negation preserves `IsEvenMod d`. -/
theorem IsEvenMod.neg {R : Type*} [NegZeroClass R] {d : ℕ} {α : ArithmeticFunction R}
    (hα : IsEvenMod d α) : IsEvenMod d (-α) := fun n hn ↦ by rw [neg_apply, neg_apply, hα hn]
/-- Subtraction preserves `IsEvenMod d`. -/
theorem IsEvenMod.sub {R : Type*} [SubNegZeroMonoid R] {d : ℕ} {α β : ArithmeticFunction R}
    (hα : IsEvenMod d α) (hβ : IsEvenMod d β) : IsEvenMod d (α - β) := fun n hn ↦ by
  rw [sub_apply, sub_apply, hα hn, hβ hn]
/-- Scalar multiplication preserves `IsEvenMod d`. -/
theorem IsEvenMod.smul {M R : Type*} [Zero R] [SMulZeroClass M R] {d : ℕ} (c : M)
    {α : ArithmeticFunction R} (hα : IsEvenMod d α) : IsEvenMod d (c • α) := fun n hn ↦ by
  rw [smul_apply, smul_apply, hα hn]
/-- The constant-`1` arithmetic function `ζ` is even $(\bmod\, d)$ for every `d : ℕ`. -/
theorem isEvenMod_zeta (d : ℕ) : IsEvenMod d (ζ : ArithmeticFunction ℕ) := by
  rcases eq_or_ne d 0 with rfl | _; · exact isEvenMod_zero_left _
  intro n hn; rw [zeta_apply_ne hn.ne', zeta_apply_ne (Nat.gcd_pos_of_pos_left d hn).ne']
/-- The coerced function `(ζ : ArithmeticFunction R)` is even $(\bmod\, d)$ for every `d : ℕ`. -/
theorem isEvenMod_natCoe_zeta {R : Type*} [AddMonoidWithOne R] (d : ℕ) :
    IsEvenMod d (ζ : ArithmeticFunction R) := fun n hn ↦ by
  rw [natCoe_apply, natCoe_apply, isEvenMod_zeta d hn]
/-- Ramanujan's sum $n \mapsto c_r(n)$ packaged as an `ArithmeticFunction ℤ` (`0 ↦ 0`). -/
def ramanujanArithFun (r : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n = 0 then 0 else ZMod.intRamanujanSum r n, rfl⟩
theorem ramanujanArithFun_def (r : ℕ) :
    ramanujanArithFun r = ⟨fun n ↦ if n = 0 then 0 else ZMod.intRamanujanSum r n, rfl⟩ := by rfl
@[simp, grind =] theorem ramanujanArithFun_apply_of_ne_zero {r n : ℕ} (hn : n ≠ 0) :
    ramanujanArithFun r n = ZMod.intRamanujanSum r n := by
  rw [ramanujanArithFun_def]; exact ite_eq_right hn
/-- Evaluation of `ArithmeticFunction.ramanujanArithFun` at `0 < n`. -/
theorem ramanujanArithFun_apply_pos {r n : ℕ} (hn : 0 < n) :
    ramanujanArithFun r n = ZMod.intRamanujanSum r n := ramanujanArithFun_apply_of_ne_zero hn.ne'
/-- `ramanujanArithFun r` is even $(\bmod\, r)$ for every `r : ℕ`. -/
theorem isEvenMod_ramanujanArithFun_self (r : ℕ) : IsEvenMod r (ramanujanArithFun r) := by
  rcases eq_or_ne r 0 with rfl | _; · exact isEvenMod_zero_left _
  intro n hn
  rw [ramanujanArithFun_apply_pos hn, ramanujanArithFun_apply_pos (Nat.gcd_pos_of_pos_left r hn),
    ZMod.intRamanujanSum_natGcd_right]
/-- Whenever `r ∣ d`, `ramanujanArithFun r` is even $(\bmod\, d)$. -/
theorem isEvenMod_ramanujanArithFun_of_dvd {r d : ℕ} (hrd : r ∣ d) :
    IsEvenMod d (ramanujanArithFun r) := IsEvenMod.mono_dvd hrd (isEvenMod_ramanujanArithFun_self r)
/-- Whenever `r ∣ d`, `(ramanujanArithFun r : ArithmeticFunction R)` is even $(\bmod\, d)$. -/
theorem isEvenMod_intCoe_ramanujanArithFun_of_dvd {R : Type*} [AddGroupWithOne R] {r d : ℕ}
    (hrd : r ∣ d) : IsEvenMod d (ramanujanArithFun r : ArithmeticFunction R) := fun n hn ↦ by
  rw [intCoe_apply, intCoe_apply, isEvenMod_ramanujanArithFun_of_dvd hrd hn]
end IsEvenMod

/-! ### Ramanujan transform, Ramanujan–Fourier expansion, uniqueness, and $d = 2$ sharpness -/
section RamanujanFourier
/-- Unnormalized Ramanujan transform $(\mathcal{R}_\alpha)(r) =
\sum_{\delta \mid d} \alpha(d / \delta)\, c_\delta(d / r)$ at level `d`. -/
noncomputable def ramanujanTransform (d : ℕ) (α : ArithmeticFunction ℂ) (r : ℕ) : ℂ :=
  ∑ δ ∈ d.divisors, α (d / δ) * (ZMod.intRamanujanSum δ (d / r) : ℂ)
theorem ramanujanTransform_def (d : ℕ) (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanTransform d α r =
      ∑ δ ∈ d.divisors, α (d / δ) * (ZMod.intRamanujanSum δ (d / r) : ℂ) := by rfl
/-- Normalized Ramanujan–Fourier coefficient $\frac{1}{d} (\mathcal{R}_\alpha)(r)$. -/
noncomputable def ramanujanCoeff (d : ℕ) (α : ArithmeticFunction ℂ) (r : ℕ) : ℂ :=
  (d : ℂ)⁻¹ * ramanujanTransform d α r
theorem ramanujanCoeff_def (d : ℕ) (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanCoeff d α r = (d : ℂ)⁻¹ * ramanujanTransform d α r := by rfl
@[simp, grind =] theorem ramanujanTransform_zero_left (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanTransform 0 α r = 0 := by simp [ramanujanTransform_def]
@[simp, grind =] theorem ramanujanCoeff_zero_left (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanCoeff 0 α r = 0 := by simp [ramanujanCoeff_def]
@[simp, grind =] theorem ramanujanTransform_one_left (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanTransform 1 α r = α 1 := by simp [ramanujanTransform_def]
@[simp, grind =] theorem ramanujanCoeff_one_left (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanCoeff 1 α r = α 1 := by simp [ramanujanCoeff_def]
@[simp, grind =] theorem ramanujanTransform_zero (d r : ℕ) : ramanujanTransform d 0 r = 0 := by
  simp [ramanujanTransform_def]
@[simp, grind =] theorem ramanujanCoeff_zero (d r : ℕ) : ramanujanCoeff d 0 r = 0 := by
  simp [ramanujanCoeff_def]
/-- Linearity of `ramanujanTransform` in `α` under addition. -/
theorem ramanujanTransform_add (d : ℕ) (α β : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanTransform d (α + β) r = ramanujanTransform d α r + ramanujanTransform d β r := by
  simp only [ramanujanTransform_def, add_apply, add_mul, Finset.sum_add_distrib]
/-- Linearity of `ramanujanCoeff` in `α` under addition. -/
theorem ramanujanCoeff_add (d : ℕ) (α β : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanCoeff d (α + β) r = ramanujanCoeff d α r + ramanujanCoeff d β r := by
  rw [ramanujanCoeff_def, ramanujanTransform_add, mul_add, ← ramanujanCoeff_def,
    ← ramanujanCoeff_def]
/-- Linearity of `ramanujanTransform` in `α` under scalar multiplication. -/
theorem ramanujanTransform_smul (d : ℕ) (c : ℂ) (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanTransform d (c • α) r = c * ramanujanTransform d α r := by
  simp only [ramanujanTransform_def, smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
/-- Linearity of `ramanujanCoeff` in `α` under scalar multiplication. -/
theorem ramanujanCoeff_smul (d : ℕ) (c : ℂ) (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanCoeff d (c • α) r = c * ramanujanCoeff d α r := by
  rw [ramanujanCoeff_def, ramanujanTransform_smul, ramanujanCoeff_def]; ring
/-- Reindexing `ramanujanTransform d α r` via complementary divisors `δ ↦ d / δ`. -/
theorem ramanujanTransform_eq_sum_divisors_div (d : ℕ) (α : ArithmeticFunction ℂ) (r : ℕ) :
    ramanujanTransform d α r =
      ∑ δ ∈ d.divisors, α δ * (ZMod.intRamanujanSum (d / δ) (d / r) : ℂ) := by
  rw [ramanujanTransform_def]
  exact (Nat.sum_divisorsAntidiagonal
    (f := fun x y ↦ α y * (ZMod.intRamanujanSum x (d / r) : ℂ)) (n := d)).symm.trans
    (Nat.sum_divisorsAntidiagonal'
      (f := fun x y ↦ α y * (ZMod.intRamanujanSum x (d / r) : ℂ)) (n := d))
/-- For `0 < d`, summing `ramanujanTransform d α r * c_r(n)` over `d.divisors` gives
`d * α(gcd(n, d))`. -/
theorem sum_divisors_ramanujanTransform_mul_eq {d : ℕ} (hd : 0 < d) (α : ArithmeticFunction ℂ)
    (n : ℕ) : ∑ r ∈ d.divisors, ramanujanTransform d α r * (ZMod.intRamanujanSum r n : ℂ) =
      (d : ℂ) * α (n.gcd d) := by
  have h1 : ∑ r ∈ d.divisors, ramanujanTransform d α r * (ZMod.intRamanujanSum r n : ℂ) =
      ∑ δ ∈ d.divisors, α (d / δ) * (if n.gcd d = d / δ then (d : ℂ) else 0) := by
    simp_rw [ramanujanTransform_def, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    rw [← Finset.mul_sum, ZMod.sum_divisors_complex_intRamanujanSum_div_eq_ite hd hδ n]
  have hgd : n.gcd d ∣ d := Nat.gcd_dvd_right n d
  rw [h1, Finset.sum_eq_single (d / n.gcd d)]
  · rw [Nat.div_div_self hgd hd.ne', ite_eq_left rfl, mul_comm]
  · intro δ hδ hne
    have hneq : n.gcd d ≠ d / δ := fun heq ↦ hne <| by
      rw [heq, Nat.div_div_self (Nat.dvd_of_mem_divisors hδ) hd.ne']
    rw [ite_eq_right hneq, mul_zero]
  · exact fun h ↦ absurd (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hgd, hd.ne'⟩) h
/-- For `0 < d`, `IsEvenMod d α`, and `0 < n`, the unnormalized sum equals `(d : ℂ) * α n`. -/
theorem IsEvenMod.sum_divisors_ramanujanTransform_mul {d : ℕ} (hd : 0 < d)
    {α : ArithmeticFunction ℂ} (hα : IsEvenMod d α) {n : ℕ} (hn : 0 < n) :
    ∑ r ∈ d.divisors, ramanujanTransform d α r * (ZMod.intRamanujanSum r n : ℂ) =
      (d : ℂ) * α n := by rw [sum_divisors_ramanujanTransform_mul_eq hd α n, ← hα hn]
/-- **Ramanujan–Fourier expansion** (`ramanujanTransform` form): for `0 < d`, `IsEvenMod d α`, and
`0 < n`, `α n = d⁻¹ * ∑_{r ∣ d} ramanujanTransform d α r * c_r(n)`. -/
theorem IsEvenMod.eq_inv_mul_sum_ramanujanTransform {d : ℕ} (hd : 0 < d)
    {α : ArithmeticFunction ℂ} (hα : IsEvenMod d α) {n : ℕ} (hn : 0 < n) :
    α n = (d : ℂ)⁻¹ *
      ∑ r ∈ d.divisors, ramanujanTransform d α r * (ZMod.intRamanujanSum r n : ℂ) := by
  rw [IsEvenMod.sum_divisors_ramanujanTransform_mul hd hα hn,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne')]
/-- **Ramanujan–Fourier expansion** (`ramanujanCoeff` form): for `0 < d`, `IsEvenMod d α`, and
`0 < n`, `α n = ∑_{r ∣ d} ramanujanCoeff d α r * c_r(n)`. -/
theorem IsEvenMod.eq_sum_ramanujanCoeff {d : ℕ} (hd : 0 < d) {α : ArithmeticFunction ℂ}
    (hα : IsEvenMod d α) {n : ℕ} (hn : 0 < n) :
    α n = ∑ r ∈ d.divisors, ramanujanCoeff d α r * (ZMod.intRamanujanSum r n : ℂ) := by
  rw [IsEvenMod.eq_inv_mul_sum_ramanujanTransform hd hα hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← ramanujanCoeff_def]
/-- Any function admitting a Ramanujan–Fourier expansion over `d.divisors` on `n > 0` is even
$(\bmod\, d)$. -/
theorem isEvenMod_of_eq_sum_intRamanujanSum {d : ℕ} {α : ArithmeticFunction ℂ} {γ : ℕ → ℂ}
    (hγ : ∀ n : ℕ, 0 < n → α n = ∑ r ∈ d.divisors, γ r * (ZMod.intRamanujanSum r n : ℂ)) :
    IsEvenMod d α := fun n hn ↦ by
  rw [hγ n hn, hγ (n.gcd d) (Nat.gcd_pos_of_pos_left d hn)]
  exact Finset.sum_congr rfl fun r hr ↦ by
    rw [ZMod.intRamanujanSum_natGcd_of_dvd (Nat.dvd_of_mem_divisors hr) n]
/-- If `α n = ∑_{r ∣ d} γ(r) * c_r(n)` for `n > 0` (`0 < d`), then
`ramanujanTransform d α r = d * γ(r)` on `d.divisors`. -/
theorem ramanujanTransform_eq_mul_of_eq_sum_intRamanujanSum {d : ℕ} (hd : 0 < d)
    {α : ArithmeticFunction ℂ} {γ : ℕ → ℂ}
    (hγ : ∀ n : ℕ, 0 < n → α n = ∑ r ∈ d.divisors, γ r * (ZMod.intRamanujanSum r n : ℂ))
    {r : ℕ} (hr : r ∈ d.divisors) : ramanujanTransform d α r = (d : ℂ) * γ r := by
  have h1 : ramanujanTransform d α r =
      ∑ s ∈ d.divisors, γ s * (if (d / r).gcd d = d / s then (d : ℂ) else 0) := by
    have hexp : ramanujanTransform d α r = ∑ δ ∈ d.divisors,
        (∑ s ∈ d.divisors, γ s * (ZMod.intRamanujanSum s (d / δ) : ℂ)) *
          (ZMod.intRamanujanSum δ (d / r : ℕ) : ℂ) := by
      rw [ramanujanTransform_def]; refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      rw [hγ (d / δ) (Nat.div_pos (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hδ))
        (Nat.pos_of_mem_divisors hδ)), ← Int.natCast_ediv d r]
      simp_rw [Int.natCast_ediv d δ]
    rw [hexp]; simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.mul_sum, ZMod.sum_divisors_complex_intRamanujanSum_div_eq_ite hd hs (d / r)]
  have hr_dvd : r ∣ d := Nat.dvd_of_mem_divisors hr
  have hgcd_dr : (d / r).gcd d = d / r := Nat.gcd_eq_left (Nat.div_dvd_of_dvd hr_dvd)
  rw [h1, Finset.sum_eq_single r]
  · rw [hgcd_dr, ite_eq_left rfl, mul_comm]
  · intro s hs hne
    have hneq : (d / r).gcd d ≠ d / s := by
      rw [hgcd_dr]; intro heq; apply hne
      calc s = d / (d / s) := (Nat.div_div_self (Nat.dvd_of_mem_divisors hs) hd.ne').symm
        _ = r := by rw [← heq, Nat.div_div_self hr_dvd hd.ne']
    rw [ite_eq_right hneq, mul_zero]
  · exact fun h ↦ absurd hr h
/-- **Uniqueness of Ramanujan–Fourier coefficients**: if `0 < d` and
`α n = ∑_{r ∣ d} γ(r) * c_r(n)` for `n > 0`, then `γ r = ramanujanCoeff d α r` on `d.divisors`. -/
theorem eq_ramanujanCoeff_of_eq_sum_intRamanujanSum {d : ℕ} (hd : 0 < d)
    {α : ArithmeticFunction ℂ} {γ : ℕ → ℂ}
    (hγ : ∀ n : ℕ, 0 < n → α n = ∑ r ∈ d.divisors, γ r * (ZMod.intRamanujanSum r n : ℂ))
    {r : ℕ} (hr : r ∈ d.divisors) : γ r = ramanujanCoeff d α r := by
  rw [ramanujanCoeff_def, ramanujanTransform_eq_mul_of_eq_sum_intRamanujanSum hd hγ hr,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne')]
/-- Combined Ramanujan–Fourier converse and coefficient uniqueness over `d.divisors` (`0 < d`). -/
theorem isEvenMod_and_eq_ramanujanCoeff_of_expansion {d : ℕ} (hd : 0 < d)
    {α : ArithmeticFunction ℂ} {γ : ℕ → ℂ}
    (hγ : ∀ n : ℕ, 0 < n → α n = ∑ r ∈ d.divisors, γ r * (ZMod.intRamanujanSum r n : ℂ)) :
    IsEvenMod d α ∧ ∀ r ∈ d.divisors, γ r = ramanujanCoeff d α r :=
  ⟨isEvenMod_of_eq_sum_intRamanujanSum hγ, fun _ hr ↦
    eq_ramanujanCoeff_of_eq_sum_intRamanujanSum hd hγ hr⟩
/-- For `0 < d`, `α` is even $(\bmod\, d)$ iff it has a Ramanujan–Fourier expansion on `n > 0`. -/
theorem isEvenMod_iff_exists_ramanujan_expansion {d : ℕ} (hd : 0 < d) {α : ArithmeticFunction ℂ} :
    IsEvenMod d α ↔ ∃ γ : ℕ → ℂ, ∀ n : ℕ, 0 < n →
      α n = ∑ r ∈ d.divisors, γ r * (ZMod.intRamanujanSum r n : ℂ) :=
  ⟨fun hα ↦ ⟨ramanujanCoeff d α, fun _ hn ↦ IsEvenMod.eq_sum_ramanujanCoeff hd hα hn⟩,
    fun ⟨_, hγ⟩ ↦ isEvenMod_of_eq_sum_intRamanujanSum hγ⟩
/-- Explicit evaluation of `ramanujanTransform d (ζ : ArithmeticFunction ℂ) r` on `d.divisors`. -/
theorem ramanujanTransform_zeta_apply {d r : ℕ} (hd : 0 < d) (hr : r ∈ d.divisors) :
    ramanujanTransform d (ζ : ArithmeticFunction ℂ) r = if r = 1 then (d : ℂ) else 0 := by
  have hexp : ∀ n : ℕ, 0 < n → (ζ : ArithmeticFunction ℂ) n =
      ∑ s ∈ d.divisors, (if s = 1 then (1 : ℂ) else 0) * (ZMod.intRamanujanSum s n : ℂ) := by
    intro n hn; rw [Finset.sum_eq_single 1]
    · simp [hn.ne']
    · intro s _ hs1; simp [hs1]
    · exact fun h ↦ absurd (Nat.one_mem_divisors.mpr hd.ne') h
  rw [ramanujanTransform_eq_mul_of_eq_sum_intRamanujanSum hd hexp hr]; split_ifs <;> simp
/-- For `0 < d` and `0 < n`, the unnormalized sum for `(ζ : ArithmeticFunction ℂ)` equals `d`. -/
theorem sum_divisors_ramanujanTransform_zeta_apply {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∑ r ∈ d.divisors,
      ramanujanTransform d (ζ : ArithmeticFunction ℂ) r * (ZMod.intRamanujanSum r n : ℂ) = d := by
  rw [IsEvenMod.sum_divisors_ramanujanTransform_mul hd (isEvenMod_natCoe_zeta d) hn]; simp [hn.ne']
/-- At `d = 2`, `α = (ζ : ArithmeticFunction ℂ)`, and `n = 1`, the unnormalized sum equals `2`. -/
theorem sum_divisors_ramanujanTransform_two_zeta_one :
    ∑ r ∈ (2 : ℕ).divisors,
      ramanujanTransform 2 (ζ : ArithmeticFunction ℂ) r * (ZMod.intRamanujanSum r 1 : ℂ) = 2 := by
  simpa using sum_divisors_ramanujanTransform_zeta_apply (d := 2) (n := 1) Nat.two_pos Nat.one_pos
/-- At `d = 2` and `α = (ζ : ArithmeticFunction ℂ)`, the unnormalized sum at `1` ≠ `α 1`. -/
theorem sum_divisors_ramanujanTransform_two_zeta_one_ne_apply :
    (∑ r ∈ (2 : ℕ).divisors,
      ramanujanTransform 2 (ζ : ArithmeticFunction ℂ) r * (ZMod.intRamanujanSum r 1 : ℂ)) ≠
        (ζ : ArithmeticFunction ℂ) 1 := by rw [sum_divisors_ramanujanTransform_two_zeta_one]; simp
/-- For `d ≥ 2`, the unnormalized sum of `(ζ : ArithmeticFunction ℂ)` at `1` differs from `ζ 1`. -/
theorem sum_divisors_ramanujanTransform_zeta_one_ne_apply {d : ℕ} (hd : 2 ≤ d) :
    (∑ r ∈ d.divisors,
      ramanujanTransform d (ζ : ArithmeticFunction ℂ) r * (ZMod.intRamanujanSum r 1 : ℂ)) ≠
        (ζ : ArithmeticFunction ℂ) 1 := by
  have h1 := sum_divisors_ramanujanTransform_zeta_apply (by omega : 0 < d) Nat.one_pos
  simp only [Nat.cast_one] at h1
  have hzeta1 : (ζ : ArithmeticFunction ℂ) 1 = 1 := by simp
  rw [h1, hzeta1, ne_eq, Nat.cast_eq_one]; omega
end RamanujanFourier
end ArithmeticFunction
end Papers.arxiv_1804_08103
