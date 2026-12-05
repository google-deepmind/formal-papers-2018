module

public import Papers.arxiv_1804_08103.IdempotentSystem
public import Papers.arxiv_1804_08103.RamanujanFourier

/-!
# Operator Ramanujan Sums, GCD-Stratum Idempotents, and Ramanujan Expansions

Formalizes Section 3 (lines 398–562) of `arXiv:1804.08103v1` over an arbitrary associative unital
$\mathbb{C}$-algebra $A$: the generator $S(n)$ (`dftGenerator`), operator Ramanujan sum $C_j(n)$
(`operatorRamanujanSum`), gcd-stratum idempotents $T_{r,j}(n)$ (`gcdStratumIdempotent`), and
coprime-stratum idempotent $T_j(n) = T_{n,j}(n)$ (`coprimeStratumIdempotent`), with convolution
formulas, multiplicativity, prime-factorization products, divisor-indexed orthogonal idempotents,
Ramanujan-sum inversion, and the operator Ramanujan–Fourier identity.

## Main declarations

- `ArithmeticFunction.dftGenerator`, `ArithmeticFunction.operatorRamanujanSum`,
  `ArithmeticFunction.gcdStratumIdempotent`, `ArithmeticFunction.coprimeStratumIdempotent`.
- `ArithmeticFunction.dftGenerator_pow`, `ArithmeticFunction.dftGenerator_pow_self`,
  `ArithmeticFunction.dftGenerator_pow_dvd`,
  `ArithmeticFunction.sum_Icc_exp_neg_mul_dftGenerator_pow`,
  `ArithmeticFunction.sum_range_exp_neg_mul_dftGenerator_pow`.
- `ArithmeticFunction.operatorRamanujanSum_eq_moebius_mul`,
  `ArithmeticFunction.coprimeStratumIdempotent_eq_zeta_mul`.
- `ArithmeticFunction.IsOrthogonalIdempotentSystem.isMultiplicative_operatorRamanujanSum`,
  `ArithmeticFunction.IsOrthogonalIdempotentSystem.isMultiplicative_coprimeStratumIdempotent`,
  `ArithmeticFunction.operatorRamanujanSum_eq_mul_prod_primeFactors`,
  `ArithmeticFunction.coprimeStratumIdempotent_eq_prod_primeFactors`.
- `ArithmeticFunction.sum_divisors_gcdStratumIdempotent`,
  `ArithmeticFunction.gcdStratumIdempotent_mul_eq_ite`,
  `ArithmeticFunction.card_image_gcdStratumIdempotent_eq_sigma_zero`.
- `ArithmeticFunction.operatorRamanujanSum_eq_sum_gcdStratumIdempotent`,
  `ArithmeticFunction.gcdStratumIdempotent_self_eq_inv_mul_sum_operatorRamanujanSum`,
  `ArithmeticFunction.sum_divisors_evenMod_smul_operatorRamanujanSum`.

## Source correspondence

- `arXiv:1804.08103v1`, Section 3 (lines 406–416): `dftGenerator`, `dftGenerator_eq_sum_range`,
  `dftGenerator_pow`, `dftGenerator_pow_self`, `dftGenerator_pow_dvd`,
  `dftGenerator_pow_mul_of_dvd`, `sum_Icc_exp_neg_mul_dftGenerator_pow`,
  `sum_range_exp_neg_mul_dftGenerator_pow`, `operatorRamanujanSum`, `gcdStratumIdempotent`,
  `coprimeStratumIdempotent`, `coprimeStratumIdempotent_eq_sum_coprime`.
- `arXiv:1804.08103v1`, Section 3 (lines 418–480): `zeta_mul_operatorRamanujanSum`,
  `operatorRamanujanSum_eq_moebius_mul`, `operatorRamanujanSum_apply_eq_moebius_mul`,
  `coprimeStratumIdempotent_eq_zeta_mul_int`, `coprimeStratumIdempotent_eq_zeta_mul`,
  `coprimeStratumIdempotent_apply_eq_zeta_mul`,
  `IsOrthogonalIdempotentSystem.isMultiplicative_operatorRamanujanSum`,
  `IsOrthogonalIdempotentSystem.isMultiplicative_coprimeStratumIdempotent`,
  `operatorRamanujanSum_apply_prime_pow`, `coprimeStratumIdempotent_apply_prime_pow`,
  `coprimeStratumIdempotent_apply_prime_sq`, `coprimeStratumIdempotent_modEqIndicator_four_ne_zero`,
  `operatorRamanujanSum_eq_mul_prod_primeFactors`,
  `operatorRamanujanSum_eq_mul_finsetProd_primeFactors`,
  `coprimeStratumIdempotent_eq_prod_primeFactors`,
  `coprimeStratumIdempotent_eq_finsetProd_primeFactors`.
- `arXiv:1804.08103v1`, Section 3 (lines 482–561): `sum_divisors_gcdStratumIdempotent`,
  `gcdStratumIdempotent_mul_eq_ite`, `isIdempotentElem_gcdStratumIdempotent`,
  `gcdStratumIdempotent_ne_zero`, `injOn_gcdStratumIdempotent`,
  `card_image_gcdStratumIdempotent_eq_sigma_zero`,
  `exists_isOrthogonalIdempotentSystem_card_image_gcdStratumIdempotent_lt`,
  `operatorRamanujanSum_eq_sum_Icc_intRamanujanSum`,
  `operatorRamanujanSum_eq_sum_gcdStratumIdempotent`,
  `gcdStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum`,
  `gcdStratumIdempotent_self_eq_inv_mul_sum_operatorRamanujanSum`,
  `coprimeStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum`,
  `sum_divisors_smul_operatorRamanujanSum`, `sum_divisors_evenMod_smul_operatorRamanujanSum`.

## Formalization Notes
- **Section 3 (`arXiv:1804.08103v1`, lines 466–470)**: The proof display writes $T_j(p^k) = 0$ for
  $k \ge 2$, whereas $(\nu_0 * \mu P_j)(p^k) = e - P_j(p)$ for all $k \ge 1$
  (`coprimeStratumIdempotent_apply_prime_pow`, `coprimeStratumIdempotent_apply_prime_sq`,
  `coprimeStratumIdempotent_modEqIndicator_four_ne_zero`).
- **Section 3 (`arXiv:1804.08103v1`, lines 482–488)**: Distinctness of $\{T_{r,j}(n) : r \mid n\}$
  as a set of size $\tau(n)$ requires $P_k(n) \ne 0$ for all $k$
  (`card_image_gcdStratumIdempotent_eq_sigma_zero`,
  `exists_isOrthogonalIdempotentSystem_card_image_gcdStratumIdempotent_lt`).
-/
public section
open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma Real
namespace Papers.arxiv_1804_08103
namespace ArithmeticFunction
open _root_.ArithmeticFunction
/-! ### Private summation, list-product, and periodicity helpers -/
private theorem sum_Icc_one_eq_sum_range_of_eq {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    {r : ℕ} (hr : 0 < r) (hper : g r = g 0) :
    ∑ k ∈ Finset.Icc 1 r, g k = ∑ k ∈ Finset.range r, g k := by
  rcases r with _ | m; · omega
  have hmap : (range (m + 1)).map ⟨(· + 1), add_left_injective 1⟩ = Icc 1 (m + 1) := by
    ext k; simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
    exact ⟨by rintro ⟨a, ha, rfl⟩; omega, fun hk ↦ ⟨k - 1, by omega, by omega⟩⟩
  rw [← hmap, Finset.sum_map, Function.Embedding.coeFn_mk, Finset.sum_range_succ,
    Finset.sum_range_succ', hper]
private theorem sum_range_add_shift_of_periodic {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n)
    (g : ℕ → M) (hper : ∀ m : ℕ, g (m + n) = g m) (j : ℕ) :
    ∑ k ∈ Finset.range n, g (k + j) = ∑ k ∈ Finset.range n, g k := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hrew : (∑ k ∈ Finset.range (m + 1), g (k + (j + 1))) =
        ∑ k ∈ Finset.range (m + 1), g ((k + 1) + j) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← add_assoc, add_right_comm]
    rw [hrew, Finset.sum_range_succ, ← ih, Finset.sum_range_succ', zero_add,
      show m + 1 + j = j + (m + 1) by omega, hper j]
private theorem sum_range_add_mul {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : 0 < q) (d : ℕ)
    (g : ℕ → M) : (∑ r ∈ Finset.range q, ∑ s ∈ Finset.range d, g (r + s * q)) =
      ∑ k ∈ Finset.range (q * d), g k := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p ↦ p.1 + p.2 * q) (fun k ↦ (k % q, k / q)) ?_ ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · rintro ⟨r, s⟩ hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact Finset.mem_range.mpr (by nlinarith [hp.1, hp.2])
  · intro k hk; rw [Finset.mem_range] at hk
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k hq),
      Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hk)⟩
  · rintro ⟨r, s⟩ hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp; ext
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
    · rw [Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hp.1, zero_add]
  · intro k _; exact Nat.mod_add_div' k q
private theorem modEq_iff_eq_of_mem_Icc {n k l : ℕ} (hk : k ∈ Finset.Icc 1 n)
    (hl : l ∈ Finset.Icc 1 n) : k ≡ l [MOD n] ↔ k = l := by
  rw [Finset.mem_Icc] at hk hl; refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Nat.ModEq.refl _⟩
  rcases eq_or_lt_of_le hk.2 with rfl | hlt <;> rcases eq_or_lt_of_le hl.2 with rfl | hlt'
  · rfl
  · simp [Nat.ModEq, Nat.mod_eq_of_lt hlt'] at h; omega
  · simp [Nat.ModEq, Nat.mod_eq_of_lt hlt] at h; omega
  · simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] using h
private theorem div_gcd_eq_iff {n r : ℕ} (hn : 0 < n) (hr : r ∈ n.divisors) (k : ℕ) :
    n / k.gcd n = r ↔ k.gcd n = n / r :=
  ⟨fun h ↦ by rw [← h, Nat.div_div_self (Nat.gcd_dvd_right k n) hn.ne'],
    fun h ↦ by rw [h, Nat.div_div_self (Nat.dvd_of_mem_divisors hr) hn.ne']⟩
private theorem div_gcd_mem_divisors {n : ℕ} (hn : 0 < n) (k : ℕ) : n / k.gcd n ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), hn.ne'⟩
private theorem sum_Icc_exp_zpow_eq_ite {n : ℕ} (hn : 0 < n) (m : ℤ) :
    ∑ k ∈ Finset.Icc 1 n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (m * (k : ℤ)) =
      if (n : ℤ) ∣ m then (n : ℂ) else 0 := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hw_pow : w ^ (n : ℤ) = 1 := by rw [zpow_natCast]; exact Complex.exp_two_pi_I_div_pow_self hn
  have hn_int : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  set r : ℕ := (m % (n : ℤ)).toNat
  have hr_cast : (r : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m hn_int.ne')
  have hr_lt : r < n := by have := Int.emod_lt_of_pos m hn_int; omega
  have hterm : ∀ k : ℕ, w ^ (m * (k : ℤ)) = w ^ (k * r) := fun k ↦ by
    conv_lhs => rw [(Int.emod_add_mul_ediv m (n : ℤ)).symm]
    rw [add_mul, zpow_add₀ (Complex.exp_ne_zero _), mul_assoc (n : ℤ), zpow_mul w (n : ℤ), hw_pow,
      one_zpow, mul_one, ← hr_cast, mul_comm (r : ℤ), ← Nat.cast_mul, zpow_natCast]
  have hdvd : n ∣ r ↔ (n : ℤ) ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hr_lt, ← Int.ofNat_inj, hr_cast, Nat.cast_zero,
      Int.dvd_iff_emod_eq_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Complex.fullExpSum_def,
    Complex.fullExpSum_eq_ite hn r]; simp only [hdvd]
private theorem list_prod_map_smul {R A α : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (L : List α) (c : α → R) (f : α → A) :
    (L.map fun x ↦ c x • f x).prod = (L.map c).prod • (L.map f).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← mul_smul, mul_comm]

/-! ### Operators $S(n)$, $C_j(n)$, $T_{r,j}(n)$, and $T_j(n)$ -/
section OperatorDefs
section Module
variable {A : Type*} [AddCommMonoid A] [Module ℂ A]
/-- Discrete Fourier generator $S(n) = \sum_{j=1}^n e^{2\pi i j / n} P_j(n)$ of $P$. -/
noncomputable def dftGenerator (P : ℕ → ℕ → A) (n : ℕ) : A :=
  ∑ j ∈ Finset.Icc 1 n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j • P j n
theorem dftGenerator_def (P : ℕ → ℕ → A) (n : ℕ) : dftGenerator P n =
    ∑ j ∈ Finset.Icc 1 n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j • P j n := by rfl
@[simp, grind =] theorem dftGenerator_zero (P : ℕ → ℕ → A) : dftGenerator P 0 = 0 := by
  simp [dftGenerator_def]
@[simp, grind =] theorem dftGenerator_one (P : ℕ → ℕ → A) : dftGenerator P 1 = P 1 1 := by
  simp [dftGenerator_def, Complex.exp_two_pi_mul_I]
end Module
section SemiringModule
variable {A : Type*} [Semiring A] [Module ℂ A]
/-- Zero-based representation $S(n) = \sum_{j=0}^{n-1} e^{2\pi i j / n} P_j(n)$ for $n > 0$. -/
theorem dftGenerator_eq_sum_range {P : ℕ → ℕ → A} (hP : IsArithmeticIdempotentSystem P) {n : ℕ}
    (hn : 0 < n) : dftGenerator P n =
      ∑ j ∈ Finset.range n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ j • P j n := by
  rw [dftGenerator_def]; refine sum_Icc_one_eq_sum_range_of_eq _ hn ?_
  rw [Complex.exp_two_pi_I_div_pow_self hn, pow_zero, show P n n = P (0 + n) n by simp,
    hP.add_period hn 0]
/-- Operator Ramanujan sum
$C_j(n) = \sum_{1 \le k \le n,\, \gcd(k, n) = 1} e^{-2\pi i j k / n} S(n)^k$ (`0` at `n = 0`). -/
noncomputable def operatorRamanujanSum (P : ℕ → ℕ → A) (j : ℕ) : ArithmeticFunction A :=
  ⟨fun n ↦ if n = 0 then 0 else ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
    (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k), rfl⟩
theorem operatorRamanujanSum_def (P : ℕ → ℕ → A) (j : ℕ) :
    operatorRamanujanSum P j = ⟨fun n ↦ if n = 0 then 0 else
      ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
        (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k),
      rfl⟩ := by rfl
@[simp, grind =] theorem operatorRamanujanSum_apply_of_ne_zero (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ}
    (hn : n ≠ 0) : operatorRamanujanSum P j n = ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k) :=
  ite_eq_right hn
/-- Evaluation of `operatorRamanujanSum P j` at a positive integer `n > 0`. -/
theorem operatorRamanujanSum_apply_pos (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    operatorRamanujanSum P j n = ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n),
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k) :=
  operatorRamanujanSum_apply_of_ne_zero P j hn.ne'
end SemiringModule
section AddCommMonoid
variable {A : Type*} [AddCommMonoid A]
/-- GCD-stratum operator $T_{r,j}(n) = \sum_{1 \le k \le n,\, \gcd(k, n) = n / r} P_{k+j}(n)$. -/
def gcdStratumIdempotent (P : ℕ → ℕ → A) (r j n : ℕ) : A :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k.gcd n = n / r), P (k + j) n
theorem gcdStratumIdempotent_def (P : ℕ → ℕ → A) (r j n : ℕ) : gcdStratumIdempotent P r j n =
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k.gcd n = n / r), P (k + j) n := by rfl
@[simp, grind =] theorem gcdStratumIdempotent_zero_right (P : ℕ → ℕ → A) (r j : ℕ) :
    gcdStratumIdempotent P r j 0 = 0 := by simp [gcdStratumIdempotent_def]
/-- Coprime-stratum arithmetic function $T_j(n) = T_{n,j}(n)$ (`0` at `n = 0`). -/
def coprimeStratumIdempotent (P : ℕ → ℕ → A) (j : ℕ) : ArithmeticFunction A :=
  ⟨fun n ↦ if n = 0 then 0 else gcdStratumIdempotent P n j n, rfl⟩
theorem coprimeStratumIdempotent_def (P : ℕ → ℕ → A) (j : ℕ) : coprimeStratumIdempotent P j =
    ⟨fun n ↦ if n = 0 then 0 else gcdStratumIdempotent P n j n, rfl⟩ := by rfl
@[simp, grind =] theorem coprimeStratumIdempotent_apply_of_ne_zero (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ}
    (hn : n ≠ 0) : coprimeStratumIdempotent P j n = gcdStratumIdempotent P n j n := ite_eq_right hn
/-- Evaluation of `coprimeStratumIdempotent P j` at `n > 0` as `gcdStratumIdempotent P n j n`. -/
theorem coprimeStratumIdempotent_apply_pos (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    coprimeStratumIdempotent P j n = gcdStratumIdempotent P n j n :=
  coprimeStratumIdempotent_apply_of_ne_zero P j hn.ne'
/-- For `n > 0`, `gcdStratumIdempotent P n j n` sums `P (k + j) n` over `1 ≤ k ≤ n` coprime to
`n`. -/
theorem gcdStratumIdempotent_self_eq_sum_coprime (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    gcdStratumIdempotent P n j n = ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), P (k + j) n :=
  by rw [gcdStratumIdempotent_def, Nat.div_self hn]
/-- Direct coprime-sum representation of `coprimeStratumIdempotent P j n` for `n > 0`. -/
theorem coprimeStratumIdempotent_eq_sum_coprime (P : ℕ → ℕ → A) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    coprimeStratumIdempotent P j n =
      ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), P (k + j) n := by
  rw [coprimeStratumIdempotent_apply_pos P j hn, gcdStratumIdempotent_self_eq_sum_coprime P j hn]
end AddCommMonoid
end OperatorDefs

/-! ### Powers, level reduction, and discrete Fourier inversion for `dftGenerator` -/
section DftGeneratorTheory
variable {A : Type*} [Semiring A] [Algebra ℂ A] {P : ℕ → ℕ → A}
/-- Spectral power formula $S(n)^k = \sum_{j=1}^n e^{2\pi i k j / n} P_j(n)$ for all
$k \in \mathbb{N}$ when $P$ is an orthogonal idempotent system and $n > 0$. -/
theorem dftGenerator_pow (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    dftGenerator P n ^ k =
      ∑ j ∈ Finset.Icc 1 n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (k * j) • P j n := by
  have hmul := (isArithmeticIdempotentSystem_iff_Icc.mp hP.toIsArithmeticIdempotentSystem).1 hn
  induction k with
  | zero => simpa using (hP.sum_Icc_eq_one hn).symm
  | succ k ih =>
    rw [pow_succ, ih, dftGenerator_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_eq_single j ?_ (fun hnot ↦ (hnot hj).elim)).trans ?_
    · intro i hi hne
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hmul j hj i hi,
        ite_eq_right (Ne.symm hne), smul_zero, smul_zero]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hmul j hj j hj, ite_eq_left rfl,
        ← mul_smul, ← pow_add, Nat.succ_mul]
/-- Zero-based spectral power formula $S(n)^k = \sum_{j=0}^{n-1} e^{2\pi i k j / n} P_j(n)$ for
$n > 0$. -/
theorem dftGenerator_pow_eq_sum_range (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (k : ℕ) : dftGenerator P n ^ k =
      ∑ j ∈ Finset.range n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (k * j) • P j n := by
  rw [dftGenerator_pow hP hn k]; refine sum_Icc_one_eq_sum_range_of_eq _ hn ?_
  rw [mul_comm k n, pow_mul, Complex.exp_two_pi_I_div_pow_self hn, one_pow, mul_zero, pow_zero,
    show P n n = P (0 + n) n by simp, hP.add_period hn 0]
/-- Periodicity of powers $S(n)^n = 1$ for an orthogonal idempotent system and $n > 0$. -/
theorem dftGenerator_pow_self (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) :
    dftGenerator P n ^ n = 1 := by
  rw [dftGenerator_pow hP hn n]
  have h1 : ∀ j ∈ Finset.Icc 1 n,
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (n * j) • P j n = P j n := fun j _ ↦ by
    rw [pow_mul, Complex.exp_two_pi_I_div_pow_self hn, one_pow, one_smul]
  rw [Finset.sum_congr rfl h1, hP.sum_Icc_eq_one hn]
/-- Level-reduction law $S(n)^d = S(n / d)$ for every divisor $d \mid n$ of $n > 0$. -/
theorem dftGenerator_pow_dvd (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    {d : ℕ} (hd : d ∣ n) : dftGenerator P n ^ d = dftGenerator P (n / d) := by
  set q := n / d; have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
  have hqd : q * d = n := Nat.div_mul_cancel hd
  have hq_dvd : q ∣ n := Nat.div_dvd_of_dvd hd
  have hnq : n / q = d := Nat.div_div_self hd hn.ne'
  rw [dftGenerator_eq_sum_range hP.toIsArithmeticIdempotentSystem hq_pos,
    dftGenerator_pow_eq_sum_range hP hn d]; symm
  have hstep : (∑ r ∈ Finset.range q,
      (Complex.exp (2 * Real.pi * Complex.I / q)) ^ r • P r q) =
      ∑ r ∈ Finset.range q, ∑ s ∈ Finset.range d,
        (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (d * (r + s * q)) • P (r + s * q) n := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hP.sum_range_progression hq_pos hd_pos r, hqd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hdiv := Complex.exp_two_pi_I_div_pow_mul_div hn hq_dvd 1 (r + s * q)
    rw [hnq, mul_one] at hdiv
    rw [hdiv, one_mul, pow_add, mul_comm s q, pow_mul,
      Complex.exp_two_pi_I_div_pow_self hq_pos, one_pow, mul_one]
  rw [hstep, sum_range_add_mul hq_pos d
    (fun j ↦ (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (d * j) • P j n), hqd]
/-- Power scaling $S(n)^{k d} = S(n / d)^k$ along a divisor $d \mid n$ ($n > 0$). -/
theorem dftGenerator_pow_mul_of_dvd (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    {d : ℕ} (hd : d ∣ n) (k : ℕ) : dftGenerator P n ^ (k * d) = dftGenerator P (n / d) ^ k := by
  rw [mul_comm k d, pow_mul, dftGenerator_pow_dvd hP hn hd]
/-- One-based discrete Fourier inversion
$\sum_{k=1}^n e^{-2\pi i j k / n} S(n)^k = n \cdot P_j(n)$ for $n > 0$. -/
theorem sum_Icc_exp_neg_mul_dftGenerator_pow (hP : IsOrthogonalIdempotentSystem P) {n : ℕ}
    (hn : 0 < n) (j : ℕ) : ∑ k ∈ Finset.Icc 1 n,
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k) =
        (n : ℂ) • P j n := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hexpand : ∑ k ∈ Finset.Icc 1 n, w ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k) =
      ∑ l ∈ Finset.Icc 1 n,
        (∑ k ∈ Finset.Icc 1 n, w ^ (((l : ℤ) - (j : ℤ)) * (k : ℤ))) • P l n := by
    simp_rw [dftGenerator_pow hP hn, Finset.smul_sum, ← mul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← zpow_natCast w (k * l), ← zpow_add₀ (Complex.exp_ne_zero _)]; congr 1; push_cast; ring
  let l₀ : ℕ := if j % n = 0 then n else j % n
  have hl₀_mem : l₀ ∈ Finset.Icc 1 n := by
    simp only [l₀, Finset.mem_Icc]; split_ifs with h0
    · exact ⟨hn, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt j hn).le⟩
  have hl₀_mod : l₀ ≡ j [MOD n] := by
    simp only [l₀, Nat.ModEq]; split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_mod j n
  rw [hexpand]; refine (Finset.sum_eq_single l₀ ?_ (fun hnot ↦ (hnot hl₀_mem).elim)).trans ?_
  · intro l hl hne
    have hndvd : ¬ ((n : ℤ) ∣ (l : ℤ) - (j : ℤ)) := fun hdvd ↦ hne <|
      (modEq_iff_eq_of_mem_Icc hl hl₀_mem).mp
        ((Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)).symm.trans hl₀_mod.symm)
    rw [sum_Icc_exp_zpow_eq_ite hn, ite_eq_right hndvd, zero_smul]
  · have hdvd : (n : ℤ) ∣ (l₀ : ℤ) - (j : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hl₀_mod.symm)
    rw [sum_Icc_exp_zpow_eq_ite hn, ite_eq_left hdvd, hP.congr_modEq hn hl₀_mod]
/-- Zero-based discrete Fourier inversion
$\sum_{k=0}^{n-1} e^{-2\pi i j k / n} S(n)^k = n \cdot P_j(n)$ for $n > 0$. -/
theorem sum_range_exp_neg_mul_dftGenerator_pow (hP : IsOrthogonalIdempotentSystem P) {n : ℕ}
    (hn : 0 < n) (j : ℕ) : ∑ k ∈ Finset.range n,
      (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * k : ℤ)) • (dftGenerator P n ^ k) =
        (n : ℂ) • P j n := by
  rw [← sum_Icc_exp_neg_mul_dftGenerator_pow hP hn j]; symm
  refine sum_Icc_one_eq_sum_range_of_eq _ hn ?_
  have hexp : (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (-(j * n : ℤ)) = 1 := by
    rw [show -(j * n : ℤ) = (n : ℤ) * -(j : ℤ) by ring, zpow_mul, zpow_natCast,
      Complex.exp_two_pi_I_div_pow_self hn, one_zpow]
  rw [hexp, dftGenerator_pow_self hP hn, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, pow_zero]
/-- Spectral expansion $C_j(n) = \sum_{l=1}^n c_n(l)\, P_{l+j}(n)$ of the operator Ramanujan sum
for $n > 0$. -/
theorem operatorRamanujanSum_eq_sum_Icc_intRamanujanSum (hP : IsOrthogonalIdempotentSystem P)
    {n : ℕ} (hn : 0 < n) (j : ℕ) : operatorRamanujanSum P j n =
      ∑ l ∈ Finset.Icc 1 n, (ZMod.intRamanujanSum n l : ℂ) • P (l + j) n := by
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have h1 : operatorRamanujanSum P j n =
      ∑ m ∈ Finset.Icc 1 n, (ZMod.intRamanujanSum n ((m : ℤ) - (j : ℤ)) : ℂ) • P m n := by
    rw [operatorRamanujanSum_apply_pos P j hn]
    simp_rw [dftGenerator_pow hP hn, Finset.smul_sum, ← mul_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_smul, ← Complex.sum_Icc_coprime_exp_zpow_eq_intRamanujanSum hn]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← zpow_natCast w (k * m), ← zpow_add₀ (Complex.exp_ne_zero _)]; congr 1; push_cast; ring
  let g : ℕ → A := fun m ↦ (ZMod.intRamanujanSum n ((m : ℤ) - (j : ℤ)) : ℂ) • P m n
  have hg_per : ∀ m : ℕ, g (m + n) = g m := fun m ↦ by
    simp only [g, Nat.cast_add]
    rw [show (m : ℤ) + (n : ℤ) - (j : ℤ) = ((m : ℤ) - (j : ℤ)) + (n : ℤ) by ring,
      ZMod.intRamanujanSum_add_right, hP.add_period hn m]
  rw [h1, sum_Icc_one_eq_sum_range_of_eq g hn (by simpa using hg_per 0),
    ← sum_range_add_shift_of_periodic hn g hg_per j]
  simp_rw [show ∀ l : ℕ, g (l + j) = (ZMod.intRamanujanSum n l : ℂ) • P (l + j) n from fun l ↦ by
    simp only [g, Nat.cast_add, add_sub_cancel_right]]
  exact (sum_Icc_one_eq_sum_range_of_eq (fun l ↦ (ZMod.intRamanujanSum n l : ℂ) • P (l + j) n) hn
    (by rw [Nat.cast_zero, ← zero_add (n : ℤ), ZMod.intRamanujanSum_add_right, zero_add,
      add_comm n j, hP.add_period hn j])).symm
private theorem sum_Icc_intRamanujanSum_of_dvd (hP : IsOrthogonalIdempotentSystem P) {r n : ℕ}
    (hn : 0 < n) (hrd : r ∣ n) (j : ℕ) :
    ∑ l ∈ Finset.Icc 1 r, (ZMod.intRamanujanSum r l : ℂ) • P (l + j) r =
      ∑ k ∈ Finset.Icc 1 n, (ZMod.intRamanujanSum r k : ℂ) • P (k + j) n := by
  have hr : 0 < r := Nat.pos_of_dvd_of_pos hrd hn
  have hrq : r * (n / r) = n := Nat.mul_div_cancel' hrd
  rw [sum_Icc_one_eq_sum_range_of_eq (fun l ↦ (ZMod.intRamanujanSum r l : ℂ) • P (l + j) r) hr
      (by rw [Nat.cast_zero, ← zero_add (r : ℤ), ZMod.intRamanujanSum_add_right, zero_add,
        add_comm r j, hP.add_period hr j]),
    sum_Icc_one_eq_sum_range_of_eq (fun k ↦ (ZMod.intRamanujanSum r k : ℂ) • P (k + j) n) hn
      (by obtain ⟨c, rfl⟩ := hrd
          rw [Nat.cast_mul, mul_comm (r : ℤ), ← zero_add ((c : ℤ) * (r : ℤ)),
            ZMod.intRamanujanSum_add_mul_right, Nat.cast_zero, zero_add, add_comm (r * c) j,
            hP.add_period hn j])]
  have hexp : (∑ l ∈ Finset.range r, (ZMod.intRamanujanSum r l : ℂ) • P (l + j) r) =
      ∑ l ∈ Finset.range r, ∑ s ∈ Finset.range (n / r),
        (ZMod.intRamanujanSum r ((l + s * r : ℕ) : ℤ) : ℂ) • P ((l + s * r) + j) n := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hP.sum_range_of_dvd hr hn hrd (l + j), Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_mul, ZMod.intRamanujanSum_add_mul_right,
      show l + j + s * r = l + s * r + j by omega]
  rw [hexp, sum_range_add_mul hr (n / r)
    (fun k ↦ (ZMod.intRamanujanSum r (k : ℤ) : ℂ) • P (k + j) n), hrq]
end DftGeneratorTheory

/-! ### Dirichlet convolution factorizations of $C_j$ and $T_j$ -/
section ConvolutionIdentities
/-- Divisor-sum identity $\zeta * C_j = \nu_1 P_j$ (`∑_{d ∣ n} C_j(d) = n • P_j(n)`). -/
theorem zeta_mul_operatorRamanujanSum {A : Type*} [Semiring A] [Algebra ℂ A] {P : ℕ → ℕ → A}
    (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) :
    (ζ : ArithmeticFunction A) * operatorRamanujanSum P j =
      weightedIdempotent (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) P j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [coe_zeta_mul_apply, weightedIdempotent_apply, natCoe_apply, pow_apply,
    ite_eq_right (by omega), pow_one]
  have hstep : ∑ d ∈ n.divisors, operatorRamanujanSum P j d =
      ∑ k ∈ Finset.Icc 1 n, (∑ d ∈ n.divisors, (ZMod.intRamanujanSum d k : ℂ)) • P (k + j) n := by
    have h1 : ∑ d ∈ n.divisors, operatorRamanujanSum P j d =
        ∑ d ∈ n.divisors, ∑ k ∈ Finset.Icc 1 n, (ZMod.intRamanujanSum d k : ℂ) • P (k + j) n :=
      Finset.sum_congr rfl fun d hd ↦
        (operatorRamanujanSum_eq_sum_Icc_intRamanujanSum hP (Nat.pos_of_mem_divisors hd) j).trans
          (sum_Icc_intRamanujanSum_of_dvd hP hn (Nat.dvd_of_mem_divisors hd) j)
    rw [h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_smul.symm
  rw [hstep]
  refine (Finset.sum_eq_single n ?_ (fun hnot ↦ (hnot (Finset.right_mem_Icc.mpr hn)).elim)).trans ?_
  · intro k hk hne
    have hndvd : ¬ n ∣ k := fun hdiv ↦ hne <| le_antisymm (Finset.mem_Icc.mp hk).2
      (Nat.le_of_dvd (Finset.mem_Icc.mp hk).1 hdiv)
    have hsum0 : ∑ d ∈ n.divisors, (ZMod.intRamanujanSum d k : ℂ) = 0 := by
      simp_rw [← Nat.ramanujanSum_eq_intRamanujanSum]
      exact_mod_cast (Nat.sum_divisors_ramanujanSum hn0 k).trans (ite_eq_right hndvd)
    rw [hsum0, zero_smul]
  · have hsumn : ∑ d ∈ n.divisors, (ZMod.intRamanujanSum d n : ℂ) = (n : ℂ) := by
      simp_rw [← Nat.ramanujanSum_eq_intRamanujanSum]
      exact_mod_cast (Nat.sum_divisors_ramanujanSum hn0 n).trans (ite_eq_left (dvd_refl n))
    rw [hsumn, add_comm n j, hP.add_period hn j]
/-- Integer-weighted convolution formula $T_j = \zeta * (\mu P_j)$ over any associative unital ring
$A$. -/
theorem coprimeStratumIdempotent_eq_zeta_mul_int {A : Type*} [Ring A] {P : ℕ → ℕ → A}
    (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) : coprimeStratumIdempotent P j =
      (ζ : ArithmeticFunction A) * weightedIdempotent (μ : ArithmeticFunction ℤ) P j := by
  ext n; rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  rw [coprimeStratumIdempotent_eq_sum_coprime P j hn, coe_zeta_mul_apply]
  have hdiv : ∀ δ ∈ n.divisors, weightedIdempotent (μ : ArithmeticFunction ℤ) P j δ =
      ∑ k ∈ Finset.Icc 1 n, if δ ∣ k then μ δ • P (k + j) n else 0 := fun δ hδ ↦ by
    have hδ_pos : 0 < δ := Nat.pos_of_mem_divisors hδ
    have hδ_dvd : δ ∣ n := Nat.dvd_of_mem_divisors hδ
    rw [weightedIdempotent_apply, hP.sum_Icc_of_dvd hδ_pos hn hδ_dvd j, Finset.smul_sum,
      ← Finset.sum_filter]
    refine Finset.sum_nbij' (· * δ) (· / δ) ?_ ?_ ?_ ?_ fun q _ ↦ by rw [add_comm j (q * δ)]
    · intro q hq; rw [Finset.mem_Icc] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.le_mul_of_pos_left δ hq.1).trans'
        hδ_pos, (Nat.mul_le_mul_right δ hq.2).trans_eq (Nat.div_mul_cancel hδ_dvd)⟩,
        dvd_mul_left δ q⟩
    · intro k hk; obtain ⟨hk_mem, hδk⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_mem
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk1 hδk) hδ_pos,
        Nat.div_le_div_right hkn⟩
    · intro q _; exact Nat.mul_div_cancel q hδ_pos
    · intro k hk; exact Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : n.divisors.filter (· ∣ k) = (k.gcd n).divisors := by
    ext δ; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hn0,
      Nat.gcd_ne_zero_right hn0, ne_eq, not_false_eq_true]; tauto
  have hmu : ∑ δ ∈ (k.gcd n).divisors, μ δ = if k.Coprime n then (1 : ℤ) else 0 := by
    have h1 : ((μ : ArithmeticFunction ℤ) * ζ) (k.gcd n) =
        (1 : ArithmeticFunction ℤ) (k.gcd n) := by rw [moebius_mul_coe_zeta]
    rwa [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
  rw [← Finset.sum_filter, hfilt, ← Finset.sum_smul, hmu]
  by_cases hcop : k.Coprime n <;> simp [hcop]
section RingAlgebra
variable {A : Type*} [Ring A] [Algebra ℂ A] {P : ℕ → ℕ → A}
/-- Möbius convolution formula $C_j = \mu * (\nu_1 P_j)$ over any associative unital
$\mathbb{C}$-algebra $A$. -/
theorem operatorRamanujanSum_eq_moebius_mul (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) :
    operatorRamanujanSum P j = (μ : ArithmeticFunction A) *
      weightedIdempotent (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) P j := by
  rw [← zeta_mul_operatorRamanujanSum hP j, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
/-- Pointwise Möbius convolution evaluation $C_j(n) = (\mu * (\nu_1 P_j))(n)$. -/
theorem operatorRamanujanSum_apply_eq_moebius_mul (hP : IsOrthogonalIdempotentSystem P)
    (j n : ℕ) : operatorRamanujanSum P j n = ((μ : ArithmeticFunction A) *
      weightedIdempotent (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) P j) n := by
  rw [operatorRamanujanSum_eq_moebius_mul hP j]
/-- Complex-weighted convolution formula $T_j = \zeta * (\mu P_j)$ over any associative unital
$\mathbb{C}$-algebra $A$. -/
theorem coprimeStratumIdempotent_eq_zeta_mul (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) :
    coprimeStratumIdempotent P j =
      (ζ : ArithmeticFunction A) * weightedIdempotent (μ : ArithmeticFunction ℂ) P j := by
  have hcast : weightedIdempotent (μ : ArithmeticFunction ℂ) P j =
      weightedIdempotent (μ : ArithmeticFunction ℤ) P j := by
    ext n; rw [weightedIdempotent_apply, weightedIdempotent_apply, intCoe_apply,
      Int.cast_smul_eq_zsmul]
  rw [hcast, coprimeStratumIdempotent_eq_zeta_mul_int hP j]
/-- Pointwise convolution evaluation $T_j(n) = (\zeta * (\mu P_j))(n)$. -/
theorem coprimeStratumIdempotent_apply_eq_zeta_mul (hP : IsOrthogonalIdempotentSystem P)
    (j n : ℕ) : coprimeStratumIdempotent P j n =
      ((ζ : ArithmeticFunction A) * weightedIdempotent (μ : ArithmeticFunction ℂ) P j) n := by
  rw [coprimeStratumIdempotent_eq_zeta_mul hP j]
end RingAlgebra
end ConvolutionIdentities

/-! ### Multiplicativity, prime-power evaluations, and prime-factorization products -/
section MultiplicativityAndProducts
section Ring
variable {A : Type*} [Ring A] {P : ℕ → ℕ → A}
/-- Over any associative unital ring $A$, `coprimeStratumIdempotent P j` is multiplicative for
every orthogonal idempotent system $P$. -/
theorem IsOrthogonalIdempotentSystem.isMultiplicative_coprimeStratumIdempotent
    (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) :
    (coprimeStratumIdempotent P j).IsMultiplicative := by
  rw [coprimeStratumIdempotent_eq_zeta_mul_int hP j]
  have hζ : (ζ : ArithmeticFunction A).IsMultiplicative := isMultiplicative_zeta.natCast
  have hw : (weightedIdempotent (μ : ArithmeticFunction ℤ) P j).IsMultiplicative :=
    hP.isMultiplicative_weightedIdempotent isMultiplicative_moebius j
  exact isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by rw [mul_apply_one, hζ.map_one, hw.map_one, mul_one],
      (IsMultiplicative.isWeaklyMultiplicative hζ).mul_of_mem_range_algebraMap_left (R := ℤ)
        (IsMultiplicative.isWeaklyMultiplicative hw) fun m ↦ ⟨(ζ m : ℤ), by simp⟩⟩
/-- Prime-power evaluation $T_j(p^k) = 1 - P_j(p)$ for every prime $p$ and every $k > 0$. -/
theorem coprimeStratumIdempotent_apply_prime_pow (hP : IsOrthogonalIdempotentSystem P) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) (j : ℕ) : coprimeStratumIdempotent P j (p ^ k) = 1 - P j p := by
  rcases k with _ | m; · omega
  have h := congr_fun (congr_arg DFunLike.coe (coprimeStratumIdempotent_eq_zeta_mul_int hP j))
    (p ^ (m + 1))
  rw [h, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ',
    Finset.sum_range_succ', pow_zero, pow_one, weightedIdempotent_apply, weightedIdempotent_apply,
    moebius_apply_one, one_smul, hP.apply_one j, moebius_apply_prime hp, neg_one_smul,
    Finset.sum_eq_zero]
  · abel
  · intro l _; rw [weightedIdempotent_apply, moebius_apply_prime_pow hp (by omega),
      ite_eq_right (by omega), zero_smul]
/-- At exponent $k = 2$, $T_j(p^2) = 1 - P_j(p)$ for every prime $p$ (matching $k = 1$). -/
theorem coprimeStratumIdempotent_apply_prime_sq (hP : IsOrthogonalIdempotentSystem P) {p : ℕ}
    (hp : p.Prime) (j : ℕ) : coprimeStratumIdempotent P j (p ^ 2) = 1 - P j p :=
  coprimeStratumIdempotent_apply_prime_pow hP hp Nat.two_pos j
/-- Ordered prime-factor product formula $T_j(n) = \prod_{p \mid n} (1 - P_j(p))$ for $n > 0$ over
any associative unital ring $A$. -/
theorem coprimeStratumIdempotent_eq_prod_primeFactors (hP : IsOrthogonalIdempotentSystem P)
    {n : ℕ} (hn : 0 < n) (j : ℕ) : coprimeStratumIdempotent P j n =
      ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ 1 - P j p).prod := by
  rw [IsMultiplicative.eq_primePowProd (hP.isMultiplicative_coprimeStratumIdempotent j) hn,
    primePowProd_def]
  congr 1; refine List.map_congr_left fun p hp ↦ ?_
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
  exact coprimeStratumIdempotent_apply_prime_pow hP (Nat.prime_of_mem_primeFactors hp_mem)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (n.support_factorization ▸ hp_mem))) j
end Ring
section RingAlgebra
variable {A : Type*} [Ring A] [Algebra ℂ A] {P : ℕ → ℕ → A}
/-- Over any associative unital $\mathbb{C}$-algebra $A$, `operatorRamanujanSum P j` is
multiplicative for every orthogonal idempotent system $P$. -/
theorem IsOrthogonalIdempotentSystem.isMultiplicative_operatorRamanujanSum
    (hP : IsOrthogonalIdempotentSystem P) (j : ℕ) :
    (operatorRamanujanSum P j).IsMultiplicative := by
  rw [operatorRamanujanSum_eq_moebius_mul hP j]
  have hμ : (μ : ArithmeticFunction A).IsMultiplicative := isMultiplicative_moebius.intCast
  have hw : IsMultiplicative
      (weightedIdempotent (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) P j) :=
    hP.isMultiplicative_weightedIdempotent isMultiplicative_pow.natCast j
  exact isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by rw [mul_apply_one, hμ.map_one, hw.map_one, mul_one],
      (IsMultiplicative.isWeaklyMultiplicative hμ).mul_of_mem_range_algebraMap_left
        (IsMultiplicative.isWeaklyMultiplicative hw) fun m ↦ ⟨(μ m : ℂ), by simp⟩⟩
/-- Prime-power evaluation $C_j(p^k) = p^k (P_j(p^k) - p^{-1} P_j(p^{k-1}))$ for prime $p$ and
$k > 0$. -/
theorem operatorRamanujanSum_apply_prime_pow (hP : IsOrthogonalIdempotentSystem P) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) (j : ℕ) : operatorRamanujanSum P j (p ^ k) =
      ((p ^ k : ℕ) : ℂ) • (P j (p ^ k) - (p : ℂ)⁻¹ • P j (p ^ (k - 1))) := by
  rcases k with _ | m; · omega
  rw [operatorRamanujanSum_apply_eq_moebius_mul hP j (p ^ (m + 1)), ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun x y ↦ (μ : ArithmeticFunction A) x *
      weightedIdempotent (ArithmeticFunction.pow 1 : ArithmeticFunction ℂ) P j y),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero,
    pow_one, Nat.div_one, show p ^ (m + 1) / p = p ^ m by
      rw [pow_succ, Nat.mul_div_cancel (p ^ m) hp.pos],
    intCoe_apply, intCoe_apply, moebius_apply_one, moebius_apply_prime hp, Int.cast_one, one_mul,
    Int.cast_neg, Int.cast_one, neg_one_mul, weightedIdempotent_apply, weightedIdempotent_apply,
    natCoe_apply, natCoe_apply, pow_apply, pow_apply, ite_eq_right (by simp),
    ite_eq_right (by simp), pow_one, pow_one, Finset.sum_eq_zero]
  · have hpow : ((p ^ (m + 1) : ℕ) : ℂ) * (p : ℂ)⁻¹ = ((p ^ m : ℕ) : ℂ) := by
      rw [pow_succ, Nat.cast_mul, mul_inv_cancel_right₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    rw [Nat.add_sub_cancel, smul_sub, ← mul_smul, hpow]; abel
  · intro l _; rw [intCoe_apply, moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega),
      Int.cast_zero, zero_mul]
/-- Ordered prime-factorization product formula
$C_j(n) = n \cdot \prod_{p \mid n} (P_j(p^{v_p(n)}) - p^{-1} P_j(p^{v_p(n)-1}))$ for $n > 0$ over
any associative unital $\mathbb{C}$-algebra $A$. -/
theorem operatorRamanujanSum_eq_mul_prod_primeFactors (hP : IsOrthogonalIdempotentSystem P)
    {n : ℕ} (hn : 0 < n) (j : ℕ) : operatorRamanujanSum P j n = (n : ℂ) •
      (((n.primeFactors.sort (· ≤ ·)).map fun p ↦
        P j (p ^ n.factorization p) - (p : ℂ)⁻¹ • P j (p ^ (n.factorization p - 1))).prod) := by
  rw [IsMultiplicative.eq_primePowProd (hP.isMultiplicative_operatorRamanujanSum j) hn,
    primePowProd_def]
  have hmap : ((n.primeFactors.sort (· ≤ ·)).map fun p ↦
      operatorRamanujanSum P j (p ^ n.factorization p)) =
      (n.primeFactors.sort (· ≤ ·)).map fun p ↦ ((p ^ n.factorization p : ℕ) : ℂ) •
        (P j (p ^ n.factorization p) - (p : ℂ)⁻¹ • P j (p ^ (n.factorization p - 1))) :=
    List.map_congr_left fun p hp ↦ by
      have hp_mem : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
      exact operatorRamanujanSum_apply_prime_pow hP (Nat.prime_of_mem_primeFactors hp_mem)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (n.support_factorization ▸ hp_mem))) j
  have hscalar : ((n.primeFactors.sort (· ≤ ·)).map fun p ↦
      ((p ^ n.factorization p : ℕ) : ℂ)).prod = (n : ℂ) := by
    have hnat : ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ p ^ n.factorization p).prod = n := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, n.primeFactors.sort_eq (· ≤ ·),
        ← Finset.prod_eq_multiset_prod, ← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    have hcast := congrArg (Nat.cast (R := ℂ)) hnat
    rwa [Nat.cast_list_prod, List.map_map] at hcast
  rw [hmap, list_prod_map_smul, hscalar]
end RingAlgebra
/-- Concrete witness on $\mathbb{N} \to \mathbb{C}$ showing $T_0(2^2) \ne 0$ for
`modEqIndicator ℂ`. -/
theorem coprimeStratumIdempotent_modEqIndicator_four_ne_zero :
    coprimeStratumIdempotent (modEqIndicator ℂ) 0 (2 ^ 2) ≠ 0 := by
  rw [coprimeStratumIdempotent_apply_prime_sq (isOrthogonalIdempotentSystem_modEqIndicator ℂ)
    Nat.prime_two 0]
  intro h0; have h1 := congr_fun h0 1; simp [modEqIndicator_apply, Nat.ModEq] at h1
/-- Commutative `Finset.prod` prime-factorization formula for `operatorRamanujanSum P j n`
($n > 0$). -/
theorem operatorRamanujanSum_eq_mul_finsetProd_primeFactors {B : Type*} [CommRing B]
    [Algebra ℂ B] {P : ℕ → ℕ → B} (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (j : ℕ) : operatorRamanujanSum P j n = (n : ℂ) • ∏ p ∈ n.primeFactors,
      (P j (p ^ n.factorization p) - (p : ℂ)⁻¹ • P j (p ^ (n.factorization p - 1))) := by
  rw [operatorRamanujanSum_eq_mul_prod_primeFactors hP hn j]; congr 1
  rw [← Multiset.prod_coe, ← Multiset.map_coe, n.primeFactors.sort_eq (· ≤ ·),
    Finset.prod_eq_multiset_prod]
/-- Commutative `Finset.prod` prime-factor formula $T_j(n) = \prod_{p \mid n} (1 - P_j(p))$ for
$n > 0$. -/
theorem coprimeStratumIdempotent_eq_finsetProd_primeFactors {B : Type*} [CommRing B]
    {P : ℕ → ℕ → B} (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    coprimeStratumIdempotent P j n = ∏ p ∈ n.primeFactors, (1 - P j p) := by
  rw [coprimeStratumIdempotent_eq_prod_primeFactors hP hn j, ← Multiset.prod_coe,
    ← Multiset.map_coe, n.primeFactors.sort_eq (· ≤ ·), Finset.prod_eq_multiset_prod]
end MultiplicativityAndProducts

/-! ### Divisor-indexed orthogonal idempotents $\{T_{r,j}(n) : r \mid n\}$ -/
section GcdStratumOrthogonality
section Semiring
variable {A : Type*} [Semiring A] {P : ℕ → ℕ → A}
/-- Partition of unity $\sum_{r \mid n} T_{r,j}(n) = 1$ across the divisors of $n > 0$. -/
theorem sum_divisors_gcdStratumIdempotent (hP : IsOrthogonalIdempotentSystem P) {n : ℕ}
    (hn : 0 < n) (j : ℕ) : ∑ r ∈ n.divisors, gcdStratumIdempotent P r j n = 1 := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (fun k (_ : k ∈ Finset.Icc 1 n) ↦ div_gcd_mem_divisors hn k) (fun k ↦ P (k + j) n)
  have hcongr : ∑ r ∈ n.divisors, gcdStratumIdempotent P r j n =
      ∑ r ∈ n.divisors, ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ n / k.gcd n = r), P (k + j) n :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [gcdStratumIdempotent_def]
      exact Finset.sum_congr (by ext k; simp [div_gcd_eq_iff hn hr k]) fun _ _ ↦ rfl
  rw [hcongr, hfib, hP.sum_shift_Icc_eq_one hn j]
private theorem mul_shift_Icc_eq_ite (hP : IsArithmeticIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (j : ℕ) {k l : ℕ} (hk : k ∈ Finset.Icc 1 n) (hl : l ∈ Finset.Icc 1 n) :
    P (k + j) n * P (l + j) n = if k = l then P (k + j) n else 0 := by
  have hiff : (k + j ≡ l + j [MOD n]) ↔ k = l :=
    ⟨fun h ↦ (modEq_iff_eq_of_mem_Icc hk hl).mp (Nat.ModEq.add_right_cancel' j h),
      fun h ↦ h ▸ Nat.ModEq.refl _⟩
  rw [hP.mul_eq_ite hn]; simp only [hiff]
/-- Pairwise orthogonality and idempotence $T_{r,j}(n) T_{r',j}(n) = \delta_{r,r'} T_{r,j}(n)$
for $r, r' \in n.\mathrm{divisors}$ ($n > 0$). -/
theorem gcdStratumIdempotent_mul_eq_ite (hP : IsOrthogonalIdempotentSystem P) {n : ℕ}
    (hn : 0 < n) (j : ℕ) {r r' : ℕ} (hr : r ∈ n.divisors) (hr' : r' ∈ n.divisors) :
    gcdStratumIdempotent P r j n * gcdStratumIdempotent P r' j n =
      if r = r' then gcdStratumIdempotent P r j n else 0 := by
  rw [gcdStratumIdempotent_def, gcdStratumIdempotent_def, Finset.sum_mul]
  split_ifs with hrr
  · subst hrr; rw [← gcdStratumIdempotent_def, gcdStratumIdempotent_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_eq_single k ?_ (fun hnot ↦ (hnot hk).elim)).trans ?_
    · intro l hl hne
      rw [mul_shift_Icc_eq_ite hP.toIsArithmeticIdempotentSystem hn j
        (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hl).1, ite_eq_right (Ne.symm hne)]
    · rw [mul_shift_Icc_eq_ite hP.toIsArithmeticIdempotentSystem hn j
        (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).1, ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun l hl ↦ ?_
    obtain ⟨hk_mem, hk_gcd⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl_mem, hl_gcd⟩ := Finset.mem_filter.mp hl
    have hkl : k ≠ l := fun heq ↦ hrr <| by
      rw [← (div_gcd_eq_iff hn hr k).mpr hk_gcd, heq, (div_gcd_eq_iff hn hr' l).mpr hl_gcd]
    rw [mul_shift_Icc_eq_ite hP.toIsArithmeticIdempotentSystem hn j hk_mem hl_mem,
      ite_eq_right hkl]
/-- Every gcd-stratum operator $T_{r,j}(n)$ ($r \in n.\mathrm{divisors}$, $n > 0$) is idempotent. -/
theorem isIdempotentElem_gcdStratumIdempotent (hP : IsOrthogonalIdempotentSystem P) {n : ℕ}
    (hn : 0 < n) (j : ℕ) {r : ℕ} (hr : r ∈ n.divisors) :
    IsIdempotentElem (gcdStratumIdempotent P r j n) :=
  isIdempotentElem_iff.mpr (by simpa using gcdStratumIdempotent_mul_eq_ite hP hn j hr hr)
/-- If all level-$n$ projections $P_k(n)$ are nonzero ($n > 0$), then $T_{r,j}(n) \ne 0$ for every
divisor $r \in n.\mathrm{divisors}$. -/
theorem gcdStratumIdempotent_ne_zero (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (j : ℕ) (hP_ne : ∀ k : ℕ, P k n ≠ 0) {r : ℕ} (hr : r ∈ n.divisors) :
    gcdStratumIdempotent P r j n ≠ 0 := by
  have hr_dvd : r ∣ n := Nat.dvd_of_mem_divisors hr
  have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr
  set k₀ := n / r
  have hk₀_Icc : k₀ ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hr_dvd) hr_pos, Nat.div_le_self n r⟩
  have hk₀_mem : k₀ ∈ (Finset.Icc 1 n).filter (fun k ↦ k.gcd n = n / r) :=
    Finset.mem_filter.mpr ⟨hk₀_Icc, Nat.gcd_eq_left (Nat.div_dvd_of_dvd hr_dvd)⟩
  have hprod : gcdStratumIdempotent P r j n * P (k₀ + j) n = P (k₀ + j) n := by
    rw [gcdStratumIdempotent_def, Finset.sum_mul]
    refine (Finset.sum_eq_single k₀ ?_ (fun hnot ↦ (hnot hk₀_mem).elim)).trans ?_
    · intro k hk hne
      rw [mul_shift_Icc_eq_ite hP.toIsArithmeticIdempotentSystem hn j
        (Finset.mem_filter.mp hk).1 hk₀_Icc, ite_eq_right hne]
    · rw [mul_shift_Icc_eq_ite hP.toIsArithmeticIdempotentSystem hn j hk₀_Icc hk₀_Icc,
        ite_eq_left rfl]
  intro h0; rw [h0, zero_mul] at hprod; exact hP_ne (k₀ + j) hprod.symm
/-- When all level-$n$ projections $P_k(n)$ are nonzero ($n > 0$),
`r ↦ gcdStratumIdempotent P r j n` is injective on `n.divisors`. -/
theorem injOn_gcdStratumIdempotent (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n)
    (j : ℕ) (hP_ne : ∀ k : ℕ, P k n ≠ 0) :
    Set.InjOn (fun r ↦ gcdStratumIdempotent P r j n) ↑n.divisors := by
  intro r hr r' hr' heq; dsimp only at heq; rw [Finset.mem_coe] at hr hr'
  by_contra hne
  have hmul := gcdStratumIdempotent_mul_eq_ite hP hn j hr hr'
  rw [ite_eq_right hne, ← heq, (isIdempotentElem_gcdStratumIdempotent hP hn j hr).eq] at hmul
  exact gcdStratumIdempotent_ne_zero hP hn j hP_ne hr hmul
/-- When all level-$n$ projections $P_k(n)$ are nonzero ($n > 0$), the image
$\{T_{r,j}(n) : r \mid n\}$ consists of $\tau(n) = \sigma_0(n)$ distinct orthogonal idempotents. -/
theorem card_image_gcdStratumIdempotent_eq_sigma_zero [DecidableEq A]
    (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ)
    (hP_ne : ∀ k : ℕ, P k n ≠ 0) :
    (n.divisors.image fun r ↦ gcdStratumIdempotent P r j n).card = σ 0 n := by
  rw [Finset.card_image_of_injOn (injOn_gcdStratumIdempotent hP hn j hP_ne), sigma_apply]; simp
end Semiring
/-- On $\mathbb{C}$ at $n = 4$, evaluating `modEqIndicator ℂ` at $0$ yields an orthogonal
idempotent system whose gcd-stratum set $\{T_{r,0}(4) : r \mid 4\}$ has cardinality $2 < 3 =
\sigma_0(4)$, showing sharpness of `∀ k, P k n ≠ 0`. -/
theorem exists_isOrthogonalIdempotentSystem_card_image_gcdStratumIdempotent_lt :
    ∃ P : ℕ → ℕ → ℂ, IsOrthogonalIdempotentSystem P ∧
      (((4 : ℕ).divisors.image fun r ↦ gcdStratumIdempotent P r 0 4).card < σ 0 4) := by
  let P : ℕ → ℕ → ℂ := fun j n ↦ modEqIndicator ℂ j n 0
  have hM := isOrthogonalIdempotentSystem_modEqIndicator ℂ
  have hP : IsOrthogonalIdempotentSystem P :=
    { mul_eq_ite := fun n hn i j ↦ by
        simpa only [P, Pi.mul_apply, apply_ite (fun f : ℕ → ℂ ↦ f 0), Pi.zero_apply] using
          congr_fun (hM.mul_eq_ite hn i j) 0
      add_period := fun n hn j ↦ congr_fun (hM.add_period hn j) 0
      sum_progression := fun n r hn hr j ↦ by
        simpa only [P, Finset.sum_apply] using congr_fun (hM.sum_progression hn hr j) 0
      sum_range_eq_one := fun n hn ↦ by
        simpa only [P, Finset.sum_apply, Pi.one_apply] using congr_fun (hM.sum_range_eq_one hn) 0 }
  refine ⟨P, hP, ?_⟩; have hdiv : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have ht1 : gcdStratumIdempotent P 1 0 4 = 1 := by
    rw [gcdStratumIdempotent_def,
      show (Finset.Icc 1 4).filter (fun k : ℕ ↦ k.gcd 4 = 4 / 1) = {4} by decide,
      Finset.sum_singleton]; simp [P, modEqIndicator_apply, Nat.ModEq]
  have ht2 : gcdStratumIdempotent P 2 0 4 = 0 := by
    rw [gcdStratumIdempotent_def,
      show (Finset.Icc 1 4).filter (fun k : ℕ ↦ k.gcd 4 = 4 / 2) = {2} by decide,
      Finset.sum_singleton]; simp [P, modEqIndicator_apply, Nat.ModEq]
  have ht4 : gcdStratumIdempotent P 4 0 4 = 0 := by
    rw [gcdStratumIdempotent_def,
      show (Finset.Icc 1 4).filter (fun k : ℕ ↦ k.gcd 4 = 4 / 4) = {1, 3} by decide,
      Finset.sum_pair (by decide)]; simp [P, modEqIndicator_apply, Nat.ModEq]
  have himg : ((4 : ℕ).divisors.image fun r ↦ gcdStratumIdempotent P r 0 4) = {1, 0} := by
    rw [hdiv]; ext x; simp [ht1, ht2, ht4]
  rw [himg, Finset.card_pair one_ne_zero, show σ 0 4 = 3 by rw [sigma_apply, hdiv]; decide]; decide
end GcdStratumOrthogonality

/-! ### Mutual Ramanujan-sum inversion and operator Ramanujan–Fourier identity -/
section RamanujanExpansions
variable {A : Type*} [Ring A] [Algebra ℂ A] {P : ℕ → ℕ → A}
/-- Expansion of the operator Ramanujan sum along the gcd-stratum idempotents:
$C_j(n) = \sum_{r \mid n} c_n(n / r)\, T_{r,j}(n)$ for $n > 0$. -/
theorem operatorRamanujanSum_eq_sum_gcdStratumIdempotent
    (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    operatorRamanujanSum P j n =
      ∑ r ∈ n.divisors, (ZMod.intRamanujanSum n (n / r) : ℂ) • gcdStratumIdempotent P r j n := by
  rw [operatorRamanujanSum_eq_sum_Icc_intRamanujanSum hP hn j,
    ← Finset.sum_fiberwise_of_maps_to
      (fun k (_ : k ∈ Finset.Icc 1 n) ↦ div_gcd_mem_divisors hn k)
      (fun k ↦ (ZMod.intRamanujanSum n k : ℂ) • P (k + j) n)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [gcdStratumIdempotent_def, Finset.smul_sum]
  refine Finset.sum_congr (by ext k; simp [div_gcd_eq_iff hn hr k]) fun k hk ↦ ?_
  rw [← ZMod.intRamanujanSum_natGcd_right n k, (Finset.mem_filter.mp hk).2, Int.natCast_ediv]
/-- Divisor-sum inversion $T_{\delta, j}(n) = n^{-1} \sum_{r \mid n} c_\delta(n / r)\, C_j(r)$
for $\delta \in n.\mathrm{divisors}$ and $n > 0$. -/
theorem gcdStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum
    (hP : IsOrthogonalIdempotentSystem P) {n δ : ℕ} (hn : 0 < n) (hδ : δ ∈ n.divisors) (j : ℕ) :
    gcdStratumIdempotent P δ j n = (n : ℂ)⁻¹ •
      ∑ r ∈ n.divisors, (ZMod.intRamanujanSum δ (n / r) : ℂ) • operatorRamanujanSum P j r := by
  have hsum : ∑ r ∈ n.divisors,
      (ZMod.intRamanujanSum δ (n / r) : ℂ) • operatorRamanujanSum P j r =
      (n : ℂ) • gcdStratumIdempotent P δ j n :=
    calc ∑ r ∈ n.divisors, (ZMod.intRamanujanSum δ (n / r) : ℂ) • operatorRamanujanSum P j r
        = ∑ r ∈ n.divisors, ∑ k ∈ Finset.Icc 1 n,
            ((ZMod.intRamanujanSum δ (n / r) : ℂ) * (ZMod.intRamanujanSum r k : ℂ)) •
              P (k + j) n := Finset.sum_congr rfl fun r hr ↦ by
          rw [operatorRamanujanSum_eq_sum_Icc_intRamanujanSum hP (Nat.pos_of_mem_divisors hr) j,
            sum_Icc_intRamanujanSum_of_dvd hP hn (Nat.dvd_of_mem_divisors hr) j, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_smul _ _ _).symm
      _ = ∑ k ∈ Finset.Icc 1 n, if k.gcd n = n / δ then (n : ℂ) • P (k + j) n else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_smul, ZMod.sum_divisors_complex_intRamanujanSum_div_eq_ite hn hδ k]
          by_cases hkg : k.gcd n = n / δ <;> simp [hkg]
      _ = (n : ℂ) • gcdStratumIdempotent P δ j n := by
          rw [← Finset.sum_filter, ← Finset.smul_sum, ← gcdStratumIdempotent_def]
  rw [hsum, ← mul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
/-- Inversion formula $T_{n,j}(n) = n^{-1} \sum_{r \mid n} c_n(n / r)\, C_j(r)$ for $n > 0$. -/
theorem gcdStratumIdempotent_self_eq_inv_mul_sum_operatorRamanujanSum
    (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    gcdStratumIdempotent P n j n = (n : ℂ)⁻¹ •
      ∑ r ∈ n.divisors, (ZMod.intRamanujanSum n (n / r) : ℂ) • operatorRamanujanSum P j r :=
  gcdStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum hP hn (Nat.mem_divisors_self n hn.ne') j
/-- Inversion formula expressing `coprimeStratumIdempotent P j n` via `operatorRamanujanSum P j r`
for $n > 0$. -/
theorem coprimeStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum
    (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    coprimeStratumIdempotent P j n = (n : ℂ)⁻¹ •
      ∑ r ∈ n.divisors, (ZMod.intRamanujanSum n (n / r) : ℂ) • operatorRamanujanSum P j r := by
  rw [coprimeStratumIdempotent_apply_pos P j hn,
    gcdStratumIdempotent_self_eq_inv_mul_sum_operatorRamanujanSum hP hn j]
/-- Operator Ramanujan–Fourier identity $\sum_{r \mid n} \alpha(n / r)\, C_j(r) =
\sum_{r \mid n} (\mathcal{R}_n \alpha)(r)\, T_{r,j}(n)$ for an even function $\alpha$ $(\bmod\, n)$
and $n > 0$. -/
theorem sum_divisors_evenMod_smul_operatorRamanujanSum
    (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) {α : ArithmeticFunction ℂ}
    (hα : IsEvenMod n α) (j : ℕ) : ∑ r ∈ n.divisors, α (n / r) • operatorRamanujanSum P j r =
      ∑ r ∈ n.divisors, ramanujanTransform n α r • gcdStratumIdempotent P r j n := by
  have hexp : ∑ r ∈ n.divisors, α (n / r) • operatorRamanujanSum P j r =
      ∑ r ∈ n.divisors, ∑ δ ∈ n.divisors, ramanujanCoeff n α δ •
        ((ZMod.intRamanujanSum δ (n / r) : ℂ) • operatorRamanujanSum P j r) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [IsEvenMod.eq_sum_ramanujanCoeff hn hα
        (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hr)) (Nat.pos_of_mem_divisors hr)),
        Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _
  rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun δ hδ ↦ ?_
  rw [← Finset.smul_sum, ramanujanCoeff_def, mul_comm (n : ℂ)⁻¹, mul_smul,
    ← gcdStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum hP hn hδ j]
/-- Unconditional operator Ramanujan–Fourier identity $\sum_{r \mid n} \alpha(n / r)\, C_j(r) =
\sum_{r \mid n} (\mathcal{R}_n \alpha)(r)\, T_{r,j}(n)$ for arbitrary $\alpha :
\mathrm{ArithmeticFunction}\;\mathbb{C}$ and $n > 0$. -/
theorem sum_divisors_smul_operatorRamanujanSum
    (hP : IsOrthogonalIdempotentSystem P) {n : ℕ} (hn : 0 < n) (α : ArithmeticFunction ℂ)
    (j : ℕ) : ∑ r ∈ n.divisors, α (n / r) • operatorRamanujanSum P j r =
      ∑ r ∈ n.divisors, ramanujanTransform n α r • gcdStratumIdempotent P r j n := by
  let αEven : ArithmeticFunction ℂ := ⟨fun k ↦ if k = 0 then 0 else α (k.gcd n), rfl⟩
  have hαEven : IsEvenMod n αEven := isEvenMod_iff.mpr fun k hk ↦ by
    simp [αEven, hk.ne', (Nat.gcd_pos_of_pos_right k hn).ne']
  have hdiv_eq : ∀ d ∈ n.divisors, αEven (n / d) = α (n / d) := fun d hd ↦ by
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors hd)
    simp [αEven, hpos.ne', Nat.gcd_eq_left (Nat.div_dvd_of_dvd hd_dvd)]
  trans ∑ r ∈ n.divisors, αEven (n / r) • operatorRamanujanSum P j r
  · exact Finset.sum_congr rfl fun r hr ↦ by rw [hdiv_eq r hr]
  rw [sum_divisors_evenMod_smul_operatorRamanujanSum hP hn hαEven j]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; rw [ramanujanTransform_def, ramanujanTransform_def]
  exact Finset.sum_congr rfl fun δ hδ ↦ by rw [hdiv_eq δ hδ]
end RamanujanExpansions
end ArithmeticFunction
end Papers.arxiv_1804_08103
