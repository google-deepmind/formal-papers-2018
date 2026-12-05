module

public import Papers.arxiv_1804_08103.HolomorphicDisk
public import Papers.arxiv_1804_08103.RamanujanOperators

/-!
# Coherent Root-of-Unity Power Sums, Holomorphic Disk Projections, and Spectral Identities

Formalizes coherent root-of-unity coprime power sums from Section 1 (eq. (1.3), lines 183–185) and
holomorphic-disk operator instantiations, finite-dimensional monomial truncations, and
determinant/trace identities from Section 4 (lines 578–630 and 662) of `arXiv:1804.08103v1`.

## Main declarations

- `ArithmeticFunction.coprimePowSum`, `ArithmeticFunction.isMultiplicative_coprimePowSum`,
  `ArithmeticFunction.operatorRamanujanSum_zero_eq_coprimePowSum`,
  `ArithmeticFunction.exists_pow_self_eq_one_not_isWeaklyMultiplicative_coprimePowSum`.
- `Complex.isArithmeticIdempotentSystem_projOp`, `Complex.isOrthogonalIdempotentSystem_projOp`,
  `Complex.projOp_ne_zero`, `Complex.dftGenerator_projOp`,
  `Complex.ncard_image_gcdStratumIdempotent_projOp`,
  `Complex.operatorRamanujanSum_projOp_monomialDisk`,
  `Complex.gcdStratumIdempotent_projOp_zero_monomialDisk`,
  `Complex.coprimeStratumIdempotent_projOp_zero_monomialDisk`.
- `Complex.monomialSubspace`, `Complex.monomialSubspaceBasis`, `Complex.projZeroTruncMatrix`,
  `Complex.operatorRamanujanTruncMatrix`, `Complex.coprimeStratumTruncMatrix`,
  `Complex.det_operatorRamanujanTruncMatrix`, `Complex.trace_operatorRamanujanTruncMatrix`,
  `Complex.trace_coprimeStratumTruncMatrix`, `Complex.trace_projZeroTruncMatrix`.
- `ZMod.prod_Icc_intRamanujanSum`, `Nat.card_Icc_coprime_eq_sum_divisors_moebius`,
  `Nat.card_Icc_coprime_eq_sum_coprime_div`, `Nat.card_Icc_coprime_prime_pow`,
  `ZMod.sum_Icc_intRamanujanSum_eq_sum_divisors`, `ZMod.sum_Icc_intRamanujanSum_prime_pow`.

## Source correspondence

- `arXiv:1804.08103v1`, Section 1, lines 183–185 (eq. (1.3)): `ArithmeticFunction.coprimePowSum`,
  `ArithmeticFunction.isMultiplicative_coprimePowSum`, `ArithmeticFunction.coprimePowSum_const_one`,
  `ArithmeticFunction.operatorRamanujanSum_zero_eq_coprimePowSum`,
  `ArithmeticFunction.exists_pow_self_eq_one_not_isWeaklyMultiplicative_coprimePowSum`.
- `arXiv:1804.08103v1`, Section 4, lines 578–614 & 662 (eqs. (4.4)–(4.5)):
  `Complex.isArithmeticIdempotentSystem_projOp`, `Complex.isOrthogonalIdempotentSystem_projOp`,
  `Complex.projOp_ne_zero`, `Complex.dftGenerator_projOp`,
  `Complex.injOn_gcdStratumIdempotent_projOp`, `Complex.ncard_image_gcdStratumIdempotent_projOp`,
  `Complex.operatorRamanujanSum_projOp_monomialDisk`,
  `Complex.operatorRamanujanSum_projOp_zero_monomialDisk`,
  `Complex.gcdStratumIdempotent_projOp_zero_monomialDisk`,
  `Complex.coprimeStratumIdempotent_projOp_zero_monomialDisk`,
  `Complex.coprimeStratumIdempotent_projOp_zero_four_ne_zero`,
  `Complex.limsup_nnnorm_taylorCoeffDisk_testGeomDiskZero_half_gt`.
- `arXiv:1804.08103v1`, Section 4, lines 615–630 (eqs. (4.6)–(4.8)):
  `Complex.monomialSubspace`, `Complex.monomialSubspaceBasis`, `Complex.projZeroTruncMatrix`,
  `Complex.operatorRamanujanTruncMatrix`, `Complex.coprimeStratumTruncMatrix`,
  `Complex.projZeroTruncMatrix_eq_diagonal`, `Complex.operatorRamanujanTruncMatrix_eq_diagonal`,
  `Complex.coprimeStratumTruncMatrix_eq_diagonal`, `Complex.det_operatorRamanujanTruncMatrix`,
  `Complex.trace_operatorRamanujanTruncMatrix`, `Complex.trace_coprimeStratumTruncMatrix`,
  `Complex.trace_projZeroTruncMatrix`, `ZMod.prod_Icc_intRamanujanSum`,
  `ZMod.prod_Icc_intRamanujanSum_two_three_ne_unsigned`,
  `Nat.card_Icc_coprime_eq_sum_divisors_moebius`, `Nat.card_Icc_coprime_eq_sum_coprime_div`,
  `Nat.card_Icc_coprime_prime_pow`, `Nat.sum_coprime_sub_div_two_three_ne`,
  `Nat.omega_sub_sum_primeFactors_div_six_ne`, `ZMod.sum_Icc_intRamanujanSum_eq_sum_divisors`,
  `ZMod.sum_Icc_intRamanujanSum_prime_pow`,
  `ZMod.sum_Icc_intRamanujanSum_six_five_ne_sum_primeFactors`,
  `Complex.det_operatorRamanujanTruncMatrix_eq_ite`,
  `Complex.trace_coprimeStratumTruncMatrix_eq_sum_divisors`,
  `Complex.trace_coprimeStratumTruncMatrix_eq_sum_coprime_div`,
  `Complex.trace_operatorRamanujanTruncMatrix_eq_sum_divisors`.

## Formalization Notes

- **Section 1, lines 183–185 (`arXiv:1804.08103v1`)**: Independent $n$-th roots $s_n^n = e$ without
  divisor coherence $s_n^d = s_{n/d}$ fail multiplicativity at $2 \cdot 3 = 6$
  (`ArithmeticFunction.exists_pow_self_eq_one_not_isWeaklyMultiplicative_coprimePowSum`).
- **Section 3, lines 466–470 & Section 4, line 662 (`arXiv:1804.08103v1`)**: Concrete $H_R$
  witnesses showing $T_0(2^2) \ne 0$ (`Complex.coprimeStratumIdempotent_projOp_zero_four_ne_zero`)
  and $\limsup_{m \to \infty} |a_m|^{1/m} = 2 > 1 / 2 = R$ on $H_{1/2}$
  (`Complex.limsup_nnnorm_taylorCoeffDisk_testGeomDiskZero_half_gt`).
- **Section 4, lines 616–630 (`arXiv:1804.08103v1`, eqs. (4.6)–(4.8))**: Eq. (4.6) omits
  $(-1)^{N \omega(n)}$ (`ZMod.prod_Icc_intRamanujanSum_two_three_ne_unsigned`); eq. (4.7) writes
  $\lfloor (N - k) / n \rfloor$ in place of $\lfloor (N + n - k) / n \rfloor$
  (`Nat.sum_coprime_sub_div_two_three_ne`) and its middle expression $N \omega(n) - \sum_{p \mid n}
  \lfloor N / p \rfloor$ holds on prime powers (`Nat.card_Icc_coprime_prime_pow`) rather than
  composite $n$ (`Nat.omega_sub_sum_primeFactors_div_six_ne`); eq. (4.8)'s prime-power sum holds
  when $n = p^a$ is a prime power (`ZMod.sum_Icc_intRamanujanSum_prime_pow`) rather than composite
  $n$ (`ZMod.sum_Icc_intRamanujanSum_six_five_ne_sum_primeFactors`).
-/
public section
open Finset Filter
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
  ArithmeticFunction.omega ENNReal NNReal Real

namespace Papers.arxiv_1804_08103
private theorem coprime_of_modEq_aux {N x y : ℕ} (h : x ≡ y [MOD N]) (hy : y.Coprime N) :
    x.Coprime N := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]; exact hy

/-! ### 1. Coherent Root-of-Unity Coprime Power Sums -/
namespace ArithmeticFunction
open _root_.ArithmeticFunction
section CoprimePowSumHelpers
private theorem pow_eq_of_modEq {M : Type*} [Monoid M] {u : M} {N : ℕ} (hu : u ^ N = 1) {x y : ℕ}
    (hxy : x ≡ y [MOD N]) : u ^ x = u ^ y := by
  have hmod : ∀ z : ℕ, u ^ z = u ^ (z % N) := fun z ↦ by
    conv_lhs => rw [← Nat.mod_add_div z N]
    rw [pow_add, pow_mul, hu, one_pow, mul_one]
  rw [hmod x, hmod y, hxy]
private def posModRep (N x : ℕ) : ℕ := if x % N = 0 then N else x % N
private theorem posModRep_mem_Icc {N : ℕ} (hN : 0 < N) (x : ℕ) :
    posModRep N x ∈ Finset.Icc 1 N := by
  simp only [posModRep, Finset.mem_Icc]; split_ifs with h0
  · exact ⟨hN, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt x hN).le⟩
private theorem posModRep_modEq (N x : ℕ) : posModRep N x ≡ x [MOD N] := by
  simp only [posModRep, Nat.ModEq]; split_ifs with h0
  · rw [Nat.mod_self, h0]
  · exact Nat.mod_mod x N
private theorem eq_of_mem_Icc_of_modEq {N x y : ℕ} (hx : x ∈ Finset.Icc 1 N)
    (hy : y ∈ Finset.Icc 1 N) (h : x ≡ y [MOD N]) : x = y := by
  rw [Finset.mem_Icc] at hx hy
  rcases eq_or_lt_of_le hx.2 with rfl | hxl <;> rcases eq_or_lt_of_le hy.2 with rfl | hyl
  · rfl
  · simp [Nat.ModEq, Nat.mod_eq_of_lt hyl] at h; omega
  · simp [Nat.ModEq, Nat.mod_eq_of_lt hxl] at h; omega
  · simpa [Nat.ModEq, Nat.mod_eq_of_lt hxl, Nat.mod_eq_of_lt hyl] using h
private theorem card_Icc_filter_coprime {N : ℕ} (hN : 0 < N) :
    ((Finset.Icc 1 N).filter (Nat.Coprime · N)).card = N.totient := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN1
  · decide
  · have hfilt : (Finset.Icc 1 N).filter (Nat.Coprime · N) =
        (Finset.range N).filter N.Coprime := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.coprime_comm]
      refine ⟨fun ⟨⟨_, hkN⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hkN, hcop⟩ ↦ ⟨⟨?_, by omega⟩, hcop⟩⟩
      · rcases eq_or_lt_of_le hkN with rfl | hlt
        · rw [Nat.coprime_self] at hcop; omega
        · exact hlt
      · rcases eq_or_ne k 0 with rfl | hk0
        · rw [Nat.coprime_zero_right] at hcop; omega
        · omega
    rw [hfilt, ← Nat.totient_eq_card_coprime]
end CoprimePowSumHelpers

/-- Arithmetic function $n \mapsto \sum_{1 \le k \le n,\, \gcd(k, n) = 1} s(n)^k$ (`0` at `n = 0`)
associated to a level-indexed sequence $s : \mathbb{N} \to A$ in a semiring $A$. -/
def coprimePowSum {A : Type*} [Semiring A] (s : ℕ → A) : ArithmeticFunction A :=
  ⟨fun n ↦ if n = 0 then 0 else ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), s n ^ k, rfl⟩
theorem coprimePowSum_def {A : Type*} [Semiring A] (s : ℕ → A) :
    coprimePowSum s =
      ⟨fun n ↦ if n = 0 then 0 else ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), s n ^ k,
        rfl⟩ := by rfl
@[simp, grind =] theorem coprimePowSum_apply_of_ne_zero {A : Type*} [Semiring A] (s : ℕ → A)
    {n : ℕ} (hn : n ≠ 0) :
    coprimePowSum s n = ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), s n ^ k :=
  ite_eq_right hn
/-- Evaluation of `ArithmeticFunction.coprimePowSum` at a positive integer `n > 0`. -/
theorem coprimePowSum_apply_pos {A : Type*} [Semiring A] (s : ℕ → A) {n : ℕ} (hn : 0 < n) :
    coprimePowSum s n = ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), s n ^ k :=
  coprimePowSum_apply_of_ne_zero s hn.ne'
/-- At `1`, `ArithmeticFunction.coprimePowSum s 1` evaluates to `s 1`. -/
@[grind =] theorem coprimePowSum_one {A : Type*} [Semiring A] (s : ℕ → A) :
    coprimePowSum s 1 = s 1 := by
  rw [coprimePowSum_apply_of_ne_zero s one_ne_zero,
    show (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} by decide, Finset.sum_singleton, pow_one]

/-- Over any semiring `A`, if `s : ℕ → A` is normalized (`s 1 = 1`) and coherent along divisors
(`s n ^ d = s (n / d)` whenever `0 < n` and `d ∣ n`), then `coprimePowSum s` is multiplicative. -/
theorem isMultiplicative_coprimePowSum {A : Type*} [Semiring A] {s : ℕ → A} (h1 : s 1 = 1)
    (hdvd : ∀ ⦃n d : ℕ⦄, 0 < n → d ∣ n → s n ^ d = s (n / d)) :
    (coprimePowSum s).IsMultiplicative := by
  rw [isMultiplicative_iff_map_one_and_isWeaklyMultiplicative, isWeaklyMultiplicative_iff_pos]
  refine ⟨by rw [coprimePowSum_one, h1], fun m n hm hn hcop ↦ ?_⟩
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hs_self : s (m * n) ^ (m * n) = 1 := by
    rw [hdvd hmn (dvd_refl (m * n)), Nat.div_self hmn, h1]
  have hs_n : s (m * n) ^ n = s m := by rw [hdvd hmn (dvd_mul_left n m), Nat.mul_div_cancel m hn]
  have hs_m : s (m * n) ^ m = s n := by
    rw [hdvd hmn (dvd_mul_right m n), Nat.mul_div_cancel_left n hm]
  set Sm := (Finset.Icc 1 m).filter (Nat.Coprime · m)
  set Sn := (Finset.Icc 1 n).filter (Nat.Coprime · n)
  set Smn := (Finset.Icc 1 (m * n)).filter (Nat.Coprime · (m * n))
  let φ : ℕ × ℕ → ℕ := fun p ↦ posModRep (m * n) (p.1 * n + p.2 * m)
  have hsub : (Sm ×ˢ Sn).image φ ⊆ Smn := by
    intro k hk
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have ha_cop : a.Coprime m := (Finset.mem_filter.mp ha).2
    have hb_cop : b.Coprime n := (Finset.mem_filter.mp hb).2
    have hmod : φ (a, b) ≡ a * n + b * m [MOD m * n] := posModRep_modEq (m * n) _
    have hmod_m : φ (a, b) ≡ a * n [MOD m] :=
      (hmod.of_dvd (dvd_mul_right m n)).trans (by simp [Nat.ModEq])
    have hmod_n : φ (a, b) ≡ b * m [MOD n] :=
      (hmod.of_dvd (dvd_mul_left n m)).trans (by simp [Nat.ModEq])
    exact Finset.mem_filter.mpr ⟨posModRep_mem_Icc hmn _,
      (coprime_of_modEq_aux hmod_m (ha_cop.mul_left hcop.symm)).mul_right
        (coprime_of_modEq_aux hmod_n (hb_cop.mul_left hcop))⟩
  have hinj : Set.InjOn φ ↑(Sm ×ˢ Sn) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    have heq' : posModRep (m * n) (a₁ * n + b₁ * m) = posModRep (m * n) (a₂ * n + b₂ * m) := heq
    have hmod : a₁ * n + b₁ * m ≡ a₂ * n + b₂ * m [MOD m * n] :=
      (posModRep_modEq (m * n) _).symm.trans (heq' ▸ posModRep_modEq (m * n) _)
    have hmod_m : a₁ * n ≡ a₂ * n [MOD m] := by
      simpa [Nat.ModEq] using hmod.of_dvd (dvd_mul_right m n)
    have hmod_n : b₁ * m ≡ b₂ * m [MOD n] := by
      simpa [Nat.ModEq] using hmod.of_dvd (dvd_mul_left n m)
    exact Prod.ext
      (eq_of_mem_Icc_of_modEq (Finset.mem_filter.mp h₁.1).1 (Finset.mem_filter.mp h₂.1).1
        (Nat.ModEq.cancel_right_of_coprime hcop hmod_m))
      (eq_of_mem_Icc_of_modEq (Finset.mem_filter.mp h₁.2).1 (Finset.mem_filter.mp h₂.2).1
        (Nat.ModEq.cancel_right_of_coprime hcop.symm hmod_n))
  have himg : (Sm ×ˢ Sn).image φ = Smn := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_Icc_filter_coprime hm,
      card_Icc_filter_coprime hn, card_Icc_filter_coprime hmn, Nat.totient_mul hcop]
  rw [coprimePowSum_apply_pos s hmn, coprimePowSum_apply_pos s hm, coprimePowSum_apply_pos s hn]
  change ∑ k ∈ Smn, s (m * n) ^ k = (∑ a ∈ Sm, s m ^ a) * ∑ b ∈ Sn, s n ^ b
  rw [← himg, Finset.sum_image hinj, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
  rw [pow_eq_of_modEq hs_self (posModRep_modEq (m * n) (a * n + b * m)), pow_add,
    mul_comm a n, pow_mul, hs_n, mul_comm b m, pow_mul, hs_m]

/-- Specializing `coprimePowSum` to the constant sequence `1` recovers Euler's totient coerced to
`ArithmeticFunction A`. -/
@[simp] theorem coprimePowSum_const_one {A : Type*} [Semiring A] :
    coprimePowSum (fun _ ↦ (1 : A)) = (totient : ArithmeticFunction A) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [coprimePowSum_apply_of_ne_zero _ hn, natCoe_apply, totient_apply]
  simp [card_Icc_filter_coprime (Nat.pos_of_ne_zero hn)]

/-- At shift `j = 0`, `operatorRamanujanSum P 0` equals `coprimePowSum (dftGenerator P)`. -/
theorem operatorRamanujanSum_zero_eq_coprimePowSum {A : Type*} [Semiring A] [Module ℂ A]
    (P : ℕ → ℕ → A) : operatorRamanujanSum P 0 = coprimePowSum (dftGenerator P) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [operatorRamanujanSum_apply_of_ne_zero P 0 hn, coprimePowSum_apply_of_ne_zero _ hn]; simp

/-- Choosing `s n` with `s n ^ n = 1` independently at each `n > 0` (`s 2 = -1`, `s n = 1` for
`n ≠ 2`) does not make `coprimePowSum s` weakly multiplicative (`2 ≠ -2` at `2 * 3 = 6`). -/
theorem exists_pow_self_eq_one_not_isWeaklyMultiplicative_coprimePowSum :
    ∃ s : ℕ → ℂ, (∀ n : ℕ, 0 < n → s n ^ n = 1) ∧ ¬ IsWeaklyMultiplicative (coprimePowSum s) := by
  let s : ℕ → ℂ := fun n ↦ if n = 2 then -1 else 1
  refine ⟨s, fun n _ ↦ ?_, fun hf ↦ ?_⟩
  · by_cases hn2 : n = 2; · subst hn2; norm_num [s]
    · simp [s, hn2]
  · have hmul := (isWeaklyMultiplicative_iff.mp hf) (show Nat.Coprime 2 3 by decide)
    have h2 : coprimePowSum s 2 = -1 := by
      rw [coprimePowSum_apply_of_ne_zero s (by decide),
        show (Finset.Icc 1 2).filter (Nat.Coprime · 2) = {1} by decide, Finset.sum_singleton]
      simp [s]
    have h3 : coprimePowSum s 3 = 2 := by
      rw [coprimePowSum_apply_of_ne_zero s (by decide),
        show (Finset.Icc 1 3).filter (Nat.Coprime · 3) = {1, 2} by decide]; norm_num [s]
    have h6 : coprimePowSum s (2 * 3) = 2 := by
      rw [coprimePowSum_apply_of_ne_zero s (by decide),
        show (Finset.Icc 1 (2 * 3)).filter (Nat.Coprime · (2 * 3)) = {1, 5} by decide]; norm_num [s]
    rw [h6, h2, h3] at hmul; norm_num at hmul

end ArithmeticFunction

/-! ### 2. Instantiation of Section 3 on `HolomorphicDisk R →L[ℂ] HolomorphicDisk R` -/

namespace Complex
open _root_.Complex

section DiskOperatorInstantiation

private theorem rotOp_pow_monomialDisk_eq (R : ℝ) (n k m : ℕ) :
    (rotOp R n ^ k) (monomialDisk R m) = (primRootExp n ^ (k * m)) • monomialDisk R m := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      ContinuousLinearMap.map_smul, rotOp_monomialDisk, smul_smul, ← pow_add]
    congr 2; ring

/-- The spectral projections `Complex.projOp R` form an arithmetic system of idempotents in the
continuous endomorphism algebra `HolomorphicDisk R →L[ℂ] HolomorphicDisk R`. -/
theorem isArithmeticIdempotentSystem_projOp (R : ℝ) :
    ArithmeticFunction.IsArithmeticIdempotentSystem (projOp R) := by
  refine .of_lt (fun n hn i hi j hj ↦ ?_) (fun n _ j ↦ projOp_add_self R j n)
    (fun n r hn hr j ↦ projOp_eq_sum_Icc_mul hn hr j)
  rw [projOp_mul_projOp hn i j]
  have hmod : (i ≡ j [MOD n]) ↔ i = j := by
    simp [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  by_cases hij : i = j
  · subst hij; simp [Nat.ModEq]
  · simp [mt hmod.mp hij, hij]

/-- The spectral projections `Complex.projOp R` form an arithmetic system of orthogonal idempotents
in `HolomorphicDisk R →L[ℂ] HolomorphicDisk R`. -/
theorem isOrthogonalIdempotentSystem_projOp (R : ℝ) :
    ArithmeticFunction.IsOrthogonalIdempotentSystem (projOp R) :=
  ⟨isArithmeticIdempotentSystem_projOp R, fun _ hn ↦ sum_range_projOp hn⟩

/-- For positive disk radius `0 < R` and positive level `0 < n`, every spectral projection
`projOp R k n` is nonzero. -/
theorem projOp_ne_zero {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    projOp R k n ≠ 0 := fun h0 ↦ by
  have hev := congrArg (fun T : HolomorphicDisk R →L[ℂ] HolomorphicDisk R ↦ T (monomialDisk R k)) h0
  rw [projOp_monomialDisk hn k k, zero_apply, ite_eq_left (Nat.ModEq.refl k)] at hev
  exact monomialDisk_ne_zero hR k hev

/-- For `0 < n`, the discrete Fourier generator `dftGenerator (projOp R) n` coincides with the
rotation operator `rotOp R n` on `HolomorphicDisk R`. -/
theorem dftGenerator_projOp {R : ℝ} {n : ℕ} (hn : 0 < n) :
    ArithmeticFunction.dftGenerator (projOp R) n = rotOp R n := by
  rw [clm_ext_monomialDisk]; intro m
  rw [ArithmeticFunction.dftGenerator_eq_sum_range (isArithmeticIdempotentSystem_projOp R) hn,
    FunLike.coe_sum, Finset.sum_apply, rotOp_monomialDisk]
  have hcongr : ∑ j ∈ Finset.range n,
      ((exp (2 * Real.pi * I / n)) ^ j • projOp R j n) (monomialDisk R m) =
      ∑ j ∈ Finset.range n,
        if j = m % n then (primRootExp n ^ (m % n)) • monomialDisk R m else 0 :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [smul_apply]
      have hmod : (m ≡ j [MOD n]) ↔ j = m % n := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hj), eq_comm]
      by_cases hjm : j = m % n
      · subst hjm
        rw [projOp_monomialDisk hn, ite_eq_left (hmod.mpr rfl), ite_eq_left rfl, primRootExp_def]
      · rw [projOp_monomialDisk hn, ite_eq_right (mt hmod.mp hjm), smul_zero, ite_eq_right hjm]
  have hpow : primRootExp n ^ (m % n) = primRootExp n ^ m := by
    conv_rhs => rw [← Nat.mod_add_div m n]
    rw [pow_add, pow_mul, primRootExp_pow_self, one_pow, mul_one]
  rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt m hn)), hpow]

/-- For `0 < R` and `0 < n`, `r ↦ gcdStratumIdempotent (projOp R) r j n` is injective on
`n.divisors`. -/
theorem injOn_gcdStratumIdempotent_projOp {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Set.InjOn (fun r ↦ ArithmeticFunction.gcdStratumIdempotent (projOp R) r j n) ↑n.divisors :=
  ArithmeticFunction.injOn_gcdStratumIdempotent (isOrthogonalIdempotentSystem_projOp R) hn j
    (projOp_ne_zero hR hn)

/-- For `0 < R` and `0 < n`, `{gcdStratumIdempotent (projOp R) r j n | r ∈ n.divisors}` has
cardinality `σ 0 n = τ(n)`. -/
theorem ncard_image_gcdStratumIdempotent_projOp {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Set.ncard ((fun r ↦ ArithmeticFunction.gcdStratumIdempotent (projOp R) r j n) '' ↑n.divisors) =
      ArithmeticFunction.sigma 0 n := by
  rw [(injOn_gcdStratumIdempotent_projOp hR hn j).ncard_image, Set.ncard_coe_finset,
    ArithmeticFunction.sigma_apply]; simp

/-- Monomial eigenfunction action of `operatorRamanujanSum (projOp R) j n` (`0 < n`):
`C_j(n) e_m = c_n(m - j) e_m`. -/
theorem operatorRamanujanSum_projOp_monomialDisk {R : ℝ} {n : ℕ} (hn : 0 < n) (j m : ℕ) :
    ArithmeticFunction.operatorRamanujanSum (projOp R) j n (monomialDisk R m) =
      (ZMod.intRamanujanSum n ((m : ℤ) - (j : ℤ)) : ℂ) • monomialDisk R m := by
  rw [ArithmeticFunction.operatorRamanujanSum_apply_pos _ j hn, dftGenerator_projOp hn,
    FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ k : ℕ,
      ((exp (2 * Real.pi * I / n)) ^ (-(j * k : ℤ)) • (rotOp R n ^ k)) (monomialDisk R m) =
        ((exp (2 * Real.pi * I / n)) ^ (((m : ℤ) - (j : ℤ)) * (k : ℤ))) • monomialDisk R m :=
    fun k ↦ by
      rw [smul_apply, rotOp_pow_monomialDisk_eq, primRootExp_def, smul_smul,
        ← zpow_natCast _ (k * m), ← zpow_add₀ (exp_ne_zero _)]
      congr 2; push_cast; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_smul,
    sum_Icc_coprime_exp_zpow_eq_intRamanujanSum hn ((m : ℤ) - (j : ℤ))]

/-- At shift `j = 0` and `0 < n`, `C_0(n) e_m = c_n(m) e_m`. -/
@[simp, grind =] theorem operatorRamanujanSum_projOp_zero_monomialDisk {R : ℝ} {n : ℕ} (hn : 0 < n)
    (m : ℕ) :
    ArithmeticFunction.operatorRamanujanSum (projOp R) 0 n (monomialDisk R m) =
      (ZMod.intRamanujanSum n m : ℂ) • monomialDisk R m := by
  simpa using operatorRamanujanSum_projOp_monomialDisk (R := R) hn 0 m

/-- Monomial projection formula for `gcdStratumIdempotent (projOp R) r 0 n` (`0 < n`,
`r ∈ n.divisors`): selects `e_m` with `gcd(m, n) = n / r`. -/
theorem gcdStratumIdempotent_projOp_zero_monomialDisk {R : ℝ} {n r : ℕ} (hn : 0 < n)
    (hr : r ∈ n.divisors) (m : ℕ) :
    ArithmeticFunction.gcdStratumIdempotent (projOp R) r 0 n (monomialDisk R m) =
      if m.gcd n = n / r then monomialDisk R m else 0 := by
  rw [ArithmeticFunction.gcdStratumIdempotent_eq_inv_mul_sum_operatorRamanujanSum
    (isOrthogonalIdempotentSystem_projOp R) hn hr 0, smul_apply, FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ d ∈ n.divisors,
      ((ZMod.intRamanujanSum r (n / d) : ℂ) •
        ArithmeticFunction.operatorRamanujanSum (projOp R) 0 d) (monomialDisk R m) =
      ((ZMod.intRamanujanSum r (n / d) : ℂ) * (ZMod.intRamanujanSum d m : ℂ)) •
        monomialDisk R m := fun d hd ↦ by
    rw [smul_apply, operatorRamanujanSum_projOp_zero_monomialDisk (Nat.pos_of_mem_divisors hd) m,
      smul_smul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul,
    ZMod.sum_divisors_complex_intRamanujanSum_div_eq_ite hn hr m]
  by_cases hmn : m.gcd n = n / r
  · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [ite_eq_left hmn, ite_eq_left hmn, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  · simp [hmn]

/-- Monomial projection formula for `coprimeStratumIdempotent (projOp R) 0 n` (`0 < n`): selects
`e_m` with `gcd(n, m) = 1`. -/
@[simp, grind =] theorem coprimeStratumIdempotent_projOp_zero_monomialDisk {R : ℝ} {n : ℕ}
    (hn : 0 < n) (m : ℕ) :
    ArithmeticFunction.coprimeStratumIdempotent (projOp R) 0 n (monomialDisk R m) =
      if n.Coprime m then monomialDisk R m else 0 := by
  rw [ArithmeticFunction.coprimeStratumIdempotent_apply_pos _ 0 hn,
    gcdStratumIdempotent_projOp_zero_monomialDisk hn (Nat.mem_divisors_self n hn.ne') m,
    Nat.div_self hn]
  simp only [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]

/-- On `HolomorphicDisk R` (`0 < R`), the prime-square coprime-stratum operator `T_0(2^2)` is
nonzero (`T_0(4) e_1 = e_1 ≠ 0`). -/
theorem coprimeStratumIdempotent_projOp_zero_four_ne_zero {R : ℝ} (hR : 0 < R) :
    ArithmeticFunction.coprimeStratumIdempotent (projOp R) 0 (2 ^ 2) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (fun T : HolomorphicDisk R →L[ℂ] HolomorphicDisk R ↦ T (monomialDisk R 1)) h0
  rw [coprimeStratumIdempotent_projOp_zero_monomialDisk (by decide : 0 < 2 ^ 2) 1, zero_apply,
    ite_eq_left (Nat.coprime_one_right _)] at hev
  exact monomialDisk_ne_zero hR 1 hev

/-- On `HolomorphicDisk (1 / 2)`, `testGeomDiskZero hR` has Taylor-coefficient root growth
`2 > 1 / 2 = R`, demonstrating that Cauchy–Hadamard membership in `H_R` is governed by `R⁻¹`
rather than `R`. -/
theorem limsup_nnnorm_taylorCoeffDisk_testGeomDiskZero_half_gt (hR : (0 : ℝ) < 1 / 2) :
    ENNReal.ofReal (1 / 2 : ℝ) <
      Filter.limsup
        (fun m : ℕ ↦ (‖taylorCoeffDisk hR m (testGeomDiskZero hR).1‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ)))
        Filter.atTop := by
  have hev : (fun m : ℕ ↦
      (‖taylorCoeffDisk hR m (testGeomDiskZero hR).1‖₊ : ℝ≥0∞) ^ (1 / (m : ℝ))) =ᶠ[atTop]
      fun _ : ℕ ↦ (2 : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hinv : ((1 / 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ) := by push_cast; norm_num
    have hnn : (‖(2 : ℂ) ^ m‖₊ : ℝ≥0∞) = (2 : ℝ≥0∞) ^ (m : ℝ) := by
      rw [nnNorm_pow, show ‖(2 : ℂ)‖₊ = (2 : ℝ≥0) by norm_num, ENNReal.coe_pow, ENNReal.coe_ofNat,
        ENNReal.rpow_natCast]
    rw [taylorCoeffDisk_testGeomDiskZero hR hm0, hinv, hnn, ← ENNReal.rpow_mul,
      mul_one_div_cancel hmR, ENNReal.rpow_one]
  rw [Filter.limsup_congr hev, limsup_const, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end DiskOperatorInstantiation
end Complex

private theorem card_Icc_filter_dvd_aux {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ((Finset.Icc 1 N).filter (n ∣ ·)).card = N / n := by
  have hmap : (Finset.Icc 1 (N / n)).map ⟨(· * n), mul_left_injective₀ hn.ne'⟩ =
      (Finset.Icc 1 N).filter (n ∣ ·) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
      exact ⟨⟨(Nat.le_mul_of_pos_left n hq1).trans' hn,
        (Nat.mul_le_mul_right n hqN).trans (Nat.div_mul_le_self N n)⟩, dvd_mul_left n q⟩
    · rintro ⟨⟨hk1, hkN⟩, ⟨q, rfl⟩⟩
      have hq1 : 1 ≤ q := by
        rcases eq_or_ne q 0 with rfl | hq0; · simp at hk1
        · omega
      exact ⟨q, ⟨hq1, (Nat.le_div_iff_mul_le hn).mpr (by rwa [mul_comm])⟩, mul_comm q n⟩
  rw [← hmap, Finset.card_map, Nat.card_Icc, Nat.add_sub_cancel]

/-! ### 3. Finite-Dimensional Monomial Subspaces and Truncation Matrices -/

namespace Complex
open _root_.Complex

section MonomialTruncations

private theorem sum_fin_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ i : Fin N, f (i.val + 1)) = ∑ k ∈ Finset.Icc 1 N, f k := by
  refine Finset.sum_bij (fun i _ ↦ i.val + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i _ j _ h ↦ Fin.ext (by omega)) ?_ (fun _ _ ↦ rfl)
  intro k hk; rw [Finset.mem_Icc] at hk
  exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

private theorem prod_fin_succ_eq_prod_Icc {M : Type*} [CommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∏ i : Fin N, f (i.val + 1)) = ∏ k ∈ Finset.Icc 1 N, f k := by
  refine Finset.prod_bij (fun i _ ↦ i.val + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i _ j _ h ↦ Fin.ext (by omega)) ?_ (fun _ _ ↦ rfl)
  intro k hk; rw [Finset.mem_Icc] at hk
  exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- Finite-dimensional `ℂ`-subspace of `HolomorphicDisk R` spanned by `{e_1, …, e_N}` (`z^1, …,
z^N`). -/
noncomputable def monomialSubspace (R : ℝ) (N : ℕ) : Submodule ℂ (HolomorphicDisk R) :=
  Submodule.span ℂ (Set.range fun i : Fin N ↦ monomialDisk R (i.val + 1))
theorem monomialSubspace_def (R : ℝ) (N : ℕ) :
    monomialSubspace R N =
      Submodule.span ℂ (Set.range fun i : Fin N ↦ monomialDisk R (i.val + 1)) := by rfl

/-- Canonical `ℂ`-basis `(e_1, …, e_N)` of `monomialSubspace R N` when `0 < R`. -/
noncomputable def monomialSubspaceBasis {R : ℝ} (hR : 0 < R) (N : ℕ) :
    Module.Basis (Fin N) ℂ (monomialSubspace R N) :=
  Module.Basis.span
    ((linearIndependent_monomialDisk hR).comp (fun i : Fin N ↦ i.val + 1)
      fun _ _ h ↦ Fin.ext (Nat.add_right_cancel h))
@[simp, grind =] theorem coe_monomialSubspaceBasis_apply {R : ℝ} (hR : 0 < R) (N : ℕ) (i : Fin N) :
    (monomialSubspaceBasis hR N i : HolomorphicDisk R) = monomialDisk R (i.val + 1) := by
  unfold monomialSubspace monomialSubspaceBasis; rw [Module.Basis.coe_span_apply]

private theorem mapsTo_monomialSubspace_of_diag {R : ℝ} {N : ℕ}
    (L : HolomorphicDisk R →L[ℂ] HolomorphicDisk R) (d : Fin N → ℂ)
    (hd : ∀ i : Fin N, L (monomialDisk R (i.val + 1)) = d i • monomialDisk R (i.val + 1)) :
    ∀ x ∈ monomialSubspace R N, L x ∈ monomialSubspace R N := by
  intro x hx; rw [monomialSubspace_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨i, rfl⟩ := hy; rw [hd i]
    exact Submodule.smul_mem _ (d i) (Submodule.subset_span ⟨i, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c _ _ ihx => rw [ContinuousLinearMap.map_smul]; exact Submodule.smul_mem _ c ihx

private theorem toMatrix_restrict_monomialSubspaceBasis_eq_diagonal {R : ℝ} (hR : 0 < R) (N : ℕ)
    (L : HolomorphicDisk R →L[ℂ] HolomorphicDisk R)
    (hL : ∀ x ∈ monomialSubspace R N, L x ∈ monomialSubspace R N) (d : Fin N → ℂ)
    (hd : ∀ i : Fin N, L (monomialDisk R (i.val + 1)) = d i • monomialDisk R (i.val + 1)) :
    LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
        (L.toLinearMap.restrict hL) = Matrix.diagonal d := by
  ext j i
  have hact : (L.toLinearMap.restrict hL) (monomialSubspaceBasis hR N i) =
      d i • monomialSubspaceBasis hR N i := by
    apply Subtype.ext
    rw [LinearMap.coe_restrict_apply, ContinuousLinearMap.coe_coe, coe_monomialSubspaceBasis_apply,
      hd i, Submodule.coe_smul, coe_monomialSubspaceBasis_apply]
  rw [LinearMap.toMatrix_apply, hact, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `projOp R 0 n` maps `monomialSubspace R N` into itself for every `n : ℕ`. -/
theorem mapsTo_monomialSubspace_projOp_zero (R : ℝ) (N n : ℕ) :
    ∀ x ∈ monomialSubspace R N, projOp R 0 n x ∈ monomialSubspace R N := by
  rcases eq_or_ne n 0 with rfl | hn0; · intro _ _; simp
  refine mapsTo_monomialSubspace_of_diag (projOp R 0 n)
    (fun i ↦ if n ∣ i.val + 1 then 1 else 0) fun i ↦ ?_
  rw [projOp_monomialDisk (Nat.pos_of_ne_zero hn0)]; simp only [Nat.modEq_zero_iff_dvd]
  by_cases hd : n ∣ i.val + 1 <;> simp [hd]
/-- `operatorRamanujanSum (projOp R) 0 n` maps `monomialSubspace R N` into itself for every
`n : ℕ`. -/
theorem mapsTo_monomialSubspace_operatorRamanujanSum_zero (R : ℝ) (N n : ℕ) :
    ∀ x ∈ monomialSubspace R N,
      ArithmeticFunction.operatorRamanujanSum (projOp R) 0 n x ∈ monomialSubspace R N := by
  rcases eq_or_ne n 0 with rfl | hn0; · intro _ _; simp
  exact mapsTo_monomialSubspace_of_diag _
    (fun i ↦ (ZMod.intRamanujanSum n (i.val + 1 : ℕ) : ℂ)) fun i ↦
    operatorRamanujanSum_projOp_zero_monomialDisk (Nat.pos_of_ne_zero hn0) (i.val + 1)
/-- `coprimeStratumIdempotent (projOp R) 0 n` maps `monomialSubspace R N` into itself for every
`n : ℕ`. -/
theorem mapsTo_monomialSubspace_coprimeStratumIdempotent_zero (R : ℝ) (N n : ℕ) :
    ∀ x ∈ monomialSubspace R N,
      ArithmeticFunction.coprimeStratumIdempotent (projOp R) 0 n x ∈ monomialSubspace R N := by
  rcases eq_or_ne n 0 with rfl | hn0; · intro _ _; simp
  refine mapsTo_monomialSubspace_of_diag _
    (fun i ↦ if n.Coprime (i.val + 1) then 1 else 0) fun i ↦ ?_
  rw [coprimeStratumIdempotent_projOp_zero_monomialDisk (Nat.pos_of_ne_zero hn0) (i.val + 1)]
  by_cases hc : n.Coprime (i.val + 1) <;> simp [hc]

/-- `N × N` matrix `[P_0(n)]_N` of the restriction of `projOp R 0 n` to `monomialSubspace R N`
with respect to `monomialSubspaceBasis hR N`. -/
noncomputable def projZeroTruncMatrix {R : ℝ} (hR : 0 < R) (N n : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
    ((projOp R 0 n).toLinearMap.restrict (mapsTo_monomialSubspace_projOp_zero R N n))
theorem projZeroTruncMatrix_def {R : ℝ} (hR : 0 < R) (N n : ℕ) :
    projZeroTruncMatrix hR N n =
      LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
        ((projOp R 0 n).toLinearMap.restrict (mapsTo_monomialSubspace_projOp_zero R N n)) := by rfl
/-- `N × N` matrix `[C_0(n)]_N` of the restriction of `operatorRamanujanSum (projOp R) 0 n` to
`monomialSubspace R N` with respect to `monomialSubspaceBasis hR N`. -/
noncomputable def operatorRamanujanTruncMatrix {R : ℝ} (hR : 0 < R) (N n : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
    ((ArithmeticFunction.operatorRamanujanSum (projOp R) 0 n).toLinearMap.restrict
      (mapsTo_monomialSubspace_operatorRamanujanSum_zero R N n))
theorem operatorRamanujanTruncMatrix_def {R : ℝ} (hR : 0 < R) (N n : ℕ) :
    operatorRamanujanTruncMatrix hR N n =
      LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
        ((ArithmeticFunction.operatorRamanujanSum (projOp R) 0 n).toLinearMap.restrict
          (mapsTo_monomialSubspace_operatorRamanujanSum_zero R N n)) := by rfl
/-- `N × N` matrix `[T_0(n)]_N` of the restriction of `coprimeStratumIdempotent (projOp R) 0 n` to
`monomialSubspace R N` with respect to `monomialSubspaceBasis hR N`. -/
noncomputable def coprimeStratumTruncMatrix {R : ℝ} (hR : 0 < R) (N n : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
    ((ArithmeticFunction.coprimeStratumIdempotent (projOp R) 0 n).toLinearMap.restrict
      (mapsTo_monomialSubspace_coprimeStratumIdempotent_zero R N n))
theorem coprimeStratumTruncMatrix_def {R : ℝ} (hR : 0 < R) (N n : ℕ) :
    coprimeStratumTruncMatrix hR N n =
      LinearMap.toMatrix (monomialSubspaceBasis hR N) (monomialSubspaceBasis hR N)
        ((ArithmeticFunction.coprimeStratumIdempotent (projOp R) 0 n).toLinearMap.restrict
          (mapsTo_monomialSubspace_coprimeStratumIdempotent_zero R N n)) := by rfl

/-- For `0 < n`, `projZeroTruncMatrix hR N n` is the diagonal matrix with `(i, i)`-entry `1` if
`n ∣ i.val + 1` and `0` otherwise. -/
theorem projZeroTruncMatrix_eq_diagonal {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    projZeroTruncMatrix hR N n =
      Matrix.diagonal fun i : Fin N ↦ if n ∣ i.val + 1 then 1 else 0 := by
  refine toMatrix_restrict_monomialSubspaceBasis_eq_diagonal hR N _ _ _ fun i ↦ ?_
  rw [projOp_monomialDisk hn]; simp only [Nat.modEq_zero_iff_dvd]
  by_cases hd : n ∣ i.val + 1 <;> simp [hd]
/-- For `0 < n`, `operatorRamanujanTruncMatrix hR N n` (`[C_0(n)]_N`) is the diagonal matrix with
diagonal entries `c_n(i.val + 1)`. -/
theorem operatorRamanujanTruncMatrix_eq_diagonal {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ}
    (hn : 0 < n) :
    operatorRamanujanTruncMatrix hR N n =
      Matrix.diagonal fun i : Fin N ↦ (ZMod.intRamanujanSum n (i.val + 1) : ℂ) := by
  refine toMatrix_restrict_monomialSubspaceBasis_eq_diagonal hR N _ _ _ fun i ↦ ?_
  simpa [Nat.cast_add, Nat.cast_one] using
    operatorRamanujanSum_projOp_zero_monomialDisk (R := R) hn (i.val + 1)
/-- For `0 < n`, `coprimeStratumTruncMatrix hR N n` (`[T_0(n)]_N`) is the diagonal matrix with
`(i, i)`-entry `1` if `n.Coprime (i.val + 1)` and `0` otherwise. -/
theorem coprimeStratumTruncMatrix_eq_diagonal {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    coprimeStratumTruncMatrix hR N n =
      Matrix.diagonal fun i : Fin N ↦ if n.Coprime (i.val + 1) then 1 else 0 := by
  refine toMatrix_restrict_monomialSubspaceBasis_eq_diagonal hR N _ _ _ fun i ↦ ?_
  rw [coprimeStratumIdempotent_projOp_zero_monomialDisk hn (i.val + 1)]
  by_cases hc : n.Coprime (i.val + 1) <;> simp [hc]

/-- For `0 < n`, the determinant of `[C_0(n)]_N` equals `∏_{k=1}^N c_n(k)`. -/
theorem det_operatorRamanujanTruncMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    (operatorRamanujanTruncMatrix hR N n).det =
      ∏ k ∈ Finset.Icc 1 N, (ZMod.intRamanujanSum n k : ℂ) := by
  rw [operatorRamanujanTruncMatrix_eq_diagonal hR N hn, Matrix.det_diagonal]
  simpa [Nat.cast_add, Nat.cast_one] using
    prod_fin_succ_eq_prod_Icc N (fun k ↦ (ZMod.intRamanujanSum n k : ℂ))
/-- For `0 < n`, the trace of `[C_0(n)]_N` equals `∑_{k=1}^N c_n(k)`. -/
theorem trace_operatorRamanujanTruncMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    (operatorRamanujanTruncMatrix hR N n).trace =
      ∑ k ∈ Finset.Icc 1 N, (ZMod.intRamanujanSum n k : ℂ) := by
  rw [operatorRamanujanTruncMatrix_eq_diagonal hR N hn, Matrix.trace_diagonal]
  simpa [Nat.cast_add, Nat.cast_one] using
    sum_fin_succ_eq_sum_Icc N (fun k ↦ (ZMod.intRamanujanSum n k : ℂ))
/-- For `0 < n`, the trace of `[T_0(n)]_N` equals the count of integers in `[1, N]` coprime to
`n`. -/
theorem trace_coprimeStratumTruncMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    (coprimeStratumTruncMatrix hR N n).trace =
      (((Finset.Icc 1 N).filter (Nat.Coprime · n)).card : ℂ) := by
  rw [coprimeStratumTruncMatrix_eq_diagonal hR N hn, Matrix.trace_diagonal,
    sum_fin_succ_eq_sum_Icc N (fun k ↦ if n.Coprime k then (1 : ℂ) else 0)]
  have hcomm : (∑ k ∈ Finset.Icc 1 N, if n.Coprime k then (1 : ℂ) else 0) =
      ∑ k ∈ Finset.Icc 1 N, if k.Coprime n then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [Nat.coprime_comm]
  rw [hcomm, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
/-- For `0 < n`, the trace of `[P_0(n)]_N` equals `⌊N / n⌋`. -/
theorem trace_projZeroTruncMatrix {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ} (hn : 0 < n) :
    (projZeroTruncMatrix hR N n).trace = ((N / n : ℕ) : ℂ) := by
  rw [projZeroTruncMatrix_eq_diagonal hR N hn, Matrix.trace_diagonal,
    sum_fin_succ_eq_sum_Icc N (fun k ↦ if n ∣ k then (1 : ℂ) else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_one, card_Icc_filter_dvd_aux hn N]
end MonomialTruncations
end Complex

/-! ### 4. Partial Products, Coprime Counts, and Partial Sums of Ramanujan Sums (Eqs. 4.6–4.8) -/

namespace Nat
open _root_.Nat
section CoprimeCountIdentities

/-- Möbius-divisor formula for the number of integers in `[1, N]` coprime to `n > 0`:
`#{1 ≤ k ≤ N : gcd(k, n) = 1} = ∑_{r ∣ n} μ(r) ⌊N / r⌋`. -/
theorem card_Icc_coprime_eq_sum_divisors_moebius {n : ℕ} (hn : 0 < n) (N : ℕ) :
    (((Finset.Icc 1 N).filter (Nat.Coprime · n)).card : ℤ) =
      ∑ r ∈ n.divisors, μ r * ((N / r : ℕ) : ℤ) := by
  have hcard : (((Finset.Icc 1 N).filter (Nat.Coprime · n)).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 N, if k.Coprime n then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  have hterm : ∀ k : ℕ, (if k.Coprime n then (1 : ℤ) else 0) =
      ∑ r ∈ n.divisors, if r ∣ k then μ r else 0 := fun k ↦ by
    have hmu : ∑ r ∈ (k.gcd n).divisors, μ r = if k.Coprime n then (1 : ℤ) else 0 := by
      have h1 : ((μ : ArithmeticFunction ℤ) * ζ) (k.gcd n) =
          (1 : ArithmeticFunction ℤ) (k.gcd n) := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rwa [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    have hfilt : n.divisors.filter (· ∣ k) = (k.gcd n).divisors := by
      ext r; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hn.ne',
        Nat.gcd_ne_zero_right hn.ne', ne_eq, not_false_eq_true]; tauto
    rw [← hmu, ← hfilt, Finset.sum_filter]
  rw [hcard, Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_Icc_filter_dvd_aux (Nat.pos_of_mem_divisors hr) N]

/-- Residue-class decomposition of the coprime count in `[1, N]` (`n > 0`):
`#{1 ≤ m ≤ N : gcd(m, n) = 1} = ∑_{1 ≤ k ≤ n, gcd(k, n) = 1} ⌊(N + n - k) / n⌋`. -/
theorem card_Icc_coprime_eq_sum_coprime_div {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ((Finset.Icc 1 N).filter (Nat.Coprime · n)).card =
      ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), (N + n - k) / n := by
  let rep : ℕ → ℕ := fun m ↦ if m % n = 0 then n else m % n
  have hrep_mod : ∀ m : ℕ, rep m ≡ m [MOD n] := fun m ↦ by
    simp only [rep, Nat.ModEq]; split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_mod m n
  have hrep_congr : ∀ x y : ℕ, x ≡ y [MOD n] → rep x = rep y := fun x y h ↦ by
    simp only [rep]; rw [h]
  have hrep_id : ∀ k ∈ Finset.Icc 1 n, rep k = k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; simp only [rep]
    rcases eq_or_lt_of_le hk.2 with rfl | hlt
    · simp
    · rw [Nat.mod_eq_of_lt hlt, ite_eq_right (by omega)]
  have hmaps : ∀ m ∈ (Finset.Icc 1 N).filter (Nat.Coprime · n),
      rep m ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n) := fun m hm ↦ by
    refine Finset.mem_filter.mpr ⟨?_, coprime_of_modEq_aux (hrep_mod m) (Finset.mem_filter.mp hm).2⟩
    simp only [rep, Finset.mem_Icc]; split_ifs with h0
    · exact ⟨hn, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt m hn).le⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk_Icc, hk_cop⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_Icc
  symm
  refine (Finset.card_range ((N + n - k) / n)).symm.trans
    (Finset.card_bij (fun q _ ↦ k + q * n) ?_
      (fun _ _ _ _ h ↦ Nat.mul_right_cancel hn (Nat.add_left_cancel h)) ?_)
  · intro q hq
    have hmul : (q + 1) * n ≤ N + n - k :=
      (Nat.le_div_iff_mul_le hn).mp (Nat.add_one_le_iff.mpr (Finset.mem_range.mp hq))
    have hle_N : k + q * n ≤ N := by
      have : q * n + n ≤ N + n - k := by simpa [Nat.add_mul] using hmul
      omega
    have hmod : k + q * n ≡ k [MOD n] := by simp [Nat.ModEq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, hle_N⟩, coprime_of_modEq_aux hmod hk_cop⟩,
      (hrep_congr _ _ hmod).trans (hrep_id k hk_Icc)⟩
  · intro m hm
    obtain ⟨hm_filt, hrep_eq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_filt).1
    have hmod : m ≡ k [MOD n] := hrep_eq ▸ (hrep_mod m).symm
    have hkm : k ≤ m := by
      by_contra hlt
      have hm_id : rep m = m := hrep_id m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
      omega
    have hdvd : n ∣ m - k := (Nat.modEq_iff_dvd' hkm).mp hmod.symm
    refine ⟨(m - k) / n, Finset.mem_range.mpr ?_, by rw [Nat.div_mul_cancel hdvd]; omega⟩
    rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hn, Nat.add_mul, one_mul,
      Nat.div_mul_cancel hdvd]; omega

/-- At a prime power `p ^ a` (`p` prime, `a > 0`), the coprime count in `[1, N]` equals
`N * ω (p ^ a) - ∑_{q ∈ (p ^ a).primeFactors} (N / q) = N - N / p`. -/
theorem card_Icc_coprime_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (N : ℕ) :
    ((Finset.Icc 1 N).filter (Nat.Coprime · (p ^ a))).card =
      N * ω (p ^ a) - ∑ q ∈ (p ^ a).primeFactors, N / q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp (Nat.succ_ne_zero m), mul_one,
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero m) hp, Finset.sum_singleton]
  have hz := card_Icc_coprime_eq_sum_divisors_moebius (pow_pos hp.pos (m + 1)) N
  rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero,
    pow_one, ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
    Nat.div_one, one_mul, neg_one_mul, Finset.sum_eq_zero] at hz
  · refine Int.ofNat_inj.mp (hz.trans ?_)
    rw [Int.ofNat_sub (Nat.div_le_self N p)]; ring
  · intro l _
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega), zero_mul]

/-- At `n = 2 ≥ 2` and `N = 3 ≥ 1`, `∑_{k=1, gcd(k,2)=1}^2 ⌊(3 - k)/2⌋ = 1` (with nonnegative
numerator `3 - 1 = 2`), whereas `∑_{r ∣ 2} μ(r) ⌊3 / r⌋ = 2`. -/
theorem sum_coprime_sub_div_two_three_ne :
    (∑ k ∈ (Finset.Icc 1 2).filter (Nat.Coprime · 2), (((3 : ℤ) - (k : ℤ)) / (2 : ℤ))) ≠
      ∑ r ∈ (2 : ℕ).divisors, μ r * ((3 / r : ℕ) : ℤ) := by
  have hlhs : (∑ k ∈ (Finset.Icc 1 2).filter (Nat.Coprime · 2),
      (((3 : ℤ) - (k : ℤ)) / (2 : ℤ))) = 1 := by decide
  have hrhs : ∑ r ∈ (2 : ℕ).divisors, μ r * ((3 / r : ℕ) : ℤ) = 2 := by
    rw [← card_Icc_coprime_eq_sum_divisors_moebius Nat.two_pos 3]; decide
  rw [hlhs, hrhs]; decide

/-- At composite `n = 6 ≥ 2` and `N = 6 ≥ 1`, `6 * ω(6) - ∑_{p ∈ 6.primeFactors} ⌊6 / p⌋ = 7`,
whereas `∑_{r ∣ 6} μ(r) ⌊6 / r⌋ = 2`. -/
theorem omega_sub_sum_primeFactors_div_six_ne :
    ((6 * ω 6 : ℕ) : ℤ) - (∑ p ∈ (6 : ℕ).primeFactors, ((6 / p : ℕ) : ℤ)) ≠
      ∑ r ∈ (6 : ℕ).divisors, μ r * ((6 / r : ℕ) : ℤ) := by
  have h6_pf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl
  have homega : ω 6 = 2 := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, h6_pf]; decide
  have hrhs : ∑ r ∈ (6 : ℕ).divisors, μ r * ((6 / r : ℕ) : ℤ) = 2 := by
    rw [← card_Icc_coprime_eq_sum_divisors_moebius (by decide : 0 < 6) 6]; decide
  rw [homega, h6_pf, Finset.sum_pair (by decide), hrhs]; norm_num

end CoprimeCountIdentities
end Nat

namespace ZMod
open _root_.ZMod
section RamanujanProdAndSumIdentities

private theorem intRamanujanSum_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℤ) :
    intRamanujanSum (∏ p ∈ S, p) a = ∏ p ∈ S, intRamanujanSum p a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q T)
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ T, p) := Nat.Coprime.prod_right fun p hp ↦
      (Nat.coprime_primes hq_prime (hT_prime p hp)).mpr fun hqp ↦ hq (hqp ▸ hp)
    rw [Finset.prod_insert hq, Finset.prod_insert hq, intRamanujanSum_mul_of_coprime hcop,
      ih hT_prime]

private theorem prod_Icc_intRamanujanSum_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∏ k ∈ Finset.Icc 1 N, intRamanujanSum p k = (-1) ^ N * (1 - (p : ℤ)) ^ (N / p) := by
  have hterm : ∀ k : ℕ,
      intRamanujanSum p k = (-1 : ℤ) * (if p ∣ k then 1 - (p : ℤ) else 1) := fun k ↦ by
    by_cases hpk : p ∣ k
    · rw [intRamanujanSum_of_dvd (Int.natCast_dvd_natCast.mpr hpk), Nat.totient_prime hp,
        ite_eq_left hpk]
      have hp1 : 1 ≤ p := hp.pos; omega
    · have hgcd : Int.gcd (k : ℤ) p = 1 := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
        exact (hp.coprime_iff_not_dvd.mpr hpk).gcd_eq_one
      rw [intRamanujanSum_of_coprime hgcd, ArithmeticFunction.moebius_apply_prime hp,
        ite_eq_right hpk, mul_one]
  rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const, card_Icc_filter_dvd_aux hp.pos N]

/-- Partial product of integer Ramanujan sums over `1 ≤ k ≤ N` (`0 < N`, all `n : ℕ`):
`∏_{k=1}^N c_n(k) = (-1)^{N ω(n)} ∏_{p ∣ n} (1 - p)^{⌊N / p⌋}` if `n` is squarefree, and `0`
otherwise. -/
theorem prod_Icc_intRamanujanSum (n : ℕ) {N : ℕ} (hN : 0 < N) :
    ∏ k ∈ Finset.Icc 1 N, intRamanujanSum n k =
      if Squarefree n then
        (-1) ^ (N * ω n) * ∏ p ∈ n.primeFactors, (1 - (p : ℤ)) ^ (N / p)
      else 0 := by
  by_cases hsq : Squarefree n
  · rw [ite_eq_left hsq]
    have hn_eq : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
    have hfac : ∀ k : ℕ, intRamanujanSum n k = ∏ p ∈ n.primeFactors, intRamanujanSum p k :=
      fun k ↦ by
        conv_lhs => rw [← hn_eq]
        exact intRamanujanSum_prod_primes (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) k
    rw [Finset.prod_congr rfl fun k _ ↦ hfac k, Finset.prod_comm,
      Finset.prod_congr rfl fun p hp ↦
        prod_Icc_intRamanujanSum_prime (Nat.prime_of_mem_primeFactors hp) N,
      Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  · rw [ite_eq_right hsq]
    refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) ?_
    rw [Nat.cast_one, intRamanujanSum_one_right]
    exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq

/-- At `n = 2 ≥ 2` and `N = 3 ≥ 1`, `∏_{k=1}^3 c_2(k) = 1`, whereas the unsigned product
`∏_{p ∈ 2.primeFactors} (1 - p)^{⌊3 / p⌋}` equals `-1`. -/
theorem prod_Icc_intRamanujanSum_two_three_ne_unsigned :
    ∏ k ∈ Finset.Icc (1 : ℕ) 3, intRamanujanSum 2 k ≠
      ∏ p ∈ (2 : ℕ).primeFactors, (1 - (p : ℤ)) ^ (3 / p) := by
  rw [prod_Icc_intRamanujanSum 2 (by decide : 0 < 3), ite_eq_left Nat.prime_two.squarefree,
    ArithmeticFunction.cardDistinctFactors_apply_prime Nat.prime_two,
    Nat.prime_two.primeFactors, Finset.prod_singleton]
  norm_num

/-- Partial sum of integer Ramanujan sums over `1 ≤ k ≤ N` (`0 < n`):
`∑_{k=1}^N c_n(k) = ∑_{d ∣ n} d μ(n / d) ⌊N / d⌋`. -/
theorem sum_Icc_intRamanujanSum_eq_sum_divisors {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, intRamanujanSum n k =
      ∑ d ∈ n.divisors, (d : ℤ) * μ (n / d) * ((N / d : ℕ) : ℤ) := by
  have hterm : ∀ k : ℕ, intRamanujanSum n k =
      ∑ d ∈ n.divisors, if d ∣ k then (d : ℤ) * μ (n / d) else 0 := fun k ↦ by
    have hfilt : n.divisors.filter (· ∣ k) = (Int.gcd (k : ℤ) n).divisors := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Int.gcd_natCast_natCast,
        Nat.dvd_gcd_iff, hn.ne', Nat.gcd_ne_zero_right hn.ne', ne_eq, not_false_eq_true]; tauto
    rw [intRamanujanSum_def, ← hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_Icc_filter_dvd_aux (Nat.pos_of_mem_divisors hd) N]

/-- At a prime power `n = p ^ a` (`p` prime, `a > 0`), the partial sum of Ramanujan sums simplifies
to `p^a ⌊N / p^a⌋ - p^{a-1} ⌊N / p^{a-1}⌋`. -/
theorem sum_Icc_intRamanujanSum_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, intRamanujanSum (p ^ a) k =
      (p ^ a : ℤ) * ((N / p ^ a : ℕ) : ℤ) -
        (p ^ (a - 1) : ℤ) * ((N / p ^ (a - 1) : ℕ) : ℤ) := by
  rcases a with _ | m; · omega
  rw [sum_Icc_intRamanujanSum_eq_sum_divisors (pow_pos hp.pos (m + 1)) N,
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
  · rw [Nat.div_self (pow_pos hp.pos (m + 1)),
      show p ^ (m + 1) / p ^ m = p by rw [pow_succ', Nat.mul_div_cancel _ (pow_pos hp.pos m)],
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
      Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_pow]
    ring
  · intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    rw [Nat.pow_div (by omega) hp.pos,
      ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]; ring

/-- At composite `n = 6 ≥ 2` and `N = 5 ≥ 1`, `∑_{k=1}^5 c_6(k) = -2`, whereas summing the
prime-power differences `p^{v_p(6)} ⌊5 / p^{v_p(6)}⌋ - p^{v_p(6)-1} ⌊5 / p^{v_p(6)-1}⌋` over
`p ∈ 6.primeFactors` gives `-3`. -/
theorem sum_Icc_intRamanujanSum_six_five_ne_sum_primeFactors :
    ∑ k ∈ Finset.Icc (1 : ℕ) 5, intRamanujanSum 6 k ≠
      ∑ p ∈ (6 : ℕ).primeFactors,
        (((p ^ (6 : ℕ).factorization p : ℕ) : ℤ) *
          ((5 / p ^ (6 : ℕ).factorization p : ℕ) : ℤ) -
        ((p ^ ((6 : ℕ).factorization p - 1) : ℕ) : ℤ) *
          ((5 / p ^ ((6 : ℕ).factorization p - 1) : ℕ) : ℤ)) := by
  have hlhs : ∑ k ∈ Finset.Icc (1 : ℕ) 5, intRamanujanSum 6 k = -2 := by
    have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
    have hmu6 : μ 6 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), hmu2, hmu3]
      norm_num
    rw [sum_Icc_intRamanujanSum_eq_sum_divisors (by decide : 0 < 6) 5,
      show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    simp [hmu2, hmu3, hmu6]
  have h6_pf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl
  have hv2 : (6 : ℕ).factorization 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have hv3 : (6 : ℕ).factorization 3 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.prime_three.factorization_self]
  rw [hlhs, h6_pf, Finset.sum_pair (by decide), hv2, hv3]; norm_num

end RamanujanProdAndSumIdentities
end ZMod

/-! ### 5. Closed-Form Matrix Determinant and Trace Corollaries on `monomialSubspace` -/

namespace Complex
open _root_.Complex

/-- Closed-form determinant of `[C_0(n)]_N` (`0 < R`, `0 < N`, `0 < n`), combining
`det_operatorRamanujanTruncMatrix` with `ZMod.prod_Icc_intRamanujanSum`. -/
theorem det_operatorRamanujanTruncMatrix_eq_ite {R : ℝ} (hR : 0 < R) {N n : ℕ} (hN : 0 < N)
    (hn : 0 < n) :
    (operatorRamanujanTruncMatrix hR N n).det =
      if Squarefree n then
        (-1) ^ (N * ω n) * ∏ p ∈ n.primeFactors, (1 - (p : ℂ)) ^ (N / p)
      else 0 := by
  rw [det_operatorRamanujanTruncMatrix hR N hn]
  have h := congrArg (Int.cast (R := ℂ)) (ZMod.prod_Icc_intRamanujanSum n hN)
  simpa only [Int.cast_prod, apply_ite (Int.cast (R := ℂ)), Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_sub, Int.cast_natCast, Int.cast_zero] using h

/-- Divisor Möbius-quotient formula for the trace of `[T_0(n)]_N` (`0 < R`, `0 < n`). -/
theorem trace_coprimeStratumTruncMatrix_eq_sum_divisors {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ}
    (hn : 0 < n) :
    (coprimeStratumTruncMatrix hR N n).trace =
      ∑ r ∈ n.divisors, (μ r : ℂ) * ((N / r : ℕ) : ℂ) := by
  rw [trace_coprimeStratumTruncMatrix hR N hn]
  have h := congrArg (Int.cast (R := ℂ)) (Nat.card_Icc_coprime_eq_sum_divisors_moebius hn N)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] using h

/-- Coprime residue-quotient formula for the trace of `[T_0(n)]_N` (`0 < R`, `0 < n`). -/
theorem trace_coprimeStratumTruncMatrix_eq_sum_coprime_div {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ}
    (hn : 0 < n) :
    (coprimeStratumTruncMatrix hR N n).trace =
      ∑ k ∈ (Finset.Icc 1 n).filter (Nat.Coprime · n), (((N + n - k) / n : ℕ) : ℂ) := by
  rw [trace_coprimeStratumTruncMatrix hR N hn, Nat.card_Icc_coprime_eq_sum_coprime_div hn N,
    Nat.cast_sum]

/-- Divisor Möbius-quotient formula for the trace of `[C_0(n)]_N` (`0 < R`, `0 < n`). -/
theorem trace_operatorRamanujanTruncMatrix_eq_sum_divisors {R : ℝ} (hR : 0 < R) (N : ℕ) {n : ℕ}
    (hn : 0 < n) :
    (operatorRamanujanTruncMatrix hR N n).trace =
      ∑ d ∈ n.divisors, (d : ℂ) * (μ (n / d) : ℂ) * ((N / d : ℕ) : ℂ) := by
  rw [trace_operatorRamanujanTruncMatrix hR N hn]
  have h := congrArg (Int.cast (R := ℂ)) (ZMod.sum_Icc_intRamanujanSum_eq_sum_divisors hn N)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using h

end Complex
end Papers.arxiv_1804_08103
