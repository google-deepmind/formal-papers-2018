module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_02599.QuadCharSums

import Papers.arxiv_1810_02599.QuarticJacobi
import Papers.arxiv_1810_02599.Zeta12Jacobi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cubic, Sextic, and Duodecic Jacobi Sums for arXiv:1810.02599

This module evaluates the cubic Jacobsthal sums $I_3(1), I_3(\alpha^{-1}), I_3(\alpha^{-2})$ and
the exact mod-2 order-12 SLCE coset counts for any prime $q = 1 + 3 \cdot 4^m$ ($m \ge 3$) whose
proper representation $q = x^2 + 4y^2$ satisfies $3 \nmid x$ and $y / 2$ odd, uniformly handling
all three primes $q \in \{193, 769, 12289\}$ of Counterexample 2 (`main.tex:366-376`).
-/

public section

namespace Papers.arxiv_1810_02599

open Finset

/-! ### 5. Cubic, sextic, and duodecic Jacobi sums for primes $q = 1 + 3 \cdot 4^m$ -/

section DuodecicCounterexample

/-- Step 1 (cubic Jacobi sum): for any prime $q = 1 + 3 \cdot 4^m$ ($m \ge 3$), determines the
order-3 coset sums $S_0 = -1$ and $\{S_1, S_2\} = \{2^m, -2^m\}$, together with $I_3(1) = -3$ and
$I_3(\alpha^{-1}) \equiv I_3(\alpha^{-2}) \equiv 0 \pmod 4$. -/
private lemma cubic_data_of_prime_three_four_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {m : ℕ} (hm : 3 ≤ m)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F = 1 + 3 * 4 ^ m) :
    let S : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (j + k * 3) + 1)
    S 0 = -1 ∧
    (S 1 = (2 ^ m : ℤ) ∧ S 2 = -(2 ^ m : ℤ) ∨ S 1 = -(2 ^ m : ℤ) ∧ S 2 = (2 ^ m : ℤ)) ∧
    jacobsthalI 3 (1 : F) = -3 ∧
    jacobsthalI 3 (α ^ 1)⁻¹ ≡ 0 [ZMOD 4] ∧
    jacobsthalI 3 (α ^ 2)⁻¹ ≡ 0 [ZMOD 4] := by
  intro S
  have h4m1 : 4 ^ m = 4 * 4 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2m_sq : (2 ^ m) ^ 2 = 4 ^ m := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8_dvd_2m : 8 ∣ 2 ^ m := by
    refine ⟨2 ^ (m - 3), ?_⟩
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (m - 3) = m by omega]
  have hodd : Odd (Fintype.card F) := ⟨3 * (2 * 4 ^ (m - 1)), by omega⟩
  have hq3 : Fintype.card F = 3 * (4 ^ m) + 1 := by omega
  have hq6 : Fintype.card F = 6 * (2 * 4 ^ (m - 1)) + 1 := by omega
  have hf3_even : Even (4 ^ m) := ⟨2 * 4 ^ (m - 1), by rw [h4m1]; ring⟩
  have hS_sum : S 0 + S 1 + S 2 = -1 := by
    have hsplit := sum_units_powChar_split hα hq3 (r := (1 : Zeta12Int)) (one_pow 3)
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))
    have hlhs : (∑ u : Fˣ, powChar hα ⟨4 ^ m, by omega⟩ (one_pow 3) u *
        (quadraticChar F ((u : F) + 1) : Zeta12Int)) = ((-1 : ℤ) : Zeta12Int) := by
      simp_rw [z12_powChar_one, one_mul, ← Int.cast_sum]
      have hbij : ∑ u : Fˣ, quadraticChar F ((u : F) + 1) =
          ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F (u + 1) := by
        refine Finset.sum_bij (fun u _ ↦ (u : F)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, sum_quadraticChar_erase_zero_add_one hodd]
    rw [hlhs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    simp only [one_pow, one_mul, ← Int.cast_sum] at hsplit
    have hc0 := congrArg Zeta12Int.c0 hsplit
    rw [z12_intCast_c0, z12_sum3_one_c0] at hc0
    exact hc0.symm
  let ψ3 : Fˣ →* Zeta12Int := powChar hα ⟨4 ^ m, by omega⟩ omega3_pow_three
  have hψ3_unit : ∀ u : Fˣ, ψ3 u * Zeta12Int.conj (ψ3 u) = 1 := by
    intro u
    obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
    have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
    rw [hu, powChar_pow, map_pow, ← mul_pow, omega3_mul_conj, one_pow]
  have hψ3_sum1 : ∑ u : Fˣ, ψ3 u = 0 := by
    have h := sum_units_powChar_split hα hq3 omega3_pow_three (fun _ ↦ (1 : Zeta12Int))
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [h, ← Finset.sum_mul, zeta12_sum_range_three_omega, zero_mul]
  have hψ3_sumη : ∑ u : Fˣ, ψ3 u * (quadraticChar F (u : F) : Zeta12Int) = 0 := by
    have hω6 : omega3 ^ 6 = 1 := z12_omega3_pow_six
    have hψ3_eq : ψ3 = powChar hα ⟨2 * 4 ^ (m - 1), by omega⟩ hω6 := by
      refine MonoidHom.ext fun u ↦ ?_
      obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
      have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
      rw [hu]; simp only [ψ3, powChar_pow]
    rw [hψ3_eq, sum_units_powChar_split hα hq6 hω6 (fun u ↦ (quadraticChar F u : Zeta12Int))]
    have hinner : ∀ j < 6, ∑ k ∈ Finset.range (2 * 4 ^ (m - 1)),
        (quadraticChar F (α ^ (j + k * 6)) : Zeta12Int) =
        ((2 * 4 ^ (m - 1) : ℕ) : Zeta12Int) * (-1 : Zeta12Int) ^ j := by
      intro j _
      have hterm : ∀ k ∈ Finset.range (2 * 4 ^ (m - 1)),
          (quadraticChar F (α ^ (j + k * 6)) : Zeta12Int) = (-1 : Zeta12Int) ^ j := by
        intro k _
        rw [quadraticChar_pow_primitiveRoot hα hodd, pow_add, mul_comm k 6, pow_mul]
        have h6 : (-1 : ℤ) ^ 6 = 1 := by decide
        rw [h6, one_pow, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrew : ∀ j ∈ Finset.range 6,
        omega3 ^ j * ∑ k ∈ Finset.range (2 * 4 ^ (m - 1)),
          (quadraticChar F (α ^ (j + k * 6)) : Zeta12Int) =
        ((2 * 4 ^ (m - 1) : ℕ) : Zeta12Int) * (omega3 * (-1 : Zeta12Int)) ^ j := by
      intro j hj
      rw [hinner j (Finset.mem_range.mp hj), mul_pow]
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, zeta12_sum_range_six_neg_omega, mul_zero]
  have hJ3_split : (∑ u : Fˣ, ψ3 u * (quadraticChar F ((u : F) + 1) : Zeta12Int)) =
      ⟨S 0 - S 1, 0, S 1 - S 2, 0⟩ := by
    rw [sum_units_powChar_split hα hq3 omega3_pow_three
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [← Int.cast_sum]
    exact z12_sum3_omega3 (S 0) (S 1) (S 2)
  have hnorm3 := jacobiSum_mul_conj_eq_card hodd ψ3 hψ3_unit hψ3_sum1 hψ3_sumη
  rw [hJ3_split] at hnorm3
  have hnorm3_eq : (S 0 - S 1) ^ 2 + (S 0 - S 1) * (S 1 - S 2) + (S 1 - S 2) ^ 2 =
      (Fintype.card F : ℤ) := by
    have hc := congrArg Zeta12Int.c0 hnorm3
    rw [z12_mul_conj_eisenstein_c0, z12_natCast_c0] at hc
    exact hc
  have h4q_eq : 4 * (Fintype.card F : ℤ) = (3 * S 0 + 1) ^ 2 + 3 * (S 1 - S 2) ^ 2 := by
    have hring : 4 * ((S 0 - S 1) ^ 2 + (S 0 - S 1) * (S 1 - S 2) + (S 1 - S 2) ^ 2) =
        (2 * S 0 - S 1 - S 2) ^ 2 + 3 * (S 1 - S 2) ^ 2 := by ring
    have h2S0 : 2 * S 0 - S 1 - S 2 = 3 * S 0 + 1 := by linarith
    rw [h2S0] at hring
    linarith
  have hS0_odd : S 0 % 2 = 1 := by
    have h0 := coset_sum_quadraticChar_eq hα hq3 hf3_even (j := 0) (by omega)
    simp only [↓reduceIte] at h0
    change S 0 = ((4 ^ m : ℕ) : ℤ) - 1 - 2 * (cosetNegCount α 3 (4 ^ m) 0 : ℤ) at h0
    obtain ⟨r, hr⟩ := hf3_even
    omega
  have h3S0_even : (3 * S 0 + 1) % 2 = 0 := by omega
  have hS12_even : (S 1 - S 2) % 2 = 0 := by
    by_contra hne
    have h1 : (3 * S 0 + 1) ^ 2 % 4 = 0 := by
      have : 3 * S 0 + 1 = 2 * ((3 * S 0 + 1) / 2) := by omega
      rw [this]; ring_nf; omega
    have h2 : (S 1 - S 2) ^ 2 % 4 = 1 := by
      have : S 1 - S 2 = 2 * ((S 1 - S 2) / 2) + 1 := by omega
      rw [this]; ring_nf; omega
    omega
  have hq_three : (Fintype.card F : ℤ) =
      ((3 * S 0 + 1) / 2) ^ 2 + 3 * ((S 1 - S 2) / 2) ^ 2 := by
    have hA : 3 * S 0 + 1 = 2 * ((3 * S 0 + 1) / 2) := by omega
    have hB : S 1 - S 2 = 2 * ((S 1 - S 2) / 2) := by omega
    rw [hA, hB] at h4q_eq
    linarith
  have hq_three' : (Fintype.card F : ℤ) = 1 ^ 2 + 3 * ((2 : ℤ) ^ m) ^ 2 := by
    have hcast : (Fintype.card F : ℤ) = 1 + 3 * ((4 ^ m : ℕ) : ℤ) := by omega
    have hsq : ((4 ^ m : ℕ) : ℤ) = ((2 : ℤ) ^ m) ^ 2 := by
      rw [← h2m_sq]; push_cast; ring
    rw [hcast, hsq]; ring
  have hq_gt3 : 3 < Fintype.card F := by
    have : 64 ≤ 4 ^ m := calc
      64 = 4 ^ 3 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  have ⟨habsA, habsB⟩ := brahmagupta_three_unique hp hq_gt3 hq_three hq_three'
  have hS0_val : S 0 = -1 := by
    rw [abs_one] at habsA
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habsA with h1 | hm1 <;> omega
  have hS12_abs : S 1 = (2 ^ m : ℤ) ∧ S 2 = -(2 ^ m : ℤ) ∨
      S 1 = -(2 ^ m : ℤ) ∧ S 2 = (2 ^ m : ℤ) := by
    have hpos : (0 : ℤ) ≤ (2 ^ m : ℤ) := by positivity
    rw [abs_of_nonneg hpos] at habsB
    rcases abs_eq hpos |>.mp habsB with h1 | hm1
    · left; omega
    · right; omega
  have hI3_formula : ∀ t < 3, jacobsthalI 3 ((α ^ t)⁻¹) = 3 * (-1) ^ t * S t := by
    intro t ht
    have hα0 : α ≠ 0 := primitiveRoot_ne_zero hα
    have hpow_ne : α ^ t ≠ 0 := pow_ne_zero t hα0
    have hbij : jacobsthalI 3 (α ^ t)⁻¹ =
        ∑ n ∈ Finset.range (3 * 4 ^ m), quadraticChar F ((α ^ n) ^ 3 + (α ^ t)⁻¹) := by
      rw [jacobsthalI_eq_sum]
      symm
      refine Finset.sum_bij (fun n _ ↦ α ^ n) ?_ ?_ ?_ ?_
      · intro n _; exact Finset.mem_erase.mpr ⟨pow_ne_zero n hα0, Finset.mem_univ _⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        exact primitiveRoot_pow_inj hα (by rw [Finset.mem_range] at hn₁; omega)
          (by rw [Finset.mem_range] at hn₂; omega) heq
      · intro u hu
        obtain ⟨n, hn, rfl⟩ := primitiveRoot_exists_pow_eq hα (Finset.mem_erase.mp hu).1
        exact ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hcard_split : Finset.range (3 * 4 ^ m) =
        (Finset.range 3 ×ˢ Finset.range (4 ^ m)).image (fun p ↦ p.1 * 4 ^ m + p.2) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
      constructor
      · intro hn
        have hf3pos : 0 < 4 ^ m := Nat.pow_pos (by omega)
        refine ⟨n / 4 ^ m, n % 4 ^ m, ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hn),
          Nat.mod_lt n hf3pos⟩, ?_⟩
        have := Nat.div_add_mod n (4 ^ m); rw [mul_comm (n / 4 ^ m) (4 ^ m)]; omega
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        have ha1 : a + 1 ≤ 3 := ha
        calc a * 4 ^ m + b < a * 4 ^ m + 4 ^ m := Nat.add_lt_add_left hb _
          _ = (a + 1) * 4 ^ m := by ring
          _ ≤ 3 * 4 ^ m := Nat.mul_le_mul_right (4 ^ m) ha1
    rw [hcard_split, Finset.sum_image, Finset.sum_product]
    · have hinner : ∀ a ∈ Finset.range 3,
          ∑ b ∈ Finset.range (4 ^ m), quadraticChar F ((α ^ (a * 4 ^ m + b)) ^ 3 + (α ^ t)⁻¹) =
            (-1) ^ t * S t := by
        intro a _
        dsimp only [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcube : (α ^ (a * 4 ^ m + b)) ^ 3 = α ^ (b * 3) := by
          rw [← pow_mul]
          have hq_sub : Fintype.card F - 1 = 3 * 4 ^ m := by omega
          have hexp : (a * 4 ^ m + b) * 3 = (Fintype.card F - 1) * a + b * 3 := by
            rw [hq_sub]; ring
          rw [hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
        rw [hcube]
        have hfac : α ^ (b * 3) + (α ^ t)⁻¹ = (α ^ t)⁻¹ * (α ^ (t + b * 3) + 1) := by
          rw [mul_add, pow_add, inv_mul_cancel_left₀ hpow_ne, mul_one]
        have hη_inv : quadraticChar F (α ^ t)⁻¹ = quadraticChar F (α ^ t) := by
          have h1 : quadraticChar F (α ^ t) * quadraticChar F (α ^ t)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hpow_ne, map_one]
          rcases quadraticChar_dichotomy hpow_ne with h | h <;> rw [h] at h1 ⊢ <;> omega
        rw [hfac, map_mul, hη_inv, quadraticChar_pow_primitiveRoot hα hodd]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
      have hb : b₁ = b₂ := by
        have h1 : (a₁ * 4 ^ m + b₁) % 4 ^ m = b₁ := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₁.2]
        have h2 : (a₂ * 4 ^ m + b₂) % 4 ^ m = b₂ := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₂.2]
        rw [← h1, ← h2, heq]
      subst hb
      have hf3pos : 0 < 4 ^ m := Nat.pow_pos (by omega)
      have ha : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right hf3pos (by omega)
      rw [ha]
  have hI3_1 : jacobsthalI 3 (1 : F) = -3 := by
    have h0 := hI3_formula 0 (by omega)
    simp only [pow_zero, inv_one, mul_one, hS0_val] at h0
    linarith
  obtain ⟨k8, hk8⟩ := h8_dvd_2m
  have hk8' : (2 : ℤ) ^ m = 8 * (k8 : ℤ) := by exact_mod_cast hk8
  have hI3_m1 : jacobsthalI 3 (α ^ 1)⁻¹ ≡ 0 [ZMOD 4] := by
    rw [Int.modEq_zero_iff_dvd, hI3_formula 1 (by omega)]
    rcases hS12_abs with ⟨hS1, _⟩ | ⟨hS1, _⟩
    · rw [hS1, hk8']; refine ⟨-6 * (k8 : ℤ), by ring⟩
    · rw [hS1, hk8']; refine ⟨6 * (k8 : ℤ), by ring⟩
  have hI3_m2 : jacobsthalI 3 (α ^ 2)⁻¹ ≡ 0 [ZMOD 4] := by
    rw [Int.modEq_zero_iff_dvd, hI3_formula 2 (by omega)]
    rcases hS12_abs with ⟨_, hS2⟩ | ⟨_, hS2⟩
    · rw [hS2, hk8']; refine ⟨-6 * (k8 : ℤ), by ring⟩
    · rw [hS2, hk8']; refine ⟨6 * (k8 : ℤ), by ring⟩
  exact ⟨hS0_val, hS12_abs, hI3_1, hI3_m1, hI3_m2⟩

/-- Step 2 (sextic coset sums): for $q = 1 + 3 \cdot 4^m$ ($m \ge 3$), resolves all six order-6
coset sums $T_0, \dots, T_5$ and proves every order-6 SLCE coset count is even. -/
private lemma sextic_data_of_prime_three_four_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {m : ℕ} (hm : 3 ≤ m)
    (hq : Fintype.card F = 1 + 3 * 4 ^ m)
    (hS0 : ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (0 + k * 3) + 1) = -1)
    (hS12 : (∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (1 + k * 3) + 1) = (2 ^ m : ℤ) ∧
             ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (2 + k * 3) + 1) = -(2 ^ m : ℤ)) ∨
            (∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (1 + k * 3) + 1) = -(2 ^ m : ℤ) ∧
             ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (2 + k * 3) + 1) = (2 ^ m : ℤ))) :
    let f6 : ℕ := 2 * 4 ^ (m - 1)
    let T : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range f6, quadraticChar F (α ^ (j + k * 6) + 1)
    T 0 = -1 ∧ T 2 = 0 ∧ T 3 = 0 ∧ T 4 = 0 ∧
    (8 : ℤ) ∣ T 1 ∧ (8 : ℤ) ∣ T 5 ∧
    ∀ j < 6, Even (cosetNegCount α 6 f6 j) := by
  intro f6 T
  have h4m1 : 4 ^ m = 4 * 4 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h4m2 : 4 ^ (m - 1) = 4 * 4 ^ (m - 2) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have h8_dvd_2m : 8 ∣ 2 ^ m := by
    refine ⟨2 ^ (m - 3), ?_⟩
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (m - 3) = m by omega]
  have hodd : Odd (Fintype.card F) := ⟨3 * (2 * 4 ^ (m - 1)), by omega⟩
  have hq6 : Fintype.card F = 6 * f6 + 1 := by dsimp only [f6]; omega
  have hf6_even : Even f6 := ⟨4 ^ (m - 1), by dsimp only [f6]; ring⟩
  have hS_eq : ∀ j, ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (j + k * 3) + 1) =
      T j + T (j + 3) := fun j ↦ by
    have hf3_eq : 4 ^ m = 2 * f6 := by dsimp only [f6]; omega
    simpa [T, hf3_eq] using coset_sum_split_two α 3 f6 j
  have hT_neg : ∀ j, 0 < j → j < 6 → T j = (-1) ^ j * T (6 - j) := fun j _ hj6 ↦
    coset_sum_quadraticChar_neg_index hα hq6 ⟨3, rfl⟩ hf6_even hj6
  have hT15 : T 1 = -T 5 := by simpa using hT_neg 1 (by omega) (by omega)
  have hT24 : T 2 = T 4 := by simpa using hT_neg 2 (by omega) (by omega)
  have hT3 : T 3 = 0 := by
    have := hT_neg 3 (by omega) (by omega)
    simp at this; omega
  have hT_alt : T 0 - T 1 + T 2 - T 3 + T 4 - T 5 = -1 := by
    have hneg1 : (-1 : Zeta12Int) ^ 6 = 1 := z12_neg_one_pow_six
    have hsplit := sum_units_powChar_split hα hq6 (r := (-1 : Zeta12Int)) hneg1
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))
    have hη_char : ∀ u : Fˣ, powChar hα ⟨f6, by omega⟩ hneg1 u =
        (quadraticChar F (u : F) : Zeta12Int) := by
      intro u
      obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
      have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
      rw [hu, powChar_pow, Units.val_pow_eq_pow_val, Units.val_mk0,
        quadraticChar_pow_primitiveRoot hα hodd]; simp
    simp_rw [hη_char] at hsplit
    have hlhs : (∑ u : Fˣ, (quadraticChar F (u : F) : Zeta12Int) *
        (quadraticChar F ((u : F) + 1) : Zeta12Int)) = ((-1 : ℤ) : Zeta12Int) := by
      simp_rw [← Int.cast_mul, ← Int.cast_sum]
      have hbij : ∑ u : Fˣ, quadraticChar F (u : F) * quadraticChar F ((u : F) + 1) =
          ∑ u ∈ (Finset.univ : Finset F).erase 0, quadraticChar F u * quadraticChar F (u + 1) := by
        refine Finset.sum_bij (fun u _ ↦ (u : F)) ?_ ?_ ?_ ?_
        · intro u _; exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h; exact Units.ext h
        · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij, sum_quadraticChar_mul_add_one hodd]
    rw [hlhs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    simp only [← Int.cast_sum] at hsplit
    have hc0 := congrArg Zeta12Int.c0 hsplit
    rw [z12_intCast_c0, z12_sum6_neg_one_c0] at hc0
    exact hc0.symm
  have hT0 : T 0 = -1 := by have := hS_eq 0; linarith
  have hT4 : T 4 = 0 := by linarith
  have hT2 : T 2 = 0 := by linarith
  have hT1_eq : T 1 = ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (1 + k * 3) + 1) := by
    have := hS_eq 1; linarith
  have hT5_eq : T 5 = ∑ k ∈ Finset.range (4 ^ m), quadraticChar F (α ^ (2 + k * 3) + 1) := by
    have := hS_eq 2; linarith
  obtain ⟨k8, hk8⟩ := h8_dvd_2m
  have h2m_8 : (8 : ℤ) ∣ (2 : ℤ) ^ m := ⟨(k8 : ℤ), by exact_mod_cast hk8⟩
  have hT1_8 : (8 : ℤ) ∣ T 1 := by
    rw [hT1_eq]
    rcases hS12 with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact h2m_8
    · rw [h1]; exact dvd_neg.mpr h2m_8
  have hT5_8 : (8 : ℤ) ∣ T 5 := by
    rw [hT5_eq]
    rcases hS12 with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact dvd_neg.mpr h2m_8
    · rw [h2]; exact h2m_8
  refine ⟨hT0, hT2, hT3, hT4, hT1_8, hT5_8, ?_⟩
  intro j hj
  have hcj := coset_sum_quadraticChar_eq hα hq6 hf6_even hj
  change T j = (f6 : ℤ) - (if j = 0 then 1 else 0) - 2 * (cosetNegCount α 6 f6 j : ℤ) at hcj
  have hf6_4 : (f6 : ℤ) % 4 = 0 := by
    have : f6 = 8 * 4 ^ (m - 2) := by dsimp only [f6]; rw [h4m2]; ring
    omega
  obtain ⟨t1, ht1⟩ := hT1_8
  obtain ⟨t5, ht5⟩ := hT5_8
  have h4_dvd_2b : (2 * (cosetNegCount α 6 f6 j : ℤ)) % 4 = 0 := by
    interval_cases j
    · simp only [↓reduceIte] at hcj; omega
    · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcj; omega
    · simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcj; omega
    · simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcj; omega
    · simp only [show (4 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcj; omega
    · simp only [show (5 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcj; omega
  exact ⟨cosetNegCount α 6 f6 j / 2, by omega⟩

/-- Step 3 (duodecic vs. quartic Jacobi sums): for a prime $q = 1 + 3 \cdot 4^m$ ($m \ge 3$)
with proper representation $q = x^2 + 4y^2$ satisfying $3 \nmid x$ and $y/2$ odd, resolves the
antisymmetric order-12 combinations $E_j = U_j - U_{j+6}$ modulo $8$. -/
private lemma duodecic_antisym_of_prime_three_four_pow {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {m : ℕ} (hm : 3 ≤ m)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F = 1 + 3 * 4 ^ m)
    {x y : ℤ} (hrep : IsProperRep (Fintype.card F) x y) (h3x : ¬ (3 : ℤ) ∣ x)
    (hy_odd : Odd (y / 2))
    (hT2 : ∑ k ∈ Finset.range (2 * 4 ^ (m - 1)), quadraticChar F (α ^ (2 + k * 6) + 1) = 0) :
    let f12 : ℕ := 4 ^ (m - 1)
    let U : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range f12, quadraticChar F (α ^ (j + k * 12) + 1)
    let E : ℕ → ℤ := fun j ↦ U j - U (j + 6)
    ∃ x₀ y₀ : ℤ,
      x₀ % 8 = 1 ∧
      Even y₀ ∧
      Odd (y₀ / 2) ∧
      E 0 = -x₀ ∧
      E 2 = 0 ∧
      E 4 = 0 ∧
      E 5 = E 1 ∧
      (8 : ℤ) ∣ E 1 ∧
      2 * E 1 - E 3 = 2 * y₀ := by
  intro f12 U E
  have h4m1 : 4 ^ m = 4 * 4 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h4m2 : 4 ^ (m - 1) = 4 * 4 ^ (m - 2) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  have hodd : Odd (Fintype.card F) := ⟨3 * (2 * 4 ^ (m - 1)), by omega⟩
  have hq12 : Fintype.card F = 12 * f12 + 1 := by dsimp only [f12]; omega
  have hq8 : Fintype.card F = 8 * (3 * 2 * 4 ^ (m - 2)) + 1 := by omega
  have hq4' : Fintype.card F = 4 * (2 * (3 * 2 * 4 ^ (m - 2))) + 1 := by omega
  have hf12_even : Even f12 := ⟨2 * 4 ^ (m - 2), by dsimp only [f12]; rw [h4m2]; ring⟩
  have h2f_ev : Even (2 * (3 * 2 * 4 ^ (m - 2))) := ⟨3 * 2 * 4 ^ (m - 2), by ring⟩
  have hU_neg : ∀ j, 0 < j → j < 12 → U j = (-1) ^ j * U (12 - j) := fun j _ hj12 ↦
    coset_sum_quadraticChar_neg_index hα hq12 ⟨6, rfl⟩ hf12_even hj12
  have hE5 : E 5 = E 1 := by
    have h1 := hU_neg 1 (by omega) (by omega)
    have h5 := hU_neg 5 (by omega) (by omega)
    simp only [show 12 - 1 = 11 by omega, show 12 - 5 = 7 by omega] at h1 h5
    dsimp only [E]; norm_num at h1 h5; linarith
  have hE4 : E 4 = -E 2 := by
    have h2 := hU_neg 2 (by omega) (by omega)
    have h4 := hU_neg 4 (by omega) (by omega)
    simp only [show 12 - 2 = 10 by omega, show 12 - 4 = 8 by omega] at h2 h4
    dsimp only [E]; norm_num at h2 h4; linarith
  let ψ12 : Fˣ →* Zeta12Int := powChar hα ⟨f12, by omega⟩ zeta12_pow_twelve
  have hψ12_unit : ∀ u : Fˣ, ψ12 u * Zeta12Int.conj (ψ12 u) = 1 := by
    intro u
    obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
    have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
    rw [hu, powChar_pow, map_pow, ← mul_pow, zeta12_mul_conj, one_pow]
  have hψ12_sum1 : ∑ u : Fˣ, ψ12 u = 0 := by
    have h := sum_units_powChar_split hα hq12 zeta12_pow_twelve (fun _ ↦ (1 : Zeta12Int))
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [h, ← Finset.sum_mul, zeta12_sum_range_twelve_zeta, zero_mul]
  have hψ12_sumη : ∑ u : Fˣ, ψ12 u * (quadraticChar F (u : F) : Zeta12Int) = 0 := by
    have h := sum_units_powChar_split hα hq12 zeta12_pow_twelve
      (fun u ↦ (quadraticChar F u : Zeta12Int))
    rw [h]
    have hinner : ∀ j < 12, ∑ k ∈ Finset.range f12,
        (quadraticChar F (α ^ (j + k * 12)) : Zeta12Int) =
        (f12 : Zeta12Int) * (-1 : Zeta12Int) ^ j := by
      intro j _
      have hterm : ∀ k ∈ Finset.range f12,
          (quadraticChar F (α ^ (j + k * 12)) : Zeta12Int) = (-1 : Zeta12Int) ^ j := by
        intro k _
        rw [quadraticChar_pow_primitiveRoot hα hodd, pow_add, mul_comm k 12, pow_mul]
        have h12 : (-1 : ℤ) ^ 12 = 1 := by decide
        rw [h12, one_pow, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrew : ∀ j ∈ Finset.range 12,
        zeta12 ^ j * ∑ k ∈ Finset.range f12,
          (quadraticChar F (α ^ (j + k * 12)) : Zeta12Int) =
        (f12 : Zeta12Int) * (zeta12 * (-1 : Zeta12Int)) ^ j := by
      intro j hj
      rw [hinner j (Finset.mem_range.mp hj), mul_pow]
      ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, zeta12_sum_range_twelve_neg_zeta, mul_zero]
  have hJ12_split : (∑ u : Fˣ, ψ12 u * (quadraticChar F ((u : F) + 1) : Zeta12Int)) =
      ⟨E 0 + E 2, 0, 0, E 1 + E 3⟩ := by
    rw [sum_units_powChar_split hα hq12 zeta12_pow_twelve
      (fun u ↦ (quadraticChar F (u + 1) : Zeta12Int))]
    simp only [← Int.cast_sum]
    have hsum12 : ∑ j ∈ Finset.range 12, zeta12 ^ j * (U j : Zeta12Int) =
        ∑ j ∈ Finset.range 6, zeta12 ^ j * (E j : Zeta12Int) := by
      rw [show (12 : ℕ) = 6 + 6 by rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 6 j, pow_add, z12_zeta12_pow_six]
      dsimp only [E]
      push_cast
      ring
    change ∑ j ∈ Finset.range 12, zeta12 ^ j * (U j : Zeta12Int) = _
    rw [hsum12, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hE4, hE5]
    exact z12_sum6_zeta12 (E 0) (E 1) (E 2) (E 3)
  have hnorm12 := jacobiSum_mul_conj_eq_card hodd ψ12 hψ12_unit hψ12_sum1 hψ12_sumη
  rw [hJ12_split] at hnorm12
  have hcd_sq : (E 0 + E 2) ^ 2 + (E 1 + E 3) ^ 2 = (Fintype.card F : ℤ) := by
    have hc := congrArg Zeta12Int.c0 hnorm12
    rw [z12_mul_conj_gauss_c0, z12_natCast_c0] at hc
    exact hc
  obtain ⟨x₀, y₀, hq_rep0, hx₀_mod4, hy₀_even, ha0_0, ha2_0, ha1_0, ha3_0, _, _, huniq⟩ :=
    quartic_coset_counts_of_mod_eight hα hq8
  have ⟨hx_eq, hy_eq⟩ := huniq x y hrep
  have h3x₀ : ¬ (3 : ℤ) ∣ x₀ := by rwa [← hx_eq]
  have hy₀_odd : Odd (y₀ / 2) := by
    rcases hy_eq with rfl | rfl
    · exact hy_odd
    · obtain ⟨k, hk⟩ := hy_odd
      obtain ⟨r, hr⟩ := hy₀_even
      exact ⟨-k - 1, by omega⟩
  have hJ4_eq : E 0 - 2 * E 2 = -x₀ ∧ 2 * E 1 - E 3 = 2 * y₀ := by
    have h4f : 2 * (3 * 2 * 4 ^ (m - 2)) = 3 * f12 := by
      dsimp only [f12]; rw [h4m2]; ring
    have hsplit4 : ∀ j < 4,
        ∑ k ∈ Finset.range (2 * (3 * 2 * 4 ^ (m - 2))),
          quadraticChar F (α ^ (j + k * 4) + 1) = U j + U (j + 4) + U (j + 8) := by
      intro j _
      rw [h4f]
      have hcard3 : Finset.range (3 * f12) =
          (Finset.range 3 ×ˢ Finset.range f12).image (fun p ↦ p.1 + p.2 * 3) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
        constructor
        · intro hn; refine ⟨n % 3, n / 3, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; omega
      rw [hcard3, Finset.sum_image, Finset.sum_product, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      · dsimp only [U]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
          · refine Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
        · refine Finset.sum_congr rfl fun k _ ↦ by congr 2; ring
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
        ext <;> omega
    have hS4_0 := hsplit4 0 (by omega)
    have hS4_1 := hsplit4 1 (by omega)
    have hS4_2 := hsplit4 2 (by omega)
    have hS4_3 := hsplit4 3 (by omega)
    have hc0 := coset_sum_quadraticChar_eq hα hq4' h2f_ev (j := 0) (by omega)
    have hc1 := coset_sum_quadraticChar_eq hα hq4' h2f_ev (j := 1) (by omega)
    have hc2 := coset_sum_quadraticChar_eq hα hq4' h2f_ev (j := 2) (by omega)
    have hc3 := coset_sum_quadraticChar_eq hα hq4' h2f_ev (j := 3) (by omega)
    simp only [↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (3 : ℕ) ≠ 0 by omega] at hc0 hc1 hc2 hc3
    have hS02_x : (U 0 + U 4 + U 8) - (U 2 + U 6 + U 10) = -x₀ := by
      rw [← hS4_0, ← hS4_2, hc0, hc2, ha0_0, ha2_0]
      omega
    have hS13_y : (U 1 + U 5 + U 9) - (U 3 + U 7 + U 11) = 2 * y₀ := by
      rw [← hS4_1, ← hS4_3, hc1, hc3, ha1_0, ha3_0]
      obtain ⟨r, hr⟩ := hy₀_even
      omega
    have hE02_rel : (U 0 + U 4 + U 8) - (U 2 + U 6 + U 10) = E 0 - 2 * E 2 := by
      dsimp only [E] at hE4 ⊢; linarith
    have hE13_rel : (U 1 + U 5 + U 9) - (U 3 + U 7 + U 11) = 2 * E 1 - E 3 := by
      dsimp only [E] at hE5 ⊢; linarith
    exact ⟨by linarith, by linarith⟩
  set c : ℤ := E 0 + E 2
  set d : ℤ := E 1 + E 3
  have hbrah := brahmagupta_one_unique hp hcd_sq.symm
    (by linarith : (Fintype.card F : ℤ) = x₀ ^ 2 + (2 * y₀) ^ 2)
  have hE2_even : E 2 % 2 = 0 := by
    have hsplit2 : U 2 + U 8 = 0 := by
      have h := coset_sum_split_two α 6 f12 2
      rw [hT2] at h
      simpa [U] using h.symm
    have hE2_def : E 2 = U 2 - U 8 := rfl
    omega
  have hc_odd : c % 2 = 1 := by
    have : c + x₀ = 3 * E 2 := by linarith [hJ4_eq.1]
    omega
  have hc_abs : |c| = |x₀| ∧ |d| = |2 * y₀| := by
    rcases hbrah with h | ⟨hc2y, _⟩
    · exact h
    · exfalso
      rcases abs_eq_abs.mp hc2y with h | h <;> omega
  have hc_eq : c = -x₀ := by
    rcases abs_eq_abs.mp hc_abs.1 with hpos | hneg
    · exfalso
      have h3c : 3 * E 2 = 2 * x₀ := by linarith [hJ4_eq.1]
      exact h3x₀ ⟨E 2 / 2, by omega⟩
    · exact hneg
  have hE2_zero : E 2 = 0 := by linarith [hJ4_eq.1]
  have hE4_zero : E 4 = 0 := by linarith
  have hE0_eq : E 0 = -x₀ := by linarith
  have h8_dvd_E1 : (8 : ℤ) ∣ E 1 := by
    have h3E1 : 3 * E 1 = d + 2 * y₀ := by linarith [hJ4_eq.2]
    rcases abs_eq_abs.mp hc_abs.2 with hd_pos | hd_neg
    · have h3y : 3 * E 1 = 4 * y₀ := by linarith
      obtain ⟨r, hr⟩ := hy₀_even
      have h3r : (3 : ℤ) ∣ r := ⟨(E 1 - 2 * r) / 2, by omega⟩
      obtain ⟨s, hs⟩ := h3r
      exact ⟨s, by omega⟩
    · exact ⟨0, by linarith⟩
  have hx₀_mod8 : x₀ % 8 = 1 := by
    obtain ⟨r, hr⟩ := hy₀_even
    set k : ℤ := (x₀ - 1) / 4
    have hk : x₀ = 1 + 4 * k := by omega
    have h16_4m : (16 : ℤ) ∣ (4 ^ m : ℕ) := by
      refine ⟨(4 ^ (m - 2) : ℕ), ?_⟩
      exact_mod_cast (by rw [h4m1, h4m2]; ring : 4 ^ m = 16 * 4 ^ (m - 2))
    obtain ⟨w, hw⟩ := h16_4m
    have hq16 : (Fintype.card F : ℤ) = 1 + 48 * w := by omega
    have heq16 : 1 + 48 * w = (1 + 4 * k) ^ 2 + 4 * (r + r) ^ 2 := by
      rw [← hq16, hq_rep0, ← hk, ← hr]
    have hk_even : k % 2 = 0 := by
      set M : ℤ := 3 * w - k ^ 2 - r ^ 2
      have : 8 * k = 16 * M := by dsimp only [M]; linarith
      omega
    omega
  exact ⟨x₀, y₀, hx₀_mod8, hy₀_even, hy₀_odd, hE0_eq, hE2_zero, hE4_zero, hE5, h8_dvd_E1, hJ4_eq.2⟩

/-- For any finite field of prime cardinality $q = 1 + 3 \cdot 4^m$ ($m \ge 3$) with proper
representation $q = x^2 + 4y^2$ satisfying $3 \nmid x$ and $y / 2$ odd, we determine:
1. $I_3(1) = -3$,
2. $I_3(\alpha^{-1}) \equiv I_3(\alpha^{-2}) \equiv 0 \pmod 4$, and
3. the exact mod-2 order-12 coset counts, giving `foldedPoly α 12 (4 ^ (m - 1)) = X ^ 3 + X ^ 9`. -/
theorem duodecic_data_of_prime_three_four_pow {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {m : ℕ} (hm : 3 ≤ m)
    (hp : (Fintype.card F).Prime) (hq : Fintype.card F = 1 + 3 * 4 ^ m)
    {x y : ℤ} (hrep : IsProperRep (Fintype.card F) x y) (h3x : ¬ (3 : ℤ) ∣ x)
    (hy_odd : Odd (y / 2)) :
    jacobsthalI 3 (1 : F) = -3 ∧
    jacobsthalI 3 (α ^ 1)⁻¹ ≡ 0 [ZMOD 4] ∧
    jacobsthalI 3 (α ^ 2)⁻¹ ≡ 0 [ZMOD 4] ∧
    ∀ j < 12, (cosetNegCount α 12 (4 ^ (m - 1)) j : ZMod 2) =
      if j = 3 ∨ j = 9 then 1 else 0 := by
  have h4m1 : 4 ^ m = 4 * 4 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h4m2 : 4 ^ (m - 1) = 4 * 4 ^ (m - 2) := by
    rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
  set f12 : ℕ := 4 ^ (m - 1)
  have hq12 : Fintype.card F = 12 * f12 + 1 := by omega
  have hf12_even : Even f12 := ⟨2 * 4 ^ (m - 2), by rw [h4m2]; ring⟩
  obtain ⟨hS0, hS12, hI3_1, hI3_m1, hI3_m2⟩ := cubic_data_of_prime_three_four_pow hα hm hp hq
  obtain ⟨hT0, hT2, hT3, hT4, hT1_8, hT5_8, hb6_even⟩ :=
    sextic_data_of_prime_three_four_pow hα hm hq hS0 hS12
  obtain ⟨x₀, y₀, hx₀_mod8, hy₀_even, hy₀_odd, hE0_eq, hE2_zero, hE4_zero, hE5, h8_dvd_E1,
    hE13_eq⟩ := duodecic_antisym_of_prime_three_four_pow hα hm hp hq hrep h3x hy_odd hT2
  refine ⟨hI3_1, hI3_m1, hI3_m2, ?_⟩
  let U : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range f12, quadraticChar F (α ^ (j + k * 12) + 1)
  let T : ℕ → ℤ := fun j ↦ ∑ k ∈ Finset.range (2 * f12), quadraticChar F (α ^ (j + k * 6) + 1)
  let E : ℕ → ℤ := fun j ↦ U j - U (j + 6)
  change T 0 = -1 at hT0
  change T 2 = 0 at hT2
  change T 3 = 0 at hT3
  change T 4 = 0 at hT4
  change (8 : ℤ) ∣ T 1 at hT1_8
  change (8 : ℤ) ∣ T 5 at hT5_8
  change E 0 = -x₀ at hE0_eq
  change E 2 = 0 at hE2_zero
  change E 4 = 0 at hE4_zero
  change E 5 = E 1 at hE5
  change (8 : ℤ) ∣ E 1 at h8_dvd_E1
  change 2 * E 1 - E 3 = 2 * y₀ at hE13_eq
  have h2U : ∀ j, 2 * U j = T j + E j := fun j ↦ by
    have h := coset_sum_split_two α 6 f12 j
    change T j = U j + U (j + 6) at h
    have hE : E j = U j - U (j + 6) := rfl
    linarith
  have hf12_mod4 : (f12 : ℤ) % 4 = 0 := by
    have : (f12 : ℤ) = 4 * (4 ^ (m - 2) : ℕ) := by exact_mod_cast h4m2
    omega
  obtain ⟨e1, he1⟩ := h8_dvd_E1
  obtain ⟨t1, ht1⟩ := hT1_8
  obtain ⟨t5, ht5⟩ := hT5_8
  obtain ⟨ry, hry⟩ := hy₀_even
  obtain ⟨ty, hty⟩ := hy₀_odd
  have hparity : ∀ n : ℕ, (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
    intro n
    have hmod : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2]
      push_cast
      have h2z : (2 : ZMod 2) = 0 := by decide
      simp [h2z]
    rw [hmod]
    have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
    interval_cases (n % 2) <;> decide
  have hmod2_low : ∀ j < 6,
      (cosetNegCount α 12 f12 j : ZMod 2) = if j = 3 then 1 else 0 := by
    intro j hj
    have hcj := coset_sum_quadraticChar_eq hα hq12 hf12_even (j := j) (by omega)
    change U j = (f12 : ℤ) - (if j = 0 then 1 else 0) - 2 * (cosetNegCount α 12 f12 j : ℤ) at hcj
    have h2Uj := h2U j
    rw [hparity]
    interval_cases j
    · simp only [↓reduceIte, show (0 : ℕ) ≠ 3 by omega] at hcj ⊢
      have hb0 : cosetNegCount α 12 f12 0 % 2 = 0 := by omega
      simp [hb0]
    · simp only [show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 3 by omega, ↓reduceIte] at hcj ⊢
      have hb1 : cosetNegCount α 12 f12 1 % 2 = 0 := by omega
      simp [hb1]
    · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 3 by omega, ↓reduceIte] at hcj ⊢
      have hb2 : cosetNegCount α 12 f12 2 % 2 = 0 := by omega
      simp [hb2]
    · simp only [show (3 : ℕ) ≠ 0 by omega, ↓reduceIte] at hcj ⊢
      have hb3 : cosetNegCount α 12 f12 3 % 2 = 1 := by omega
      simp [hb3]
    · simp only [show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 3 by omega, ↓reduceIte] at hcj ⊢
      have hb4 : cosetNegCount α 12 f12 4 % 2 = 0 := by omega
      simp [hb4]
    · simp only [show (5 : ℕ) ≠ 0 by omega, show (5 : ℕ) ≠ 3 by omega, ↓reduceIte] at hcj ⊢
      have hb5 : cosetNegCount α 12 f12 5 % 2 = 0 := by omega
      simp [hb5]
  intro j hj
  by_cases hj6 : j < 6
  · rw [hmod2_low j hj6]
    have hne9 : j ≠ 9 := by omega
    simp [hne9]
  · set j' := j - 6
    have hj'6 : j' < 6 := by omega
    have hj_eq : j = j' + 6 := by omega
    rw [hj_eq]
    have hsplit_cnt := cosetNegCount_split_two α 6 f12 j'
    obtain ⟨r, hr⟩ := hb6_even j' hj'6
    have hcast :
        ((cosetNegCount α 12 f12 j' + cosetNegCount α 12 f12 (j' + 6) : ℕ) : ZMod 2) = 0 := by
      rw [← hsplit_cnt, hr]
      push_cast
      have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
      exact h2z _
    push_cast at hcast
    have hsame :
        (cosetNegCount α 12 f12 (j' + 6) : ZMod 2) = (cosetNegCount α 12 f12 j' : ZMod 2) := by
      have hadd_eq : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact hadd_eq _ _ hcast
    rw [hsame, hmod2_low j' hj'6]
    by_cases h3 : j' = 3
    · simp [h3]
    · simp [h3]

end DuodecicCounterexample


end Papers.arxiv_1810_02599
