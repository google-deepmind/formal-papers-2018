module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Index, Prime Ideal
   Factorization in simplest Quartic Fields and counting their discriminants", arXiv:1801.02232v1
   (2018-01-07), https://arxiv.org/abs/1801.02232. Original paper copyright (c) 2018 Mohammed
   Seddik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1801_02232.TwoAdicBases

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion

/-!
# Integral Bases, Discriminants, and Even-Parameter Field Indices

Explicit $\mathbb{Z}$-bases of $\mathcal{O}_{\mathbb{K}_m}$ for $v_2(m) = 2$ and
$v_2(m) \ge 3$, together with the unified field discriminant $D(\mathbb{K}_m)$, Proposition 2.1
for $I(\theta)$, and $I(\mathbb{K}_m) = 1$ for even admissible parameters $m$.

## Main declarations

- **Singly-divisible-by-4 parameter case ($m \equiv 4 \pmod 8$, $v_2(m) = 2$,
  `namespace Papers.arxiv_1801_02232`)**:
  - `fourModEightBasisVecs`, `span_fourModEightBasisVecs_eq_top`: $\mathbb{Z}$-basis
    $\{1, \theta, (1 + \theta^2)/2, (1 + \theta + \theta^2 + \theta^3)/4\}$.
  - `fourModEightEta`, `fourModEightEtaPoly`, `minpoly_fourModEightEtaInt`,
    `not_two_dvd_fourModEightEta_index`, `not_two_dvd_exponent_fourModEightEta`,
    `discr_of_mod_eight_eq_four`, `theta_index_of_mod_eight_eq_four`.
- **Divisible-by-8 parameter case ($8 \mid m$, $v_2(m) \ge 3$)**:
  - `eightDvdBasisVecs`, `span_eightDvdBasisVecs_eq_top`: $\mathbb{Z}$-basis
    $\{1, \theta, (3 + 2\theta + \theta^2)/4, (2 + 3\theta + \theta^3)/4\}$.
  - `eightDvdEta`, `eightDvdEtaPoly`, `minpoly_eightDvdEtaInt`,
    `not_two_dvd_eightDvdEta_index`, `not_two_dvd_exponent_eightDvdEta`,
    `discr_of_mod_eight_eq_zero`, `theta_index_of_mod_eight_eq_zero`.
- **Unified discriminant, index of $\theta$, and even-parameter field index**:
  - `discr_eq_expectedDiscr`: $D(\mathbb{K}_m) = \mathrm{expectedDiscr}(m)$.
  - `proposition1_theta_index`: $I(\theta) \in \{2, 2^2, 2^3, 2^4\}$ according to
    $v_2(m) \in \{0, 1, 2, \ge 3\}$.
  - `fieldIndex_eq_one_of_isParam_even`: $I(\mathbb{K}_m) = 1$ whenever $m$ is even.

## Source correspondence

- Equation (1.1): used via
  `TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr`.
- Proposition 2.1: `proposition1_theta_index`.
- Theorem 2.1 (Part 1, even $m$): `fieldIndex_eq_one_of_isParam_even`.

## Formalization notes

None.
-/

@[expose] public section

open scoped NumberField
open NumberField Polynomial Matrix

namespace Papers.arxiv_1801_02232

private lemma map_cubic_zmod_two_eq_one {c3 c2 c1 c0 : ℤ}
    (h3 : 2 ∣ c3) (h2 : 2 ∣ c2) (h1 : 2 ∣ c1) (h0 : c0 % 2 = 1) :
    (C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).map (Int.castRingHom (ZMod 2)) = 1 := by
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  simp only [eq_intCast]
  have hc3 : (c3 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c3 2).mpr h3
  have hc2 : (c2 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c2 2).mpr h2
  have hc1 : (c1 : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c1 2).mpr h1
  have hc0 : (c0 : ZMod 2) = 1 := by
    rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']; omega
  rw [hc3, hc2, hc1, hc0]
  simp only [C_0, C_1]
  ring

/-! ### Case 3: `m ≡ 4 (mod 8)` (`v_2(m) = 2`) -/

section FourModEightCase

/-- The four integral basis generators `{1, θ, (1 + θ^2)/2, (1 + θ + θ^2 + θ^3)/4}` for
`m ≡ 4 (mod 8)`. -/
def fourModEightBasisVecs {K : Type*} [Field K] (θ : K) : Fin 4 → K :=
  ![1, θ, (1 + θ ^ 2) / 2, (1 + θ + θ ^ 2 + θ ^ 3) / 4]

/-- Definitional formula for `fourModEightBasisVecs`. -/
theorem fourModEightBasisVecs_def {K : Type*} [Field K] (θ : K) :
    fourModEightBasisVecs θ = ![1, θ, (1 + θ ^ 2) / 2, (1 + θ + θ ^ 2 + θ ^ 3) / 4] :=
  rfl

@[simp]
theorem fourModEightBasisVecs_zero {K : Type*} [Field K] (θ : K) :
    fourModEightBasisVecs θ 0 = 1 := rfl

@[simp]
theorem fourModEightBasisVecs_one {K : Type*} [Field K] (θ : K) :
    fourModEightBasisVecs θ 1 = θ := rfl

@[simp]
theorem fourModEightBasisVecs_two {K : Type*} [Field K] (θ : K) :
    fourModEightBasisVecs θ 2 = (1 + θ ^ 2) / 2 := rfl

@[simp]
theorem fourModEightBasisVecs_three {K : Type*} [Field K] (θ : K) :
    fourModEightBasisVecs θ 3 = (1 + θ + θ ^ 2 + θ ^ 3) / 4 := rfl

/-- The `2`-maximal primitive integer `(1 + θ + θ^2 + θ^3)/4` for `m ≡ 4 (mod 8)`. -/
def fourModEightEta {K : Type*} [Field K] (θ : K) : K :=
  (1 + θ + θ ^ 2 + θ ^ 3) / 4

/-- Definitional formula for `fourModEightEta`. -/
theorem fourModEightEta_def {K : Type*} [Field K] (θ : K) :
    fourModEightEta θ = (1 + θ + θ ^ 2 + θ ^ 3) / 4 :=
  rfl

/-- Minimal polynomial over `ℤ` of `fourModEightEta θ` for `m = 4 * k` (`k` odd). -/
noncomputable def fourModEightEtaPoly (k : ℤ) : ℤ[X] :=
  X ^ 4 + C (-4 - 16 * k - 4 * k ^ 2 - 16 * k ^ 3) * X ^ 3 +
    C (-12 + 20 * k - 12 * k ^ 2 + 20 * k ^ 3) * X ^ 2 +
    C (8 - 4 * k + 8 * k ^ 2 - 4 * k ^ 3) * X + C (-1 - k ^ 2)

/-- Definitional formula for `fourModEightEtaPoly`. -/
theorem fourModEightEtaPoly_def (k : ℤ) :
    fourModEightEtaPoly k =
      X ^ 4 + C (-4 - 16 * k - 4 * k ^ 2 - 16 * k ^ 3) * X ^ 3 +
        C (-12 + 20 * k - 12 * k ^ 2 + 20 * k ^ 3) * X ^ 2 +
        C (8 - 4 * k + 8 * k ^ 2 - 4 * k ^ 3) * X + C (-1 - k ^ 2) :=
  rfl

private noncomputable def fourModEightMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![ ![1, 0, 1 / 2, 1 / 4], ![0, 1, 0, 1 / 4], ![0, 0, 1 / 2, 1 / 4],
    ![0, 0, 0, 1 / 4]]

private lemma fourModEightMatrix_det : fourModEightMatrix.det = 1 / 8 := by
  simp only [fourModEightMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.isValue]
  norm_num

private lemma fourModEightBasisVecs_eq_vecMul {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    fourModEightBasisVecs θ =
      thetaPowerBasis hm0 hm3 hroot hgen ᵥ* fourModEightMatrix.map (algebraMap ℚ K) := by
  ext j
  rw [basis_vecMul_eval]
  fin_cases j <;> simp [fourModEightMatrix] <;> ring

private lemma fourModEightBasisVecs_mul_closed {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 4 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ∀ i j : Fin 4,
      fourModEightBasisVecs θ i * fourModEightBasisVecs θ j ∈
        Submodule.span ℤ (Set.range (fourModEightBasisVecs θ)) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 4 * k := ⟨(m / 4 : ℕ), by omega⟩
  have hmK : (m : K) = 4 * (k : K) := by exact_mod_cast hmk
  let w := fourModEightBasisVecs θ
  have h11 : w 1 * w 1 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 1 = (-1 : ℤ) * w 0 + (0 : ℤ) * w 1 + (2 : ℤ) * w 2 + (0 : ℤ) * w 3 := by
      simp only [w, fourModEightBasisVecs_zero, fourModEightBasisVecs_one,
        fourModEightBasisVecs_two, fourModEightBasisVecs_three]
      push_cast; ring
    rw [heq]; exact span_mem_of_comb w (-1) 0 2 0
  have h12 : w 1 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 2 = (0 : ℤ) * w 0 + (0 : ℤ) * w 1 + (-1 : ℤ) * w 2 + (2 : ℤ) * w 3 := by
      simp only [w, fourModEightBasisVecs_zero, fourModEightBasisVecs_one,
        fourModEightBasisVecs_two, fourModEightBasisVecs_three]
      push_cast; ring
    rw [heq]; exact span_mem_of_comb w 0 0 (-1) 2
  have h13 : w 1 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 3 = (-2 : ℤ) * w 0 + ((-2 * k : ℤ) : K) * w 1 +
        ((3 - 2 * k : ℤ) : K) * w 2 + ((1 + 4 * k : ℤ) : K) * w 3 := by
      simp only [w, fourModEightBasisVecs_zero, fourModEightBasisVecs_one,
        fourModEightBasisVecs_two, fourModEightBasisVecs_three]
      push_cast
      rw [show θ * ((1 + θ + θ ^ 2 + θ ^ 3) / 4) = (θ + θ ^ 2 + θ ^ 3 + θ ^ 4) / 4 by ring,
        theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h22 : w 2 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 2 = (-2 : ℤ) * w 0 + ((-2 * k : ℤ) : K) * w 1 +
        ((4 - 2 * k : ℤ) : K) * w 2 + ((4 * k : ℤ) : K) * w 3 := by
      simp only [w, fourModEightBasisVecs_zero, fourModEightBasisVecs_one,
        fourModEightBasisVecs_two, fourModEightBasisVecs_three]
      push_cast
      rw [show ((1 + θ ^ 2) / 2) * ((1 + θ ^ 2) / 2) = (1 + 2 * θ ^ 2 + θ ^ 4) / 4 by ring,
        theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h23 : w 2 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 3 = ((-1 - 3 * k : ℤ) : K) * w 0 +
        ((-1 - k - 4 * k ^ 2 : ℤ) : K) * w 1 + ((4 * k - 4 * k ^ 2 : ℤ) : K) * w 2 +
        ((4 + 2 * k + 8 * k ^ 2 : ℤ) : K) * w 3 := by
      simp only [w, fourModEightBasisVecs_zero, fourModEightBasisVecs_one,
        fourModEightBasisVecs_two, fourModEightBasisVecs_three]
      push_cast
      rw [show ((1 + θ ^ 2) / 2) * ((1 + θ + θ ^ 2 + θ ^ 3) / 4) =
          (1 + θ + 2 * θ ^ 2 + 2 * θ ^ 3 + θ ^ 4 + θ ^ 5) / 8 by ring,
        theta_pow_five hroot, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h33 : w 3 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 3 * w 3 = ((-4 - 3 * k - 6 * k ^ 2 : ℤ) : K) * w 0 +
        ((-1 - 6 * k - 4 * k ^ 2 - 8 * k ^ 3 : ℤ) : K) * w 1 +
        ((5 - 2 * k + 6 * k ^ 2 - 8 * k ^ 3 : ℤ) : K) * w 2 +
        ((4 + 14 * k + 8 * k ^ 2 + 16 * k ^ 3 : ℤ) : K) * w 3 := by
      simp only [w, fourModEightBasisVecs_zero, fourModEightBasisVecs_one,
        fourModEightBasisVecs_two, fourModEightBasisVecs_three]
      push_cast
      rw [show ((1 + θ + θ ^ 2 + θ ^ 3) / 4) * ((1 + θ + θ ^ 2 + θ ^ 3) / 4) =
          (1 + 2 * θ + 3 * θ ^ 2 + 4 * θ ^ 3 + 3 * θ ^ 4 + 2 * θ ^ 5 + θ ^ 6) / 16 by ring,
        theta_pow_six hroot, theta_pow_five hroot, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  exact span_mul_closed_of_upper w (fourModEightBasisVecs_zero θ) h11 h12 h13 h22 h23 h33

/-- Every vector in `fourModEightBasisVecs θ` is integral over `ℤ` when `4 ∣ m`. -/
theorem isIntegral_fourModEightBasisVecs {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 4 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) (i : Fin 4) :
    IsIntegral ℤ (fourModEightBasisVecs θ i) :=
  isIntegral_of_span_mul_closed (fourModEightBasisVecs θ) (fourModEightBasisVecs_zero θ)
    (fourModEightBasisVecs_mul_closed hm hroot) i

/-- Package `fourModEightEta θ` as an element of `𝓞 K`. -/
noncomputable def fourModEightEtaInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 4 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨fourModEightEta θ, isIntegral_fourModEightBasisVecs hm hroot 3⟩

@[simp]
theorem coe_fourModEightEtaInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 4 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((fourModEightEtaInt hm hroot : 𝓞 K) : K) = fourModEightEta θ :=
  rfl

/-- `fourModEightEta θ` generates `K` over `ℚ`. -/
theorem adjoin_fourModEightEta_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Algebra.adjoin ℚ {fourModEightEta θ} = ⊤ := by
  refine adjoin_eq_top_of_galoisAut_sq_ne hm0 hm3 hroot hgen ?_
  let σ := galoisAut hm0 hm3 hroot hgen
  have h1 := galoisAut_sq_theta_eq hm0 hm3 hroot hgen
  have h2 := galoisAut_sq_theta_sq hm0 hm3 hroot hgen
  have h3 := galoisAut_sq_theta_cube hm0 hm3 hroot hgen
  have hdiff : (σ ^ 2) (fourModEightEta θ) - fourModEightEta θ =
      (((m : ℚ) ^ 3 + (m : ℚ) ^ 2 + 12 * (m : ℚ) + 6) / 4 : ℚ) +
        ((-5 * (m : ℚ) ^ 2 - 5 * (m : ℚ) - 42) / 4 : ℚ) * θ +
        ((-(m : ℚ) ^ 3 - (m : ℚ) ^ 2 - 8 * (m : ℚ) - 2) / 4 : ℚ) * θ ^ 2 +
        (((m : ℚ) ^ 2 + (m : ℚ) + 6) / 4 : ℚ) * θ ^ 3 := by
    simp only [fourModEightEta_def, map_div₀, map_add, map_pow, map_one, map_ofNat]
    rw [h3, h2, h1]
    push_cast
    ring
  intro heq
  apply ne_zero_of_theta_cube_coeff hm0 hm3 hroot hgen
    (q0 := ((m : ℚ) ^ 3 + m ^ 2 + 12 * m + 6) / 4) (q1 := (-5 * m ^ 2 - 5 * m - 42) / 4)
    (q2 := (-(m : ℚ) ^ 3 - m ^ 2 - 8 * m - 2) / 4) (q3 := ((m : ℚ) ^ 2 + m + 6) / 4)
    (by positivity)
  rw [← hdiff, heq, sub_self]

/-- Package `fourModEightEtaInt` as an `IntegralPrimitiveElement K`. -/
noncomputable def fourModEightEtaPrim {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : m ≠ 3) (hm : m % 4 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    TauCeti.NumberField.IntegralPrimitiveElement K :=
  ⟨fourModEightEtaInt hm hroot, adjoin_fourModEightEta_eq_top hm0 hm3 hroot hgen⟩

@[simp]
theorem coe_fourModEightEtaPrim {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : m ≠ 3) (hm : m % 4 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ((fourModEightEtaPrim hm0 hm3 hm hroot hgen : TauCeti.NumberField.IntegralPrimitiveElement K) :
      𝓞 K) = fourModEightEtaInt hm hroot :=
  rfl

private lemma fourModEightEta_eval_poly {K : Type*} [Field K] [CharZero K] {m : ℕ} {k : ℤ}
    (hmk : (m : ℤ) = 4 * k) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    aeval (fourModEightEta θ) (fourModEightEtaPoly k) = 0 := by
  have hmK : (m : K) = 4 * (k : K) := by exact_mod_cast hmk
  let w0 : K := 1
  let w1 : K := θ
  let w2 : K := (1 + θ ^ 2) / 2
  let w3 : K := (1 + θ + θ ^ 2 + θ ^ 3) / 4
  have heta : fourModEightEta θ = w3 := rfl
  have h13 : w1 * w3 = -2 * w0 - 2 * (k : K) * w1 + (3 - 2 * (k : K)) * w2 +
      (1 + 4 * (k : K)) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show θ * ((1 + θ + θ ^ 2 + θ ^ 3) / 4) = (θ + θ ^ 2 + θ ^ 3 + θ ^ 4) / 4 by ring,
      theta_pow_four hroot, hmK]
    ring
  have h23 : w2 * w3 = (-1 - 3 * (k : K)) * w0 + (-1 - (k : K) - 4 * (k : K) ^ 2) * w1 +
      (4 * (k : K) - 4 * (k : K) ^ 2) * w2 + (4 + 2 * (k : K) + 8 * (k : K) ^ 2) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show ((1 + θ ^ 2) / 2) * ((1 + θ + θ ^ 2 + θ ^ 3) / 4) =
        (1 + θ + 2 * θ ^ 2 + 2 * θ ^ 3 + θ ^ 4 + θ ^ 5) / 8 by ring,
      theta_pow_five hroot, theta_pow_four hroot, hmK]
    ring
  have h33 : w3 * w3 = (-4 - 3 * (k : K) - 6 * (k : K) ^ 2) * w0 +
      (-1 - 6 * (k : K) - 4 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w1 +
      (5 - 2 * (k : K) + 6 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w2 +
      (4 + 14 * (k : K) + 8 * (k : K) ^ 2 + 16 * (k : K) ^ 3) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show ((1 + θ + θ ^ 2 + θ ^ 3) / 4) * ((1 + θ + θ ^ 2 + θ ^ 3) / 4) =
        (1 + 2 * θ + 3 * θ ^ 2 + 4 * θ ^ 3 + 3 * θ ^ 4 + 2 * θ ^ 5 + θ ^ 6) / 16 by ring,
      theta_pow_six hroot, theta_pow_five hroot, theta_pow_four hroot, hmK]
    ring
  have h1 : w3 * (w3 + (-4 - 16 * (k : K) - 4 * (k : K) ^ 2 - 16 * (k : K) ^ 3) * w0) +
      (-12 + 20 * (k : K) - 12 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0 =
      (-16 + 17 * (k : K) - 18 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0 +
        (-1 - 6 * (k : K) - 4 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w1 +
        (5 - 2 * (k : K) + 6 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w2 +
        (-2 * (k : K) + 4 * (k : K) ^ 2) * w3 := by
    calc w3 * (w3 + (-4 - 16 * (k : K) - 4 * (k : K) ^ 2 - 16 * (k : K) ^ 3) * w0) +
          (-12 + 20 * (k : K) - 12 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0
        = w3 * w3 + (-4 - 16 * (k : K) - 4 * (k : K) ^ 2 - 16 * (k : K) ^ 3) * w3 * w0 +
            (-12 + 20 * (k : K) - 12 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0 := by ring
      _ = _ := by rw [h33]; simp only [w0]; ring
  have h2 : w3 * ((-16 + 17 * (k : K) - 18 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0 +
      (-1 - 6 * (k : K) - 4 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w1 +
      (5 - 2 * (k : K) + 6 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w2 +
      (-2 * (k : K) + 4 * (k : K) ^ 2) * w3) +
      (8 - 4 * (k : K) + 8 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w0 =
      (5 + 3 * (k : K) + 6 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w0 +
        (-5 + (k : K) - 4 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w1 +
        (-3 - 6 * (k : K) - 4 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w2 +
        (3 + (k : K) + 2 * (k : K) ^ 2) * w3 := by
    calc w3 * ((-16 + 17 * (k : K) - 18 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0 +
          (-1 - 6 * (k : K) - 4 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w1 +
          (5 - 2 * (k : K) + 6 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * w2 +
          (-2 * (k : K) + 4 * (k : K) ^ 2) * w3) +
          (8 - 4 * (k : K) + 8 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w0
        = (-16 + 17 * (k : K) - 18 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w3 * w0 +
            (-1 - 6 * (k : K) - 4 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * (w1 * w3) +
            (5 - 2 * (k : K) + 6 * (k : K) ^ 2 - 8 * (k : K) ^ 3) * (w2 * w3) +
            (-2 * (k : K) + 4 * (k : K) ^ 2) * (w3 * w3) +
            (8 - 4 * (k : K) + 8 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w0 := by ring
      _ = _ := by rw [h13, h23, h33]; simp only [w0]; ring
  have h3 : w3 * ((5 + 3 * (k : K) + 6 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w0 +
      (-5 + (k : K) - 4 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w1 +
      (-3 - 6 * (k : K) - 4 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w2 +
      (3 + (k : K) + 2 * (k : K) ^ 2) * w3) + (-1 - (k : K) ^ 2) * w0 = 0 := by
    calc w3 * ((5 + 3 * (k : K) + 6 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w0 +
          (-5 + (k : K) - 4 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w1 +
          (-3 - 6 * (k : K) - 4 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w2 +
          (3 + (k : K) + 2 * (k : K) ^ 2) * w3) + (-1 - (k : K) ^ 2) * w0
        = (5 + 3 * (k : K) + 6 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * w3 * w0 +
            (-5 + (k : K) - 4 * (k : K) ^ 2 + 2 * (k : K) ^ 3) * (w1 * w3) +
            (-3 - 6 * (k : K) - 4 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * (w2 * w3) +
            (3 + (k : K) + 2 * (k : K) ^ 2) * (w3 * w3) + (-1 - (k : K) ^ 2) * w0 := by ring
      _ = 0 := by rw [h13, h23, h33]; simp only [w0]; ring
  have horner : aeval (fourModEightEta θ) (fourModEightEtaPoly k) =
      w3 * (w3 * (w3 * (w3 + (-4 - 16 * (k : K) - 4 * (k : K) ^ 2 - 16 * (k : K) ^ 3) * w0) +
        (-12 + 20 * (k : K) - 12 * (k : K) ^ 2 + 20 * (k : K) ^ 3) * w0) +
        (8 - 4 * (k : K) + 8 * (k : K) ^ 2 - 4 * (k : K) ^ 3) * w0) + (-1 - (k : K) ^ 2) * w0 := by
    simp only [fourModEightEtaPoly_def, map_add, map_mul, map_pow, aeval_X, aeval_C, heta, w0]
    simp only [eq_intCast]
    push_cast
    ring
  rw [horner, h1, h2, h3]

/-- Minimal polynomial over `ℤ` of `fourModEightEtaInt` when `m = 4 * k`. -/
theorem minpoly_fourModEightEtaInt {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm : m % 4 = 0) {k : ℤ} (hmk : (m : ℤ) = 4 * k)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    minpoly ℤ (fourModEightEtaInt hm hroot) = fourModEightEtaPoly k := by
  refine minpoly_int_eq_of_natDegree_four hm0 hm3 hroot hgen ?_ ?_ ?_ ?_
  · rw [coe_fourModEightEtaInt]
    exact adjoin_fourModEightEta_eq_top hm0 hm3 hroot hgen
  · rw [fourModEightEtaPoly_def]; monicity!
  · rw [fourModEightEtaPoly_def]; compute_degree!
  · rw [coe_fourModEightEtaInt]
    exact fourModEightEta_eval_poly hmk hroot

/-- When `m % 8 = 4`, `2` does not divide the index of `fourModEightEta θ`. -/
theorem not_two_dvd_fourModEightEta_index {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm8 : m % 8 = 4) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ 2 ∣ (fourModEightEtaPrim hm0 hm3 (by omega) hroot hgen).index := by
  have hm4 : m % 4 = 0 := by omega
  obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 8 * q + 4 := ⟨((m - 4) / 8 : ℕ), by omega⟩
  let k : ℤ := 2 * q + 1
  have hmk : (m : ℤ) = 4 * k := by dsimp [k]; omega
  let ηp := fourModEightEtaPrim hm0 hm3 hm4 hroot hgen
  have hmin : minpoly ℤ ηp.1 = fourModEightEtaPoly k := by
    simpa [ηp] using minpoly_fourModEightEtaInt hm0 hm3 hm4 hmk hroot hgen
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : Unit → (ZMod 2)[X] := fun _ ↦ X
  let e : Unit → ℕ := fun _ ↦ 4
  let Φ : Unit → ℤ[X] := fun _ ↦ X
  let H : ℤ[X] := C (-2 - 8 * k - 2 * k ^ 2 - 8 * k ^ 3) * X ^ 3 +
    C (-6 + 10 * k - 6 * k ^ 2 + 10 * k ^ 3) * X ^ 2 +
    C (4 - 2 * k + 4 * k ^ 2 - 2 * k ^ 3) * X + C (-1 - 2 * q - 2 * q ^ 2)
  have hΦ : ∀ i : Unit, (Φ i).map (Int.castRingHom (ZMod 2)) = φ i := fun _ ↦ by
    simp [Φ, φ]
  have hH : C (2 : ℤ) * H = minpoly ℤ ηp.1 - ∏ i : Unit, Φ i ^ e i := by
    rw [hmin, Fintype.prod_unique]
    simp only [fourModEightEtaPoly_def, Φ, e, H, k, C_add, C_sub, C_mul, C_pow, C_neg, C_1,
      C_ofNat]
    ring
  have hH_mod : H.map (Int.castRingHom (ZMod 2)) = 1 :=
    map_cubic_zmod_two_eq_one
      ⟨-1 - 4 * k - k ^ 2 - 4 * k ^ 3, by ring⟩
      ⟨-3 + 5 * k - 3 * k ^ 2 + 5 * k ^ 3, by ring⟩
      ⟨2 - k + 2 * k ^ 2 - k ^ 3, by ring⟩ (by omega)
  exact ηp.not_dvd_index_of_forall_eq_one_or_not_dvd_map
    (fun _ ↦ irreducible_X) (fun _ ↦ monic_X) (fun _ _ _ ↦ rfl) (fun _ ↦ by decide) hΦ hH
    (fun _ ↦ Or.inr (by
      rw [hH_mod]
      exact fun hdvd ↦ irreducible_X.not_isUnit (isUnit_of_dvd_one hdvd)))

/-- When `m % 8 = 4`, `2` does not divide the conductor exponent of `fourModEightEtaInt`. -/
theorem not_two_dvd_exponent_fourModEightEta {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm8 : m % 8 = 4) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ 2 ∣ NumberField.RingOfIntegers.exponent
      (fourModEightEtaInt (by omega : m % 4 = 0) hroot) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  exact not_two_dvd_fourModEightEta_index hm0 hm3 hm8 hroot hgen
    (((fourModEightEtaPrim hm0 hm3 (by omega) hroot hgen).dvd_index_iff_dvd_exponent).mpr h)

/-- For an admissible parameter `m ≡ 4 (mod 8)`, the `ℤ`-span of `fourModEightBasisVecs θ` is
`𝓞 K`. -/
theorem span_fourModEightBasisVecs_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 4) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Submodule.span ℤ (Set.range fun i : Fin 4 ↦
      (⟨fourModEightBasisVecs θ i, isIntegral_fourModEightBasisVecs (by omega) hroot i⟩ : 𝓞 K)) =
      ⊤ := by
  have hm4 : m % 4 = 0 := by omega
  let w := fourModEightBasisVecs θ
  let hwint := isIntegral_fourModEightBasisVecs hm4 hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  let ηp := fourModEightEtaPrim hm.pos hm.ne_three hm4 hroot hgen
  have hη_mem : ((ηp : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range w) :=
    Submodule.subset_span ⟨3, rfl⟩
  have hL_dvd_η : L.cardQuot ∣ ηp.index :=
    span_cardQuot_dvd_index_of_mem w hwint (fourModEightBasisVecs_zero θ)
      (fourModEightBasisVecs_mul_closed hm4 hroot) ηp hη_mem
  have hnot2 : ¬ 2 ∣ L.cardQuot :=
    fun h2 ↦ not_two_dvd_fourModEightEta_index hm.pos hm.ne_three hm8 hroot hgen (h2.trans hL_dvd_η)
  have hL_dvd_θ : L.cardQuot ∣ (thetaIntPrim hroot hgen).index :=
    span_cardQuot_dvd_index_of_mem w hwint (fourModEightBasisVecs_zero θ)
      (fourModEightBasisVecs_mul_closed hm4 hroot)
      (thetaIntPrim hroot hgen) (Submodule.subset_span ⟨1, rfl⟩)
  exact span_eq_top_of_not_two_dvd_cardQuot hm hroot hgen L hL_dvd_θ hnot2

/-- For an admissible parameter `m ≡ 4 (mod 8)`, `NumberField.discr K = expectedDiscr m`. -/
theorem discr_of_mod_eight_eq_four {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 4) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    NumberField.discr K = expectedDiscr m := by
  let w := fourModEightBasisVecs θ
  let hwint := isIntegral_fourModEightBasisVecs (by omega : m % 4 = 0) hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  have htop := span_fourModEightBasisVecs_eq_top hm hm8 hroot hgen
  have hcard1 : L.cardQuot = 1 := Submodule.cardQuot_eq_one_iff.mpr htop
  have hdet : fourModEightMatrix.det ≠ 0 := by rw [fourModEightMatrix_det]; norm_num
  have hd_w : Algebra.discr ℚ w = (expectedDiscr m : ℚ) := by
    rw [discr_of_vecMul_theta hm.pos hm.ne_three hroot hgen w fourModEightMatrix
      (fourModEightBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen), fourModEightMatrix_det]
    have hmul : (16 : ℚ) * (expectedDiscr m : ℚ) = ((m : ℚ) ^ 2 + 16) ^ 3 := by
      exact_mod_cast sixteen_mul_expectedDiscr_of_mod_eight_eq_four hm8
    linarith
  have hd_L := discr_eq_cardQuot_sq_mul_discr_of_span hm.pos hm.ne_three hroot hgen w hwint
    fourModEightMatrix hdet (fourModEightBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen)
  change Algebra.discr ℚ w = (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) at hd_L
  rw [hcard1, hd_w] at hd_L
  apply Int.cast_injective (α := ℚ)
  simpa using hd_L.symm

/-- For an admissible parameter `m ≡ 4 (mod 8)`, `(thetaIntPrim hroot hgen).index = 2 ^ 3`. -/
theorem theta_index_of_mod_eight_eq_four {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 4) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (thetaIntPrim hroot hgen).index = 2 ^ 3 := by
  let θp := thetaIntPrim hroot hgen
  have hform := θp.discr_minpoly_eq_index_sq_mul_discr
  rw [coe_thetaIntPrim, minpoly_thetaInt hm.pos hm.ne_three hroot, discr_poly,
    discr_of_mod_eight_eq_four hm hm8 hroot hgen] at hform
  have hmul : ((m : ℤ) ^ 2 + 16) ^ 3 = 16 * expectedDiscr m :=
    (sixteen_mul_expectedDiscr_of_mod_eight_eq_four hm8).symm
  rw [hmul] at hform
  have hpos := expectedDiscr_pos hm.pos
  have hsq : (θp.index : ℤ) ^ 2 = (2 ^ 3 : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination -hform
  have hval : (θp.index : ℤ) = 2 ^ 3 := by nlinarith [θp.index_pos]
  exact_mod_cast hval

end FourModEightCase

/-! ### Case 4: `8 ∣ m` (`3 ≤ v_2(m)`) -/

section EightDvdCase

/-- The four integral basis generators `{1, θ, (3 + 2θ + θ^2)/4, (2 + 3θ + θ^3)/4}` for
`8 ∣ m`. -/
def eightDvdBasisVecs {K : Type*} [Field K] (θ : K) : Fin 4 → K :=
  ![1, θ, (3 + 2 * θ + θ ^ 2) / 4, (2 + 3 * θ + θ ^ 3) / 4]

/-- Definitional formula for `eightDvdBasisVecs`. -/
theorem eightDvdBasisVecs_def {K : Type*} [Field K] (θ : K) :
    eightDvdBasisVecs θ = ![1, θ, (3 + 2 * θ + θ ^ 2) / 4, (2 + 3 * θ + θ ^ 3) / 4] :=
  rfl

@[simp]
theorem eightDvdBasisVecs_zero {K : Type*} [Field K] (θ : K) :
    eightDvdBasisVecs θ 0 = 1 := rfl

@[simp]
theorem eightDvdBasisVecs_one {K : Type*} [Field K] (θ : K) :
    eightDvdBasisVecs θ 1 = θ := rfl

@[simp]
theorem eightDvdBasisVecs_two {K : Type*} [Field K] (θ : K) :
    eightDvdBasisVecs θ 2 = (3 + 2 * θ + θ ^ 2) / 4 := rfl

@[simp]
theorem eightDvdBasisVecs_three {K : Type*} [Field K] (θ : K) :
    eightDvdBasisVecs θ 3 = (2 + 3 * θ + θ ^ 3) / 4 := rfl

/-- The `2`-maximal primitive integer `(2 + 7θ + θ^3)/4` for `8 ∣ m`. -/
def eightDvdEta {K : Type*} [Field K] (θ : K) : K :=
  (2 + 7 * θ + θ ^ 3) / 4

/-- Definitional formula for `eightDvdEta`. -/
theorem eightDvdEta_def {K : Type*} [Field K] (θ : K) :
    eightDvdEta θ = (2 + 7 * θ + θ ^ 3) / 4 :=
  rfl

/-- Minimal polynomial over `ℤ` of `eightDvdEta θ` for `m = 8 * k`. -/
noncomputable def eightDvdEtaPoly (k : ℤ) : ℤ[X] :=
  X ^ 4 + C (-2 - 44 * k - 128 * k ^ 3) * X ^ 3 +
    C (-59 + 66 * k - 188 * k ^ 2 + 192 * k ^ 3) * X ^ 2 +
    C (60 + 122 * k + 188 * k ^ 2 + 416 * k ^ 3) * X +
    C (18 - 72 * k + 65 * k ^ 2 - 240 * k ^ 3)

/-- Definitional formula for `eightDvdEtaPoly`. -/
theorem eightDvdEtaPoly_def (k : ℤ) :
    eightDvdEtaPoly k =
      X ^ 4 + C (-2 - 44 * k - 128 * k ^ 3) * X ^ 3 +
        C (-59 + 66 * k - 188 * k ^ 2 + 192 * k ^ 3) * X ^ 2 +
        C (60 + 122 * k + 188 * k ^ 2 + 416 * k ^ 3) * X +
        C (18 - 72 * k + 65 * k ^ 2 - 240 * k ^ 3) :=
  rfl

private noncomputable def eightDvdMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![ ![1, 0, 3 / 4, 1 / 2], ![0, 1, 1 / 2, 3 / 4], ![0, 0, 1 / 4, 0],
    ![0, 0, 0, 1 / 4]]

private lemma eightDvdMatrix_det : eightDvdMatrix.det = 1 / 16 := by
  simp only [eightDvdMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Matrix.of_apply, Fin.isValue]
  norm_num

private lemma eightDvdBasisVecs_eq_vecMul {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    eightDvdBasisVecs θ =
      thetaPowerBasis hm0 hm3 hroot hgen ᵥ* eightDvdMatrix.map (algebraMap ℚ K) := by
  ext j
  rw [basis_vecMul_eval]
  fin_cases j <;> simp [eightDvdMatrix] <;> ring

private lemma eightDvdBasisVecs_mul_closed {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ∀ i j : Fin 4,
      eightDvdBasisVecs θ i * eightDvdBasisVecs θ j ∈
        Submodule.span ℤ (Set.range (eightDvdBasisVecs θ)) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 8 * k := ⟨(m / 8 : ℕ), by omega⟩
  have hmK : (m : K) = 8 * (k : K) := by exact_mod_cast hmk
  let w := eightDvdBasisVecs θ
  have h11 : w 1 * w 1 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 1 = (-3 : ℤ) * w 0 + (-2 : ℤ) * w 1 + (4 : ℤ) * w 2 + (0 : ℤ) * w 3 := by
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one, eightDvdBasisVecs_two,
        eightDvdBasisVecs_three]
      push_cast; ring
    rw [heq]; exact span_mem_of_comb w (-3) (-2) 4 0
  have h12 : w 1 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 2 = (-2 : ℤ) * w 0 + (-1 : ℤ) * w 1 + (2 : ℤ) * w 2 + (1 : ℤ) * w 3 := by
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one, eightDvdBasisVecs_two,
        eightDvdBasisVecs_three]
      push_cast; ring
    rw [heq]; exact span_mem_of_comb w (-2) (-1) 2 1
  have h13 : w 1 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 3 = ((-7 - 4 * k : ℤ) : K) * w 0 + ((-4 - 8 * k : ℤ) : K) * w 1 +
        (9 : ℤ) * w 2 + ((8 * k : ℤ) : K) * w 3 := by
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one, eightDvdBasisVecs_two,
        eightDvdBasisVecs_three]
      push_cast
      rw [show θ * ((2 + 3 * θ + θ ^ 3) / 4) = (2 * θ + 3 * θ ^ 2 + θ ^ 4) / 4 by ring,
        theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h22 : w 2 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 2 = ((-3 - k : ℤ) : K) * w 0 + ((-2 - 2 * k : ℤ) : K) * w 1 +
        (4 : ℤ) * w 2 + ((1 + 2 * k : ℤ) : K) * w 3 := by
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one, eightDvdBasisVecs_two,
        eightDvdBasisVecs_three]
      push_cast
      rw [show ((3 + 2 * θ + θ ^ 2) / 4) * ((3 + 2 * θ + θ ^ 2) / 4) =
          (9 + 12 * θ + 10 * θ ^ 2 + 4 * θ ^ 3 + θ ^ 4) / 16 by ring,
        theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h23 : w 2 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 3 = ((-5 - 10 * k - 8 * k ^ 2 : ℤ) : K) * w 0 +
        ((-4 - 9 * k - 16 * k ^ 2 : ℤ) : K) * w 1 + ((5 + 10 * k : ℤ) : K) * w 2 +
        ((3 + 4 * k + 16 * k ^ 2 : ℤ) : K) * w 3 := by
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one, eightDvdBasisVecs_two,
        eightDvdBasisVecs_three]
      push_cast
      rw [show ((3 + 2 * θ + θ ^ 2) / 4) * ((2 + 3 * θ + θ ^ 3) / 4) =
          (6 + 13 * θ + 8 * θ ^ 2 + 6 * θ ^ 3 + 2 * θ ^ 4 + θ ^ 5) / 16 by ring,
        theta_pow_five hroot, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h33 : w 3 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 3 * w 3 = ((-16 - 17 * k - 64 * k ^ 2 - 64 * k ^ 3 : ℤ) : K) * w 0 +
        ((-10 - 32 * k - 40 * k ^ 2 - 128 * k ^ 3 : ℤ) : K) * w 1 +
        ((20 + 80 * k ^ 2 : ℤ) : K) * w 2 +
        ((1 + 34 * k + 128 * k ^ 3 : ℤ) : K) * w 3 := by
      simp only [w, eightDvdBasisVecs_zero, eightDvdBasisVecs_one, eightDvdBasisVecs_two,
        eightDvdBasisVecs_three]
      push_cast
      rw [show ((2 + 3 * θ + θ ^ 3) / 4) * ((2 + 3 * θ + θ ^ 3) / 4) =
          (4 + 12 * θ + 9 * θ ^ 2 + 4 * θ ^ 3 + 6 * θ ^ 4 + θ ^ 6) / 16 by ring,
        theta_pow_six hroot, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  exact span_mul_closed_of_upper w (eightDvdBasisVecs_zero θ) h11 h12 h13 h22 h23 h33

/-- Every vector in `eightDvdBasisVecs θ` is integral over `ℤ` whenever `8 ∣ m`. -/
theorem isIntegral_eightDvdBasisVecs {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) (i : Fin 4) :
    IsIntegral ℤ (eightDvdBasisVecs θ i) :=
  isIntegral_of_span_mul_closed (eightDvdBasisVecs θ) (eightDvdBasisVecs_zero θ)
    (eightDvdBasisVecs_mul_closed hm hroot) i

/-- `eightDvdEta θ` is integral over `ℤ` whenever `8 ∣ m`. -/
theorem isIntegral_eightDvdEta {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 8 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    IsIntegral ℤ (eightDvdEta θ) := by
  have heq : eightDvdEta θ = eightDvdBasisVecs θ 1 + eightDvdBasisVecs θ 3 := by
    simp only [eightDvdEta_def, eightDvdBasisVecs_one, eightDvdBasisVecs_three]; ring
  rw [heq]
  exact (isIntegral_eightDvdBasisVecs hm hroot 1).add (isIntegral_eightDvdBasisVecs hm hroot 3)

/-- Package `eightDvdEta θ` as an element of `𝓞 K`. -/
noncomputable def eightDvdEtaInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 8 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨eightDvdEta θ, isIntegral_eightDvdEta hm hroot⟩

@[simp]
theorem coe_eightDvdEtaInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 8 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((eightDvdEtaInt hm hroot : 𝓞 K) : K) = eightDvdEta θ :=
  rfl

/-- `eightDvdEta θ` generates `K` over `ℚ`. -/
theorem adjoin_eightDvdEta_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Algebra.adjoin ℚ {eightDvdEta θ} = ⊤ := by
  refine adjoin_eq_top_of_galoisAut_sq_ne hm0 hm3 hroot hgen ?_
  let σ := galoisAut hm0 hm3 hroot hgen
  have h1 := galoisAut_sq_theta_eq hm0 hm3 hroot hgen
  have h3 := galoisAut_sq_theta_cube hm0 hm3 hroot hgen
  have hdiff : (σ ^ 2) (eightDvdEta θ) - eightDvdEta θ =
      (((m : ℚ) ^ 3 + 18 * (m : ℚ)) / 4 : ℚ) +
        ((-5 * (m : ℚ) ^ 2 - 84) / 4 : ℚ) * θ +
        ((-(m : ℚ) ^ 3 - 14 * (m : ℚ)) / 4 : ℚ) * θ ^ 2 +
        (((m : ℚ) ^ 2 + 12) / 4 : ℚ) * θ ^ 3 := by
    simp only [eightDvdEta_def, map_div₀, map_add, map_mul, map_pow, map_ofNat]
    rw [h3, h1]
    push_cast
    ring
  intro heq
  apply ne_zero_of_theta_cube_coeff hm0 hm3 hroot hgen (q0 := ((m : ℚ) ^ 3 + 18 * m) / 4)
    (q1 := (-5 * m ^ 2 - 84) / 4) (q2 := (-(m : ℚ) ^ 3 - 14 * m) / 4)
    (q3 := ((m : ℚ) ^ 2 + 12) / 4) (by positivity)
  rw [← hdiff, heq, sub_self]

/-- Package `eightDvdEtaInt` as an `IntegralPrimitiveElement K`. -/
noncomputable def eightDvdEtaPrim {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : m ≠ 3) (hm : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    TauCeti.NumberField.IntegralPrimitiveElement K :=
  ⟨eightDvdEtaInt hm hroot, adjoin_eightDvdEta_eq_top hm0 hm3 hroot hgen⟩

@[simp]
theorem coe_eightDvdEtaPrim {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : m ≠ 3) (hm : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ((eightDvdEtaPrim hm0 hm3 hm hroot hgen : TauCeti.NumberField.IntegralPrimitiveElement K) :
      𝓞 K) = eightDvdEtaInt hm hroot :=
  rfl

private lemma eightDvdEta_eval_poly {K : Type*} [Field K] [CharZero K] {m : ℕ} {k : ℤ}
    (hmk : (m : ℤ) = 8 * k) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    aeval (eightDvdEta θ) (eightDvdEtaPoly k) = 0 := by
  have hmK : (m : K) = 8 * (k : K) := by exact_mod_cast hmk
  let w0 : K := 1
  let w1 : K := θ
  let w2 : K := (3 + 2 * θ + θ ^ 2) / 4
  let w3 : K := (2 + 3 * θ + θ ^ 3) / 4
  have heta : eightDvdEta θ = w1 + w3 := by simp [eightDvdEta_def, w1, w3]; ring
  have h11 : w1 * w1 = -3 * w0 - 2 * w1 + 4 * w2 := by simp [w0, w1, w2]; ring
  have h12 : w1 * w2 = -2 * w0 - w1 + 2 * w2 + w3 := by simp [w0, w1, w2, w3]; ring
  have h13 : w1 * w3 = (-7 - 4 * (k : K)) * w0 + (-4 - 8 * (k : K)) * w1 + 9 * w2 +
      8 * (k : K) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show θ * ((2 + 3 * θ + θ ^ 3) / 4) = (2 * θ + 3 * θ ^ 2 + θ ^ 4) / 4 by ring,
      theta_pow_four hroot, hmK]
    ring
  have h23 : w2 * w3 = (-5 - 10 * (k : K) - 8 * (k : K) ^ 2) * w0 +
      (-4 - 9 * (k : K) - 16 * (k : K) ^ 2) * w1 + (5 + 10 * (k : K)) * w2 +
      (3 + 4 * (k : K) + 16 * (k : K) ^ 2) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show ((3 + 2 * θ + θ ^ 2) / 4) * ((2 + 3 * θ + θ ^ 3) / 4) =
        (6 + 13 * θ + 8 * θ ^ 2 + 6 * θ ^ 3 + 2 * θ ^ 4 + θ ^ 5) / 16 by ring,
      theta_pow_five hroot, theta_pow_four hroot, hmK]
    ring
  have h33 : w3 * w3 = (-16 - 17 * (k : K) - 64 * (k : K) ^ 2 - 64 * (k : K) ^ 3) * w0 +
      (-10 - 32 * (k : K) - 40 * (k : K) ^ 2 - 128 * (k : K) ^ 3) * w1 +
      (20 + 80 * (k : K) ^ 2) * w2 + (1 + 34 * (k : K) + 128 * (k : K) ^ 3) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show ((2 + 3 * θ + θ ^ 3) / 4) * ((2 + 3 * θ + θ ^ 3) / 4) =
        (4 + 12 * θ + 9 * θ ^ 2 + 4 * θ ^ 3 + 6 * θ ^ 4 + θ ^ 6) / 16 by ring,
      theta_pow_six hroot, theta_pow_four hroot, hmK]
    ring
  have h1 : (w1 + w3) * ((w1 + w3) + (-2 - 44 * (k : K) - 128 * (k : K) ^ 3) * w0) +
      (-59 + 66 * (k : K) - 188 * (k : K) ^ 2 + 192 * (k : K) ^ 3) * w0 =
      (-92 + 41 * (k : K) - 252 * (k : K) ^ 2 + 128 * (k : K) ^ 3) * w0 +
        (-22 - 92 * (k : K) - 40 * (k : K) ^ 2 - 256 * (k : K) ^ 3) * w1 +
        (42 + 80 * (k : K) ^ 2) * w2 + (-1 + 6 * (k : K)) * w3 := by
    calc (w1 + w3) * ((w1 + w3) + (-2 - 44 * (k : K) - 128 * (k : K) ^ 3) * w0) +
          (-59 + 66 * (k : K) - 188 * (k : K) ^ 2 + 192 * (k : K) ^ 3) * w0
        = w1 * w1 + 2 * (w1 * w3) + w3 * w3 +
            (-2 - 44 * (k : K) - 128 * (k : K) ^ 3) * (w1 + w3) * w0 +
            (-59 + 66 * (k : K) - 188 * (k : K) ^ 2 + 192 * (k : K) ^ 3) * w0 := by ring
      _ = _ := by rw [h11, h13, h33]; simp only [w0]; ring
  have h2 : (w1 + w3) * ((-92 + 41 * (k : K) - 252 * (k : K) ^ 2 + 128 * (k : K) ^ 3) * w0 +
      (-22 - 92 * (k : K) - 40 * (k : K) ^ 2 - 256 * (k : K) ^ 3) * w1 +
      (42 + 80 * (k : K) ^ 2) * w2 + (-1 + 6 * (k : K)) * w3) +
      (60 + 122 * (k : K) + 188 * (k : K) ^ 2 + 416 * (k : K) ^ 3) * w0 =
      (9 + 593 * (k : K) - 2 * (k : K) ^ 2 + 2016 * (k : K) ^ 3) * w0 +
        (-156 + 347 * (k : K) - 548 * (k : K) ^ 2 + 1152 * (k : K) ^ 3) * w1 +
        (-21 - 602 * (k : K) - 40 * (k : K) ^ 2 - 2048 * (k : K) ^ 3) * w2 +
        (75 - 3 * (k : K) + 256 * (k : K) ^ 2) * w3 := by
    calc (w1 + w3) * ((-92 + 41 * (k : K) - 252 * (k : K) ^ 2 + 128 * (k : K) ^ 3) * w0 +
          (-22 - 92 * (k : K) - 40 * (k : K) ^ 2 - 256 * (k : K) ^ 3) * w1 +
          (42 + 80 * (k : K) ^ 2) * w2 + (-1 + 6 * (k : K)) * w3) +
          (60 + 122 * (k : K) + 188 * (k : K) ^ 2 + 416 * (k : K) ^ 3) * w0
        = (-92 + 41 * (k : K) - 252 * (k : K) ^ 2 + 128 * (k : K) ^ 3) * (w1 + w3) * w0 +
            (-22 - 92 * (k : K) - 40 * (k : K) ^ 2 - 256 * (k : K) ^ 3) * (w1 * w1 + w1 * w3) +
            (42 + 80 * (k : K) ^ 2) * (w1 * w2 + w2 * w3) +
            (-1 + 6 * (k : K)) * (w1 * w3 + w3 * w3) +
            (60 + 122 * (k : K) + 188 * (k : K) ^ 2 + 416 * (k : K) ^ 3) * w0 := by ring
      _ = _ := by rw [h11, h12, h13, h23, h33]; simp only [w0]; ring
  have h3 : (w1 + w3) * ((9 + 593 * (k : K) - 2 * (k : K) ^ 2 + 2016 * (k : K) ^ 3) * w0 +
      (-156 + 347 * (k : K) - 548 * (k : K) ^ 2 + 1152 * (k : K) ^ 3) * w1 +
      (-21 - 602 * (k : K) - 40 * (k : K) ^ 2 - 2048 * (k : K) ^ 3) * w2 +
      (75 - 3 * (k : K) + 256 * (k : K) ^ 2) * w3) +
      (18 - 72 * (k : K) + 65 * (k : K) ^ 2 - 240 * (k : K) ^ 3) * w0 = 0 := by
    calc (w1 + w3) * ((9 + 593 * (k : K) - 2 * (k : K) ^ 2 + 2016 * (k : K) ^ 3) * w0 +
          (-156 + 347 * (k : K) - 548 * (k : K) ^ 2 + 1152 * (k : K) ^ 3) * w1 +
          (-21 - 602 * (k : K) - 40 * (k : K) ^ 2 - 2048 * (k : K) ^ 3) * w2 +
          (75 - 3 * (k : K) + 256 * (k : K) ^ 2) * w3) +
          (18 - 72 * (k : K) + 65 * (k : K) ^ 2 - 240 * (k : K) ^ 3) * w0
        = (9 + 593 * (k : K) - 2 * (k : K) ^ 2 + 2016 * (k : K) ^ 3) * (w1 + w3) * w0 +
            (-156 + 347 * (k : K) - 548 * (k : K) ^ 2 + 1152 * (k : K) ^ 3) *
              (w1 * w1 + w1 * w3) +
            (-21 - 602 * (k : K) - 40 * (k : K) ^ 2 - 2048 * (k : K) ^ 3) *
              (w1 * w2 + w2 * w3) +
            (75 - 3 * (k : K) + 256 * (k : K) ^ 2) * (w1 * w3 + w3 * w3) +
            (18 - 72 * (k : K) + 65 * (k : K) ^ 2 - 240 * (k : K) ^ 3) * w0 := by ring
      _ = 0 := by rw [h11, h12, h13, h23, h33]; simp only [w0]; ring
  have horner : aeval (eightDvdEta θ) (eightDvdEtaPoly k) =
      (w1 + w3) * ((w1 + w3) * ((w1 + w3) * ((w1 + w3) +
        (-2 - 44 * (k : K) - 128 * (k : K) ^ 3) * w0) +
        (-59 + 66 * (k : K) - 188 * (k : K) ^ 2 + 192 * (k : K) ^ 3) * w0) +
        (60 + 122 * (k : K) + 188 * (k : K) ^ 2 + 416 * (k : K) ^ 3) * w0) +
        (18 - 72 * (k : K) + 65 * (k : K) ^ 2 - 240 * (k : K) ^ 3) * w0 := by
    simp only [eightDvdEtaPoly_def, map_add, map_mul, map_pow, aeval_X, aeval_C, heta, w0]
    simp only [eq_intCast]
    push_cast
    ring
  rw [horner, h1, h2, h3]

/-- Minimal polynomial over `ℤ` of `eightDvdEtaInt` when `m = 8 * k`. -/
theorem minpoly_eightDvdEtaInt {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm : m % 8 = 0) {k : ℤ} (hmk : (m : ℤ) = 8 * k)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    minpoly ℤ (eightDvdEtaInt hm hroot) = eightDvdEtaPoly k := by
  refine minpoly_int_eq_of_natDegree_four hm0 hm3 hroot hgen ?_ ?_ ?_ ?_
  · rw [coe_eightDvdEtaInt]
    exact adjoin_eightDvdEta_eq_top hm0 hm3 hroot hgen
  · rw [eightDvdEtaPoly_def]; monicity!
  · rw [eightDvdEtaPoly_def]; compute_degree!
  · rw [coe_eightDvdEtaInt]
    exact eightDvdEta_eval_poly hmk hroot

/-- When `8 ∣ m`, `2` does not divide the index of `eightDvdEta θ`. -/
theorem not_two_dvd_eightDvdEta_index {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ 2 ∣ (eightDvdEtaPrim hm0 hm3 hm8 hroot hgen).index := by
  let ηp := eightDvdEtaPrim hm0 hm3 hm8 hroot hgen
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hm16 : m % 16 = 8
  · obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 16 * q + 8 := ⟨((m - 8) / 16 : ℕ), by omega⟩
    let k : ℤ := 2 * q + 1
    have hmk : (m : ℤ) = 8 * k := by dsimp [k]; omega
    have hmin : minpoly ℤ ηp.1 = eightDvdEtaPoly k := by
      simpa [ηp] using minpoly_eightDvdEtaInt hm0 hm3 hm8 hmk hroot hgen
    let φ : Unit → (ZMod 2)[X] := fun _ ↦ X ^ 2 + X + 1
    let e : Unit → ℕ := fun _ ↦ 2
    let Φ : Unit → ℤ[X] := fun _ ↦ X ^ 2 + X + 1
    let H : ℤ[X] := C (-2 - 22 * k - 64 * k ^ 3) * X ^ 3 +
      C (-31 + 33 * k - 94 * k ^ 2 + 96 * k ^ 3) * X ^ 2 +
      C (29 + 61 * k + 94 * k ^ 2 + 208 * k ^ 3) * X +
      C (41 - 36 * k + 130 * q + 130 * q ^ 2 - 120 * k ^ 3)
    have hΦ : ∀ i : Unit, (Φ i).map (Int.castRingHom (ZMod 2)) = φ i := fun _ ↦ by
      simp [Φ, φ]
    have hH : C (2 : ℤ) * H = minpoly ℤ ηp.1 - ∏ i : Unit, Φ i ^ e i := by
      rw [hmin, Fintype.prod_unique]
      simp only [eightDvdEtaPoly_def, Φ, e, H, k, C_add, C_sub, C_mul, C_pow, C_neg, C_1,
        C_ofNat]
      ring
    have hH_mod : H.map (Int.castRingHom (ZMod 2)) = 1 :=
      map_cubic_zmod_two_eq_one
        ⟨-1 - 11 * k - 32 * k ^ 3, by ring⟩
        ⟨1 + 33 * q - 47 * (2 * q + 1) ^ 2 + 48 * (2 * q + 1) ^ 3, by dsimp [k]; ring⟩
        ⟨45 + 61 * q + 47 * (2 * q + 1) ^ 2 + 104 * (2 * q + 1) ^ 3, by dsimp [k]; ring⟩
        (by dsimp [k]; omega)
    exact ηp.not_dvd_index_of_forall_eq_one_or_not_dvd_map
      (fun _ ↦ irreducible_X_sq_add_X_add_one_zmod_two)
      (fun _ ↦ by monicity!) (fun _ _ _ ↦ rfl) (fun _ ↦ by decide) hΦ hH
      (fun _ ↦ Or.inr (by
        rw [hH_mod]
        exact fun hdvd ↦
          irreducible_X_sq_add_X_add_one_zmod_two.not_isUnit (isUnit_of_dvd_one hdvd)))
  · have hm16_0 : m % 16 = 0 := by omega
    obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 16 * q := ⟨(m / 16 : ℕ), by omega⟩
    let k : ℤ := 2 * q
    have hmk : (m : ℤ) = 8 * k := by dsimp [k]; omega
    have hmin : minpoly ℤ ηp.1 = eightDvdEtaPoly k := by
      simpa [ηp] using minpoly_eightDvdEtaInt hm0 hm3 hm8 hmk hroot hgen
    let φ : Bool → (ZMod 2)[X] := fun b ↦ if b then X + 1 else X
    let e : Bool → ℕ := fun _ ↦ 2
    let Φ : Bool → ℤ[X] := fun b ↦ if b then X + 1 else X
    let H : ℤ[X] := C (-2 - 44 * q - 512 * q ^ 3) * X ^ 3 +
      C (-30 + 66 * q - 376 * q ^ 2 + 768 * q ^ 3) * X ^ 2 +
      C (30 + 122 * q + 376 * q ^ 2 + 1664 * q ^ 3) * X +
      C (9 - 72 * q + 130 * q ^ 2 - 960 * q ^ 3)
    have hΦ : ∀ b : Bool, (Φ b).map (Int.castRingHom (ZMod 2)) = φ b := by
      rintro (_ | _) <;> simp [Φ, φ]
    have hH : C (2 : ℤ) * H = minpoly ℤ ηp.1 - ∏ b : Bool, Φ b ^ e b := by
      rw [hmin, Fintype.prod_bool]
      simp only [eightDvdEtaPoly_def, Φ, e, H, k, ↓reduceIte, Bool.false_eq_true, C_add, C_sub,
        C_mul, C_pow, C_neg, C_ofNat]
      ring
    have hH_mod : H.map (Int.castRingHom (ZMod 2)) = 1 :=
      map_cubic_zmod_two_eq_one
        ⟨-1 - 22 * q - 256 * q ^ 3, by ring⟩
        ⟨-15 + 33 * q - 188 * q ^ 2 + 384 * q ^ 3, by ring⟩
        ⟨15 + 61 * q + 188 * q ^ 2 + 832 * q ^ 3, by ring⟩ (by omega)
    have hirr_X_add_one : Irreducible (X + 1 : (ZMod 2)[X]) := by
      have heq : (X + 1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
        rw [C_1, CharTwo.sub_eq_add]
      rw [heq]
      exact irreducible_X_sub_C (1 : ZMod 2)
    have hφ_irr : ∀ b : Bool, Irreducible (φ b) := by
      rintro (_ | _)
      · simpa [φ] using irreducible_X
      · simpa [φ] using hirr_X_add_one
    have hφ_mon : ∀ b : Bool, (φ b).Monic := by
      rintro (_ | _)
      · simp [φ]
      · simp only [φ, ↓reduceIte]; monicity!
    have hφ_inj : Function.Injective φ := by
      rintro (_ | _) (_ | _) h
      · rfl
      · exfalso
        have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
        simp [φ] at h0
      · exfalso
        have h0 := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
        simp [φ] at h0
      · rfl
    exact ηp.not_dvd_index_of_forall_eq_one_or_not_dvd_map hφ_irr hφ_mon hφ_inj
      (fun _ ↦ by decide) hΦ hH (fun b ↦ Or.inr (by
        rw [hH_mod]
        exact fun hdvd ↦ (hφ_irr b).not_isUnit (isUnit_of_dvd_one hdvd)))

/-- When `8 ∣ m`, `2` does not divide the conductor exponent of `eightDvdEtaInt`. -/
theorem not_two_dvd_exponent_eightDvdEta {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ 2 ∣ NumberField.RingOfIntegers.exponent (eightDvdEtaInt hm8 hroot) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  exact not_two_dvd_eightDvdEta_index hm0 hm3 hm8 hroot hgen
    (((eightDvdEtaPrim hm0 hm3 hm8 hroot hgen).dvd_index_iff_dvd_exponent).mpr h)

/-- For an admissible parameter `m` with `8 ∣ m`, the `ℤ`-span of `eightDvdBasisVecs θ` is
`𝓞 K`. -/
theorem span_eightDvdBasisVecs_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Submodule.span ℤ (Set.range fun i : Fin 4 ↦
      (⟨eightDvdBasisVecs θ i, isIntegral_eightDvdBasisVecs hm8 hroot i⟩ : 𝓞 K)) =
      ⊤ := by
  let w := eightDvdBasisVecs θ
  let hwint := isIntegral_eightDvdBasisVecs hm8 hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  let ηp := eightDvdEtaPrim hm.pos hm.ne_three hm8 hroot hgen
  have hη_mem : ((ηp : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range w) := by
    change eightDvdEta θ ∈ Submodule.span ℤ (Set.range w)
    rw [show eightDvdEta θ = w 1 + w 3 by
      simp only [eightDvdEta_def, w, eightDvdBasisVecs_one, eightDvdBasisVecs_three]; ring]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
  have hL_dvd_η : L.cardQuot ∣ ηp.index :=
    span_cardQuot_dvd_index_of_mem w hwint (eightDvdBasisVecs_zero θ)
      (eightDvdBasisVecs_mul_closed hm8 hroot) ηp hη_mem
  have hnot2 : ¬ 2 ∣ L.cardQuot :=
    fun h2 ↦ not_two_dvd_eightDvdEta_index hm.pos hm.ne_three hm8 hroot hgen (h2.trans hL_dvd_η)
  have hL_dvd_θ : L.cardQuot ∣ (thetaIntPrim hroot hgen).index :=
    span_cardQuot_dvd_index_of_mem w hwint (eightDvdBasisVecs_zero θ)
      (eightDvdBasisVecs_mul_closed hm8 hroot)
      (thetaIntPrim hroot hgen) (Submodule.subset_span ⟨1, rfl⟩)
  exact span_eq_top_of_not_two_dvd_cardQuot hm hroot hgen L hL_dvd_θ hnot2

/-- For an admissible parameter `m` with `8 ∣ m`, `NumberField.discr K = expectedDiscr m`. -/
theorem discr_of_mod_eight_eq_zero {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    NumberField.discr K = expectedDiscr m := by
  let w := eightDvdBasisVecs θ
  let hwint := isIntegral_eightDvdBasisVecs hm8 hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  have htop := span_eightDvdBasisVecs_eq_top hm hm8 hroot hgen
  have hcard1 : L.cardQuot = 1 := Submodule.cardQuot_eq_one_iff.mpr htop
  have hdet : eightDvdMatrix.det ≠ 0 := by rw [eightDvdMatrix_det]; norm_num
  have hd_w : Algebra.discr ℚ w = (expectedDiscr m : ℚ) := by
    rw [discr_of_vecMul_theta hm.pos hm.ne_three hroot hgen w eightDvdMatrix
      (eightDvdBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen), eightDvdMatrix_det]
    have hmul : (64 : ℚ) * (expectedDiscr m : ℚ) = ((m : ℚ) ^ 2 + 16) ^ 3 := by
      exact_mod_cast sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero hm8
    linarith
  have hd_L := discr_eq_cardQuot_sq_mul_discr_of_span hm.pos hm.ne_three hroot hgen w hwint
    eightDvdMatrix hdet (eightDvdBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen)
  change Algebra.discr ℚ w = (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) at hd_L
  rw [hcard1, hd_w] at hd_L
  apply Int.cast_injective (α := ℚ)
  simpa using hd_L.symm

/-- For an admissible parameter `m` with `8 ∣ m`, `(thetaIntPrim hroot hgen).index = 2 ^ 4`. -/
theorem theta_index_of_mod_eight_eq_zero {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm8 : m % 8 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (thetaIntPrim hroot hgen).index = 2 ^ 4 := by
  let θp := thetaIntPrim hroot hgen
  have hform := θp.discr_minpoly_eq_index_sq_mul_discr
  rw [coe_thetaIntPrim, minpoly_thetaInt hm.pos hm.ne_three hroot, discr_poly,
    discr_of_mod_eight_eq_zero hm hm8 hroot hgen] at hform
  have hmul : ((m : ℤ) ^ 2 + 16) ^ 3 = 64 * expectedDiscr m :=
    (sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero hm8).symm
  rw [hmul] at hform
  have hpos := expectedDiscr_pos hm.pos
  have hsq : (θp.index : ℤ) ^ 2 = (2 ^ 4 : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination -hform
  have hval : (θp.index : ℤ) = 2 ^ 4 := by nlinarith [θp.index_pos]
  exact_mod_cast hval

end EightDvdCase

/-! ### Unified Discriminant, Proposition 2.1, and Even-Parameter Field Index -/

section MainResults

/-- For any admissible parameter `m` (`IsParam m`) and any number field `K = ℚ(θ)` generated by a
root `θ` of `ratPoly m`, `NumberField.discr K = expectedDiscr m`. -/
theorem discr_eq_expectedDiscr {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    NumberField.discr K = expectedDiscr m := by
  have hmod : m % 2 = 1 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
  rcases hmod with h1 | h2 | h4 | h8
  · rw [discr_of_mod_two_eq_one hm h1 hroot hgen, expectedDiscr_of_mod_two_eq_one h1]
  · exact discr_of_mod_four_eq_two hm h2 hroot hgen
  · exact discr_of_mod_eight_eq_four hm h4 hroot hgen
  · exact discr_of_mod_eight_eq_zero hm h8 hroot hgen

/-- For any admissible parameter `m` (`IsParam m`), the index `I(θ) = [𝓞 K : ℤ[θ]]` equals `2`
when `m.factorization 2 = 0`, `2 ^ 2` when `m.factorization 2 = 1`, `2 ^ 3` when
`m.factorization 2 = 2`, and `2 ^ 4` when `3 ≤ m.factorization 2`. -/
theorem proposition1_theta_index {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (thetaIntPrim hroot hgen).index =
      if m.factorization 2 = 0 then 2
      else if m.factorization 2 = 1 then 2 ^ 2
      else if m.factorization 2 = 2 then 2 ^ 3
      else 2 ^ 4 := by
  have hmod : m % 2 = 1 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
  rcases hmod with h1 | h2 | h4 | h8
  · have hv0 : m.factorization 2 = 0 := (factorization_two_eq_zero_iff hm.pos).mpr h1
    simp [hv0, theta_index_of_mod_two_eq_one hm h1 hroot hgen]
  · have hv1 : m.factorization 2 = 1 := (factorization_two_eq_one_iff m).mpr h2
    simp [hv1, theta_index_of_mod_four_eq_two hm h2 hroot hgen]
  · have hv2 : m.factorization 2 = 2 := (factorization_two_eq_two_iff m).mpr h4
    simp [hv2, theta_index_of_mod_eight_eq_four hm h4 hroot hgen]
  · have hv3 : 3 ≤ m.factorization 2 := (three_le_factorization_two_iff hm.pos).mpr h8
    have h0 : m.factorization 2 ≠ 0 := by omega
    have h1 : m.factorization 2 ≠ 1 := by omega
    have h2 : m.factorization 2 ≠ 2 := by omega
    simp [h0, h1, h2, theta_index_of_mod_eight_eq_zero hm h8 hroot hgen]

/-- For an even admissible parameter `m` (`IsParam m`, `m % 2 = 0`), the field index
`fieldIndex K` equals `1`. -/
theorem fieldIndex_eq_one_of_isParam_even {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hme : m % 2 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    fieldIndex K = 1 := by
  rw [fieldIndex_eq_one_iff_forall_not_isCommonIndexDivisor]
  intro p hp hcomm
  by_cases hp2 : p = 2
  · subst hp2
    have hmod : m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
    rcases hmod with h4 | h8 | h8
    · exact not_two_dvd_twoModFourEta_index hm.pos hm.ne_three h4 hroot hgen
        (hcomm.dvd_index (twoModFourEtaPrim hm.pos hm.ne_three hme hroot hgen))
    · exact not_two_dvd_fourModEightEta_index hm.pos hm.ne_three h8 hroot hgen
        (hcomm.dvd_index (fourModEightEtaPrim hm.pos hm.ne_three (by omega) hroot hgen))
    · exact not_two_dvd_eightDvdEta_index hm.pos hm.ne_three h8 hroot hgen
        (hcomm.dvd_index (eightDvdEtaPrim hm.pos hm.ne_three h8 hroot hgen))
  · exact not_odd_prime_dvd_theta_index hm hroot hgen hp hp2
      (hcomm.dvd_index (thetaIntPrim hroot hgen))

end MainResults

end Papers.arxiv_1801_02232
