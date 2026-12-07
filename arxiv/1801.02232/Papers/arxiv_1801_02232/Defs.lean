module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Index, Prime Ideal
   Factorization in simplest Quartic Fields and counting their discriminants", arXiv:1801.02232v2
   (2018-01-07), https://arxiv.org/abs/1801.02232. Original paper copyright (c) 2018 Mohammed
   Seddik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.NumberTheory.NumberField.Monogenic

import PaperLib.Algebra.Polynomial.PalindromicDiscriminant
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Foundations for Simplest Quartic Fields, Field Indices, and Counting Constants

Foundational definitions and basic API for the formalization of Mohammed Seddik,
*Index, Prime Ideal Factorization in simplest Quartic Fields and counting their discriminants*
(`arXiv:1801.02232v2`, `main.tex`), inside `namespace Papers.arxiv_1801_02232`.

## Main declarations

- **General number field index and characteristic-polynomial discriminant**:
  - `nonempty_integralPrimitiveElement`: every number field admits an integral primitive element.
  - `charpoly_lmul_eq_minpoly`, `discr_charpoly_eq_index_sq_mul_discr`: for any integral primitive
    element $\theta \in \widehat{\mathcal{O}}_{\mathbb{K}}$, the characteristic polynomial
    $F_\theta(X)$ over $\mathbb{Q}$ equals $\mathrm{minpoly}_{\mathbb{Q}}(\theta)$ and satisfies
    $D(F_\theta) = I(\theta)^2 D_{\mathbb{K}}$.
  - `fieldIndex`, `fieldIndex_def`, `fieldIndex_pos`, `fieldIndex_dvd`,
    `dvd_fieldIndex_of_forall`, `dvd_fieldIndex_iff`,
    `not_dvd_fieldIndex_iff_exists_not_dvd_index`,
    `prime_dvd_fieldIndex_iff_isCommonIndexDivisor`,
    `fieldIndex_eq_one_of_isMonogenic`, `fieldIndex_eq_of_algEquiv`:
    the field index $I(\mathbb{K}) = \gcd_{\theta \in \widehat{\mathcal{O}}_{\mathbb{K}}} I(\theta)$
    and its divisibility, monogenicity, and isomorphism invariance API.
- **Simplest quartic polynomials and parameters**:
  - `poly`, `ratPoly`: the defining quartic polynomial
    $P_m(X) = X^4 - m X^3 - 6 X^2 + m X + 1$ over $\mathbb{Z}$ and $\mathbb{Q}$, with monicity,
    degree, coefficient, and evaluation lemmas.
  - `IsParam`: the standing parameter condition $m > 0$ and odd part of $m^2 + 16$ squarefree,
    with positive and negative concrete witnesses.
  - `expectedDiscr`, `four_dvd_sq_add_sixteen_cube`, `sixteen_dvd_sq_add_sixteen_cube`,
    `sixtyfour_dvd_sq_add_sixteen_cube`, `padicValNat_two_eq_factorization`,
    `factorization_two_eq_zero_iff`, `factorization_two_eq_one_iff`,
    `factorization_two_eq_two_iff`, `three_le_factorization_two_iff`,
    `factorization_two_eq_three_iff`, `four_le_factorization_two_iff`: the expected field
    discriminant formula in terms of $m \bmod 8$ and $v_2(m)$, with exact divisibility guards and
    positivity.
  - `IsSimplestQuarticSubfield`, `subfieldDiscr`, `subfieldIndex`, `countingSet`,
    `countingFunction`, `totalCountingSet`, `totalCountingFunction`: canonical complex subfields
    $\mathbb{K}_m \subseteq \mathbb{C}$ and counting functions $N(x, i)$ and $N(x)$.
  - `eulerFactor`, `eulerConst`, `five_le_of_prime_mod_four_eq_one`, `multipliable_eulerConst`,
    `eulerConst_pos`, `trueC2`, `trueC1`, `trueTotalConst`, `paperC2`, `paperC1`,
    `paperTotalConst`: the convergent Euler product over primes $p \equiv 1 \pmod 4$ and both the
    true asymptotic constants and the literal constants stated in the source paper.

## Source correspondence

- Section 1.1, Equations (1.1)–(1.2): `discr_charpoly_eq_index_sq_mul_discr`,
  `fieldIndex`, `not_dvd_fieldIndex_iff_exists_not_dvd_index`, and API.
- Abstract and Section 1.3: `poly`, `ratPoly`, `IsParam`.
- Section 2.2, Equation (2.1) and Corollary: `IsSimplestQuarticSubfield`,
  `countingFunction`, `totalCountingSet`, `totalCountingFunction`.
- Theorem 2.2 and Corollary constants: `eulerConst`, `trueC1`, `trueC2`,
  `trueTotalConst`, `paperC1`, `paperC2`, `paperTotalConst`.

## Formalization notes

In `arXiv:1801.02232v2`, Theorem 2.2 and its Corollary state constants `paperC2`,
`paperC1`, and `paperTotalConst` that undercount the $m \equiv 1 \pmod 2$ and $v_2(m) = 1$
contributions by a factor of $2$; the corrected constants are `trueC2`, `trueC1`, and
`trueTotalConst`, which satisfy `paperC2 < trueC2`, `paperC1 < trueC1`, and
`paperTotalConst < trueTotalConst`.
-/

@[expose] public section

open scoped NumberField
open NumberField Polynomial

namespace Papers.arxiv_1801_02232

section FieldIndex

variable (K : Type*) [Field K] [NumberField K]

/-- Every number field admits an integral primitive element, obtained by clearing denominators on
a primitive element over `ℚ`. -/
theorem nonempty_integralPrimitiveElement :
    Nonempty (TauCeti.NumberField.IntegralPrimitiveElement K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ ({α} : Finset K)
  have hyα : IsIntegral ℤ (y • α) := hy α (Finset.mem_singleton_self α)
  let θ : 𝓞 K := ⟨y • α, hyα⟩
  have hcoe : (θ : K) = α * algebraMap ℚ K (y : ℚ) := by
    change y • α = α * algebraMap ℚ K (y : ℚ)
    rw [zsmul_eq_mul, mul_comm, map_intCast]
  have hyq : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy0
  have hadj_if : IntermediateField.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [hcoe, IntermediateField.adjoin_simple_mul_algebraMap α (y : ℚ) hyq]
    exact hα
  have hadj_alg : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ (θ : K))).mp hadj_if
  exact ⟨⟨θ, hadj_alg⟩⟩

/-- The field index `I(K)` of a number field `K`, defined as the greatest common divisor of the
indices `[𝓞 K : ℤ[θ]]` over all integral primitive elements `θ` of `K`. -/
noncomputable def fieldIndex : ℕ :=
  (Submodule.IsPrincipal.generator
    (Ideal.span
      (Set.range fun θ : TauCeti.NumberField.IntegralPrimitiveElement K ↦
        (θ.index : ℤ)))).natAbs

/-- Definitional characterization of `fieldIndex`. -/
theorem fieldIndex_def :
    fieldIndex K =
      (Submodule.IsPrincipal.generator
        (Ideal.span
          (Set.range fun θ : TauCeti.NumberField.IntegralPrimitiveElement K ↦
            (θ.index : ℤ)))).natAbs :=
  rfl

variable {K}

/-- For any integral primitive element `θ` of `K`, the characteristic polynomial over `ℚ` of left
multiplication by `θ` equals `minpoly ℚ ((θ : 𝓞 K) : K)`. -/
theorem charpoly_lmul_eq_minpoly (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    (Algebra.lmul ℚ K ((θ : 𝓞 K) : K)).charpoly = minpoly ℚ ((θ : 𝓞 K) : K) := by
  let x : K := ((θ : 𝓞 K) : K)
  have hx : Algebra.adjoin ℚ {x} = ⊤ := θ.2
  have hint : IsIntegral ℚ x := IsIntegral.of_finite ℚ x
  have hdvd : minpoly ℚ x ∣ (Algebra.lmul ℚ K x).charpoly :=
    minpoly.dvd ℚ x (Algebra.aeval_self_charpoly_lmul x)
  have hdeg : ((Algebra.lmul ℚ K x).charpoly).natDegree = (minpoly ℚ x).natDegree :=
    (LinearMap.charpoly_natDegree (Algebra.lmul ℚ K x)).trans
      ((PowerBasis.ofAdjoinEqTop' hint hx).finrank.trans
        (PowerBasis.ofAdjoinEqTop'_dim hint hx))
  exact (Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd hdeg.le
    (by rw [(minpoly.monic hint).leadingCoeff, (LinearMap.charpoly_monic _).leadingCoeff])).symm

/-- Discriminant-index relation for the characteristic polynomial `F_θ` of an integral primitive
element `θ` of `K` over `ℚ`: `D(F_θ) = I(θ)^2 * D_K`. -/
theorem discr_charpoly_eq_index_sq_mul_discr
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    ((Algebra.lmul ℚ K ((θ : 𝓞 K) : K)).charpoly).discr =
      ((θ.index : ℤ) ^ 2 * NumberField.discr K : ℚ) := by
  let θ₀ : 𝓞 K := (θ : 𝓞 K)
  have hfrac : minpoly ℚ (θ₀ : K) = (minpoly ℤ θ₀).map (algebraMap ℤ ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ₀.isIntegral_coe,
      RingOfIntegers.minpoly_coe]
  have hdiscr : (minpoly ℤ θ₀).discr = (θ.index : ℤ) ^ 2 * NumberField.discr K :=
    θ.discr_minpoly_eq_index_sq_mul_discr
  rw [charpoly_lmul_eq_minpoly θ]
  change (minpoly ℚ (θ₀ : K)).discr = ((θ.index : ℤ) ^ 2 * NumberField.discr K : ℚ)
  rw [hfrac, Polynomial.discr_map_of_monic (algebraMap ℤ ℚ) (minpoly.monic θ₀.isIntegral),
    hdiscr, eq_intCast]
  push_cast
  rfl

/-- The field index divides the index of every integral primitive element of `K`. -/
theorem fieldIndex_dvd (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    fieldIndex K ∣ θ.index := by
  rw [fieldIndex_def, ← Int.dvd_natCast]
  exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (Ideal.subset_span ⟨θ, rfl⟩)

/-- A natural number dividing the index of every integral primitive element of `K` divides the
field index of `K`. -/
theorem dvd_fieldIndex_of_forall {d : ℕ}
    (h : ∀ θ : TauCeti.NumberField.IntegralPrimitiveElement K, d ∣ θ.index) :
    d ∣ fieldIndex K := by
  rw [fieldIndex_def, ← Int.natCast_dvd]
  refine Submodule.IsPrincipal.dvd_generator_span_iff.mpr ?_
  rintro _ ⟨θ, rfl⟩
  exact Int.natCast_dvd_natCast.mpr (h θ)

/-- Divisibility of `fieldIndex K` is equivalent to dividing `θ.index` for every integral
primitive element `θ` of `K`. -/
@[simp, grind =]
theorem dvd_fieldIndex_iff {d : ℕ} :
    d ∣ fieldIndex K ↔ ∀ θ : TauCeti.NumberField.IntegralPrimitiveElement K, d ∣ θ.index :=
  ⟨fun hd θ ↦ hd.trans (fieldIndex_dvd θ), dvd_fieldIndex_of_forall⟩

/-- A natural number `d` fails to divide `fieldIndex K` if and only if some integral primitive
element `θ` of `K` satisfies `¬ d ∣ θ.index`. -/
theorem not_dvd_fieldIndex_iff_exists_not_dvd_index {d : ℕ} :
    ¬ d ∣ fieldIndex K ↔ ∃ θ : TauCeti.NumberField.IntegralPrimitiveElement K, ¬ d ∣ θ.index := by
  rw [dvd_fieldIndex_iff]
  push Not
  rfl

variable (K) in
/-- The field index of any number field is strictly positive. -/
theorem fieldIndex_pos : 0 < fieldIndex K := by
  obtain ⟨θ⟩ := nonempty_integralPrimitiveElement K
  exact Nat.pos_of_dvd_of_pos (fieldIndex_dvd θ) θ.index_pos

variable (K) in
/-- The field index of any number field is nonzero. -/
theorem fieldIndex_ne_zero : fieldIndex K ≠ 0 :=
  (fieldIndex_pos K).ne'

/-- A natural number divides `fieldIndex K` if and only if it is a common index divisor of `K`. -/
theorem prime_dvd_fieldIndex_iff_isCommonIndexDivisor {p : ℕ} :
    p ∣ fieldIndex K ↔ TauCeti.NumberField.IsCommonIndexDivisor p K :=
  dvd_fieldIndex_iff.trans TauCeti.NumberField.isCommonIndexDivisor_iff.symm

/-- A monogenic number field has field index `1`. -/
theorem fieldIndex_eq_one_of_isMonogenic (h : TauCeti.NumberField.IsMonogenic K) :
    fieldIndex K = 1 := by
  obtain ⟨θ, hθ⟩ := TauCeti.NumberField.isMonogenic_iff_exists_index_eq_one.mp h
  exact Nat.dvd_one.mp (hθ ▸ fieldIndex_dvd θ)

/-- A number field with field index strictly greater than `1` is not monogenic. -/
theorem not_isMonogenic_of_one_lt_fieldIndex (h : 1 < fieldIndex K) :
    ¬ TauCeti.NumberField.IsMonogenic K :=
  fun hm ↦ h.ne' (fieldIndex_eq_one_of_isMonogenic hm)

/-- A number field of degree `1` over `ℚ` has field index `1`. -/
theorem fieldIndex_eq_one_of_finrank_eq_one (h : Module.finrank ℚ K = 1) :
    fieldIndex K = 1 := by
  obtain ⟨θ⟩ := nonempty_integralPrimitiveElement K
  have h1 := TauCeti.NumberField.IntegralPrimitiveElement.index_eq_one_of_finrank_eq_one h θ
  exact Nat.dvd_one.mp (h1 ▸ fieldIndex_dvd θ)

/-- The field index of `ℚ` is `1`. -/
@[simp]
theorem fieldIndex_rat : fieldIndex ℚ = 1 :=
  fieldIndex_eq_one_of_isMonogenic TauCeti.NumberField.isMonogenic_rat

/-- The field index of `K` is `1` if and only if no prime is a common index divisor of `K`. -/
theorem fieldIndex_eq_one_iff_forall_not_isCommonIndexDivisor :
    fieldIndex K = 1 ↔ ∀ p : ℕ, p.Prime → ¬ TauCeti.NumberField.IsCommonIndexDivisor p K := by
  constructor
  · intro h p hp
    rw [← prime_dvd_fieldIndex_iff_isCommonIndexDivisor, h]
    exact hp.not_dvd_one
  · intro h
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    exact h p hp (prime_dvd_fieldIndex_iff_isCommonIndexDivisor.mp hpdvd)

end FieldIndex

section AlgEquiv

private noncomputable def mapIntegralPrimitiveElement {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃ₐ[ℚ] L)
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    TauCeti.NumberField.IntegralPrimitiveElement L :=
  let e₀ : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e.toRingEquiv
  ⟨e₀ θ.1, by
    have hcoe : ((e₀ θ.1 : 𝓞 L) : L) = e.toAlgHom (θ.1 : K) := rfl
    rw [hcoe, ← AlgHom.map_adjoin_singleton, θ.2, Algebra.map_top, AlgHom.range_eq_top]
    exact e.surjective⟩

private theorem index_mapIntegralPrimitiveElement {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (e : K ≃ₐ[ℚ] L)
    (θ : TauCeti.NumberField.IntegralPrimitiveElement K) :
    (mapIntegralPrimitiveElement e θ).index = θ.index := by
  let e₀ : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let eAlg : 𝓞 K ≃ₐ[ℤ] 𝓞 L := e₀.toIntAlgEquiv
  let eL : 𝓞 K ≃ₗ[ℤ] 𝓞 L := eAlg.toLinearEquiv
  have hθ : (mapIntegralPrimitiveElement e θ).1 = eAlg θ.1 := rfl
  have heL : ∀ z : 𝓞 K, eL z = eAlg z := fun _ ↦ rfl
  have hsub : θ.adjoin.toSubmodule.map (eL : 𝓞 K →ₗ[ℤ] 𝓞 L) =
      (mapIntegralPrimitiveElement e θ).adjoin.toSubmodule := by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Subalgebra.mem_toSubmodule,
      TauCeti.NumberField.IntegralPrimitiveElement.mem_adjoin_iff]
    constructor
    · rintro ⟨x, ⟨G, rfl⟩, rfl⟩
      refine ⟨G, ?_⟩
      rw [hθ, heL]
      exact Polynomial.aeval_algHom_apply eAlg θ.1 G
    · rintro ⟨G, rfl⟩
      refine ⟨Polynomial.aeval θ.1 G, ⟨G, rfl⟩, ?_⟩
      rw [hθ, heL]
      exact (Polynomial.aeval_algHom_apply eAlg θ.1 G).symm
  have hq : (𝓞 K ⧸ θ.adjoin.toSubmodule) ≃ₗ[ℤ]
      (𝓞 L ⧸ (mapIntegralPrimitiveElement e θ).adjoin.toSubmodule) :=
    Submodule.Quotient.equiv θ.adjoin.toSubmodule
      (mapIntegralPrimitiveElement e θ).adjoin.toSubmodule eL hsub
  rw [TauCeti.NumberField.IntegralPrimitiveElement.index_def,
    TauCeti.NumberField.IntegralPrimitiveElement.index_def]
  exact (Nat.card_congr hq.toEquiv).symm

/-- Isomorphic number fields have equal field indices. -/
theorem fieldIndex_eq_of_algEquiv {K L : Type*} [Field K] [Field L] [NumberField K]
    [NumberField L] (e : K ≃ₐ[ℚ] L) : fieldIndex K = fieldIndex L := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [dvd_fieldIndex_iff]
    intro φ
    rw [← index_mapIntegralPrimitiveElement e.symm φ]
    exact fieldIndex_dvd _
  · rw [dvd_fieldIndex_iff]
    intro θ
    rw [← index_mapIntegralPrimitiveElement e θ]
    exact fieldIndex_dvd _

end AlgEquiv

/-! ### Defining Quartic Polynomials -/

section Polynomials

/-- The defining integer polynomial `P_m(X) = X^4 - m X^3 - 6 X^2 + m X + 1` of the simplest
quartic field attached to `m : ℕ`. -/
noncomputable def poly (m : ℕ) : ℤ[X] :=
  X ^ 4 - C (m : ℤ) * X ^ 3 - C 6 * X ^ 2 + C (m : ℤ) * X + 1

/-- The defining rational polynomial `P_m(X) ∈ ℚ[X]` of the simplest quartic field attached to
`m : ℕ`. -/
noncomputable def ratPoly (m : ℕ) : ℚ[X] :=
  (poly m).map (Int.castRingHom ℚ)

/-- Definitional formula for `poly m`. -/
theorem poly_def (m : ℕ) :
    poly m = X ^ 4 - C (m : ℤ) * X ^ 3 - C 6 * X ^ 2 + C (m : ℤ) * X + 1 := rfl

/-- Definitional formula for `ratPoly m`. -/
theorem ratPoly_def (m : ℕ) : ratPoly m = (poly m).map (Int.castRingHom ℚ) := rfl

/-- Mapping `poly m` to `ℚ[X]` via `algebraMap ℤ ℚ` yields `ratPoly m`. -/
theorem map_poly_rat (m : ℕ) : (poly m).map (algebraMap ℤ ℚ) = ratPoly m := rfl

/-- Explicit polynomial expansion of `ratPoly m`. -/
theorem ratPoly_eq_X_pow_four (m : ℕ) :
    ratPoly m = X ^ 4 - C (m : ℚ) * X ^ 3 - C 6 * X ^ 2 + C (m : ℚ) * X + 1 := by
  simp [ratPoly_def, poly_def, map_ofNat]

/-- `poly m` is monic of degree `4` for every `m : ℕ`. -/
@[simp]
theorem monic_poly (m : ℕ) : (poly m).Monic := by
  rw [poly_def]; monicity!

/-- `poly m` has natural degree `4` for every `m : ℕ`. -/
@[simp]
theorem natDegree_poly (m : ℕ) : (poly m).natDegree = 4 := by
  rw [poly_def]; compute_degree!

/-- `ratPoly m` is monic for every `m : ℕ`. -/
@[simp]
theorem monic_ratPoly (m : ℕ) : (ratPoly m).Monic := (monic_poly m).map _

/-- `ratPoly m` has natural degree `4` for every `m : ℕ`. -/
@[simp]
theorem natDegree_ratPoly (m : ℕ) : (ratPoly m).natDegree = 4 := by
  rw [ratPoly_def, (monic_poly m).natDegree_map, natDegree_poly]

/-- `poly m` is nonzero for every `m : ℕ`. -/
@[simp]
theorem poly_ne_zero (m : ℕ) : poly m ≠ 0 := (monic_poly m).ne_zero

/-- `ratPoly m` is nonzero for every `m : ℕ`. -/
@[simp]
theorem ratPoly_ne_zero (m : ℕ) : ratPoly m ≠ 0 := (monic_ratPoly m).ne_zero

@[simp]
theorem coeff_poly_zero (m : ℕ) : (poly m).coeff 0 = 1 := by
  simp only [poly_def, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

@[simp]
theorem coeff_poly_one (m : ℕ) : (poly m).coeff 1 = (m : ℤ) := by
  simp only [poly_def, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

@[simp]
theorem coeff_poly_two (m : ℕ) : (poly m).coeff 2 = -6 := by
  simp only [poly_def, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

@[simp]
theorem coeff_poly_three (m : ℕ) : (poly m).coeff 3 = -(m : ℤ) := by
  simp only [poly_def, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

@[simp]
theorem coeff_poly_four (m : ℕ) : (poly m).coeff 4 = 1 := by
  simp only [poly_def, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  norm_num

/-- All coefficients of `poly m` above degree `4` vanish. -/
theorem coeff_poly_of_lt (m : ℕ) {n : ℕ} (hn : 4 < n) : (poly m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_poly m).symm ▸ hn)

/-- The `n`-th coefficient of `ratPoly m` is the `n`-th coefficient of `poly m` cast to `ℚ`. -/
@[simp]
theorem coeff_ratPoly (m n : ℕ) : (ratPoly m).coeff n = ((poly m).coeff n : ℚ) := by
  simp [ratPoly_def]

/-- Evaluation formula for `poly m` over `ℤ`. -/
theorem poly_eval (m : ℕ) (x : ℤ) :
    (poly m).eval x = x ^ 4 - (m : ℤ) * x ^ 3 - 6 * x ^ 2 + (m : ℤ) * x + 1 := by
  simp [poly_def]

/-- Algebra evaluation formula for `poly m` in any commutative ring `R`. -/
theorem aeval_poly {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    Polynomial.aeval x (poly m) = x ^ 4 - (m : R) * x ^ 3 - 6 * x ^ 2 + (m : R) * x + 1 := by
  simp [poly_def, map_ofNat]

/-- Evaluation formula for `ratPoly m` over `ℚ`. -/
theorem ratPoly_eval (m : ℕ) (x : ℚ) :
    (ratPoly m).eval x = x ^ 4 - (m : ℚ) * x ^ 3 - 6 * x ^ 2 + (m : ℚ) * x + 1 := by
  simp [ratPoly_eq_X_pow_four]

/-- Algebra evaluation formula for `ratPoly m` in any `ℚ`-algebra `R`. -/
theorem aeval_ratPoly {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) (x : R) :
    Polynomial.aeval x (ratPoly m) = x ^ 4 - (m : R) * x ^ 3 - 6 * x ^ 2 + (m : R) * x + 1 := by
  simp [ratPoly_eq_X_pow_four, map_ofNat]

@[simp] theorem poly_eval_zero (m : ℕ) : (poly m).eval 0 = 1 := by simp [poly_eval]
@[simp] theorem poly_eval_one (m : ℕ) : (poly m).eval 1 = -4 := by simp only [poly_eval]; ring
@[simp] theorem poly_eval_neg_one (m : ℕ) : (poly m).eval (-1) = -4 := by
  simp only [poly_eval]; ring
@[simp] theorem ratPoly_eval_zero (m : ℕ) : (ratPoly m).eval 0 = 1 := by simp [ratPoly_eval]
@[simp] theorem ratPoly_eval_one (m : ℕ) : (ratPoly m).eval 1 = -4 := by
  simp only [ratPoly_eval]; ring
@[simp] theorem ratPoly_eval_neg_one (m : ℕ) : (ratPoly m).eval (-1) = -4 := by
  simp only [ratPoly_eval]; ring

end Polynomials

/-! ### Standing Parameter Predicate -/

section IsParam

/-- Standing parameter predicate `IsParam m` for the simplest quartic family: `m > 0` and the
odd part of `m^2 + 16` is squarefree. -/
def IsParam (m : ℕ) : Prop :=
  0 < m ∧ Squarefree (ordCompl[2] (m ^ 2 + 16))

/-- Definitional equality for `IsParam`. -/
theorem isParam_def (m : ℕ) :
    IsParam m = (0 < m ∧ Squarefree (ordCompl[2] (m ^ 2 + 16))) :=
  rfl

/-- Characterization of `IsParam m` as positivity of `m` and squarefreeness of the odd part of
`m^2 + 16`. -/
@[simp, grind =]
theorem isParam_iff {m : ℕ} :
    IsParam m ↔ 0 < m ∧ Squarefree (ordCompl[2] (m ^ 2 + 16)) :=
  Iff.rfl

/-- Every admissible parameter `m` is strictly positive. -/
theorem IsParam.pos {m : ℕ} (hm : IsParam m) : 0 < m :=
  hm.1

/-- Every admissible parameter `m` is nonzero. -/
theorem IsParam.ne_zero {m : ℕ} (hm : IsParam m) : m ≠ 0 :=
  hm.pos.ne'

/-- For every admissible parameter `m`, the odd part `ordCompl[2] (m^2 + 16)` is squarefree. -/
theorem IsParam.squarefree_ordCompl {m : ℕ} (hm : IsParam m) :
    Squarefree (ordCompl[2] (m ^ 2 + 16)) :=
  hm.2

/-- Every admissible parameter `m` gives a positive `m^2 + 16`. -/
theorem IsParam.sq_add_sixteen_pos {m : ℕ} (hm : IsParam m) : 0 < m ^ 2 + 16 := by
  have hpos := hm.pos
  positivity

/-- The odd part of `m^2 + 16` is positive for every admissible parameter `m`. -/
theorem IsParam.ordCompl_pos {m : ℕ} (hm : IsParam m) :
    0 < ordCompl[2] (m ^ 2 + 16) :=
  Nat.ordCompl_pos 2 hm.sq_add_sixteen_pos.ne'

/-- `m = 0` is not an admissible parameter. -/
theorem not_isParam_zero : ¬ IsParam 0 := by
  simp [isParam_iff]

/-- `m = 3` is not an admissible parameter since `3^2 + 16 = 5^2`. -/
theorem not_isParam_three : ¬ IsParam 3 := by
  intro h
  have hsq : Squarefree (ordCompl[2] (3 ^ 2 + 16)) := h.squarefree_ordCompl
  have hord : ordCompl[2] (3 ^ 2 + 16) = 25 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 25 Nat.prime_two).mpr (Or.inr (by decide))
  rw [hord] at hsq
  have h5 : IsUnit 5 := hsq 5 ⟨1, by norm_num⟩
  exact absurd h5 (by decide)

/-- Every admissible parameter `m` satisfies `m ≠ 3`. -/
theorem IsParam.ne_three {m : ℕ} (hm : IsParam m) : m ≠ 3 := by
  rintro rfl
  exact not_isParam_three hm

/-- `m = 22` is not an admissible parameter since `22^2 + 16 = 4 * 5^3`. -/
theorem not_isParam_twentyTwo : ¬ IsParam 22 := by
  intro h
  have hsq : Squarefree (ordCompl[2] (22 ^ 2 + 16)) := h.squarefree_ordCompl
  have hmul : 22 ^ 2 + 16 = 2 ^ 2 * 125 := by norm_num
  have hord : ordCompl[2] (22 ^ 2 + 16) = 125 := by
    rw [hmul]
    exact Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two (by decide)
  rw [hord] at hsq
  have h5 : IsUnit 5 := hsq 5 ⟨5, by norm_num⟩
  exact absurd h5 (by decide)

/-- `m = 1` is an admissible parameter (`1^2 + 16 = 17`). -/
theorem isParam_one : IsParam 1 := by
  refine ⟨by decide, ?_⟩
  have hord : ordCompl[2] (1 ^ 2 + 16) = 17 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 17 Nat.prime_two).mpr (Or.inr (by decide))
  rw [hord]
  exact (by decide : Nat.Prime 17).squarefree

/-- `m = 2` is an admissible parameter (`2^2 + 16 = 2^2 * 5`). -/
theorem isParam_two : IsParam 2 := by
  refine ⟨by decide, ?_⟩
  have hmul : 2 ^ 2 + 16 = 2 ^ 2 * 5 := by norm_num
  have hord : ordCompl[2] (2 ^ 2 + 16) = 5 := by
    rw [hmul]
    exact Nat.ordCompl_pow_mul_of_not_dvd 2 Nat.prime_two (by decide)
  rw [hord]
  exact (by decide : Nat.Prime 5).squarefree

/-- `m = 4` is an admissible parameter (`4^2 + 16 = 2^5`). -/
theorem isParam_four : IsParam 4 := by
  refine ⟨by decide, ?_⟩
  have hmul : 4 ^ 2 + 16 = 2 ^ 5 := by norm_num
  have hord : ordCompl[2] (4 ^ 2 + 16) = 1 := by
    rw [hmul]
    exact Nat.ordCompl_self_pow Nat.prime_two
  rw [hord]
  exact squarefree_one

/-- `m = 8` is an admissible parameter (`8^2 + 16 = 2^4 * 5`). -/
theorem isParam_eight : IsParam 8 := by
  refine ⟨by decide, ?_⟩
  have hmul : 8 ^ 2 + 16 = 2 ^ 4 * 5 := by norm_num
  have hord : ordCompl[2] (8 ^ 2 + 16) = 5 := by
    rw [hmul]
    exact Nat.ordCompl_pow_mul_of_not_dvd 4 Nat.prime_two (by decide)
  rw [hord]
  exact (by decide : Nat.Prime 5).squarefree

/-- `m = 16` is an admissible parameter (`16^2 + 16 = 2^4 * 17`). -/
theorem isParam_sixteen : IsParam 16 := by
  refine ⟨by decide, ?_⟩
  have hmul : 16 ^ 2 + 16 = 2 ^ 4 * 17 := by norm_num
  have hord : ordCompl[2] (16 ^ 2 + 16) = 17 := by
    rw [hmul]
    exact Nat.ordCompl_pow_mul_of_not_dvd 4 Nat.prime_two (by decide)
  rw [hord]
  exact (by decide : Nat.Prime 17).squarefree

end IsParam

/-! ### Expected Field Discriminant Helper -/

section ExpectedDiscr

/-- Expected field discriminant of the simplest quartic field attached to `m : ℕ`, expressed in
terms of the `2`-adic residue class of `m`. -/
def expectedDiscr (m : ℕ) : ℤ :=
  if m % 2 = 1 then ((m : ℤ) ^ 2 + 16) ^ 3
  else if m % 4 = 2 then (((m : ℤ) ^ 2 + 16) ^ 3) / 4
  else if m % 8 = 4 then (((m : ℤ) ^ 2 + 16) ^ 3) / 16
  else (((m : ℤ) ^ 2 + 16) ^ 3) / 64

/-- Definitional formula for `expectedDiscr`. -/
theorem expectedDiscr_def (m : ℕ) :
    expectedDiscr m =
      if m % 2 = 1 then ((m : ℤ) ^ 2 + 16) ^ 3
      else if m % 4 = 2 then (((m : ℤ) ^ 2 + 16) ^ 3) / 4
      else if m % 8 = 4 then (((m : ℤ) ^ 2 + 16) ^ 3) / 16
      else (((m : ℤ) ^ 2 + 16) ^ 3) / 64 :=
  rfl

/-- When `m` is even, `4` divides `(m^2 + 16)^3` in `ℤ`. -/
theorem four_dvd_sq_add_sixteen_cube {m : ℕ} (hm : m % 2 = 0) :
    (4 : ℤ) ∣ ((m : ℤ) ^ 2 + 16) ^ 3 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k := ⟨(m / 2 : ℕ), by omega⟩
  refine ⟨16 * (k ^ 2 + 4) ^ 3, ?_⟩
  rw [hk]
  ring

/-- When `4 ∣ m`, `16` divides `(m^2 + 16)^3` in `ℤ`. -/
theorem sixteen_dvd_sq_add_sixteen_cube {m : ℕ} (hm : m % 4 = 0) :
    (16 : ℤ) ∣ ((m : ℤ) ^ 2 + 16) ^ 3 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (m : ℤ) = 4 * k := ⟨(m / 4 : ℕ), by omega⟩
  refine ⟨256 * (k ^ 2 + 1) ^ 3, ?_⟩
  rw [hk]
  ring

/-- When `8 ∣ m`, `64` divides `(m^2 + 16)^3` in `ℤ`. -/
theorem sixtyfour_dvd_sq_add_sixteen_cube {m : ℕ} (hm : m % 8 = 0) :
    (64 : ℤ) ∣ ((m : ℤ) ^ 2 + 16) ^ 3 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (m : ℤ) = 8 * k := ⟨(m / 8 : ℕ), by omega⟩
  refine ⟨64 * (4 * k ^ 2 + 1) ^ 3, ?_⟩
  rw [hk]
  ring

/-- Value of `expectedDiscr m` when `m % 2 = 1`. -/
theorem expectedDiscr_of_mod_two_eq_one {m : ℕ} (hm : m % 2 = 1) :
    expectedDiscr m = ((m : ℤ) ^ 2 + 16) ^ 3 := by
  simp [expectedDiscr_def, hm]

/-- Value of `expectedDiscr m` when `m % 4 = 2`. -/
theorem expectedDiscr_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    expectedDiscr m = (((m : ℤ) ^ 2 + 16) ^ 3) / 4 := by
  have hm2 : m % 2 ≠ 1 := by omega
  simp [expectedDiscr_def, hm2, hm]

/-- Value of `expectedDiscr m` when `m % 8 = 4`. -/
theorem expectedDiscr_of_mod_eight_eq_four {m : ℕ} (hm : m % 8 = 4) :
    expectedDiscr m = (((m : ℤ) ^ 2 + 16) ^ 3) / 16 := by
  have hm2 : m % 2 ≠ 1 := by omega
  have hm4 : m % 4 ≠ 2 := by omega
  simp [expectedDiscr_def, hm2, hm4, hm]

/-- Value of `expectedDiscr m` when `m % 8 = 0`. -/
theorem expectedDiscr_of_mod_eight_eq_zero {m : ℕ} (hm : m % 8 = 0) :
    expectedDiscr m = (((m : ℤ) ^ 2 + 16) ^ 3) / 64 := by
  have hm2 : m % 2 ≠ 1 := by omega
  have hm4 : m % 4 ≠ 2 := by omega
  have hm8 : m % 8 ≠ 4 := by omega
  simp [expectedDiscr_def, hm2, hm4, hm8]

/-- Exact cleared-denominator identity for `m ≡ 2 (mod 4)`. -/
theorem four_mul_expectedDiscr_of_mod_four_eq_two {m : ℕ} (hm : m % 4 = 2) :
    4 * expectedDiscr m = ((m : ℤ) ^ 2 + 16) ^ 3 := by
  rw [expectedDiscr_of_mod_four_eq_two hm]
  exact Int.mul_ediv_cancel' (four_dvd_sq_add_sixteen_cube (by omega))

/-- Exact cleared-denominator identity for `m ≡ 4 (mod 8)`. -/
theorem sixteen_mul_expectedDiscr_of_mod_eight_eq_four {m : ℕ} (hm : m % 8 = 4) :
    16 * expectedDiscr m = ((m : ℤ) ^ 2 + 16) ^ 3 := by
  rw [expectedDiscr_of_mod_eight_eq_four hm]
  exact Int.mul_ediv_cancel' (sixteen_dvd_sq_add_sixteen_cube (by omega))

/-- Exact cleared-denominator identity for `m ≡ 0 (mod 8)`. -/
theorem sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero {m : ℕ} (hm : m % 8 = 0) :
    64 * expectedDiscr m = ((m : ℤ) ^ 2 + 16) ^ 3 := by
  rw [expectedDiscr_of_mod_eight_eq_zero hm]
  exact Int.mul_ediv_cancel' (sixtyfour_dvd_sq_add_sixteen_cube hm)

/-- The `2`-adic valuation `padicValNat 2 m` coincides with `m.factorization 2` for all `m : ℕ`. -/
theorem padicValNat_two_eq_factorization (m : ℕ) :
    padicValNat 2 m = m.factorization 2 :=
  Nat.padicValNat_def.trans (Nat.factorization_def m Nat.prime_two).symm

/-- For `m > 0`, `m.factorization 2 = 0` holds if and only if `m % 2 = 1`. -/
theorem factorization_two_eq_zero_iff {m : ℕ} (hm : 0 < m) :
    m.factorization 2 = 0 ↔ m % 2 = 1 := by
  have h1 : 1 ≤ m.factorization 2 ↔ 2 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne' (k := 1)).symm
  omega

/-- For every `m : ℕ`, `m.factorization 2 = 1` holds if and only if `m % 4 = 2`. -/
theorem factorization_two_eq_one_iff (m : ℕ) :
    m.factorization 2 = 1 ↔ m % 4 = 2 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have h1 : 1 ≤ m.factorization 2 ↔ 2 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm0 (k := 1)).symm
  have h2 : 2 ≤ m.factorization 2 ↔ 4 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm0 (k := 2)).symm
  omega

/-- For every `m : ℕ`, `m.factorization 2 = 2` holds if and only if `m % 8 = 4`. -/
theorem factorization_two_eq_two_iff (m : ℕ) :
    m.factorization 2 = 2 ↔ m % 8 = 4 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have h2 : 2 ≤ m.factorization 2 ↔ 4 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm0 (k := 2)).symm
  have h3 : 3 ≤ m.factorization 2 ↔ 8 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm0 (k := 3)).symm
  omega

/-- For `m > 0`, `3 ≤ m.factorization 2` holds if and only if `m % 8 = 0`. -/
theorem three_le_factorization_two_iff {m : ℕ} (hm : 0 < m) :
    3 ≤ m.factorization 2 ↔ m % 8 = 0 := by
  have h3 : 3 ≤ m.factorization 2 ↔ 8 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne' (k := 3)).symm
  omega

/-- For every `m : ℕ`, `m.factorization 2 = 3` holds if and only if `m % 16 = 8`. -/
theorem factorization_two_eq_three_iff (m : ℕ) :
    m.factorization 2 = 3 ↔ m % 16 = 8 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have h3 : 3 ≤ m.factorization 2 ↔ 8 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm0 (k := 3)).symm
  have h4 : 4 ≤ m.factorization 2 ↔ 16 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm0 (k := 4)).symm
  omega

/-- For `m > 0`, `4 ≤ m.factorization 2` holds if and only if `m % 16 = 0`. -/
theorem four_le_factorization_two_iff {m : ℕ} (hm : 0 < m) :
    4 ≤ m.factorization 2 ↔ m % 16 = 0 := by
  have h4 : 4 ≤ m.factorization 2 ↔ 16 ∣ m := by
    simpa using (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne' (k := 4)).symm
  omega

/-- Value of `expectedDiscr m` when `m > 0` and `m.factorization 2 = 0`. -/
theorem expectedDiscr_of_factorization_two_eq_zero {m : ℕ} (hm : 0 < m)
    (hv : m.factorization 2 = 0) :
    expectedDiscr m = ((m : ℤ) ^ 2 + 16) ^ 3 :=
  expectedDiscr_of_mod_two_eq_one ((factorization_two_eq_zero_iff hm).mp hv)

/-- Value of `expectedDiscr m` when `m.factorization 2 = 1`. -/
theorem expectedDiscr_of_factorization_two_eq_one {m : ℕ} (hv : m.factorization 2 = 1) :
    expectedDiscr m = (((m : ℤ) ^ 2 + 16) ^ 3) / 4 :=
  expectedDiscr_of_mod_four_eq_two ((factorization_two_eq_one_iff m).mp hv)

/-- Value of `expectedDiscr m` when `m.factorization 2 = 2`. -/
theorem expectedDiscr_of_factorization_two_eq_two {m : ℕ} (hv : m.factorization 2 = 2) :
    expectedDiscr m = (((m : ℤ) ^ 2 + 16) ^ 3) / 16 :=
  expectedDiscr_of_mod_eight_eq_four ((factorization_two_eq_two_iff m).mp hv)

/-- Value of `expectedDiscr m` when `m > 0` and `3 ≤ m.factorization 2`. -/
theorem expectedDiscr_of_three_le_factorization_two {m : ℕ} (hm : 0 < m)
    (hv : 3 ≤ m.factorization 2) :
    expectedDiscr m = (((m : ℤ) ^ 2 + 16) ^ 3) / 64 :=
  expectedDiscr_of_mod_eight_eq_zero ((three_le_factorization_two_iff hm).mp hv)

/-- For every `m > 0`, `2000 ≤ expectedDiscr m`. -/
theorem two_thousand_le_expectedDiscr {m : ℕ} (hm : 0 < m) :
    2000 ≤ expectedDiscr m := by
  have hmod : m % 2 = 1 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
  rcases hmod with h1 | h2 | h4 | h8
  · rw [expectedDiscr_of_mod_two_eq_one h1]
    have hm1 : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm
    have hsq : (17 : ℤ) ≤ (m : ℤ) ^ 2 + 16 := by nlinarith
    have hcub : (17 : ℤ) ^ 3 ≤ ((m : ℤ) ^ 2 + 16) ^ 3 := by gcongr
    linarith
  · have hmul := four_mul_expectedDiscr_of_mod_four_eq_two h2
    have hm2nat : 2 ≤ m := by omega
    have hm2 : (2 : ℤ) ≤ m := Int.ofNat_le.mpr hm2nat
    have hsq : (20 : ℤ) ≤ (m : ℤ) ^ 2 + 16 := by nlinarith
    have hcub : (20 : ℤ) ^ 3 ≤ ((m : ℤ) ^ 2 + 16) ^ 3 := by gcongr
    linarith
  · have hmul := sixteen_mul_expectedDiscr_of_mod_eight_eq_four h4
    have hm4nat : 4 ≤ m := by omega
    have hm4 : (4 : ℤ) ≤ m := Int.ofNat_le.mpr hm4nat
    have hsq : (32 : ℤ) ≤ (m : ℤ) ^ 2 + 16 := by nlinarith
    have hcub : (32 : ℤ) ^ 3 ≤ ((m : ℤ) ^ 2 + 16) ^ 3 := by gcongr
    linarith
  · have hmul := sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero h8
    have hm8nat : 8 ≤ m := by omega
    have hm8 : (8 : ℤ) ≤ m := Int.ofNat_le.mpr hm8nat
    have hsq : (80 : ℤ) ≤ (m : ℤ) ^ 2 + 16 := by nlinarith
    have hcub : (80 : ℤ) ^ 3 ≤ ((m : ℤ) ^ 2 + 16) ^ 3 := by gcongr
    linarith

/-- For every positive `m`, `expectedDiscr m` is strictly positive. -/
theorem expectedDiscr_pos {m : ℕ} (hm : 0 < m) : 0 < expectedDiscr m :=
  lt_of_lt_of_le (by norm_num) (two_thousand_le_expectedDiscr hm)

/-- For every positive `m`, `expectedDiscr m` is nonzero. -/
theorem expectedDiscr_ne_zero {m : ℕ} (hm : 0 < m) : expectedDiscr m ≠ 0 :=
  (expectedDiscr_pos hm).ne'

end ExpectedDiscr

/-! ### Canonical Simplest Quartic Subfields and Counting Functions -/

section SubfieldAndCounting

/-- A complex intermediate field `E ⊆ ℂ` is a **simplest quartic subfield** if `E = ℚ(θ)` for a
complex root `θ` of `ratPoly m` for some admissible parameter `m` (`IsParam m`). -/
def IsSimplestQuarticSubfield (E : IntermediateField ℚ ℂ) : Prop :=
  ∃ m : ℕ, IsParam m ∧ ∃ θ : ℂ,
    Polynomial.aeval θ (ratPoly m) = 0 ∧ IntermediateField.adjoin ℚ {θ} = E

/-- Definitional equality for `IsSimplestQuarticSubfield`. -/
theorem isSimplestQuarticSubfield_def (E : IntermediateField ℚ ℂ) :
    IsSimplestQuarticSubfield E =
      (∃ m : ℕ, IsParam m ∧ ∃ θ : ℂ,
        Polynomial.aeval θ (ratPoly m) = 0 ∧ IntermediateField.adjoin ℚ {θ} = E) :=
  rfl

/-- Characterization of `IsSimplestQuarticSubfield`. -/
@[simp, grind =]
theorem isSimplestQuarticSubfield_iff {E : IntermediateField ℚ ℂ} :
    IsSimplestQuarticSubfield E ↔
      ∃ m : ℕ, IsParam m ∧ ∃ θ : ℂ,
        Polynomial.aeval θ (ratPoly m) = 0 ∧ IntermediateField.adjoin ℚ {θ} = E :=
  Iff.rfl

/-- Every simplest quartic subfield is finite-dimensional over `ℚ`. -/
theorem IsSimplestQuarticSubfield.finiteDimensional {E : IntermediateField ℚ ℂ}
    (hE : IsSimplestQuarticSubfield E) : FiniteDimensional ℚ E := by
  obtain ⟨m, _, θ, hroot, rfl⟩ := hE
  have hint : IsIntegral ℚ θ := ⟨ratPoly m, monic_ratPoly m, hroot⟩
  exact IntermediateField.adjoin.finiteDimensional hint

/-- Every simplest quartic subfield is a number field. -/
theorem IsSimplestQuarticSubfield.numberField {E : IntermediateField ℚ ℂ}
    (hE : IsSimplestQuarticSubfield E) : NumberField E :=
  { to_charZero := inferInstance
    to_finiteDimensional := hE.finiteDimensional }

/-- The discriminant of a simplest quartic subfield `E ⊆ ℂ`. -/
noncomputable def subfieldDiscr {E : IntermediateField ℚ ℂ}
    (hE : IsSimplestQuarticSubfield E) : ℤ :=
  @NumberField.discr E _ hE.numberField

/-- The field index `I(E)` of a simplest quartic subfield `E ⊆ ℂ`. -/
noncomputable def subfieldIndex {E : IntermediateField ℚ ℂ}
    (hE : IsSimplestQuarticSubfield E) : ℕ :=
  @fieldIndex E _ hE.numberField

/-- `subfieldDiscr hE` equals `NumberField.discr E` for any `[NumberField E]` instance. -/
theorem subfieldDiscr_eq {E : IntermediateField ℚ ℂ} (hE : IsSimplestQuarticSubfield E)
    [NumberField E] : subfieldDiscr hE = NumberField.discr E :=
  rfl

/-- `subfieldIndex hE` equals `fieldIndex E` for any `[NumberField E]` instance. -/
theorem subfieldIndex_eq {E : IntermediateField ℚ ℂ} (hE : IsSimplestQuarticSubfield E)
    [NumberField E] : subfieldIndex hE = fieldIndex E :=
  rfl

/-- The discriminant of a simplest quartic subfield is nonzero. -/
theorem subfieldDiscr_ne_zero {E : IntermediateField ℚ ℂ}
    (hE : IsSimplestQuarticSubfield E) : subfieldDiscr hE ≠ 0 :=
  @NumberField.discr_ne_zero E _ hE.numberField

/-- The field index of a simplest quartic subfield is strictly positive. -/
theorem subfieldIndex_pos {E : IntermediateField ℚ ℂ}
    (hE : IsSimplestQuarticSubfield E) : 0 < subfieldIndex hE :=
  @fieldIndex_pos E _ hE.numberField

/-- The set of simplest quartic subfields `E ⊆ ℂ` of discriminant `≤ x` and field index `i`. -/
def countingSet (x : ℝ) (i : ℕ) : Set (IntermediateField ℚ ℂ) :=
  {E | ∃ hE : IsSimplestQuarticSubfield E, (subfieldDiscr hE : ℝ) ≤ x ∧ subfieldIndex hE = i}

/-- Definitional formula for `countingSet`. -/
theorem countingSet_def (x : ℝ) (i : ℕ) :
    countingSet x i =
      {E | ∃ hE : IsSimplestQuarticSubfield E,
        (subfieldDiscr hE : ℝ) ≤ x ∧ subfieldIndex hE = i} :=
  rfl

/-- Membership characterization for `countingSet`. -/
@[simp, grind =]
theorem mem_countingSet_iff {x : ℝ} {i : ℕ} {E : IntermediateField ℚ ℂ} :
    E ∈ countingSet x i ↔
      ∃ hE : IsSimplestQuarticSubfield E, (subfieldDiscr hE : ℝ) ≤ x ∧ subfieldIndex hE = i :=
  Iff.rfl

/-- The counting function `N(x, i)`: number of simplest quartic subfields `E ⊆ ℂ` with
discriminant `≤ x` and index `I(E) = i`. -/
noncomputable def countingFunction (x : ℝ) (i : ℕ) : ℕ :=
  (countingSet x i).ncard

/-- Definitional formula for `countingFunction`. -/
theorem countingFunction_def (x : ℝ) (i : ℕ) :
    countingFunction x i = (countingSet x i).ncard :=
  rfl

/-- The set of all simplest quartic subfields `E ⊆ ℂ` with discriminant `≤ x` (irrespective of
field index). -/
def totalCountingSet (x : ℝ) : Set (IntermediateField ℚ ℂ) :=
  {E | ∃ hE : IsSimplestQuarticSubfield E, (subfieldDiscr hE : ℝ) ≤ x}

/-- Definitional formula for `totalCountingSet`. -/
theorem totalCountingSet_def (x : ℝ) :
    totalCountingSet x =
      {E | ∃ hE : IsSimplestQuarticSubfield E, (subfieldDiscr hE : ℝ) ≤ x} :=
  rfl

/-- Membership characterization for `totalCountingSet`. -/
@[simp, grind =]
theorem mem_totalCountingSet_iff {x : ℝ} {E : IntermediateField ℚ ℂ} :
    E ∈ totalCountingSet x ↔
      ∃ hE : IsSimplestQuarticSubfield E, (subfieldDiscr hE : ℝ) ≤ x :=
  Iff.rfl

/-- The total counting function `N(x)`: number of simplest quartic subfields `E ⊆ ℂ` with
discriminant `≤ x`. -/
noncomputable def totalCountingFunction (x : ℝ) : ℕ :=
  (totalCountingSet x).ncard

/-- Definitional formula for `totalCountingFunction`. -/
theorem totalCountingFunction_def (x : ℝ) :
    totalCountingFunction x = (totalCountingSet x).ncard :=
  rfl

end SubfieldAndCounting

/-! ### Euler Product and Asymptotic Constants -/

section Constants

/-- The Euler factor `1 - 2 / p^2` at a natural number `p`. -/
noncomputable def eulerFactor (p : ℕ) : ℝ :=
  1 - 2 / (p : ℝ) ^ 2

/-- Definitional formula for `eulerFactor`. -/
theorem eulerFactor_def (p : ℕ) : eulerFactor p = 1 - 2 / (p : ℝ) ^ 2 :=
  rfl

/-- The convergent Euler product `∏_{p ≡ 1 (mod 4)} (1 - 2 / p^2)` over primes `p ≡ 1 (mod 4)`. -/
noncomputable def eulerConst : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, eulerFactor p

/-- Definitional formula for `eulerConst`. -/
theorem eulerConst_def :
    eulerConst = ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, eulerFactor p :=
  rfl

/-- Every prime `p ≡ 1 (mod 4)` satisfies `5 ≤ p`. -/
theorem five_le_of_prime_mod_four_eq_one {p : Nat.Primes} (hp : (p : ℕ) % 4 = 1) :
    5 ≤ (p : ℕ) := by
  have h2 : 2 ≤ (p : ℕ) := p.2.two_le
  omega

/-- Every Euler factor at a prime `p ≡ 1 (mod 4)` is strictly positive. -/
theorem eulerFactor_pos (p : {p : Nat.Primes // (p : ℕ) % 4 = 1}) :
    0 < eulerFactor (p : ℕ) := by
  have hp5 : (5 : ℝ) ≤ (p : ℕ) := by
    exact_mod_cast five_le_of_prime_mod_four_eq_one p.2
  have hp25 : (25 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 2 := by nlinarith
  rw [eulerFactor_def]
  have hlt : 2 / ((p : ℕ) : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

/-- Every Euler factor at a prime `p ≡ 1 (mod 4)` is strictly less than `1`. -/
theorem eulerFactor_lt_one (p : {p : Nat.Primes // (p : ℕ) % 4 = 1}) :
    eulerFactor (p : ℕ) < 1 := by
  have hp0 : (0 : ℝ) < (p : ℕ) := by
    exact_mod_cast p.1.2.pos
  rw [eulerFactor_def]
  have hdiv : 0 < 2 / ((p : ℕ) : ℝ) ^ 2 := by positivity
  linarith

private lemma summable_two_div_sq_primes_mod_four :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ 2 / ((p : ℕ) : ℝ) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have h2 : Summable (fun n : ℕ ↦ 2 / (n : ℝ) ^ 2) := by
    simpa [div_eq_mul_inv] using h1.mul_left 2
  exact h2.comp_injective (Subtype.val_injective.comp Subtype.val_injective)

/-- The Euler product defining `eulerConst` converges unconditionally. -/
theorem multipliable_eulerConst :
    Multipliable (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ eulerFactor p) := by
  have hnorm : Summable
      (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ ‖2 / ((p : ℕ) : ℝ) ^ 2‖) := by
    refine summable_two_div_sq_primes_mod_four.congr fun p ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  simpa [eulerFactor_def] using multipliable_one_sub_of_summable hnorm

/-- The Euler product constant `eulerConst` is strictly positive. -/
theorem eulerConst_pos : 0 < eulerConst := by
  have hsum_neg : Summable
      (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ -(2 / ((p : ℕ) : ℝ) ^ 2)) :=
    summable_two_div_sq_primes_mod_four.neg
  have hlog : Summable
      (fun p : {p : Nat.Primes // (p : ℕ) % 4 = 1} ↦ Real.log (eulerFactor p)) := by
    simpa [eulerFactor_def, sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsum_neg
  have hrexp :
      Real.exp (∑' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, Real.log (eulerFactor p)) =
        eulerConst := by
    rw [eulerConst_def]
    exact Real.rexp_tsum_eq_tprod eulerFactor_pos hlog
  rw [← hrexp]
  exact Real.exp_pos _

/-- Corrected asymptotic leading constant for index `2` simplest quartic fields:
`(1 / 2) * eulerConst`. -/
noncomputable def trueC2 : ℝ := (1 / 2 : ℝ) * eulerConst

/-- Corrected asymptotic leading constant for index `1` simplest quartic fields. -/
noncomputable def trueC1 : ℝ :=
  (1 / (2 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / 4) * eulerConst

/-- Corrected total asymptotic leading constant `trueC1 + trueC2`. -/
noncomputable def trueTotalConst : ℝ := trueC1 + trueC2

/-- Literal asymptotic leading constant for index `2` stated in the source paper:
`(1 / 4) * eulerConst`. -/
noncomputable def paperC2 : ℝ := (1 / 4 : ℝ) * eulerConst

/-- Literal asymptotic leading constant for index `1` stated in the source paper. -/
noncomputable def paperC1 : ℝ :=
  (1 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / 4) * eulerConst

/-- Literal total asymptotic leading constant stated in the source corollary. -/
noncomputable def paperTotalConst : ℝ :=
  (1 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / 2) * eulerConst

/-- Definitional formula for `trueC2`. -/
theorem trueC2_def : trueC2 = (1 / 2 : ℝ) * eulerConst := rfl

/-- Definitional formula for `trueC1`. -/
theorem trueC1_def :
    trueC1 =
      (1 / (2 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / 4) *
        eulerConst := rfl

/-- Definitional formula for `trueTotalConst`. -/
theorem trueTotalConst_def : trueTotalConst = trueC1 + trueC2 := rfl

/-- Definitional formula for `paperC2`. -/
theorem paperC2_def : paperC2 = (1 / 4 : ℝ) * eulerConst := rfl

/-- Definitional formula for `paperC1`. -/
theorem paperC1_def :
    paperC1 =
      (1 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / 4) *
        eulerConst := rfl

/-- Definitional formula for `paperTotalConst`. -/
theorem paperTotalConst_def :
    paperTotalConst =
      (1 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 1 / 2) *
        eulerConst := rfl

/-- Explicit single-expression formula for `trueTotalConst`. -/
theorem trueTotalConst_eq :
    trueTotalConst =
      (1 / (2 * (4 : ℝ) ^ (1 / 3 : ℝ)) + 1 / (4 * (2 : ℝ) ^ (1 / 3 : ℝ)) + 3 / 4) *
        eulerConst := by
  rw [trueTotalConst_def, trueC1_def, trueC2_def]; ring

/-- `paperTotalConst` equals `paperC1 + paperC2`. -/
theorem paperTotalConst_eq : paperTotalConst = paperC1 + paperC2 := by
  rw [paperTotalConst_def, paperC1_def, paperC2_def]; ring

/-- `trueC2` is strictly positive. -/
theorem trueC2_pos : 0 < trueC2 := mul_pos (by norm_num) eulerConst_pos

/-- `trueC1` is strictly positive. -/
theorem trueC1_pos : 0 < trueC1 := by
  rw [trueC1_def]
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  exact mul_pos (by positivity) eulerConst_pos

/-- `trueTotalConst` is strictly positive. -/
theorem trueTotalConst_pos : 0 < trueTotalConst := add_pos trueC1_pos trueC2_pos

/-- `paperC2` is strictly positive. -/
theorem paperC2_pos : 0 < paperC2 := mul_pos (by norm_num) eulerConst_pos

/-- `paperC1` is strictly positive. -/
theorem paperC1_pos : 0 < paperC1 := by
  rw [paperC1_def]
  have h4 : (0 : ℝ) < (4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  exact mul_pos (by positivity) eulerConst_pos

/-- `paperTotalConst` is strictly positive. -/
theorem paperTotalConst_pos : 0 < paperTotalConst := by
  rw [paperTotalConst_eq]; exact add_pos paperC1_pos paperC2_pos

/-- The literal source constant `paperC2` is strictly smaller than `trueC2`. -/
theorem paperC2_lt_trueC2 : paperC2 < trueC2 := by
  rw [paperC2_def, trueC2_def]
  exact mul_lt_mul_of_pos_right (by norm_num) eulerConst_pos

private lemma one_div_four_mul_rpow_lt {c : ℝ} (hc : 0 < c) :
    1 / (4 * c) < 1 / (2 * c) := by
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  linarith

/-- The literal source constant `paperC1` is strictly smaller than `trueC1`. -/
theorem paperC1_lt_trueC1 : paperC1 < trueC1 := by
  rw [paperC1_def, trueC1_def]
  have hlt : 1 / (4 * (4 : ℝ) ^ (1 / 3 : ℝ)) < 1 / (2 * (4 : ℝ) ^ (1 / 3 : ℝ)) :=
    one_div_four_mul_rpow_lt (by positivity)
  exact mul_lt_mul_of_pos_right (by linarith) eulerConst_pos

/-- The literal source constant `paperTotalConst` is strictly smaller than `trueTotalConst`. -/
theorem paperTotalConst_lt_trueTotalConst : paperTotalConst < trueTotalConst := by
  rw [paperTotalConst_eq, trueTotalConst_def]
  exact add_lt_add paperC1_lt_trueC1 paperC2_lt_trueC2

end Constants

end Papers.arxiv_1801_02232
