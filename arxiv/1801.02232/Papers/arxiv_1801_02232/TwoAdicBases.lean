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

public import Papers.arxiv_1801_02232.QuarticField

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.NumberField.Discriminant.OfIntegralBasis
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion

/-!
# Order Helpers and Integral Bases for $v_2(m) \in \{0, 1\}$

Shared Galois primitivity, power-reduction, and lattice-index infrastructure for the simplest
quartic fields $\mathbb{K}_m = \mathbb{Q}(\theta)$, together with the explicit integral bases,
discriminants, and primitive element indices $I(\theta)$ in the odd case ($v_2(m) = 0$) and the
$m \equiv 2 \pmod 4$ case ($v_2(m) = 1$).

## Main declarations

- **Galois primitivity and power reduction (`namespace Papers.arxiv_1801_02232`)**:
  - `thetaPowerBasis`, `discr_thetaPowerBasis`: the `Fin 4`-indexed power basis
    $\{1, \theta, \theta^2, \theta^3\}$ over $\mathbb{Q}$.
  - `adjoin_eq_top_of_galoisAut_sq_ne`, `minpoly_int_eq_of_natDegree_four`: Galois criterion for
    primitivity and minimal polynomial identification.
  - `theta_pow_four`, `theta_pow_five`, `theta_pow_six`: explicit reductions of
    $\theta^4, \theta^5, \theta^6$.
  - `isIntegral_of_span_mul_closed`, `discr_of_vecMul_theta`,
    `discr_eq_cardQuot_sq_mul_discr_of_span`, `span_cardQuot_dvd_index_of_mem`,
    `span_eq_top_of_not_two_dvd_cardQuot`: $2$-maximal order certification helpers.
- **Odd parameter case ($v_2(m) = 0$)**:
  - `oddBasisVecs`, `span_oddBasisVecs_eq_top`, `discr_of_mod_two_eq_one`,
    `theta_index_of_mod_two_eq_one`.
- **Singly even parameter case ($m \equiv 2 \pmod 4$, $v_2(m) = 1$)**:
  - `twoModFourBasisVecs`, `twoModFourEta`, `twoModFourEtaPoly`, `minpoly_twoModFourEtaInt`,
    `not_two_dvd_twoModFourEta_index`, `not_two_dvd_exponent_twoModFourEta`,
    `span_twoModFourBasisVecs_eq_top`, `discr_of_mod_four_eq_two`,
    `theta_index_of_mod_four_eq_two`.

## Source correspondence

- Equation (1.1): used via
  `TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr`
  (and `discr_charpoly_eq_index_sq_mul_discr` in `Defs.lean`).
- Proposition 2.1 ($v_2(m) = 0, 1$): `theta_index_of_mod_two_eq_one`,
  `theta_index_of_mod_four_eq_two`.

## Formalization notes

None.
-/

@[expose] public section

open scoped NumberField
open NumberField Polynomial Matrix Module

namespace Papers.arxiv_1801_02232

/-! ### Galois Primitivity, Power Reductions, and Order Helpers -/

section Helpers

private lemma eq_pow_galoisAut_of_algEquiv {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (τ : K ≃ₐ[ℚ] K) :
    let σ := galoisAut hm0 hm3 hroot hgen
    τ = 1 ∨ τ = σ ∨ τ = σ ^ 2 ∨ τ = σ ^ 3 := by
  intro σ
  let hint : IsIntegral ℚ θ := ⟨ratPoly m, monic_ratPoly m, hroot⟩
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop' hint hgen
  have hpb : pb.gen = θ := PowerBasis.ofAdjoinEqTop'_gen hint hgen
  have hτ_root : aeval (τ θ) (ratPoly m) = 0 := by
    rw [show τ θ = τ.toAlgHom θ from rfl, aeval_algHom_apply, hroot, map_zero]
  rcases eq_or_eq_of_aeval_ratPoly_eq_zero hroot hτ_root with h | h | h | h
  · left
    exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by simpa [hpb] using h))
  · right; left
    exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      simpa [hpb, σ] using h.trans (galoisAut_apply_theta hm0 hm3 hroot hgen).symm))
  · right; right; left
    exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      simpa [hpb, σ] using h.trans (galoisAut_sq_apply_theta hm0 hm3 hroot hgen).symm))
  · right; right; right
    exact AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext (by
      simpa [hpb, σ] using h.trans (galoisAut_cube_apply_theta hm0 hm3 hroot hgen).symm))

/-- An element of `K = ℚ(θ)` not fixed by `(galoisAut ...)^2` generates `K` over `ℚ`. -/
theorem adjoin_eq_top_of_galoisAut_sq_ne {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) {η : K}
    (hsq : ((galoisAut hm0 hm3 hroot hgen) ^ 2) η ≠ η) :
    Algebra.adjoin ℚ {η} = ⊤ := by
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {η}
  have : IsGalois ℚ K := isGalois_of_aeval_ratPoly_eq_zero hm0 hm3 hroot hgen
  have hfix : E.fixingSubgroup = ⊥ := by
    rw [eq_bot_iff]
    intro τ hτ
    have hητ : τ η = η :=
      (IntermediateField.mem_fixingSubgroup_iff E τ).mp hτ η
        (IntermediateField.subset_adjoin _ _ (Set.mem_singleton η))
    let σ := galoisAut hm0 hm3 hroot hgen
    rcases eq_pow_galoisAut_of_algEquiv hm0 hm3 hroot hgen τ with rfl | rfl | rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exact absurd (by rw [sq, AlgEquiv.mul_apply, hητ, hητ]) hsq
    · exact absurd hητ hsq
    · have h4 : (σ ^ 4) η = η := by rw [galoisAut_pow_four]; rfl
      have h1 : σ η = η := by
        calc σ η = σ ((σ ^ 3) η) := by rw [hητ]
          _ = (σ ^ 4) η := by
            rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, AlgEquiv.mul_apply]
          _ = η := h4
      exact absurd (by rw [sq, AlgEquiv.mul_apply, h1, h1]) hsq
  have hE : E = ⊤ := by
    calc E = IntermediateField.fixedField E.fixingSubgroup :=
          (IsGalois.fixedField_fixingSubgroup E).symm
      _ = IntermediateField.fixedField (⊥ : Subgroup (K ≃ₐ[ℚ] K)) := by rw [hfix]
      _ = ⊤ := IntermediateField.fixedField_bot
  simpa [E, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (IsAlgebraic.of_finite ℚ η)] using congrArg IntermediateField.toSubalgebra hE

/-- Any primitive algebraic integer `η : 𝓞 K` annihilated by a monic integer polynomial `f` of
degree `4` has `minpoly ℤ η = f`. -/
theorem minpoly_int_eq_of_natDegree_four {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) {η : 𝓞 K} (hη : Algebra.adjoin ℚ {(η : K)} = ⊤)
    {f : ℤ[X]} (hfmon : f.Monic) (hfdeg : f.natDegree = 4) (hfeval : aeval (η : K) f = 0) :
    minpoly ℤ η = f := by
  have hint : IsIntegral ℚ (η : K) := IsIntegral.of_finite ℚ (η : K)
  have hdeg_rat : (minpoly ℚ (η : K)).natDegree = 4 := by
    rw [← PowerBasis.ofAdjoinEqTop'_dim hint hη, ← (PowerBasis.ofAdjoinEqTop' hint hη).finrank,
      finrank_eq_four hm0 hm3 hroot hgen]
  have hdvd : minpoly ℚ (η : K) ∣ f.map (algebraMap ℤ ℚ) := by
    refine minpoly.dvd ℚ (η : K) ?_
    rwa [aeval_map_algebraMap]
  have hrat_eq : minpoly ℚ (η : K) = f.map (algebraMap ℤ ℚ) :=
    Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff hdvd
      (by rw [hfmon.natDegree_map, hfdeg, hdeg_rat])
      (by rw [(minpoly.monic hint).leadingCoeff, (hfmon.map _).leadingCoeff])
  have hfrac : minpoly ℚ (η : K) = (minpoly ℤ η).map (algebraMap ℤ ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ η.isIntegral_coe,
      RingOfIntegers.minpoly_coe]
  exact map_injective (algebraMap ℤ ℚ) Int.cast_injective (hfrac.symm.trans hrat_eq)

/-- Explicit reduction of `θ ^ 4` in terms of `1, θ, θ ^ 2, θ ^ 3`. -/
theorem theta_pow_four {K : Type*} [Field K] [CharZero K] {m : ℕ} {θ : K}
    (hroot : aeval θ (ratPoly m) = 0) :
    θ ^ 4 = (m : K) * θ ^ 3 + 6 * θ ^ 2 - (m : K) * θ - 1 := by
  have hpoly : θ ^ 4 - (m : K) * θ ^ 3 - 6 * θ ^ 2 + (m : K) * θ + 1 = 0 := by
    rw [← aeval_ratPoly, hroot]
  linear_combination hpoly

/-- Explicit reduction of `θ ^ 5` in terms of `1, θ, θ ^ 2, θ ^ 3`. -/
theorem theta_pow_five {K : Type*} [Field K] [CharZero K] {m : ℕ} {θ : K}
    (hroot : aeval θ (ratPoly m) = 0) :
    θ ^ 5 = ((m : K) ^ 2 + 6) * θ ^ 3 + 5 * (m : K) * θ ^ 2 -
      ((m : K) ^ 2 + 1) * θ - (m : K) := by
  have h4 := theta_pow_four hroot
  rw [show θ ^ 5 = θ * θ ^ 4 by ring, h4]
  linear_combination (m : K) * h4

/-- Explicit reduction of `θ ^ 6` in terms of `1, θ, θ ^ 2, θ ^ 3`. -/
theorem theta_pow_six {K : Type*} [Field K] [CharZero K] {m : ℕ} {θ : K}
    (hroot : aeval θ (ratPoly m) = 0) :
    θ ^ 6 = ((m : K) ^ 3 + 11 * (m : K)) * θ ^ 3 + (5 * (m : K) ^ 2 + 35) * θ ^ 2 -
      ((m : K) ^ 3 + 7 * (m : K)) * θ - ((m : K) ^ 2 + 6) := by
  have h4 := theta_pow_four hroot
  have h5 := theta_pow_five hroot
  rw [show θ ^ 6 = θ * θ ^ 5 by ring, h5]
  linear_combination ((m : K) ^ 2 + 6) * h4

/-- Explicit normal form of `((galoisAut ...)^2) θ` in the power basis. -/
theorem galoisAut_sq_theta_eq {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ((galoisAut hm0 hm3 hroot hgen) ^ 2) θ = θ ^ 3 - (m : K) * θ ^ 2 - 6 * θ + (m : K) := by
  have h0 := theta_ne_zero hroot
  have hpoly : θ ^ 4 - (m : K) * θ ^ 3 - 6 * θ ^ 2 + (m : K) * θ + 1 = 0 := by
    rw [← aeval_ratPoly, hroot]
  rw [galoisAut_sq_apply_theta]
  field_simp [h0]
  linear_combination -hpoly

/-- Explicit normal form of `(((galoisAut ...)^2) θ) ^ 2` in the power basis. -/
theorem galoisAut_sq_theta_sq {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (((galoisAut hm0 hm3 hroot hgen) ^ 2) θ) ^ 2 =
      (m : K) * θ ^ 3 - ((m : K) ^ 2 + 1) * θ ^ 2 - 5 * (m : K) * θ + ((m : K) ^ 2 + 6) := by
  have hpoly : θ ^ 4 - (m : K) * θ ^ 3 - 6 * θ ^ 2 + (m : K) * θ + 1 = 0 := by
    rw [← aeval_ratPoly, hroot]
  rw [galoisAut_sq_theta_eq]
  linear_combination (θ ^ 2 - (m : K) * θ - 6) * hpoly

/-- Explicit normal form of `(((galoisAut ...)^2) θ) ^ 3` in the power basis. -/
theorem galoisAut_sq_theta_cube {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (((galoisAut hm0 hm3 hroot hgen) ^ 2) θ) ^ 3 =
      ((m : K) ^ 2 + 6) * θ ^ 3 - ((m : K) ^ 3 + 7 * (m : K)) * θ ^ 2 -
        (5 * (m : K) ^ 2 + 35) * θ + ((m : K) ^ 3 + 11 * (m : K)) := by
  have hpoly : θ ^ 4 - (m : K) * θ ^ 3 - 6 * θ ^ 2 + (m : K) * θ + 1 = 0 := by
    rw [← aeval_ratPoly, hroot]
  rw [pow_succ, galoisAut_sq_theta_sq, galoisAut_sq_theta_eq]
  linear_combination ((m : K) * θ ^ 2 - ((m : K) ^ 2 + 1) * θ - 5 * (m : K)) * hpoly

/-- The `Fin 4`-indexed power basis `{1, θ, θ ^ 2, θ ^ 3}` of `K = ℚ(θ)` over `ℚ`. -/
noncomputable def thetaPowerBasis {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) : Basis (Fin 4) ℚ K :=
  let θp := thetaIntPrim hroot hgen
  have hdim : θp.powerBasis.dim = 4 := by
    rw [← θp.powerBasis.finrank, finrank_eq_four hm0 hm3 hroot hgen]
  θp.powerBasis.basis.reindex (finCongr hdim)

/-- Evaluation of `thetaPowerBasis` at `i : Fin 4` is `θ ^ (i : ℕ)`. -/
@[simp]
theorem thetaPowerBasis_apply {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (i : Fin 4) :
    thetaPowerBasis hm0 hm3 hroot hgen i = θ ^ (i : ℕ) := by
  simp only [thetaPowerBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow,
    TauCeti.NumberField.IntegralPrimitiveElement.powerBasis_gen, coe_thetaIntPrim, coe_thetaInt]
  rfl

/-- Discriminant of `thetaPowerBasis` equals `4 * ((m : ℚ) ^ 2 + 16) ^ 3`. -/
theorem discr_thetaPowerBasis {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Algebra.discr ℚ (thetaPowerBasis hm0 hm3 hroot hgen) = 4 * ((m : ℚ) ^ 2 + 16) ^ 3 := by
  let θp := thetaIntPrim hroot hgen
  rw [thetaPowerBasis, Basis.coe_reindex, Algebra.discr_reindex,
    θp.discr_powerBasis_eq_minpoly_discr, coe_thetaIntPrim, minpoly_thetaInt hm0 hm3 hroot,
    discr_poly]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast]

/-- Linear independence criterion in the power basis via a nonzero `θ ^ 3`-coefficient. -/
theorem ne_zero_of_theta_cube_coeff {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) {q0 q1 q2 q3 : ℚ} (hq3 : q3 ≠ 0) :
    (q0 : K) + (q1 : K) * θ + (q2 : K) * θ ^ 2 + (q3 : K) * θ ^ 3 ≠ 0 := by
  intro heq
  let b := thetaPowerBasis hm0 hm3 hroot hgen
  have hli := Fintype.linearIndependent_iff.mp b.linearIndependent ![q0, q1, q2, q3]
  have hsum : ∑ i : Fin 4, (![q0, q1, q2, q3] i) • b i = 0 := by
    simp only [Fin.sum_univ_four, b, thetaPowerBasis_apply, Fin.val_zero, pow_zero,
      Fin.val_one, pow_one, Fin.val_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def]
    simpa [mul_one, add_assoc] using heq
  exact hq3 (hli hsum 3)

/-- Any invertible matrix maps a `ℚ`-basis of `K` to a `ℚ`-linearly independent family. -/
theorem linearIndependent_of_basis_vecMul {K : Type*} [Field K] [Algebra ℚ K]
    {b : Basis (Fin 4) ℚ K} {P : Matrix (Fin 4) (Fin 4) ℚ} (hP : P.det ≠ 0) :
    LinearIndependent ℚ (b ᵥ* P.map (algebraMap ℚ K)) := by
  have hunit : IsUnit P.det := IsUnit.mk0 _ hP
  let e : K ≃ₗ[ℚ] K := P.toLinearEquiv b hunit
  have hb : b.map e = b ᵥ* P.map (algebraMap ℚ K) := by
    ext j
    simp only [Basis.map_apply, e, Matrix.toLinearEquiv_apply, Matrix.toLin_self,
      Matrix.vecMul, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, mul_comm]
  exact hb ▸ (b.map e).linearIndependent

/-- Evaluation of a basis transformation `thetaPowerBasis ᵥ* P` at column `j`. -/
theorem basis_vecMul_eval {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (P : Matrix (Fin 4) (Fin 4) ℚ) (j : Fin 4) :
    (thetaPowerBasis hm0 hm3 hroot hgen ᵥ* P.map (algebraMap ℚ K)) j =
      (P 0 j : K) + (P 1 j : K) * θ + (P 2 j : K) * θ ^ 2 + (P 3 j : K) * θ ^ 3 := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Fin.sum_univ_four,
    thetaPowerBasis_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one,
    Fin.val_two, Fin.isValue, show ((3 : Fin 4) : ℕ) = 3 from rfl, eq_ratCast]
  ring

/-- Every member of a unital multiplicatively closed `ℤ`-span of `4` elements is integral. -/
theorem isIntegral_of_span_mul_closed {K : Type*} [Field K] (w : Fin 4 → K)
    (hw0 : w 0 = 1) (hw_mul : ∀ i j : Fin 4, w i * w j ∈ Submodule.span ℤ (Set.range w))
    (i : Fin 4) : IsIntegral ℤ (w i) := by
  have hmul : ∀ x ∈ Submodule.span ℤ (Set.range w),
      ∀ y ∈ Submodule.span ℤ (Set.range w), x * y ∈ Submodule.span ℤ (Set.range w) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, rfl⟩ := hx
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨b, rfl⟩ := hy
        exact hw_mul a b
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul n y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ n ih
    | zero => intro y _; simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      rw [add_mul]
      exact Submodule.add_mem _ (ih₁ y hy) (ih₂ y hy)
    | smul n x _ ih =>
      intro y hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ n (ih y hy)
  have hone : (1 : K) ∈ Submodule.span ℤ (Set.range w) :=
    hw0 ▸ Submodule.subset_span ⟨0, rfl⟩
  let S : Subalgebra ℤ K :=
    { carrier := Submodule.span ℤ (Set.range w)
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := hone
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun n ↦ by
        rw [algebraMap_int_eq]
        change (n : K) ∈ Submodule.span ℤ (Set.range w)
        rw [← zsmul_one]
        exact Submodule.smul_mem (Submodule.span ℤ (Set.range w)) n hone }
  exact IsIntegral.of_mem_of_fg S (Submodule.fg_span (Set.finite_range w)) (w i)
    (Submodule.subset_span ⟨i, rfl⟩)

/-- Discriminant formula for `w = thetaPowerBasis ᵥ* P`. -/
theorem discr_of_vecMul_theta {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (w : Fin 4 → K) (P : Matrix (Fin 4) (Fin 4) ℚ)
    (hw_mat : w = thetaPowerBasis hm0 hm3 hroot hgen ᵥ* P.map (algebraMap ℚ K)) :
    Algebra.discr ℚ w = P.det ^ 2 * (4 * ((m : ℚ) ^ 2 + 16) ^ 3) := by
  rw [hw_mat, Algebra.discr_of_matrix_vecMul, discr_thetaPowerBasis]

/-- Lattice-index discriminant identity for a `ℤ`-span of `4` linearly independent integers. -/
theorem discr_eq_cardQuot_sq_mul_discr_of_span {K : Type*} [Field K] [NumberField K]
    {m : ℕ} (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (w : Fin 4 → K) (hwint : ∀ i, IsIntegral ℤ (w i))
    (P : Matrix (Fin 4) (Fin 4) ℚ) (hP : P.det ≠ 0)
    (hw_mat : w = thetaPowerBasis hm0 hm3 hroot hgen ᵥ* P.map (algebraMap ℚ K)) :
    let L : Submodule ℤ (𝓞 K) :=
      Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
    Algebra.discr ℚ w = (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) := by
  intro L
  let wInt : Fin 4 → 𝓞 K := fun i ↦ ⟨w i, hwint i⟩
  have hliℚ : LinearIndependent ℚ w := hw_mat ▸ linearIndependent_of_basis_vecMul hP
  have hliℤ : LinearIndependent ℤ wInt :=
    (hliℚ.restrict_scalars' ℤ).of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap
  let bL : Basis (Fin 4) ℤ L := Basis.span hliℤ
  have hcard : Fintype.card (Fin 4) = Module.finrank ℤ (𝓞 K) := by
    rw [Fintype.card_fin, _root_.NumberField.RingOfIntegers.rank K,
      finrank_eq_four hm0 hm3 hroot hgen]
  have h := L.discr_eq_cardQuot_sq_mul_discr bL hcard
  have hqu : (fun i ↦ algebraMap (𝓞 K) K ((bL i : L) : 𝓞 K)) = w := by
    ext i
    change algebraMap (𝓞 K) K
      ((Basis.span hliℤ i : ↥(Submodule.span ℤ (Set.range wInt))) : 𝓞 K) = w i
    rw [Basis.span_apply]
    rfl
  rwa [hqu] at h

private lemma mem_span_int_of_coe_mem_span {K : Type*} [Field K] (w : Fin 4 → K)
    (hwint : ∀ i, IsIntegral ℤ (w i)) {x : 𝓞 K}
    (hx : (x : K) ∈ Submodule.span ℤ (Set.range w)) :
    x ∈ Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K)) := by
  let wInt : Fin 4 → 𝓞 K := fun i ↦ ⟨w i, hwint i⟩
  change x ∈ Submodule.span ℤ (Set.range wInt)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  refine (Submodule.mem_span_range_iff_exists_fun (M := 𝓞 K) ℤ).mpr ⟨c, Subtype.ext ?_⟩
  change algebraMap (𝓞 K) K (∑ i, c i • wInt i) = algebraMap (𝓞 K) K x
  rw [map_sum]
  simp_rw [map_zsmul]
  exact hc

/-- Divisibility of `η.index` by the lattice index of a ring-closed `ℤ`-span containing `η`. -/
theorem span_cardQuot_dvd_index_of_mem {K : Type*} [Field K] [NumberField K]
    (w : Fin 4 → K) (hwint : ∀ i, IsIntegral ℤ (w i)) (hw0 : w 0 = 1)
    (hw_mul : ∀ i j : Fin 4, w i * w j ∈ Submodule.span ℤ (Set.range w))
    (η : TauCeti.NumberField.IntegralPrimitiveElement K)
    (hη : ((η : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range w)) :
    (Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))).cardQuot ∣ η.index := by
  let wInt : Fin 4 → 𝓞 K := fun i ↦ ⟨w i, hwint i⟩
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range wInt)
  have hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, rfl⟩ := hx
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hy =>
        obtain ⟨b, rfl⟩ := hy
        exact mem_span_int_of_coe_mem_span w hwint (hw_mul a b)
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul n y _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ n ih
    | zero => intro y _; simp
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      intro y hy
      rw [add_mul]
      exact Submodule.add_mem _ (ih₁ y hy) (ih₂ y hy)
    | smul n x _ ih =>
      intro y hy
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ n (ih y hy)
  have hone : (1 : 𝓞 K) ∈ L :=
    mem_span_int_of_coe_mem_span w hwint (by
      change (1 : K) ∈ Submodule.span ℤ (Set.range w)
      rw [← hw0]
      exact Submodule.subset_span ⟨0, rfl⟩)
  let R : Subalgebra ℤ (𝓞 K) :=
    { carrier := L
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      one_mem' := hone
      add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      algebraMap_mem' := fun n ↦ by
        rw [algebraMap_int_eq]
        change (n : 𝓞 K) ∈ L
        rw [← zsmul_one]
        exact Submodule.smul_mem L n hone }
  have hle : η.adjoin.toSubmodule ≤ L := by
    change η.adjoin ≤ R
    rw [TauCeti.NumberField.IntegralPrimitiveElement.adjoin_def, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff]
    exact mem_span_int_of_coe_mem_span w hwint hη
  rw [η.index_def, ← Submodule.cardQuot_apply]
  exact AddSubgroup.index_dvd_of_le hle

/-- If a sublattice `L` has odd index and divides `I(θ)`, then `L = ⊤`. -/
theorem span_eq_top_of_not_two_dvd_cardQuot {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (L : Submodule ℤ (𝓞 K))
    (hL_dvd : L.cardQuot ∣ (thetaIntPrim hroot hgen).index) (h2 : ¬ 2 ∣ L.cardQuot) :
    L = ⊤ := by
  rw [← Submodule.cardQuot_eq_one_iff]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  by_cases hp2 : p = 2
  · subst hp2; exact h2 hpdvd
  · exact not_odd_prime_dvd_theta_index hm hroot hgen hp hp2 (hpdvd.trans hL_dvd)

/-- Symmetry reduction for verifying `ℤ`-span multiplicative closure on `Fin 4`. -/
theorem span_mul_closed_of_upper {K : Type*} [Field K] (w : Fin 4 → K) (hw0 : w 0 = 1)
    (h11 : w 1 * w 1 ∈ Submodule.span ℤ (Set.range w))
    (h12 : w 1 * w 2 ∈ Submodule.span ℤ (Set.range w))
    (h13 : w 1 * w 3 ∈ Submodule.span ℤ (Set.range w))
    (h22 : w 2 * w 2 ∈ Submodule.span ℤ (Set.range w))
    (h23 : w 2 * w 3 ∈ Submodule.span ℤ (Set.range w))
    (h33 : w 3 * w 3 ∈ Submodule.span ℤ (Set.range w)) :
    ∀ i j : Fin 4, w i * w j ∈ Submodule.span ℤ (Set.range w) := by
  intro i j
  have hsub : ∀ k : Fin 4, w k ∈ Submodule.span ℤ (Set.range w) :=
    fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  have h0l : ∀ k : Fin 4, w 0 * w k ∈ Submodule.span ℤ (Set.range w) := fun k ↦ by
    rw [hw0, one_mul]; exact hsub k
  have h0r : ∀ k : Fin 4, w k * w 0 ∈ Submodule.span ℤ (Set.range w) := fun k ↦ by
    rw [hw0, mul_one]; exact hsub k
  fin_cases i <;> fin_cases j <;> dsimp only
  · exact h0l 0
  · exact h0l 1
  · exact h0l 2
  · exact h0l 3
  · exact h0r 1
  · exact h11
  · exact h12
  · exact h13
  · exact h0r 2
  · rw [mul_comm]; exact h12
  · exact h22
  · exact h23
  · exact h0r 3
  · rw [mul_comm]; exact h13
  · rw [mul_comm]; exact h23
  · exact h33

/-- An integer linear combination of `w 0, w 1, w 2, w 3` belongs to
`Submodule.span ℤ (Set.range w)`. -/
theorem span_mem_of_comb {K : Type*} [Field K] (w : Fin 4 → K) (c0 c1 c2 c3 : ℤ) :
    (c0 : K) * w 0 + (c1 : K) * w 1 + (c2 : K) * w 2 + (c3 : K) * w 3 ∈
      Submodule.span ℤ (Set.range w) := by
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
  · rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩)

/-- `X ^ 2 + X + 1` is irreducible in `(ZMod 2)[X]`. -/
theorem irreducible_X_sq_add_X_add_one_zmod_two :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg2]; decide) fun x hx ↦ ?_
  rw [IsRoot] at hx
  have hx01 : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
  rcases hx01 with rfl | rfl
  · have h : eval 0 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by
      simp only [eval_add, eval_pow, eval_X, eval_one]; decide
    exact absurd (h.symm.trans hx) (by decide)
  · have h : eval 1 (X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by
      simp only [eval_add, eval_pow, eval_X, eval_one]; decide
    exact absurd (h.symm.trans hx) (by decide)

private lemma not_X_sq_add_X_add_one_dvd_X_cube_add_X_zmod_two :
    ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X ^ 3 + X := by
  intro hdvd
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
  have hrem : (X + 1 : (ZMod 2)[X]) = X ^ 3 + X + (X ^ 2 + X + 1) * (X + 1) := by
    linear_combination -(X ^ 3 + X ^ 2 + X) * h2
  have hdvd1 : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ X + 1 := by
    rw [hrem]
    exact dvd_add hdvd (dvd_mul_right _ _)
  have hdeg := natDegree_le_of_dvd hdvd1 (monic_X_add_C (1 : ZMod 2)).ne_zero
  have hdeg2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  have hdeg1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
  rw [hdeg2, hdeg1] at hdeg
  omega

end Helpers

/-! ### Case 1: Odd `m` (`v_2(m) = 0`) -/

section OddCase

/-- The four integral basis generators `{1, θ, θ^2, (1 + θ^3)/2}` in `K = ℚ(θ)` for odd `m`. -/
def oddBasisVecs {K : Type*} [Field K] (θ : K) : Fin 4 → K :=
  ![1, θ, θ ^ 2, (1 + θ ^ 3) / 2]

/-- Definitional formula for `oddBasisVecs`. -/
theorem oddBasisVecs_def {K : Type*} [Field K] (θ : K) :
    oddBasisVecs θ = ![1, θ, θ ^ 2, (1 + θ ^ 3) / 2] :=
  rfl

@[simp]
theorem oddBasisVecs_zero {K : Type*} [Field K] (θ : K) : oddBasisVecs θ 0 = 1 := rfl

@[simp]
theorem oddBasisVecs_one {K : Type*} [Field K] (θ : K) : oddBasisVecs θ 1 = θ := rfl

@[simp]
theorem oddBasisVecs_two {K : Type*} [Field K] (θ : K) : oddBasisVecs θ 2 = θ ^ 2 := rfl

@[simp]
theorem oddBasisVecs_three {K : Type*} [Field K] (θ : K) :
    oddBasisVecs θ 3 = (1 + θ ^ 3) / 2 := rfl

private noncomputable def oddMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![ ![1, 0, 0, 1 / 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1 / 2]]

private lemma oddMatrix_det : oddMatrix.det = 1 / 2 := by
  simp only [oddMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.isValue]
  norm_num

private lemma oddBasisVecs_eq_vecMul {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    oddBasisVecs θ =
      thetaPowerBasis hm0 hm3 hroot hgen ᵥ* oddMatrix.map (algebraMap ℚ K) := by
  ext j
  rw [basis_vecMul_eval]
  (fin_cases j <;> simp [oddMatrix]); ring

private lemma oddBasisVecs_mul_closed {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ∀ i j : Fin 4,
      oddBasisVecs θ i * oddBasisVecs θ j ∈ Submodule.span ℤ (Set.range (oddBasisVecs θ)) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k + 1 := ⟨((m - 1) / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) + 1 := by exact_mod_cast hmk
  let w := oddBasisVecs θ
  have h11 : w 1 * w 1 ∈ Submodule.span ℤ (Set.range w) :=
    Submodule.subset_span ⟨2, by simp [w, sq]⟩
  have h12 : w 1 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 2 = (-1 : ℤ) * w 0 + (0 : ℤ) * w 1 + (0 : ℤ) * w 2 + (2 : ℤ) * w 3 := by
      simp only [w, oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
      push_cast; ring
    rw [heq]; exact span_mem_of_comb w (-1) 0 0 2
  have h13 : w 1 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 3 = ((-1 - k : ℤ) : K) * w 0 + ((-k : ℤ) : K) * w 1 +
        (3 : ℤ) * w 2 + ((1 + 2 * k : ℤ) : K) * w 3 := by
      simp only [w, oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
      push_cast
      rw [show θ * ((1 + θ ^ 3) / 2) = (θ + θ ^ 4) / 2 by ring, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h22 : w 2 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 2 = ((-2 - 2 * k : ℤ) : K) * w 0 + ((-1 - 2 * k : ℤ) : K) * w 1 +
        (6 : ℤ) * w 2 + ((2 + 4 * k : ℤ) : K) * w 3 := by
      simp only [w, oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
      push_cast
      rw [show θ ^ 2 * θ ^ 2 = θ ^ 4 by ring, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h23 : w 2 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 3 = ((-4 - 3 * k - 2 * k ^ 2 : ℤ) : K) * w 0 +
        ((-1 - 2 * k - 2 * k ^ 2 : ℤ) : K) * w 1 + ((3 + 5 * k : ℤ) : K) * w 2 +
        ((7 + 4 * k + 4 * k ^ 2 : ℤ) : K) * w 3 := by
      simp only [w, oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
      push_cast
      rw [show θ ^ 2 * ((1 + θ ^ 3) / 2) = (θ ^ 2 + θ ^ 5) / 2 by ring, theta_pow_five hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h33 : w 3 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 3 * w 3 = ((-5 - 8 * k - 4 * k ^ 2 - 2 * k ^ 3 : ℤ) : K) * w 0 +
        ((-2 - 5 * k - 3 * k ^ 2 - 2 * k ^ 3 : ℤ) : K) * w 1 +
        ((10 + 5 * k + 5 * k ^ 2 : ℤ) : K) * w 2 +
        ((7 + 14 * k + 6 * k ^ 2 + 4 * k ^ 3 : ℤ) : K) * w 3 := by
      simp only [w, oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
      push_cast
      rw [show ((1 + θ ^ 3) / 2) * ((1 + θ ^ 3) / 2) = (1 + 2 * θ ^ 3 + θ ^ 6) / 4 by ring,
        theta_pow_six hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  exact span_mul_closed_of_upper w (oddBasisVecs_zero θ) h11 h12 h13 h22 h23 h33

/-- For odd `m`, every vector in `oddBasisVecs θ` is integral over `ℤ`. -/
theorem isIntegral_oddBasisVecs {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 2 = 1)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) (i : Fin 4) :
    IsIntegral ℤ (oddBasisVecs θ i) :=
  isIntegral_of_span_mul_closed (oddBasisVecs θ) (oddBasisVecs_zero θ)
    (oddBasisVecs_mul_closed hm hroot) i

/-- For an admissible odd parameter `m` (`IsParam m`, `m % 2 = 1`), the `ℤ`-span of
`oddBasisVecs θ` is the full ring of integers `𝓞 K`. -/
theorem span_oddBasisVecs_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Submodule.span ℤ
      (Set.range fun i : Fin 4 ↦ (⟨oddBasisVecs θ i, isIntegral_oddBasisVecs hm2 hroot i⟩ : 𝓞 K)) =
      ⊤ := by
  let w := oddBasisVecs θ
  let hwint := isIntegral_oddBasisVecs hm2 hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  have hdet : oddMatrix.det ≠ 0 := by rw [oddMatrix_det]; norm_num
  have hd_w : Algebra.discr ℚ w = (((m : ℤ) ^ 2 + 16) ^ 3 : ℚ) := by
    rw [discr_of_vecMul_theta hm.pos hm.ne_three hroot hgen w oddMatrix
      (oddBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen), oddMatrix_det]
    push_cast; ring
  have hd_L := discr_eq_cardQuot_sq_mul_discr_of_span hm.pos hm.ne_three hroot hgen w hwint
    oddMatrix hdet (oddBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen)
  have h_int : ((m : ℤ) ^ 2 + 16) ^ 3 = (L.cardQuot : ℤ) ^ 2 * NumberField.discr K := by
    apply Int.cast_injective (α := ℚ)
    push_cast at hd_w ⊢
    rw [← hd_w]
    exact hd_L
  have hnot2 : ¬ 2 ∣ L.cardQuot := by
    intro h2
    have h2dvd : (2 : ℤ) ∣ ((m : ℤ) ^ 2 + 16) ^ 3 := by
      rw [h_int]
      exact dvd_mul_of_dvd_left (dvd_pow (Int.natCast_dvd_natCast.mpr h2) two_ne_zero) _
    have h2sq : (2 : ℤ) ∣ (m : ℤ) ^ 2 + 16 := Int.prime_two.dvd_of_dvd_pow h2dvd
    have h2m2 : (2 : ℤ) ∣ (m : ℤ) ^ 2 := (dvd_add_left ⟨8, by norm_num⟩).mp h2sq
    have h2m : (2 : ℤ) ∣ (m : ℤ) := Int.prime_two.dvd_of_dvd_pow h2m2
    omega
  have hLdvd : L.cardQuot ∣ (thetaIntPrim hroot hgen).index :=
    span_cardQuot_dvd_index_of_mem w hwint (oddBasisVecs_zero θ) (oddBasisVecs_mul_closed hm2 hroot)
      (thetaIntPrim hroot hgen) (Submodule.subset_span ⟨1, rfl⟩)
  exact span_eq_top_of_not_two_dvd_cardQuot hm hroot hgen L hLdvd hnot2

/-- For an admissible odd parameter `m`, `NumberField.discr K = (m^2 + 16)^3`. -/
theorem discr_of_mod_two_eq_one {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    NumberField.discr K = ((m : ℤ) ^ 2 + 16) ^ 3 := by
  let w := oddBasisVecs θ
  let hwint := isIntegral_oddBasisVecs hm2 hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  have htop := span_oddBasisVecs_eq_top hm hm2 hroot hgen
  have hcard1 : L.cardQuot = 1 := Submodule.cardQuot_eq_one_iff.mpr htop
  have hdet : oddMatrix.det ≠ 0 := by rw [oddMatrix_det]; norm_num
  have hd_w : Algebra.discr ℚ w = (((m : ℤ) ^ 2 + 16) ^ 3 : ℚ) := by
    rw [discr_of_vecMul_theta hm.pos hm.ne_three hroot hgen w oddMatrix
      (oddBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen), oddMatrix_det]
    push_cast; ring
  have hd_L := discr_eq_cardQuot_sq_mul_discr_of_span hm.pos hm.ne_three hroot hgen w hwint
    oddMatrix hdet (oddBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen)
  change Algebra.discr ℚ w = (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) at hd_L
  rw [hcard1, hd_w] at hd_L
  apply Int.cast_injective (α := ℚ)
  simpa using hd_L.symm

/-- For an admissible odd parameter `m`, `(thetaIntPrim hroot hgen).index = 2`. -/
theorem theta_index_of_mod_two_eq_one {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (thetaIntPrim hroot hgen).index = 2 := by
  let θp := thetaIntPrim hroot hgen
  have hform := θp.discr_minpoly_eq_index_sq_mul_discr
  rw [coe_thetaIntPrim, minpoly_thetaInt hm.pos hm.ne_three hroot, discr_poly,
    discr_of_mod_two_eq_one hm hm2 hroot hgen] at hform
  have hpos : (0 : ℤ) < ((m : ℤ) ^ 2 + 16) ^ 3 := by positivity
  have hsq : (θp.index : ℤ) ^ 2 = 2 ^ 2 := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination -hform
  have hval : (θp.index : ℤ) = 2 := by nlinarith [θp.index_pos]
  exact_mod_cast hval

end OddCase

/-! ### Case 2: `m ≡ 2 (mod 4)` (`v_2(m) = 1`) -/

section TwoModFourCase

/-- The four integral basis generators `{1, θ, (1 + θ^2)/2, (θ + θ^3)/2}` for `m ≡ 2 (mod 4)`. -/
def twoModFourBasisVecs {K : Type*} [Field K] (θ : K) : Fin 4 → K :=
  ![1, θ, (1 + θ ^ 2) / 2, (θ + θ ^ 3) / 2]

/-- Definitional formula for `twoModFourBasisVecs`. -/
theorem twoModFourBasisVecs_def {K : Type*} [Field K] (θ : K) :
    twoModFourBasisVecs θ = ![1, θ, (1 + θ ^ 2) / 2, (θ + θ ^ 3) / 2] :=
  rfl

@[simp]
theorem twoModFourBasisVecs_zero {K : Type*} [Field K] (θ : K) :
    twoModFourBasisVecs θ 0 = 1 := rfl

@[simp]
theorem twoModFourBasisVecs_one {K : Type*} [Field K] (θ : K) :
    twoModFourBasisVecs θ 1 = θ := rfl

@[simp]
theorem twoModFourBasisVecs_two {K : Type*} [Field K] (θ : K) :
    twoModFourBasisVecs θ 2 = (1 + θ ^ 2) / 2 := rfl

@[simp]
theorem twoModFourBasisVecs_three {K : Type*} [Field K] (θ : K) :
    twoModFourBasisVecs θ 3 = (θ + θ ^ 3) / 2 := rfl

/-- The `2`-maximal primitive integer `(1 + 2θ + θ^2)/2` for `m ≡ 2 (mod 4)`. -/
def twoModFourEta {K : Type*} [Field K] (θ : K) : K :=
  (1 + 2 * θ + θ ^ 2) / 2

/-- Definitional formula for `twoModFourEta`. -/
theorem twoModFourEta_def {K : Type*} [Field K] (θ : K) :
    twoModFourEta θ = (1 + 2 * θ + θ ^ 2) / 2 :=
  rfl

/-- Minimal polynomial over `ℤ` of `twoModFourEta θ` for `m = 2 * k` (`k` odd). -/
noncomputable def twoModFourEtaPoly (k : ℤ) : ℤ[X] :=
  X ^ 4 + C (-8 - 2 * k - 2 * k ^ 2) * X ^ 3 + C (14 + 5 * k ^ 2) * X ^ 2 +
    C (-8 + 2 * k - 2 * k ^ 2) * X + 1

/-- Definitional formula for `twoModFourEtaPoly`. -/
theorem twoModFourEtaPoly_def (k : ℤ) :
    twoModFourEtaPoly k =
      X ^ 4 + C (-8 - 2 * k - 2 * k ^ 2) * X ^ 3 + C (14 + 5 * k ^ 2) * X ^ 2 +
        C (-8 + 2 * k - 2 * k ^ 2) * X + 1 :=
  rfl

private noncomputable def twoModFourMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of ![ ![1, 0, 1 / 2, 0], ![0, 1, 0, 1 / 2], ![0, 0, 1 / 2, 0], ![0, 0, 0, 1 / 2]]

private lemma twoModFourMatrix_det : twoModFourMatrix.det = 1 / 4 := by
  simp only [twoModFourMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.isValue]
  norm_num

private lemma twoModFourBasisVecs_eq_vecMul {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    twoModFourBasisVecs θ =
      thetaPowerBasis hm0 hm3 hroot hgen ᵥ* twoModFourMatrix.map (algebraMap ℚ K) := by
  ext j
  rw [basis_vecMul_eval]
  fin_cases j <;> simp [twoModFourMatrix] <;> ring

private lemma twoModFourBasisVecs_mul_closed {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ∀ i j : Fin 4,
      twoModFourBasisVecs θ i * twoModFourBasisVecs θ j ∈
        Submodule.span ℤ (Set.range (twoModFourBasisVecs θ)) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k := ⟨(m / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) := by exact_mod_cast hmk
  let w := twoModFourBasisVecs θ
  have h11 : w 1 * w 1 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 1 = (-1 : ℤ) * w 0 + (0 : ℤ) * w 1 + (2 : ℤ) * w 2 + (0 : ℤ) * w 3 := by
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one, twoModFourBasisVecs_two,
        twoModFourBasisVecs_three]
      push_cast; ring
    rw [heq]; exact span_mem_of_comb w (-1) 0 2 0
  have h12 : w 1 * w 2 ∈ Submodule.span ℤ (Set.range w) :=
    Submodule.subset_span ⟨3, by simp [w]; ring⟩
  have h13 : w 1 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 1 * w 3 = (-4 : ℤ) * w 0 + ((-2 * k : ℤ) : K) * w 1 + (7 : ℤ) * w 2 +
        ((2 * k : ℤ) : K) * w 3 := by
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one, twoModFourBasisVecs_two,
        twoModFourBasisVecs_three]
      push_cast
      rw [show θ * ((θ + θ ^ 3) / 2) = (θ ^ 2 + θ ^ 4) / 2 by ring, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h22 : w 2 * w 2 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 2 = (-2 : ℤ) * w 0 + ((-k : ℤ) : K) * w 1 + (4 : ℤ) * w 2 +
        (k : K) * w 3 := by
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one, twoModFourBasisVecs_two,
        twoModFourBasisVecs_three]
      push_cast
      rw [show ((1 + θ ^ 2) / 2) * ((1 + θ ^ 2) / 2) = (1 + 2 * θ ^ 2 + θ ^ 4) / 4 by ring,
        theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h23 : w 2 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 2 * w 3 = ((-3 * k : ℤ) : K) * w 0 + ((-2 - 2 * k ^ 2 : ℤ) : K) * w 1 +
        ((5 * k : ℤ) : K) * w 2 + ((4 + 2 * k ^ 2 : ℤ) : K) * w 3 := by
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one, twoModFourBasisVecs_two,
        twoModFourBasisVecs_three]
      push_cast
      rw [show ((1 + θ ^ 2) / 2) * ((θ + θ ^ 3) / 2) = (θ + 2 * θ ^ 3 + θ ^ 5) / 4 by ring,
        theta_pow_five hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  have h33 : w 3 * w 3 ∈ Submodule.span ℤ (Set.range w) := by
    have heq : w 3 * w 3 = ((-14 - 6 * k ^ 2 : ℤ) : K) * w 0 +
        ((-11 * k - 4 * k ^ 3 : ℤ) : K) * w 1 + ((24 + 10 * k ^ 2 : ℤ) : K) * w 2 +
        ((13 * k + 4 * k ^ 3 : ℤ) : K) * w 3 := by
      simp only [w, twoModFourBasisVecs_zero, twoModFourBasisVecs_one, twoModFourBasisVecs_two,
        twoModFourBasisVecs_three]
      push_cast
      rw [show ((θ + θ ^ 3) / 2) * ((θ + θ ^ 3) / 2) = (θ ^ 2 + 2 * θ ^ 4 + θ ^ 6) / 4 by ring,
        theta_pow_six hroot, theta_pow_four hroot, hmK]
      ring
    rw [heq]; exact span_mem_of_comb w _ _ _ _
  exact span_mul_closed_of_upper w (twoModFourBasisVecs_zero θ) h11 h12 h13 h22 h23 h33

/-- Every vector in `twoModFourBasisVecs θ` is integral over `ℤ` whenever `m` is even. -/
theorem isIntegral_twoModFourBasisVecs {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0) (i : Fin 4) :
    IsIntegral ℤ (twoModFourBasisVecs θ i) :=
  isIntegral_of_span_mul_closed (twoModFourBasisVecs θ) (twoModFourBasisVecs_zero θ)
    (twoModFourBasisVecs_mul_closed hm hroot) i

/-- `twoModFourEta θ` is integral over `ℤ` when `m` is even. -/
theorem isIntegral_twoModFourEta {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 2 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    IsIntegral ℤ (twoModFourEta θ) := by
  have heq : twoModFourEta θ = twoModFourBasisVecs θ 1 + twoModFourBasisVecs θ 2 := by
    simp only [twoModFourEta_def, twoModFourBasisVecs_one, twoModFourBasisVecs_two]; ring
  rw [heq]
  exact (isIntegral_twoModFourBasisVecs hm hroot 1).add (isIntegral_twoModFourBasisVecs hm hroot 2)

/-- Package `twoModFourEta θ` as an element of `𝓞 K`. -/
noncomputable def twoModFourEtaInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 2 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨twoModFourEta θ, isIntegral_twoModFourEta hm hroot⟩

@[simp]
theorem coe_twoModFourEtaInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 2 = 0)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((twoModFourEtaInt hm hroot : 𝓞 K) : K) = twoModFourEta θ :=
  rfl

/-- `twoModFourEta θ` generates `K` over `ℚ`. -/
theorem adjoin_twoModFourEta_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Algebra.adjoin ℚ {twoModFourEta θ} = ⊤ := by
  refine adjoin_eq_top_of_galoisAut_sq_ne hm0 hm3 hroot hgen ?_
  let σ := galoisAut hm0 hm3 hroot hgen
  have h1 := galoisAut_sq_theta_eq hm0 hm3 hroot hgen
  have h2 := galoisAut_sq_theta_sq hm0 hm3 hroot hgen
  have hdiff : (σ ^ 2) (twoModFourEta θ) - twoModFourEta θ =
      (((m : ℚ) ^ 2 + 2 * (m : ℚ) + 6) / 2 : ℚ) +
        ((-5 * (m : ℚ) - 14) / 2 : ℚ) * θ +
        ((-(m : ℚ) ^ 2 - 2 * (m : ℚ) - 2) / 2 : ℚ) * θ ^ 2 +
        (((m : ℚ) + 2) / 2 : ℚ) * θ ^ 3 := by
    simp only [twoModFourEta_def, map_div₀, map_add, map_mul, map_pow, map_one, map_ofNat]
    rw [h2, h1]
    push_cast
    ring
  intro heq
  apply ne_zero_of_theta_cube_coeff hm0 hm3 hroot hgen (q0 := ((m : ℚ) ^ 2 + 2 * m + 6) / 2)
    (q1 := (-5 * m - 14) / 2) (q2 := (-(m : ℚ) ^ 2 - 2 * m - 2) / 2) (q3 := ((m : ℚ) + 2) / 2)
    (by positivity)
  rw [← hdiff, heq, sub_self]

/-- Package `twoModFourEtaInt` as an `IntegralPrimitiveElement K`. -/
noncomputable def twoModFourEtaPrim {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : m ≠ 3) (hm : m % 2 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    TauCeti.NumberField.IntegralPrimitiveElement K :=
  ⟨twoModFourEtaInt hm hroot, adjoin_twoModFourEta_eq_top hm0 hm3 hroot hgen⟩

@[simp]
theorem coe_twoModFourEtaPrim {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm0 : 0 < m)
    (hm3 : m ≠ 3) (hm : m % 2 = 0) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ((twoModFourEtaPrim hm0 hm3 hm hroot hgen : TauCeti.NumberField.IntegralPrimitiveElement K) :
      𝓞 K) = twoModFourEtaInt hm hroot :=
  rfl

private lemma twoModFourEta_eval_poly {K : Type*} [Field K] [CharZero K] {m : ℕ} {k : ℤ}
    (hmk : (m : ℤ) = 2 * k) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    aeval (twoModFourEta θ) (twoModFourEtaPoly k) = 0 := by
  have hmK : (m : K) = 2 * (k : K) := by exact_mod_cast hmk
  let w0 : K := 1
  let w1 : K := θ
  let w2 : K := (1 + θ ^ 2) / 2
  let w3 : K := (θ + θ ^ 3) / 2
  have heta : twoModFourEta θ = w1 + w2 := by
    simp only [twoModFourEta_def, w1, w2]; ring
  have h11 : w1 * w1 = -w0 + 2 * w2 := by simp [w0, w1, w2]; ring
  have h12 : w1 * w2 = w3 := by simp [w1, w2, w3]; ring
  have h13 : w1 * w3 = -4 * w0 - 2 * (k : K) * w1 + 7 * w2 + 2 * (k : K) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show θ * ((θ + θ ^ 3) / 2) = (θ ^ 2 + θ ^ 4) / 2 by ring, theta_pow_four hroot, hmK]
    ring
  have h22 : w2 * w2 = -2 * w0 - (k : K) * w1 + 4 * w2 + (k : K) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show ((1 + θ ^ 2) / 2) * ((1 + θ ^ 2) / 2) = (1 + 2 * θ ^ 2 + θ ^ 4) / 4 by ring,
      theta_pow_four hroot, hmK]
    ring
  have h23 : w2 * w3 = -3 * (k : K) * w0 + (-2 - 2 * (k : K) ^ 2) * w1 +
      5 * (k : K) * w2 + (4 + 2 * (k : K) ^ 2) * w3 := by
    simp only [w0, w1, w2, w3]
    rw [show ((1 + θ ^ 2) / 2) * ((θ + θ ^ 3) / 2) = (θ + 2 * θ ^ 3 + θ ^ 5) / 4 by ring,
      theta_pow_five hroot, hmK]
    ring
  have h1 : (w1 + w2) * ((w1 + w2) + (-8 - 2 * (k : K) - 2 * (k : K) ^ 2) * w0) +
      (14 + 5 * (k : K) ^ 2) * w0 =
      (11 + 5 * (k : K) ^ 2) * w0 + (-8 - 3 * (k : K) - 2 * (k : K) ^ 2) * w1 +
        (-2 - 2 * (k : K) - 2 * (k : K) ^ 2) * w2 + (2 + (k : K)) * w3 := by
    calc (w1 + w2) * ((w1 + w2) + (-8 - 2 * (k : K) - 2 * (k : K) ^ 2) * w0) +
          (14 + 5 * (k : K) ^ 2) * w0
        = w1 * w1 + 2 * (w1 * w2) + w2 * w2 +
            (-8 - 2 * (k : K) - 2 * (k : K) ^ 2) * (w1 + w2) * w0 +
            (14 + 5 * (k : K) ^ 2) * w0 := by ring
      _ = _ := by rw [h11, h12, h22]; simp only [w0]; ring
  have h2 : (w1 + w2) * ((11 + 5 * (k : K) ^ 2) * w0 + (-8 - 3 * (k : K) - 2 * (k : K) ^ 2) * w1 +
      (-2 - 2 * (k : K) - 2 * (k : K) ^ 2) * w2 + (2 + (k : K)) * w3) +
      (-8 + 2 * (k : K) - 2 * (k : K) ^ 2) * w0 =
      (-4 - (k : K) + (k : K) ^ 2) * w0 + (7 - 4 * (k : K) + (k : K) ^ 2) * w1 +
        (1 + 3 * (k : K) - 2 * (k : K) ^ 2) * w2 + (-2 + (k : K)) * w3 := by
    calc (w1 + w2) * ((11 + 5 * (k : K) ^ 2) * w0 + (-8 - 3 * (k : K) - 2 * (k : K) ^ 2) * w1 +
          (-2 - 2 * (k : K) - 2 * (k : K) ^ 2) * w2 + (2 + (k : K)) * w3) +
          (-8 + 2 * (k : K) - 2 * (k : K) ^ 2) * w0
        = (11 + 5 * (k : K) ^ 2) * (w1 + w2) * w0 +
            (-8 - 3 * (k : K) - 2 * (k : K) ^ 2) * (w1 * w1 + w1 * w2) +
            (-2 - 2 * (k : K) - 2 * (k : K) ^ 2) * (w1 * w2 + w2 * w2) +
            (2 + (k : K)) * (w1 * w3 + w2 * w3) +
            (-8 + 2 * (k : K) - 2 * (k : K) ^ 2) * w0 := by ring
      _ = _ := by rw [h11, h12, h13, h22, h23]; simp only [w0]; ring
  have h3 : (w1 + w2) * ((-4 - (k : K) + (k : K) ^ 2) * w0 + (7 - 4 * (k : K) + (k : K) ^ 2) * w1 +
      (1 + 3 * (k : K) - 2 * (k : K) ^ 2) * w2 + (-2 + (k : K)) * w3) + w0 = 0 := by
    calc (w1 + w2) * ((-4 - (k : K) + (k : K) ^ 2) * w0 + (7 - 4 * (k : K) + (k : K) ^ 2) * w1 +
          (1 + 3 * (k : K) - 2 * (k : K) ^ 2) * w2 + (-2 + (k : K)) * w3) + w0
        = (-4 - (k : K) + (k : K) ^ 2) * (w1 + w2) * w0 +
            (7 - 4 * (k : K) + (k : K) ^ 2) * (w1 * w1 + w1 * w2) +
            (1 + 3 * (k : K) - 2 * (k : K) ^ 2) * (w1 * w2 + w2 * w2) +
            (-2 + (k : K)) * (w1 * w3 + w2 * w3) + w0 := by ring
      _ = 0 := by rw [h11, h12, h13, h22, h23]; simp only [w0]; ring
  have horner : aeval (twoModFourEta θ) (twoModFourEtaPoly k) =
      (w1 + w2) * ((w1 + w2) * ((w1 + w2) * ((w1 + w2) +
        (-8 - 2 * (k : K) - 2 * (k : K) ^ 2) * w0) + (14 + 5 * (k : K) ^ 2) * w0) +
        (-8 + 2 * (k : K) - 2 * (k : K) ^ 2) * w0) + w0 := by
    simp only [twoModFourEtaPoly_def, map_add, map_mul, map_pow, map_one, aeval_X, aeval_C,
      heta, w0]
    simp only [eq_intCast]
    push_cast
    ring
  rw [horner, h1, h2, h3]

/-- Minimal polynomial over `ℤ` of `twoModFourEtaInt` when `m = 2 * k`. -/
theorem minpoly_twoModFourEtaInt {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm : m % 2 = 0) {k : ℤ} (hmk : (m : ℤ) = 2 * k)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    minpoly ℤ (twoModFourEtaInt hm hroot) = twoModFourEtaPoly k := by
  refine minpoly_int_eq_of_natDegree_four hm0 hm3 hroot hgen ?_ ?_ ?_ ?_
  · rw [coe_twoModFourEtaInt]
    exact adjoin_twoModFourEta_eq_top hm0 hm3 hroot hgen
  · rw [twoModFourEtaPoly_def]; monicity!
  · rw [twoModFourEtaPoly_def]; compute_degree!
  · rw [coe_twoModFourEtaInt]
    exact twoModFourEta_eval_poly hmk hroot

/-- When `m % 4 = 2`, `2` does not divide the index of `twoModFourEta θ`. -/
theorem not_two_dvd_twoModFourEta_index {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm4 : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ 2 ∣ (twoModFourEtaPrim hm0 hm3 (by omega) hroot hgen).index := by
  have hm2 : m % 2 = 0 := by omega
  obtain ⟨q, hmq⟩ : ∃ q : ℤ, (m : ℤ) = 4 * q + 2 := ⟨((m - 2) / 4 : ℕ), by omega⟩
  let k : ℤ := 2 * q + 1
  have hmk : (m : ℤ) = 2 * k := by dsimp [k]; omega
  let ηp := twoModFourEtaPrim hm0 hm3 hm2 hroot hgen
  have hmin : minpoly ℤ ηp.1 = twoModFourEtaPoly k := by
    simpa [ηp] using minpoly_twoModFourEtaInt hm0 hm3 hm2 hmk hroot hgen
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : Unit → (ZMod 2)[X] := fun _ ↦ X ^ 2 + X + 1
  let e : Unit → ℕ := fun _ ↦ 2
  let Φ : Unit → ℤ[X] := fun _ ↦ X ^ 2 + X + 1
  let H : ℤ[X] := C (-7 - 6 * q - 4 * q ^ 2) * X ^ 3 +
    C (8 + 10 * q + 10 * q ^ 2) * X ^ 2 + C (-5 - 2 * q - 4 * q ^ 2) * X
  have hΦ : ∀ i : Unit, (Φ i).map (Int.castRingHom (ZMod 2)) = φ i := fun _ ↦ by
    simp [Φ, φ]
  have hH : C (2 : ℤ) * H = minpoly ℤ ηp.1 - ∏ i : Unit, Φ i ^ e i := by
    rw [hmin, Fintype.prod_unique]
    simp only [twoModFourEtaPoly_def, Φ, e, H, k, C_add, C_sub, C_mul, C_pow, C_neg, C_1, C_ofNat]
    ring
  have hH_mod : H.map (Int.castRingHom (ZMod 2)) = X ^ 3 + X := by
    simp only [H, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_C]
    have hc3 : ((-7 - 6 * q - 4 * q ^ 2 : ℤ) : ZMod 2) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']; omega
    have hc2 : ((8 + 10 * q + 10 * q ^ 2 : ℤ) : ZMod 2) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨4 + 5 * q + 5 * q ^ 2, by ring⟩
    have hc1 : ((-5 - 2 * q - 4 * q ^ 2 : ℤ) : ZMod 2) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff']; omega
    simp only [eq_intCast, hc3, hc2, hc1, C_1, C_0]; ring
  exact ηp.not_dvd_index_of_forall_eq_one_or_not_dvd_map
    (fun _ ↦ irreducible_X_sq_add_X_add_one_zmod_two)
    (fun _ ↦ by change (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic; monicity!)
    (fun _ _ _ ↦ rfl) (fun _ ↦ by decide) hΦ hH
    (fun _ ↦ Or.inr (by rw [hH_mod]; exact not_X_sq_add_X_add_one_dvd_X_cube_add_X_zmod_two))

/-- When `m % 4 = 2`, `2` does not divide the conductor exponent of `twoModFourEtaInt`. -/
theorem not_two_dvd_exponent_twoModFourEta {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm0 : 0 < m) (hm3 : m ≠ 3) (hm4 : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    ¬ 2 ∣ NumberField.RingOfIntegers.exponent (twoModFourEtaInt (by omega : m % 2 = 0) hroot) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  exact not_two_dvd_twoModFourEta_index hm0 hm3 hm4 hroot hgen
    (((twoModFourEtaPrim hm0 hm3 (by omega) hroot hgen).dvd_index_iff_dvd_exponent).mpr h)

/-- For an admissible parameter `m ≡ 2 (mod 4)`, the `ℤ`-span of `twoModFourBasisVecs θ` is
`𝓞 K`. -/
theorem span_twoModFourBasisVecs_eq_top {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm4 : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    Submodule.span ℤ (Set.range fun i : Fin 4 ↦
      (⟨twoModFourBasisVecs θ i, isIntegral_twoModFourBasisVecs (by omega) hroot i⟩ : 𝓞 K)) =
      ⊤ := by
  have hm2 : m % 2 = 0 := by omega
  let w := twoModFourBasisVecs θ
  let hwint := isIntegral_twoModFourBasisVecs hm2 hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  let ηp := twoModFourEtaPrim hm.pos hm.ne_three hm2 hroot hgen
  have hη_mem : ((ηp : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range w) := by
    change ((twoModFourEtaInt hm2 hroot : 𝓞 K) : K) ∈ Submodule.span ℤ (Set.range w)
    rw [coe_twoModFourEtaInt, show twoModFourEta θ = w 1 + w 2 by
      simp only [twoModFourEta_def, w, twoModFourBasisVecs_one, twoModFourBasisVecs_two]; ring]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨2, rfl⟩)
  have hL_dvd_η : L.cardQuot ∣ ηp.index :=
    span_cardQuot_dvd_index_of_mem w hwint (twoModFourBasisVecs_zero θ)
      (twoModFourBasisVecs_mul_closed hm2 hroot) ηp hη_mem
  have hnot2 : ¬ 2 ∣ L.cardQuot :=
    fun h2 ↦ not_two_dvd_twoModFourEta_index hm.pos hm.ne_three hm4 hroot hgen (h2.trans hL_dvd_η)
  have hL_dvd_θ : L.cardQuot ∣ (thetaIntPrim hroot hgen).index :=
    span_cardQuot_dvd_index_of_mem w hwint (twoModFourBasisVecs_zero θ)
      (twoModFourBasisVecs_mul_closed hm2 hroot)
      (thetaIntPrim hroot hgen) (Submodule.subset_span ⟨1, rfl⟩)
  exact span_eq_top_of_not_two_dvd_cardQuot hm hroot hgen L hL_dvd_θ hnot2

/-- For an admissible parameter `m ≡ 2 (mod 4)`, `NumberField.discr K = expectedDiscr m`. -/
theorem discr_of_mod_four_eq_two {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm4 : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    NumberField.discr K = expectedDiscr m := by
  let w := twoModFourBasisVecs θ
  let hwint := isIntegral_twoModFourBasisVecs (by omega : m % 2 = 0) hroot
  let L : Submodule ℤ (𝓞 K) := Submodule.span ℤ (Set.range fun i ↦ (⟨w i, hwint i⟩ : 𝓞 K))
  have htop := span_twoModFourBasisVecs_eq_top hm hm4 hroot hgen
  have hcard1 : L.cardQuot = 1 := Submodule.cardQuot_eq_one_iff.mpr htop
  have hdet : twoModFourMatrix.det ≠ 0 := by rw [twoModFourMatrix_det]; norm_num
  have hd_w : Algebra.discr ℚ w = (expectedDiscr m : ℚ) := by
    rw [discr_of_vecMul_theta hm.pos hm.ne_three hroot hgen w twoModFourMatrix
      (twoModFourBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen), twoModFourMatrix_det]
    have hmul : (4 : ℚ) * (expectedDiscr m : ℚ) = ((m : ℚ) ^ 2 + 16) ^ 3 := by
      exact_mod_cast four_mul_expectedDiscr_of_mod_four_eq_two hm4
    linarith
  have hd_L := discr_eq_cardQuot_sq_mul_discr_of_span hm.pos hm.ne_three hroot hgen w hwint
    twoModFourMatrix hdet (twoModFourBasisVecs_eq_vecMul hm.pos hm.ne_three hroot hgen)
  change Algebra.discr ℚ w = (L.cardQuot : ℚ) ^ 2 * (NumberField.discr K : ℚ) at hd_L
  rw [hcard1, hd_w] at hd_L
  apply Int.cast_injective (α := ℚ)
  simpa using hd_L.symm

/-- For an admissible parameter `m ≡ 2 (mod 4)`, `(thetaIntPrim hroot hgen).index = 2 ^ 2`. -/
theorem theta_index_of_mod_four_eq_two {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm4 : m % 4 = 2) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    (thetaIntPrim hroot hgen).index = 2 ^ 2 := by
  let θp := thetaIntPrim hroot hgen
  have hform := θp.discr_minpoly_eq_index_sq_mul_discr
  rw [coe_thetaIntPrim, minpoly_thetaInt hm.pos hm.ne_three hroot, discr_poly,
    discr_of_mod_four_eq_two hm hm4 hroot hgen] at hform
  have hmul : ((m : ℤ) ^ 2 + 16) ^ 3 = 4 * expectedDiscr m :=
    (four_mul_expectedDiscr_of_mod_four_eq_two hm4).symm
  rw [hmul] at hform
  have hpos := expectedDiscr_pos hm.pos
  have hsq : (θp.index : ℤ) ^ 2 = (2 ^ 2 : ℤ) ^ 2 := by
    apply mul_right_cancel₀ hpos.ne'
    linear_combination -hform
  have hval : (θp.index : ℤ) = 2 ^ 2 := by nlinarith [θp.index_pos]
  exact_mod_cast hval

end TwoModFourCase

end Papers.arxiv_1801_02232
