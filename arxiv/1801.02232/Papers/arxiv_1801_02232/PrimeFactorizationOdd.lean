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

public import Papers.arxiv_1801_02232.IntegralBasis

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# Odd-Parameter Field Index and Prime Factorization of $2$ in Simplest Quartic Fields

This module proves Theorem 2.1 (Parts 1 and 2) of Mohammed Seddik, *Index, Prime Ideal
Factorization in simplest Quartic Fields and counting their discriminants* (`arXiv:1801.02232v2`),
showing that $2$ is a common index divisor and $I(\mathbb{K}_m) = 2$ whenever $m$ is odd,
determining $I(\mathbb{K}_m)$ for all admissible $m$, and giving the explicit prime ideal
factorization
$2\mathcal{O}_{\mathbb{K}_m} =
\langle 2, (1 + \sqrt{m^2+16})/2 \rangle \langle 2, (1 - \sqrt{m^2+16})/2 \rangle$.

## Main declarations

- `ncard_monicIrreduciblesOfDegree_zmod_two_two`: there is a unique monic irreducible quadratic
  polynomial over $\mathbb{F}_2$.
- `halfOneAddSqrtDisc`, `halfOneSubSqrtDisc`, `halfOneAddSqrtDiscInt`, `halfOneSubSqrtDiscInt`:
  the algebraic integers $(1 \pm \sqrt{m^2 + 16}) / 2$ for odd $m$.
- `theorem1_part2_odd`, `theorem1_part2_odd_of_sq`: explicit factorization of
  $2\mathcal{O}_{\mathbb{K}_m}$ into two distinct prime ideals of inertia degree $2$ for odd $m$.
- `fieldIndex_eq_two_of_isParam_odd`, `theorem1_part1`: $I(\mathbb{K}_m) = 2$ for odd $m$ and
  $I(\mathbb{K}_m) = 1$ for even $m$.

## Source correspondence

- Theorem 2.1, Part 1: `theorem1_part1`.
- Theorem 2.1, Part 2: `theorem1_part2_odd`, `theorem1_part2_odd_of_sq`.

## Formalization notes

None for Parts 1–2 (for statement discrepancies in Part 3, see `PrimeFactorizationTwo.lean`).
-/

@[expose] public section

open scoped NumberField
open NumberField Polynomial Ideal UniqueFactorizationMonoid Matrix Module

namespace Papers.arxiv_1801_02232

/-! ### Unique Monic Irreducible Quadratic over $\mathbb{F}_2$ -/

section FiniteFieldHelper

private lemma not_isRoot_of_irreducible_natDegree_two {g : (ZMod 2)[X]}
    (hirr : Irreducible g) (hdeg : g.natDegree = 2) (a : ZMod 2) : ¬ g.IsRoot a := by
  intro hroot
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hunit : ¬ IsUnit (X - C a) := by
    intro hu
    have hd0 := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at hd0
    omega
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact hunit hu
  · have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hirr.ne_zero)
    have hmul := natDegree_mul (X_sub_C_ne_zero a) hq0
    have hdeg' := congrArg natDegree hq
    rw [hdeg, hmul, natDegree_X_sub_C, natDegree_eq_zero_of_isUnit hu] at hdeg'
    omega

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma monicIrreduciblesOfDegree_zmod_two_two :
    monicIrreduciblesOfDegree (ZMod 2) 2 = {X ^ 2 + X + 1} := by
  ext g
  rw [mem_monicIrreduciblesOfDegree_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hmon, hirr, hdeg⟩
    have hg : g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      have hsum := g.as_sum_range_C_mul_X_pow
      rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      have hc2 : g.coeff 2 = 1 := by
        have hl := hmon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdeg] at hl
      conv_lhs => rw [hsum]
      rw [hc2, C_1, one_mul, pow_zero, mul_one, pow_one]
      ring
    have hr0 := not_isRoot_of_irreducible_natDegree_two hirr hdeg 0
    have hr1 := not_isRoot_of_irreducible_natDegree_two hirr hdeg 1
    rw [hg] at hr0 hr1 ⊢
    rcases zmod_two_eq_zero_or_one (g.coeff 1) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (g.coeff 0) with h0 | h0
    · exfalso; apply hr0; simp [IsRoot, h1, h0]
    · exfalso; apply hr1
      simp only [IsRoot.def, eval_add, eval_pow, eval_mul, eval_C, eval_X, h1, h0, one_pow,
        mul_one]
      decide
    · exfalso; apply hr0; simp [IsRoot, h1, h0]
    · simp [h1, h0, add_assoc]
  · rintro rfl
    refine ⟨?_, irreducible_X_sq_add_X_add_one_zmod_two, ?_⟩
    · monicity!
    · compute_degree!

/-- There is exactly one monic irreducible polynomial of degree `2` over `ZMod 2`. -/
theorem ncard_monicIrreduciblesOfDegree_zmod_two_two :
    (monicIrreduciblesOfDegree (ZMod 2) 2).ncard = 1 := by
  rw [monicIrreduciblesOfDegree_zmod_two_two, Set.ncard_singleton]

end FiniteFieldHelper

/-! ### Odd Parameter Case: Factorization of $2$ and $I(\mathbb{K}_m) = 2$ -/

section OddCase

/-- The element `(1 + sqrtDiscElt m θ) / 2` in `K = ℚ(θ)`. -/
def halfOneAddSqrtDisc (m : ℕ) {K : Type*} [Field K] (θ : K) : K :=
  (1 + sqrtDiscElt m θ) / 2

/-- The element `(1 - sqrtDiscElt m θ) / 2` in `K = ℚ(θ)`. -/
def halfOneSubSqrtDisc (m : ℕ) {K : Type*} [Field K] (θ : K) : K :=
  (1 - sqrtDiscElt m θ) / 2

/-- Definitional formula for `halfOneAddSqrtDisc`. -/
theorem halfOneAddSqrtDisc_def (m : ℕ) {K : Type*} [Field K] (θ : K) :
    halfOneAddSqrtDisc m θ = (1 + sqrtDiscElt m θ) / 2 :=
  rfl

/-- Definitional formula for `halfOneSubSqrtDisc`. -/
theorem halfOneSubSqrtDisc_def (m : ℕ) {K : Type*} [Field K] (θ : K) :
    halfOneSubSqrtDisc m θ = (1 - sqrtDiscElt m θ) / 2 :=
  rfl

/-- When `m` is odd, `halfOneAddSqrtDisc m θ` is an algebraic integer. -/
theorem isIntegral_halfOneAddSqrtDisc {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    IsIntegral ℤ (halfOneAddSqrtDisc m θ) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k + 1 := ⟨((m - 1) / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) + 1 := by exact_mod_cast hmk
  have heq : halfOneAddSqrtDisc m θ =
      θ ^ 3 - (m : K) * θ ^ 2 - 5 * θ + ((k + 1 : ℤ) : K) := by
    rw [halfOneAddSqrtDisc_def, sqrtDiscElt_def, hmK]
    push_cast
    ring
  rw [heq]
  have hint := isIntegral_of_aeval_ratPoly_eq_zero hroot
  have hmInt : IsIntegral ℤ (m : K) := by
    rw [← Int.cast_natCast (R := K)]; exact isIntegral_intCast (m : ℤ)
  have h5Int : IsIntegral ℤ (5 : K) := by
    simpa using (isIntegral_intCast (5 : ℤ) : IsIntegral ℤ ((5 : ℤ) : K))
  exact (((hint.pow 3).sub (hmInt.mul (hint.pow 2))).sub (h5Int.mul hint)).add
    (isIntegral_intCast (k + 1))

/-- When `m` is odd, `halfOneSubSqrtDisc m θ` is an algebraic integer. -/
theorem isIntegral_halfOneSubSqrtDisc {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    IsIntegral ℤ (halfOneSubSqrtDisc m θ) := by
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k + 1 := ⟨((m - 1) / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) + 1 := by exact_mod_cast hmk
  have heq : halfOneSubSqrtDisc m θ =
      -(θ ^ 3) + (m : K) * θ ^ 2 + 5 * θ + ((-k : ℤ) : K) := by
    rw [halfOneSubSqrtDisc_def, sqrtDiscElt_def, hmK]
    push_cast
    ring
  rw [heq]
  have hint := isIntegral_of_aeval_ratPoly_eq_zero hroot
  have hmInt : IsIntegral ℤ (m : K) := by
    rw [← Int.cast_natCast (R := K)]; exact isIntegral_intCast (m : ℤ)
  have h5Int : IsIntegral ℤ (5 : K) := by
    simpa using (isIntegral_intCast (5 : ℤ) : IsIntegral ℤ ((5 : ℤ) : K))
  exact (((hint.pow 3).neg.add (hmInt.mul (hint.pow 2))).add (h5Int.mul hint)).add
    (isIntegral_intCast (-k))

/-- Package `halfOneAddSqrtDisc m θ` as an element of `𝓞 K` for odd `m`. -/
noncomputable def halfOneAddSqrtDiscInt {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨halfOneAddSqrtDisc m θ, isIntegral_halfOneAddSqrtDisc hm hroot⟩

/-- Package `halfOneSubSqrtDisc m θ` as an element of `𝓞 K` for odd `m`. -/
noncomputable def halfOneSubSqrtDiscInt {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0) : 𝓞 K :=
  ⟨halfOneSubSqrtDisc m θ, isIntegral_halfOneSubSqrtDisc hm hroot⟩

@[simp]
theorem coe_halfOneAddSqrtDiscInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 2 = 1)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((halfOneAddSqrtDiscInt hm hroot : 𝓞 K) : K) = halfOneAddSqrtDisc m θ :=
  rfl

@[simp]
theorem coe_halfOneSubSqrtDiscInt {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : m % 2 = 1)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) :
    ((halfOneSubSqrtDiscInt hm hroot : 𝓞 K) : K) = halfOneSubSqrtDisc m θ :=
  rfl

private abbrev F4 : Type :=
  AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])

private lemma f4_irr : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  ⟨irreducible_X_sq_add_X_add_one_zmod_two⟩

attribute [local instance] f4_irr

private noncomputable local instance f4Field : Field F4 :=
  AdjoinRoot.instField

private noncomputable def f4Root : F4 :=
  AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])

private lemma f4_char_two : (2 : F4) = 0 := by
  rw [← map_ofNat (AdjoinRoot.of (X ^ 2 + X + 1 : (ZMod 2)[X])) 2,
    show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma f4Root_sq : f4Root ^ 2 = f4Root + 1 := by
  have h : f4Root ^ 2 + f4Root + 1 = 0 := by
    have hr := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : (ZMod 2)[X])
    simpa [f4Root, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using hr
  linear_combination h - (f4Root + 1) * f4_char_two

private lemma f4_intCast_eq_zero_or_one (n : ℤ) : (n : F4) = 0 ∨ (n : F4) = 1 := by
  have hdiv : n = 2 * (n / 2) + n % 2 := by omega
  have hcast : (n : F4) = (2 : F4) * ((n / 2 : ℤ) : F4) + ((n % 2 : ℤ) : F4) := by
    exact_mod_cast congrArg (Int.cast : ℤ → F4) hdiv
  rw [hcast, f4_char_two, zero_mul, zero_add]
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

private lemma f4_finrank : Module.finrank (ZMod 2) F4 = 2 := by
  have hne : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 :=
    irreducible_X_sq_add_X_add_one_zmod_two.ne_zero
  have hdim := (AdjoinRoot.powerBasis hne).finrank
  rw [AdjoinRoot.powerBasis_dim hne] at hdim
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  exact hdim.trans hdeg

private lemma f4_card : Nat.card F4 = 4 := by
  have hne : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 :=
    irreducible_X_sq_add_X_add_one_zmod_two.ne_zero
  let _ : Module.Finite (ZMod 2) F4 := (AdjoinRoot.powerBasis hne).finite
  have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F4)
  rw [f4_finrank, Nat.card_zmod] at hc
  norm_num at hc
  exact hc

private lemma f4_span_eq_top (x : F4) :
    ∃ a b : ZMod 2, x = AdjoinRoot.of _ a + AdjoinRoot.of _ b * f4Root := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    have hmon : f.Monic := by dsimp [f]; monicity!
    let q := p %ₘ f
    have hmod : AdjoinRoot.mk f p = AdjoinRoot.mk f q := by
      have hdiv := Polynomial.modByMonic_add_div p f
      conv_lhs => rw [← hdiv]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    have hdeg_lt : q.degree < f.degree := Polynomial.degree_modByMonic_lt p hmon
    have hdeg2 : f.degree = 2 := by dsimp [f]; compute_degree!
    have hnat : q.natDegree < 2 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [degree_eq_natDegree hq0, hdeg2] at hdeg_lt
        exact WithBot.coe_lt_coe.mp hdeg_lt
    have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
      ext n
      rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
      · simp
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n)]
        have hX0 : (X : (ZMod 2)[X]).coeff n = 0 := by
          rw [coeff_X]; exact ite_eq_right (by omega)
        have hC0 : (C (q.coeff 0)).coeff n = 0 := coeff_C_of_ne_zero (by omega)
        simp [hC0, hX0]
    refine ⟨q.coeff 0, q.coeff 1, ?_⟩
    rw [hmod]
    conv_lhs => rw [hq_eq]
    change AdjoinRoot.mk f (C (q.coeff 0) + C (q.coeff 1) * X) =
      AdjoinRoot.mk f (C (q.coeff 0)) + AdjoinRoot.mk f (C (q.coeff 1)) * f4Root
    simp only [f, f4Root, map_add, map_mul, AdjoinRoot.mk_X]

private noncomputable def oddBasisVecsInt {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0) : Fin 4 → 𝓞 K :=
  fun i ↦ ⟨oddBasisVecs θ i, isIntegral_oddBasisVecs hm2 hroot i⟩

private lemma oddBasisVecsInt_li {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    LinearIndependent ℤ (oddBasisVecsInt hm2 hroot) := by
  let w := oddBasisVecs θ
  let oddMat : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of ![ ![1, 0, 0, 1 / 2], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1 / 2]]
  have hdet : oddMat.det ≠ 0 := by
    have : oddMat.det = 1 / 2 := by
      simp only [oddMat, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
        Matrix.of_apply, Fin.isValue]
      norm_num
    rw [this]; norm_num
  have hwmat :
      w = thetaPowerBasis hm.pos hm.ne_three hroot hgen ᵥ* oddMat.map (algebraMap ℚ K) := by
    ext j; rw [basis_vecMul_eval]; fin_cases j <;> simp [oddMat, w]; ring
  have hliℚ : LinearIndependent ℚ w := hwmat ▸ linearIndependent_of_basis_vecMul hdet
  exact (hliℚ.restrict_scalars' ℤ).of_comp (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap

private noncomputable def oddBasis {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) : Basis (Fin 4) ℤ (𝓞 K) :=
  Basis.mk (oddBasisVecsInt_li hm hm2 hroot hgen)
    (le_of_eq (span_oddBasisVecs_eq_top hm hm2 hroot hgen).symm)

private lemma oddBasis_apply {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (i : Fin 4) :
    (oddBasis hm hm2 hroot hgen i : K) = oddBasisVecs θ i := by
  have hcoe : (oddBasis hm hm2 hroot hgen i : 𝓞 K) = oddBasisVecsInt hm2 hroot i :=
    congrFun (Basis.coe_mk (oddBasisVecsInt_li hm hm2 hroot hgen)
      (le_of_eq (span_oddBasisVecs_eq_top hm hm2 hroot hgen).symm)) i
  rw [hcoe]
  rfl

private lemma odd_basis_comb_eq {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) {x y : 𝓞 K} {c0 c1 c2 c3 : ℤ}
    (hK : (x : K) * (y : K) = (c0 : K) * oddBasisVecs θ 0 + (c1 : K) * oddBasisVecs θ 1 +
      (c2 : K) * oddBasisVecs θ 2 + (c3 : K) * oddBasisVecs θ 3) :
    x * y = c0 • oddBasis hm hm2 hroot hgen 0 + c1 • oddBasis hm hm2 hroot hgen 1 +
      c2 • oddBasis hm hm2 hroot hgen 2 + c3 • oddBasis hm hm2 hroot hgen 3 := by
  apply _root_.NumberField.RingOfIntegers.coe_injective
  simp only [map_mul, map_add, map_zsmul]
  change (x : K) * (y : K) =
    c0 • (oddBasis hm hm2 hroot hgen 0 : K) +
      c1 • (oddBasis hm hm2 hroot hgen 1 : K) +
      c2 • (oddBasis hm hm2 hroot hgen 2 : K) +
      c3 • (oddBasis hm hm2 hroot hgen 3 : K)
  simp only [zsmul_eq_mul, oddBasis_apply]
  exact hK

private noncomputable def mkOddRingHom {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (v : Fin 4 → F4) (hv0 : v 0 = 1)
    (hmul : ∀ i j : Fin 4,
      (oddBasis hm hm2 hroot hgen).constr ℤ v
        (oddBasis hm hm2 hroot hgen i * oddBasis hm hm2 hroot hgen j) = v i * v j) :
    𝓞 K →+* F4 :=
  let b := oddBasis hm hm2 hroot hgen
  let fL : 𝓞 K →ₗ[ℤ] F4 := b.constr ℤ v
  { toFun := fL
    map_one' := by
      have hb0 : b 0 = 1 :=
        _root_.NumberField.RingOfIntegers.ext (oddBasis_apply hm hm2 hroot hgen 0)
      rw [← hb0]
      exact (b.constr_basis ℤ v 0).trans hv0
    map_mul' := fun x y ↦ by
      have hx : x = ∑ i : Fin 4, b.repr x i • b i := (b.sum_repr x).symm
      have hy : y = ∑ j : Fin 4, b.repr y j • b j := (b.sum_repr y).symm
      have hxy : x * y = ∑ i : Fin 4, ∑ j : Fin 4, (b.repr x i * b.repr y j) • (b i * b j) := by
        conv_lhs => rw [hx, hy]
        simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [hxy]
      dsimp only [fL]
      simp_rw [map_sum, map_zsmul]
      have hmul' : ∀ i j : Fin 4, (b.constr ℤ v) (b i * b j) = v i * v j := hmul
      simp_rw [hmul']
      have hfx : fL x = ∑ i : Fin 4, b.repr x i • v i := by
        conv_lhs => rw [hx]
        simp_rw [map_sum, map_zsmul, fL, b.constr_basis]
      have hfy : fL y = ∑ j : Fin 4, b.repr y j • v j := by
        conv_lhs => rw [hy]
        simp_rw [map_sum, map_zsmul, fL, b.constr_basis]
      rw [hfx, hfy]
      simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    map_zero' := fL.map_zero
    map_add' := fL.map_add }

private lemma mkOddRingHom_basis {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (v : Fin 4 → F4) (hv0 : v 0 = 1)
    (hmul : ∀ i j : Fin 4,
      (oddBasis hm hm2 hroot hgen).constr ℤ v
        (oddBasis hm hm2 hroot hgen i * oddBasis hm hm2 hroot hgen j) = v i * v j)
    (i : Fin 4) :
    mkOddRingHom hm hm2 hroot hgen v hv0 hmul (oddBasis hm hm2 hroot hgen i) = v i :=
  (oddBasis hm hm2 hroot hgen).constr_basis ℤ v i

private lemma odd_f4_mul_check_A {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    let b := oddBasis hm hm2 hroot hgen
    let v : Fin 4 → F4 := ![1, 1, 1, f4Root]
    ∀ i j : Fin 4, b.constr ℤ v (b i * b j) = v i * v j := by
  intro b v i j
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k + 1 := ⟨((m - 1) / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) + 1 := by exact_mod_cast hmk
  have hb0 : (b 0 : K) = 1 := oddBasis_apply hm hm2 hroot hgen 0
  have hb1 : (b 1 : K) = θ := oddBasis_apply hm hm2 hroot hgen 1
  have hb2 : (b 2 : K) = θ ^ 2 := oddBasis_apply hm hm2 hroot hgen 2
  have hb3 : (b 3 : K) = (1 + θ ^ 3) / 2 := oddBasis_apply hm hm2 hroot hgen 3
  have hcomb : ∀ c0 c1 c2 c3 : ℤ,
      b.constr ℤ v (c0 • b 0 + c1 • b 1 + c2 • b 2 + c3 • b 3) =
        (c0 : F4) * v 0 + (c1 : F4) * v 1 + (c2 : F4) * v 2 +
          (c3 : F4) * v 3 := fun c0 c1 c2 c3 ↦ by
    simp only [map_add, map_zsmul, b.constr_basis]
    simp only [zsmul_eq_mul]
  have h0l : ∀ c : Fin 4, b.constr ℤ v (b 0 * b c) = v 0 * v c := fun c ↦ by
    have h1 : b 0 = 1 := _root_.NumberField.RingOfIntegers.ext hb0
    rw [h1, one_mul, b.constr_basis]; simp [v]
  have h0r : ∀ c : Fin 4, b.constr ℤ v (b c * b 0) = v c * v 0 := fun c ↦ by
    rw [mul_comm, h0l c, mul_comm]
  have h11 : b.constr ℤ v (b 1 * b 1) = v 1 * v 1 := by
    have heq : b 1 * b 1 = (0 : ℤ) • b 0 + (0 : ℤ) • b 1 + (1 : ℤ) • b 2 + (0 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb1]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        ring)
    rw [heq, hcomb]; simp [v]
  have h12 : b.constr ℤ v (b 1 * b 2) = v 1 * v 2 := by
    have heq : b 1 * b 2 = (-1 : ℤ) • b 0 + (0 : ℤ) • b 1 + (0 : ℤ) • b 2 + (2 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb1, hb2]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination (-1 + f4Root) * f4_char_two
  have h13 : b.constr ℤ v (b 1 * b 3) = v 1 * v 3 := by
    have heq : b 1 * b 3 = (-1 - k : ℤ) • b 0 + (-k : ℤ) • b 1 + (3 : ℤ) • b 2 +
        (1 + 2 * k : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb1, hb3]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show θ * ((1 + θ ^ 3) / 2) = (θ + θ ^ 4) / 2 by ring, theta_pow_four hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination (1 - (k : F4) + (k : F4) * f4Root) * f4_char_two
  have h22 : b.constr ℤ v (b 2 * b 2) = v 2 * v 2 := by
    have heq : b 2 * b 2 = (-2 - 2 * k : ℤ) • b 0 + (-1 - 2 * k : ℤ) • b 1 + (6 : ℤ) • b 2 +
        (2 + 4 * k : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb2]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show θ ^ 2 * θ ^ 2 = θ ^ 4 by ring, theta_pow_four hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination (1 - 2 * (k : F4) + (1 + 2 * (k : F4)) * f4Root) * f4_char_two
  have h23 : b.constr ℤ v (b 2 * b 3) = v 2 * v 3 := by
    have heq : b 2 * b 3 = (-4 - 3 * k - 2 * k ^ 2 : ℤ) • b 0 +
        (-1 - 2 * k - 2 * k ^ 2 : ℤ) • b 1 + (3 + 5 * k : ℤ) • b 2 +
        (7 + 4 * k + 4 * k ^ 2 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb2, hb3]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show θ ^ 2 * ((1 + θ ^ 3) / 2) = (θ ^ 2 + θ ^ 5) / 2 by ring,
          theta_pow_five hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination (-1 - 2 * (k : F4) ^ 2 +
      (3 + 2 * (k : F4) + 2 * (k : F4) ^ 2) * f4Root) * f4_char_two
  have h33 : b.constr ℤ v (b 3 * b 3) = v 3 * v 3 := by
    have heq : b 3 * b 3 = (-5 - 8 * k - 4 * k ^ 2 - 2 * k ^ 3 : ℤ) • b 0 +
        (-2 - 5 * k - 3 * k ^ 2 - 2 * k ^ 3 : ℤ) • b 1 +
        (10 + 5 * k + 5 * k ^ 2 : ℤ) • b 2 +
        (7 + 14 * k + 6 * k ^ 2 + 4 * k ^ 3 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb3]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show ((1 + θ ^ 3) / 2) * ((1 + θ ^ 3) / 2) = (1 + 2 * θ ^ 3 + θ ^ 6) / 4 by ring,
          theta_pow_six hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination -f4Root_sq + (1 - 4 * (k : F4) - (k : F4) ^ 2 - 2 * (k : F4) ^ 3 +
      (3 + 7 * (k : F4) + 3 * (k : F4) ^ 2 + 2 * (k : F4) ^ 3) * f4Root) * f4_char_two
  fin_cases i <;> fin_cases j
  · exact h0l 0
  · exact h0l 1
  · exact h0l 2
  · exact h0l 3
  · exact h0r 1
  · exact h11
  · exact h12
  · exact h13
  · exact h0r 2
  · change (b.constr ℤ v) (b 2 * b 1) = v 2 * v 1
    rw [mul_comm (b 2) (b 1), mul_comm (v 2) (v 1)]; exact h12
  · exact h22
  · exact h23
  · exact h0r 3
  · change (b.constr ℤ v) (b 3 * b 1) = v 3 * v 1
    rw [mul_comm (b 3) (b 1), mul_comm (v 3) (v 1)]; exact h13
  · change (b.constr ℤ v) (b 3 * b 2) = v 3 * v 2
    rw [mul_comm (b 3) (b 2), mul_comm (v 3) (v 2)]; exact h23
  · exact h33

private lemma odd_f4_mul_check_B {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) (k : ℤ) (hmk : (m : ℤ) = 2 * k + 1) :
    let b := oddBasis hm hm2 hroot hgen
    let v : Fin 4 → F4 := ![1, f4Root, f4Root + 1, f4Root + (k : F4) + 1]
    ∀ i j : Fin 4, b.constr ℤ v (b i * b j) = v i * v j := by
  intro b v i j
  have hmK : (m : K) = 2 * (k : K) + 1 := by exact_mod_cast hmk
  have hb0 : (b 0 : K) = 1 := oddBasis_apply hm hm2 hroot hgen 0
  have hb1 : (b 1 : K) = θ := oddBasis_apply hm hm2 hroot hgen 1
  have hb2 : (b 2 : K) = θ ^ 2 := oddBasis_apply hm hm2 hroot hgen 2
  have hb3 : (b 3 : K) = (1 + θ ^ 3) / 2 := oddBasis_apply hm hm2 hroot hgen 3
  have hcomb : ∀ c0 c1 c2 c3 : ℤ,
      b.constr ℤ v (c0 • b 0 + c1 • b 1 + c2 • b 2 + c3 • b 3) =
        (c0 : F4) * v 0 + (c1 : F4) * v 1 + (c2 : F4) * v 2 +
          (c3 : F4) * v 3 := fun c0 c1 c2 c3 ↦ by
    simp only [map_add, map_zsmul, b.constr_basis]
    simp only [zsmul_eq_mul]
  have h0l : ∀ c : Fin 4, b.constr ℤ v (b 0 * b c) = v 0 * v c := fun c ↦ by
    have h1 : b 0 = 1 := _root_.NumberField.RingOfIntegers.ext hb0
    rw [h1, one_mul, b.constr_basis]; simp [v]
  have h0r : ∀ c : Fin 4, b.constr ℤ v (b c * b 0) = v c * v 0 := fun c ↦ by
    rw [mul_comm, h0l c, mul_comm]
  have h11 : b.constr ℤ v (b 1 * b 1) = v 1 * v 1 := by
    have heq : b 1 * b 1 = (0 : ℤ) • b 0 + (0 : ℤ) • b 1 + (1 : ℤ) • b 2 + (0 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb1]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -f4Root_sq
  have h12 : b.constr ℤ v (b 1 * b 2) = v 1 * v 2 := by
    have heq : b 1 * b 2 = (-1 : ℤ) • b 0 + (0 : ℤ) • b 1 + (0 : ℤ) • b 2 + (2 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb1, hb2]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination -f4Root_sq + (k : F4) * f4_char_two
  have h13 : b.constr ℤ v (b 1 * b 3) = v 1 * v 3 := by
    have heq : b 1 * b 3 = (-1 - k : ℤ) • b 0 + (-k : ℤ) • b 1 + (3 : ℤ) • b 2 +
        (1 + 2 * k : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb1, hb3]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show θ * ((1 + θ ^ 3) / 2) = (θ + θ ^ 4) / 2 by ring, theta_pow_four hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination -f4Root_sq + (1 + (k : F4) + (k : F4) ^ 2 + f4Root) * f4_char_two
  have h22 : b.constr ℤ v (b 2 * b 2) = v 2 * v 2 := by
    have heq : b 2 * b 2 = (-2 - 2 * k : ℤ) • b 0 + (-1 - 2 * k : ℤ) • b 1 + (6 : ℤ) • b 2 +
        (2 + 4 * k : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb2]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show θ ^ 2 * θ ^ 2 = θ ^ 4 by ring, theta_pow_four hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination -f4Root_sq +
      (2 + 2 * (k : F4) + 2 * (k : F4) ^ 2 + (2 + (k : F4)) * f4Root) * f4_char_two
  have h23 : b.constr ℤ v (b 2 * b 3) = v 2 * v 3 := by
    have heq : b 2 * b 3 = (-4 - 3 * k - 2 * k ^ 2 : ℤ) • b 0 +
        (-1 - 2 * k - 2 * k ^ 2 : ℤ) • b 1 + (3 + 5 * k : ℤ) • b 2 +
        (7 + 4 * k + 4 * k ^ 2 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb2, hb3]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show θ ^ 2 * ((1 + θ ^ 3) / 2) = (θ ^ 2 + θ ^ 5) / 2 by ring,
          theta_pow_five hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination -f4Root_sq + (2 + 6 * (k : F4) + 3 * (k : F4) ^ 2 + 2 * (k : F4) ^ 3 +
      (3 + 3 * (k : F4) + (k : F4) ^ 2) * f4Root) * f4_char_two
  have h33 : b.constr ℤ v (b 3 * b 3) = v 3 * v 3 := by
    have heq : b 3 * b 3 = (-5 - 8 * k - 4 * k ^ 2 - 2 * k ^ 3 : ℤ) • b 0 +
        (-2 - 5 * k - 3 * k ^ 2 - 2 * k ^ 3 : ℤ) • b 1 +
        (10 + 5 * k + 5 * k ^ 2 : ℤ) • b 2 +
        (7 + 14 * k + 6 * k ^ 2 + 4 * k ^ 3 : ℤ) • b 3 :=
      odd_basis_comb_eq hm hm2 hroot hgen (by
        rw [hb3]
        simp only [oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two, oddBasisVecs_three]
        push_cast
        rw [show ((1 + θ ^ 3) / 2) * ((1 + θ ^ 3) / 2) = (1 + 2 * θ ^ 3 + θ ^ 6) / 4 by ring,
          theta_pow_six hroot, hmK]
        ring)
    rw [heq, hcomb]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    linear_combination -f4Root_sq +
      (5 + 8 * (k : F4) + 10 * (k : F4) ^ 2 + 4 * (k : F4) ^ 3 + 2 * (k : F4) ^ 4 +
        (6 + 6 * (k : F4) + 4 * (k : F4) ^ 2 + (k : F4) ^ 3) * f4Root) * f4_char_two
  fin_cases i <;> fin_cases j
  · exact h0l 0
  · exact h0l 1
  · exact h0l 2
  · exact h0l 3
  · exact h0r 1
  · exact h11
  · exact h12
  · exact h13
  · exact h0r 2
  · change (b.constr ℤ v) (b 2 * b 1) = v 2 * v 1
    rw [mul_comm (b 2) (b 1), mul_comm (v 2) (v 1)]; exact h12
  · exact h22
  · exact h23
  · exact h0r 3
  · change (b.constr ℤ v) (b 3 * b 1) = v 3 * v 1
    rw [mul_comm (b 3) (b 1), mul_comm (v 3) (v 1)]; exact h13
  · change (b.constr ℤ v) (b 3 * b 2) = v 3 * v 2
    rw [mul_comm (b 3) (b 2), mul_comm (v 3) (v 2)]; exact h23
  · exact h33

private lemma ker_mkOddRingHom_props {K : Type*} [Field K] [NumberField K]
    (φ : 𝓞 K →+* F4) (hsurj : Function.Surjective φ) :
    let P := RingHom.ker φ
    P.IsMaximal ∧ P.IsPrime ∧ P ≠ ⊥ ∧ P.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      Ideal.absNorm P = 4 ∧ P.inertiaDeg ℤ = 2 := by
  intro P
  have hmax : P.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
  have hprime : P.IsPrime := hmax.isPrime
  have htwo_mem : (2 : 𝓞 K) ∈ P := by
    rw [RingHom.mem_ker, map_ofNat]
    exact f4_char_two
  have hne : P ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at htwo_mem
    exact (by norm_num : (2 : 𝓞 K) ≠ 0) htwo_mem
  have hlies : P.LiesOver (Ideal.span {(2 : ℤ)}) := by
    rw [Ideal.liesOver_iff, Ideal.under_def]
    refine (Int.ideal_span_isMaximal_of_prime 2).eq_of_le
      (Ideal.comap_ne_top (algebraMap ℤ (𝓞 K)) hprime.ne_top) ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    simpa only [Nat.cast_ofNat] using htwo_mem
  have heq : 𝓞 K ⧸ P ≃+* F4 := RingHom.quotientKerEquivOfSurjective hsurj
  have hnorm : Ideal.absNorm P = 4 := by
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr heq.toEquiv, f4_card]
  have hf : P.inertiaDeg ℤ = 2 := by
    have hpow := Ideal.pow_inertiaDeg 2 P
    rw [hnorm] at hpow
    have hpow' : 2 ^ P.inertiaDeg ℤ = 2 ^ 2 := by norm_num at hpow ⊢; exact hpow
    exact Nat.pow_right_injective (by norm_num) hpow'
  exact ⟨hmax, hprime, hne, hlies, hnorm, hf⟩

private lemma f4_surj_of_basis {K : Type*} [Field K] (φ : 𝓞 K →+* F4)
    {x : 𝓞 K} (hx : φ x = f4Root) : Function.Surjective φ := by
  intro y
  obtain ⟨a, b, rfl⟩ := f4_span_eq_top y
  have hcast : ∀ z : ZMod 2,
      ∃ c : ℤ, AdjoinRoot.of (X ^ 2 + X + 1 : (ZMod 2)[X]) z = φ (c : 𝓞 K) := by
    intro z
    rcases zmod_two_eq_zero_or_one z with rfl | rfl
    · refine ⟨0, ?_⟩; simp
    · refine ⟨1, ?_⟩; simp
  obtain ⟨ca, hca⟩ := hcast a
  obtain ⟨cb, hcb⟩ := hcast b
  refine ⟨(ca : 𝓞 K) + (cb : 𝓞 K) * x, ?_⟩
  rw [map_add, map_mul, ← hca, ← hcb, hx]

/-- For an odd admissible parameter `m` (`IsParam m`, `m % 2 = 1`), the ideal `2 * 𝓞 K` factors
as a product `P₊ * P₋` of two distinct maximal (prime) ideals
`P₊ = ⟨2, (1 + sqrtDiscElt m θ)/2⟩` and `P₋ = ⟨2, (1 - sqrtDiscElt m θ)/2⟩`, each of absolute
norm `4` and inertia degree `2`. -/
theorem theorem1_part2_odd {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    let Pplus := Ideal.span {(2 : 𝓞 K), halfOneAddSqrtDiscInt hm2 hroot}
    let Pminus := Ideal.span {(2 : 𝓞 K), halfOneSubSqrtDiscInt hm2 hroot}
    Ideal.span {(2 : 𝓞 K)} = Pplus * Pminus ∧ Pplus ≠ Pminus ∧
      Pplus.IsMaximal ∧ Pminus.IsMaximal ∧
      Pplus.IsPrime ∧ Pminus.IsPrime ∧ Pplus ≠ ⊥ ∧ Pminus ≠ ⊥ ∧
      Pplus.LiesOver (Ideal.span {(2 : ℤ)}) ∧ Pminus.LiesOver (Ideal.span {(2 : ℤ)}) ∧
      Ideal.absNorm Pplus = 4 ∧ Ideal.absNorm Pminus = 4 ∧
      Pplus.inertiaDeg ℤ = 2 ∧ Pminus.inertiaDeg ℤ = 2 := by
  intro Pplus Pminus
  let αplus := halfOneAddSqrtDiscInt hm2 hroot
  let αminus := halfOneSubSqrtDiscInt hm2 hroot
  obtain ⟨k, hmk⟩ : ∃ k : ℤ, (m : ℤ) = 2 * k + 1 := ⟨((m - 1) / 2 : ℕ), by omega⟩
  have hmK : (m : K) = 2 * (k : K) + 1 := by exact_mod_cast hmk
  obtain ⟨r, hr⟩ : ∃ r : ℤ, k * (k + 1) = 2 * r :=
    even_iff_two_dvd.mp (Int.even_mul_succ_self k)
  have hsum : αplus + αminus = 1 := by
    apply _root_.NumberField.RingOfIntegers.coe_injective
    rw [map_add, map_one]
    change (αplus : K) + (αminus : K) = 1
    simp only [αplus, αminus, coe_halfOneAddSqrtDiscInt, coe_halfOneSubSqrtDiscInt,
      halfOneAddSqrtDisc_def, halfOneSubSqrtDisc_def]
    ring
  have hprod : αplus * αminus = (2 : 𝓞 K) * ((-r - 2 : ℤ) : 𝓞 K) := by
    apply _root_.NumberField.RingOfIntegers.coe_injective
    rw [map_mul, map_mul, map_ofNat, map_intCast]
    change (αplus : K) * (αminus : K) = 2 * ((-r - 2 : ℤ) : K)
    simp only [αplus, αminus, coe_halfOneAddSqrtDiscInt, coe_halfOneSubSqrtDiscInt,
      halfOneAddSqrtDisc_def, halfOneSubSqrtDisc_def]
    push_cast
    have hsq := sqrtDiscElt_sq hroot
    have h15 : ((m : K) ^ 2 + 15) = 8 * ((r : K) + 2) := by
      have hrK : (k : K) * ((k : K) + 1) = 2 * (r : K) := by exact_mod_cast hr
      rw [hmK]
      linear_combination 4 * hrK
    calc ((1 + sqrtDiscElt m θ) / 2) * ((1 - sqrtDiscElt m θ) / 2)
        = (1 - (sqrtDiscElt m θ) ^ 2) / 4 := by ring
      _ = (1 - ((m : K) ^ 2 + 16)) / 4 := by rw [hsq]
      _ = -((m : K) ^ 2 + 15) / 4 := by ring
      _ = -(8 * ((r : K) + 2)) / 4 := by rw [h15]
      _ = 2 * (-(r : K) - 2) := by ring
  have hfac : Ideal.span {(2 : 𝓞 K)} = Pplus * Pminus := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]
      have h2 : (2 : 𝓞 K) = αplus * 2 + 2 * αminus := by linear_combination 2 * hsum.symm
      rw [h2]
      exact Ideal.add_mem _
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
          (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_insert _ _))
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    · rw [Ideal.mul_le]
      intro x hx y hy
      have hx' : x ∈ Ideal.span {(2 : 𝓞 K), αplus} := hx
      have hy' : y ∈ Ideal.span {(2 : 𝓞 K), αminus} := hy
      rw [Ideal.mem_span_pair] at hx' hy'
      obtain ⟨a₁, b₁, rfl⟩ := hx'
      obtain ⟨a₂, b₂, rfl⟩ := hy'
      rw [Ideal.mem_span_singleton]
      refine ⟨a₁ * a₂ * 2 + a₁ * b₂ * αminus + b₁ * a₂ * αplus + b₁ * b₂ * ((-r - 2 : ℤ) : 𝓞 K), ?_⟩
      linear_combination b₁ * b₂ * hprod
  let b := oddBasis hm hm2 hroot hgen
  let vA : Fin 4 → F4 := ![1, 1, 1, f4Root]
  let vB : Fin 4 → F4 := ![1, f4Root, f4Root + 1, f4Root + (k : F4) + 1]
  let φA : 𝓞 K →+* F4 :=
    mkOddRingHom hm hm2 hroot hgen vA rfl (odd_f4_mul_check_A hm hm2 hroot hgen)
  let φB : 𝓞 K →+* F4 :=
    mkOddRingHom hm hm2 hroot hgen vB rfl (odd_f4_mul_check_B hm hm2 hroot hgen k hmk)
  have hsurjA : Function.Surjective φA := by
    refine f4_surj_of_basis φA (x := b 3) ?_
    exact mkOddRingHom_basis hm hm2 hroot hgen vA rfl _ 3
  have hsurjB : Function.Surjective φB := by
    refine f4_surj_of_basis φB (x := b 1) ?_
    exact mkOddRingHom_basis hm hm2 hroot hgen vB rfl _ 1
  obtain ⟨hmaxA, hprA, hneA, hlieA, hnormA, hfA⟩ := ker_mkOddRingHom_props φA hsurjA
  obtain ⟨hmaxB, hprB, hneB, hlieB, hnormB, hfB⟩ := ker_mkOddRingHom_props φB hsurjB
  have hα_expr : αplus = k • b 0 + (-5 : ℤ) • b 1 + (-m : ℤ) • b 2 + (2 : ℤ) • b 3 := by
    apply _root_.NumberField.RingOfIntegers.coe_injective
    simp only [map_add, map_zsmul]
    change (αplus : K) =
      k • (b 0 : K) + (-5 : ℤ) • (b 1 : K) + (-m : ℤ) • (b 2 : K) + (2 : ℤ) • (b 3 : K)
    simp only [αplus, coe_halfOneAddSqrtDiscInt, halfOneAddSqrtDisc_def, sqrtDiscElt_def,
      zsmul_eq_mul, b, oddBasis_apply, oddBasisVecs_zero, oddBasisVecs_one, oddBasisVecs_two,
      oddBasisVecs_three]
    push_cast
    rw [hmK]
    ring
  have hmF : (m : F4) = 2 * (k : F4) + 1 := by
    have h := congrArg (Int.cast : ℤ → F4) hmk
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] using h
  have hφA_α : φA αplus = (k : F4) := by
    rw [hα_expr, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    have hA0 : φA (b 0) = vA 0 := mkOddRingHom_basis hm hm2 hroot hgen vA rfl _ 0
    have hA1 : φA (b 1) = vA 1 := mkOddRingHom_basis hm hm2 hroot hgen vA rfl _ 1
    have hA2 : φA (b 2) = vA 2 := mkOddRingHom_basis hm hm2 hroot hgen vA rfl _ 2
    have hA3 : φA (b 3) = vA 3 := mkOddRingHom_basis hm hm2 hroot hgen vA rfl _ 3
    rw [hA0, hA1, hA2, hA3]
    simp only [vA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zsmul_eq_mul,
      Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, hmF]
    linear_combination (-(k : F4) - 3 + f4Root) * f4_char_two
  have hφB_α : φB αplus = (k : F4) + 1 := by
    rw [hα_expr, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    have hB0 : φB (b 0) = vB 0 := mkOddRingHom_basis hm hm2 hroot hgen vB rfl _ 0
    have hB1 : φB (b 1) = vB 1 := mkOddRingHom_basis hm hm2 hroot hgen vB rfl _ 1
    have hB2 : φB (b 2) = vB 2 := mkOddRingHom_basis hm hm2 hroot hgen vB rfl _ 2
    have hB3 : φB (b 3) = vB 3 := mkOddRingHom_basis hm hm2 hroot hgen vB rfl _ 3
    rw [hB0, hB1, hB2, hB3]
    simp only [vB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zsmul_eq_mul,
      Int.cast_neg, Int.cast_ofNat, Int.cast_natCast, hmF]
    linear_combination (-2 - (k : F4)) * f4Root * f4_char_two
  have match_ker : ∀ (φp φm : 𝓞 K →+* F4),
      Function.Surjective φp → Function.Surjective φm →
      φp αplus = 0 → φm αplus = 1 →
      (Pplus = RingHom.ker φp ∧ Pminus = RingHom.ker φm) := by
    intro φp φm hsp hsm hp0 hm1
    have hP_le : Pplus ≤ RingHom.ker φp := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨by simp [RingHom.mem_ker, map_ofNat, f4_char_two], hp0⟩
    have hM_le : Pminus ≤ RingHom.ker φm := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨by simp [RingHom.mem_ker, map_ofNat, f4_char_two], ?_⟩
      change φm αminus = 0
      have h1 : φm αplus + φm αminus = 1 := by rw [← map_add, hsum, map_one]
      rw [hm1] at h1
      linear_combination h1
    have hnorm_prod : Ideal.absNorm Pplus * Ideal.absNorm Pminus = 16 := by
      rw [← map_mul, ← hfac, show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) from rfl,
        Ideal.absNorm_span_natCast, _root_.NumberField.RingOfIntegers.rank K,
        finrank_eq_four hm.pos hm.ne_three hroot hgen]
      norm_num
    obtain ⟨_, _, _, _, hnp, _⟩ := ker_mkOddRingHom_props φp hsp
    obtain ⟨_, _, _, _, hnm, _⟩ := ker_mkOddRingHom_props φm hsm
    have hdvd_p : 4 ∣ Ideal.absNorm Pplus := hnp ▸ Ideal.absNorm_dvd_absNorm_of_le hP_le
    have hdvd_m : 4 ∣ Ideal.absNorm Pminus := hnm ▸ Ideal.absNorm_dvd_absNorm_of_le hM_le
    obtain ⟨ap, hap⟩ := hdvd_p
    obtain ⟨am, ham⟩ := hdvd_m
    rw [hap, ham] at hnorm_prod
    have hapm : ap * am = 1 := by nlinarith
    have hap1 : ap = 1 := Nat.eq_one_of_mul_eq_one_right hapm
    have ham1 : am = 1 := Nat.eq_one_of_mul_eq_one_left hapm
    have hnp_eq : Ideal.absNorm Pplus = Ideal.absNorm (RingHom.ker φp) := by omega
    have hnm_eq : Ideal.absNorm Pminus = Ideal.absNorm (RingHom.ker φm) := by omega
    have hP_eq : Pplus = RingHom.ker φp := by
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hP_le
      have hJnorm := congrArg Ideal.absNorm hJ
      rw [map_mul, hnp_eq, hnp] at hJnorm
      have hJone : Ideal.absNorm J = 1 := by omega
      rw [hJ, Ideal.absNorm_eq_one_iff.mp hJone, Ideal.mul_top]
    have hM_eq : Pminus = RingHom.ker φm := by
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hM_le
      have hJnorm := congrArg Ideal.absNorm hJ
      rw [map_mul, hnm_eq, hnm] at hJnorm
      have hJone : Ideal.absNorm J = 1 := by omega
      rw [hJ, Ideal.absNorm_eq_one_iff.mp hJone, Ideal.mul_top]
    exact ⟨hP_eq, hM_eq⟩
  have hne_pm : Pplus ≠ Pminus := by
    intro heq
    have h1 : (1 : 𝓞 K) ∈ Pplus := by
      rw [← hsum]
      exact Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        (heq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rcases f4_intCast_eq_zero_or_one k with hk0 | hk1
    · obtain ⟨hP_eq, _⟩ := match_ker φA φB hsurjA hsurjB (by rw [hφA_α, hk0])
        (by rw [hφB_α, hk0, zero_add])
      exact hmaxA.ne_top (Ideal.eq_top_of_isUnit_mem _ (hP_eq ▸ h1) isUnit_one)
    · obtain ⟨hP_eq, _⟩ := match_ker φB φA hsurjB hsurjA
        (by rw [hφB_α, hk1]; linear_combination f4_char_two) (by rw [hφA_α, hk1])
      exact hmaxB.ne_top (Ideal.eq_top_of_isUnit_mem _ (hP_eq ▸ h1) isUnit_one)
  rcases f4_intCast_eq_zero_or_one k with hk0 | hk1
  · obtain ⟨hP_eq, hM_eq⟩ := match_ker φA φB hsurjA hsurjB (by rw [hφA_α, hk0])
      (by rw [hφB_α, hk0, zero_add])
    rw [hP_eq, hM_eq]
    exact ⟨hP_eq ▸ hM_eq ▸ hfac, fun h ↦ hne_pm (hP_eq.trans (h.trans hM_eq.symm)), hmaxA, hmaxB,
      hprA, hprB, hneA, hneB, hlieA, hlieB, hnormA, hnormB, hfA, hfB⟩
  · obtain ⟨hP_eq, hM_eq⟩ := match_ker φB φA hsurjB hsurjA
      (by rw [hφB_α, hk1]; linear_combination f4_char_two) (by rw [hφA_α, hk1])
    rw [hP_eq, hM_eq]
    exact ⟨hP_eq ▸ hM_eq ▸ hfac, fun h ↦ hne_pm (hP_eq.trans (h.trans hM_eq.symm)), hmaxB, hmaxA,
      hprB, hprA, hneB, hneA, hlieB, hlieA, hnormB, hnormA, hfB, hfA⟩

/-- Variant of `theorem1_part2_odd` stated for an arbitrary square root `s : K` of `m^2 + 16`. -/
theorem theorem1_part2_odd_of_sq {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) {s : K} (hs : s ^ 2 = (m : K) ^ 2 + 16) :
    ∃ (hs1 : IsIntegral ℤ ((1 + s) / 2)) (hs2 : IsIntegral ℤ ((1 - s) / 2)),
      let P1 := Ideal.span {(2 : 𝓞 K), ⟨(1 + s) / 2, hs1⟩}
      let P2 := Ideal.span {(2 : 𝓞 K), ⟨(1 - s) / 2, hs2⟩}
      Ideal.span {(2 : 𝓞 K)} = P1 * P2 ∧ P1 ≠ P2 ∧
        P1.IsMaximal ∧ P2.IsMaximal ∧ P1.IsPrime ∧ P2.IsPrime ∧
        P1.inertiaDeg ℤ = 2 ∧ P2.inertiaDeg ℤ = 2 := by
  have hdiff : (s - sqrtDiscElt m θ) * (s + sqrtDiscElt m θ) = 0 := by
    rw [show (s - sqrtDiscElt m θ) * (s + sqrtDiscElt m θ) =
      s ^ 2 - (sqrtDiscElt m θ) ^ 2 by ring, hs, sqrtDiscElt_sq hroot, sub_self]
  rcases mul_eq_zero.mp hdiff with hsub | hadd
  · have hseq : s = sqrtDiscElt m θ := sub_eq_zero.mp hsub
    subst hseq
    obtain ⟨hfac, hne, hmax1, hmax2, hpr1, hpr2, _, _, _, _, _, _, hf1, hf2⟩ :=
      theorem1_part2_odd hm hm2 hroot hgen
    exact ⟨isIntegral_halfOneAddSqrtDisc hm2 hroot, isIntegral_halfOneSubSqrtDisc hm2 hroot,
      hfac, hne, hmax1, hmax2, hpr1, hpr2, hf1, hf2⟩
  · have hseq : s = -sqrtDiscElt m θ := eq_neg_of_add_eq_zero_left hadd
    subst hseq
    have h1 : (1 + -sqrtDiscElt m θ) / 2 = halfOneSubSqrtDisc m θ := by
      rw [halfOneSubSqrtDisc_def]; ring
    have h2 : (1 - -sqrtDiscElt m θ) / 2 = halfOneAddSqrtDisc m θ := by
      rw [halfOneAddSqrtDisc_def]; ring
    have hs1 : IsIntegral ℤ ((1 + -sqrtDiscElt m θ) / 2) :=
      h1 ▸ isIntegral_halfOneSubSqrtDisc hm2 hroot
    have hs2 : IsIntegral ℤ ((1 - -sqrtDiscElt m θ) / 2) :=
      h2 ▸ isIntegral_halfOneAddSqrtDisc hm2 hroot
    obtain ⟨hfac, hne, hmax1, hmax2, hpr1, hpr2, _, _, _, _, _, _, hf1, hf2⟩ :=
      theorem1_part2_odd hm hm2 hroot hgen
    refine ⟨hs1, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hp1 : (⟨(1 + -sqrtDiscElt m θ) / 2, hs1⟩ : 𝓞 K) = halfOneSubSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h1
      have hp2 : (⟨(1 - -sqrtDiscElt m θ) / 2, hs2⟩ : 𝓞 K) = halfOneAddSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h2
      rw [hp1, hp2, mul_comm]
      exact hfac
    · have hp1 : (⟨(1 + -sqrtDiscElt m θ) / 2, hs1⟩ : 𝓞 K) = halfOneSubSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h1
      have hp2 : (⟨(1 - -sqrtDiscElt m θ) / 2, hs2⟩ : 𝓞 K) = halfOneAddSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h2
      rw [hp1, hp2]; exact hne.symm
    · have hp1 : (⟨(1 + -sqrtDiscElt m θ) / 2, hs1⟩ : 𝓞 K) = halfOneSubSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h1
      rwa [hp1]
    · have hp2 : (⟨(1 - -sqrtDiscElt m θ) / 2, hs2⟩ : 𝓞 K) = halfOneAddSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h2
      rwa [hp2]
    · have hp1 : (⟨(1 + -sqrtDiscElt m θ) / 2, hs1⟩ : 𝓞 K) = halfOneSubSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h1
      rwa [hp1]
    · have hp2 : (⟨(1 - -sqrtDiscElt m θ) / 2, hs2⟩ : 𝓞 K) = halfOneAddSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h2
      rwa [hp2]
    · have hp1 : (⟨(1 + -sqrtDiscElt m θ) / 2, hs1⟩ : 𝓞 K) = halfOneSubSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h1
      rwa [hp1]
    · have hp2 : (⟨(1 - -sqrtDiscElt m θ) / 2, hs2⟩ : 𝓞 K) = halfOneAddSqrtDiscInt hm2 hroot :=
        _root_.NumberField.RingOfIntegers.ext h2
      rwa [hp2]

/-- For an odd admissible parameter `m` (`IsParam m`, `m % 2 = 1`), `2` is a common index divisor
and `fieldIndex K = 2`. -/
theorem fieldIndex_eq_two_of_isParam_odd {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (hm : IsParam m) (hm2 : m % 2 = 1) {θ : K} (hroot : aeval θ (ratPoly m) = 0)
    (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    fieldIndex K = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, hne, _, _, hpr1, hpr2, _, _, hlie1, hlie2, _, _, hf1, hf2⟩ :=
    theorem1_part2_odd hm hm2 hroot hgen
  let P1 : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), halfOneAddSqrtDiscInt hm2 hroot}
  let P2 : Ideal (𝓞 K) := Ideal.span {(2 : 𝓞 K), halfOneSubSqrtDiscInt hm2 hroot}
  let q1 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) := ⟨P1, hpr1, hlie1⟩
  let q2 : (Ideal.span {(2 : ℤ)}).primesOver (𝓞 K) := ⟨P2, hpr2, hlie2⟩
  have hq1_mem : q1 ∈ TauCeti.NumberField.primesOverOfInertiaDeg K 2 2 := by
    rw [TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff]
    exact hf1
  have hq2_mem : q2 ∈ TauCeti.NumberField.primesOverOfInertiaDeg K 2 2 := by
    rw [TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff]
    exact hf2
  have hq_ne : q1 ≠ q2 := fun h ↦ hne (congrArg Subtype.val h)
  have htwo_le : 2 ≤ (TauCeti.NumberField.primesOverOfInertiaDeg K 2 2).ncard := by
    have hsub : ({q1, q2} : Set ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K))) ⊆
        TauCeti.NumberField.primesOverOfInertiaDeg K 2 2 := by
      intro q hq
      rcases hq with rfl | rfl <;> assumption
    have hfin : (TauCeti.NumberField.primesOverOfInertiaDeg K 2 2).Finite :=
      Set.toFinite _
    calc 2 = ({q1, q2} : Set _).ncard := (Set.ncard_pair hq_ne).symm
      _ ≤ (TauCeti.NumberField.primesOverOfInertiaDeg K 2 2).ncard :=
          Set.ncard_le_ncard hsub hfin
  have hlt : (monicIrreduciblesOfDegree (ZMod 2) 2).ncard <
      (TauCeti.NumberField.primesOverOfInertiaDeg K 2 2).ncard := by
    rw [ncard_monicIrreduciblesOfDegree_zmod_two_two]
    omega
  have hcomm : TauCeti.NumberField.IsCommonIndexDivisor 2 K :=
    TauCeti.NumberField.isCommonIndexDivisor_of_ncard_lt_ncard 2 hlt
  have h2dvd : 2 ∣ fieldIndex K :=
    prime_dvd_fieldIndex_iff_isCommonIndexDivisor.mpr hcomm
  have hdvd2 : fieldIndex K ∣ 2 := by
    rw [← theta_index_of_mod_two_eq_one hm hm2 hroot hgen]
    exact fieldIndex_dvd (thetaIntPrim hroot hgen)
  exact Nat.dvd_antisymm hdvd2 h2dvd

/-- For any admissible parameter `m` (`IsParam m`), the field index `fieldIndex K` equals `2` if
`m` is odd and `1` if `m` is even. -/
theorem theorem1_part1 {K : Type*} [Field K] [NumberField K] {m : ℕ} (hm : IsParam m)
    {θ : K} (hroot : aeval θ (ratPoly m) = 0) (hgen : Algebra.adjoin ℚ {θ} = ⊤) :
    fieldIndex K = if m % 2 = 1 then 2 else 1 := by
  by_cases hm2 : m % 2 = 1
  · simp [hm2, fieldIndex_eq_two_of_isParam_odd hm hm2 hroot hgen]
  · have hme : m % 2 = 0 := by omega
    simp [hm2, fieldIndex_eq_one_of_isParam_even hm hme hroot hgen]

end OddCase

end Papers.arxiv_1801_02232
