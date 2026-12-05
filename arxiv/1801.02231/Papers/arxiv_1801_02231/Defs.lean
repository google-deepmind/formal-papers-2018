module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Common Divisors of Values
   Polynomials and common factors of indices in a Number Field", arXiv:1801.02231v1,
   https://arxiv.org/abs/1801.02231. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# Core Definitions: Field Index and Common Divisors of Polynomial Values

This module defines the fundamental arithmetic invariants of a number field `K` studied in
`arXiv:1801.02231v1`, directly on canonical `Mathlib` and `TauCeti` carriers (`NumberField`,
`𝓞 K`, `TauCeti.NumberField.IntegralPrimitiveElement K`, and `IntegralPrimitiveElement.index`):

- `charpolyInt θ`: the characteristic polynomial $F_\theta(X) \in \mathbb{Z}[X]$ of an algebraic
  integer $\theta \in \mathcal{O}_K$ over $\mathbb{Z}$, agreeing with the characteristic polynomial
  of $\theta \in K$ over $\mathbb{Q}$ and with `minpoly ℤ θ` when $\theta$ is primitive.
- `fieldIndex K`: the field index $I(K) = \gcd_{\theta \in \widehat{\mathcal{O}_K}} I(\theta)$.
- `elemPolyValGcd θ`: the common divisor $i(\theta) = \gcd_{x \in \mathbb{Z}} F_\theta(x)$ of the
  integer values of $F_\theta$.
- `fieldPolyValGcd K`: the Gunji–McQuillan invariant
  $i(K) = \mathrm{lcm}_{\theta \in \widehat{\mathcal{O}_K}} i(\theta)$.

We also establish basic properties: the finite-difference bound $i(\theta) \mid [K : \mathbb{Q}]!$,
universal divisibility characterizations of `fieldIndex`, `elemPolyValGcd`, and `fieldPolyValGcd`,
invariance under field ring isomorphisms `K ≃+* L`, and a primitive congruence perturbation lemma.

## Main declarations

- `Papers.arxiv_1801_02231.charpolyInt`
- `Papers.arxiv_1801_02231.fieldIndex`
- `Papers.arxiv_1801_02231.elemPolyValGcd`
- `Papers.arxiv_1801_02231.fieldPolyValGcd`
- `Papers.arxiv_1801_02231.exists_primitive_congruent`

## Source correspondence

- `main.tex` (`arXiv:1801.02231v1`, Section 1):
  - Eq. (1.1): `discr_charpolyInt_eq_index_sq_mul_discr`
  - Eq. (1.2): `fieldIndex`, `dvd_fieldIndex_iff`, `dvd_fieldIndex_iff_isCommonIndexDivisor`
  - Eq. (1.3): `elemPolyValGcd`, `fieldPolyValGcd`, `fieldPolyValGcd_dvd_iff`

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial Module NumberField TauCeti.NumberField
open scoped NumberField

namespace Papers.arxiv_1801_02231

section BasicSetup

variable {K : Type*} [Field K] [NumberField K]

/-- Every element of a number field has a nonzero natural-number multiple in `𝓞 K`. -/
theorem exists_nat_mul_mem_ringOfIntegers (α : K) :
    ∃ d : ℕ, 0 < d ∧ ∃ θ : 𝓞 K, (θ : K) = (d : K) * α := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) α
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hnorm0 : Algebra.norm ℤ b ≠ 0 := Algebra.norm_ne_zero_iff.mpr hb0
  let d : ℕ := (Algebra.norm ℤ b).natAbs
  have hdpos : 0 < d := Int.natAbs_pos.mpr hnorm0
  obtain ⟨c, hc⟩ := NumberField.RingOfIntegers.dvd_natAbs_norm b
  refine ⟨d, hdpos, c * a, ?_⟩
  have hca : ((c * a : 𝓞 K) : K) = (c : K) * (a : K) := map_mul (algebraMap (𝓞 K) K) c a
  have hbc : (d : K) = (b : K) * (c : K) := by
    have := congrArg (algebraMap (𝓞 K) K) hc
    simpa [d, map_mul, map_natCast] using this
  have hab' : α * (b : K) = (a : K) := by simpa using hab
  rw [hca, hbc]
  calc (c : K) * (a : K) = (c : K) * (α * (b : K)) := by rw [hab']
    _ = (b : K) * (c : K) * α := by ring

variable (K) in
/-- Every number field admits an integral primitive element. -/
theorem nonempty_integralPrimitiveElement :
    Nonempty (IntegralPrimitiveElement K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, hdpos, θ, hθeq⟩ := exists_nat_mul_mem_ringOfIntegers α
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  refine ⟨⟨θ, ?_⟩⟩
  rw [eq_top_iff]
  intro y _
  have hα_mem : α ∈ Algebra.adjoin ℚ {(θ : K)} := by
    have hθ : (θ : K) = (d : ℚ) • α := by
      rw [hθeq, Algebra.smul_def, map_natCast]
    have h1 : (θ : K) ∈ Algebra.adjoin ℚ {(θ : K)} := Algebra.subset_adjoin rfl
    have h2 : (d : ℚ)⁻¹ • (θ : K) ∈ Algebra.adjoin ℚ {(θ : K)} := Subalgebra.smul_mem _ h1 _
    have h3 : (d : ℚ)⁻¹ • (θ : K) = α := by
      rw [hθ, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    exact h3 ▸ h2
  have hsub : Algebra.adjoin ℚ {α} ≤ Algebra.adjoin ℚ {(θ : K)} :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hα_mem)
  have htop : Algebra.adjoin ℚ {α} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ α), hα]
    rfl
  exact hsub (htop ▸ Algebra.mem_top)

/-- The characteristic polynomial $F_\theta(X) \in \mathbb{Z}[X]$ of an algebraic integer
$\theta \in \mathcal{O}_K$, defined as the characteristic polynomial of left multiplication by
$\theta$ on the free finite-rank $\mathbb{Z}$-module $\mathcal{O}_K$. -/
def charpolyInt (θ : 𝓞 K) : ℤ[X] :=
  (Algebra.lmul ℤ (𝓞 K) θ).charpoly

/-- Definitional unfolding of `charpolyInt`. -/
theorem charpolyInt_def (θ : 𝓞 K) :
    charpolyInt θ = (Algebra.lmul ℤ (𝓞 K) θ).charpoly :=
  (rfl)

/-- `charpolyInt θ` is monic. -/
theorem charpolyInt_monic (θ : 𝓞 K) : (charpolyInt θ).Monic :=
  LinearMap.charpoly_monic _

/-- The degree of `charpolyInt θ` equals `[K : ℚ]`. -/
theorem charpolyInt_natDegree (θ : 𝓞 K) :
    (charpolyInt θ).natDegree = Module.finrank ℚ K := by
  rw [charpolyInt_def, LinearMap.charpoly_natDegree, NumberField.RingOfIntegers.rank]

/-- Evaluating `charpolyInt θ` at an integer `x` yields the integer norm `N_{K/ℚ}(x - θ)`. -/
@[simp]
theorem charpolyInt_eval (θ : 𝓞 K) (x : ℤ) :
    (charpolyInt θ).eval x = Algebra.norm ℤ ((x : 𝓞 K) - θ) := by
  rw [charpolyInt_def, LinearMap.eval_charpoly, Algebra.norm_apply]
  congr 1
  ext1 y
  change (x : ℤ) • y - θ * y = ((x : 𝓞 K) - θ) * y
  rw [zsmul_eq_mul, sub_mul]

/-- The image of `charpolyInt θ` in `ℚ[X]` is the characteristic polynomial of `(θ : K)` over
`ℚ`. -/
theorem charpolyInt_map_rat (θ : 𝓞 K) :
    (charpolyInt θ).map (algebraMap ℤ ℚ) = (Algebra.lmul ℚ K (θ : K)).charpoly := by
  classical
  let b := NumberField.RingOfIntegers.basis K
  let bK := NumberField.integralBasis K
  rw [charpolyInt_def, ← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ (𝓞 K) θ) b,
    ← LinearMap.charpoly_toMatrix (Algebra.lmul ℚ K (θ : K)) bK, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hbasis : ∀ x : 𝓞 K, algebraMap ℤ ℚ (b.repr x i) = bK.repr (x : K) i := by
    intro x
    have hx := (b.sum_repr x).symm
    have hcoe : (x : K) = ∑ k, algebraMap ℤ ℚ (b.repr x k) • bK k := by
      calc (x : K) = algebraMap (𝓞 K) K (∑ k, b.repr x k • b k) := by rw [← hx]
        _ = ∑ k, algebraMap (𝓞 K) K (b.repr x k • b k) := map_sum _ _ _
        _ = ∑ k, algebraMap ℤ ℚ (b.repr x k) • bK k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def, eq_intCast, map_intCast,
              NumberField.integralBasis_apply]
    have hrepr := congrArg (fun v ↦ bK.repr v i) hcoe
    simpa [map_sum, map_smul, Basis.repr_self, Finsupp.single_apply] using hrepr.symm
  have hmul : Algebra.lmul ℚ K (θ : K) (bK j) =
      ((Algebra.lmul ℤ (𝓞 K) θ (b j) : 𝓞 K) : K) := by
    change (θ : K) * bK j = ((θ * b j : 𝓞 K) : K)
    rw [NumberField.integralBasis_apply]
    rfl
  rw [hmul, ← hbasis]

/-- `charpolyInt θ` annihilates `θ` in `𝓞 K`. -/
theorem aeval_charpolyInt (θ : 𝓞 K) : aeval θ (charpolyInt θ) = 0 := by
  have hch := LinearMap.aeval_self_charpoly (Algebra.lmul ℤ (𝓞 K) θ)
  have hev := LinearMap.congr_fun hch (1 : 𝓞 K)
  have hlmul : ∀ p : ℤ[X], (aeval (Algebra.lmul ℤ (𝓞 K) θ) p) (1 : 𝓞 K) = aeval θ p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        rw [map_add, LinearMap.add_apply, hp, hq, map_add]
    | monomial n a =>
        have hpow : ∀ k : ℕ, ((Algebra.lmul ℤ (𝓞 K) θ) ^ k) (1 : 𝓞 K) = θ ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k hk =>
              rw [pow_succ', mul_apply_eq_comp, hk, pow_succ']
              rfl
        rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp]
        change (a • (1 : Module.End ℤ (𝓞 K))) (((Algebra.lmul ℤ (𝓞 K) θ) ^ n) 1) =
          (a : 𝓞 K) * θ ^ n
        rw [hpow n, LinearMap.smul_apply, one_apply_eq_self, zsmul_eq_mul]
  rw [hlmul] at hev
  simpa [charpolyInt_def] using hev

/-- For a primitive algebraic integer `θ`, `charpolyInt θ` equals `minpoly ℤ θ`. -/
theorem charpolyInt_eq_minpoly (θ : IntegralPrimitiveElement K) :
    charpolyInt θ.1 = minpoly ℤ θ.1 := by
  have hdvd : minpoly ℤ θ.1 ∣ charpolyInt θ.1 :=
    minpoly.isIntegrallyClosed_dvd θ.1.isIntegral (aeval_charpolyInt θ.1)
  have hdeg : (minpoly ℤ θ.1).natDegree = (charpolyInt θ.1).natDegree := by
    have hθ : IntermediateField.adjoin ℚ {(θ.1 : K)} = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr θ.2
    rw [charpolyInt_natDegree,
      ← (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ.1 : K)).mp hθ,
      NumberField.RingOfIntegers.minpoly_rat_coe, (minpoly.monic θ.1.isIntegral).natDegree_map]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic θ.1.isIntegral)
    (charpolyInt_monic θ.1) hdvd hdeg.ge

/-- For every integral primitive element `θ` of `K`, the discriminant of `F_θ = charpolyInt θ`
equals `I(θ)^2 * D_K`. -/
theorem discr_charpolyInt_eq_index_sq_mul_discr (θ : IntegralPrimitiveElement K) :
    (charpolyInt θ.1).discr = (θ.index : ℤ) ^ 2 * NumberField.discr K := by
  rw [charpolyInt_eq_minpoly θ]
  exact θ.discr_minpoly_eq_index_sq_mul_discr

/-- The characteristic polynomial of an algebraic integer is preserved by field ring
isomorphisms. -/
theorem charpolyInt_mapRingEquiv {L : Type*} [Field L] [NumberField L] (e : K ≃+* L) (θ : 𝓞 K) :
    charpolyInt (NumberField.RingOfIntegers.mapRingEquiv e θ) = charpolyInt θ := by
  classical
  let ψ := (NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv
  let b := NumberField.RingOfIntegers.basis K
  rw [charpolyInt_def, charpolyInt_def,
    ← LinearMap.charpoly_toMatrix _ (b.map ψ.toLinearEquiv),
    ← LinearMap.charpoly_toMatrix _ b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have h1 : Algebra.lmul ℤ (𝓞 L) (NumberField.RingOfIntegers.mapRingEquiv e θ)
      ((b.map ψ.toLinearEquiv) j) = ψ (Algebra.lmul ℤ (𝓞 K) θ (b j)) := by
    change NumberField.RingOfIntegers.mapRingEquiv e θ *
        NumberField.RingOfIntegers.mapRingEquiv e (b j) =
      NumberField.RingOfIntegers.mapRingEquiv e (θ * b j)
    exact (map_mul _ _ _).symm
  rw [h1]
  simp [Basis.map_repr]

end BasicSetup

/-! ### Finite-difference bound for monic integer polynomials -/

section FiniteDifference

/-- Forward difference operator `(Δ f)(X) = f(X + 1) - f(X)` on integer polynomials. -/
private def fwdDiff (f : ℤ[X]) : ℤ[X] :=
  f.comp (X + 1) - f

private lemma eval_fwdDiff (f : ℤ[X]) (x : ℤ) :
    (fwdDiff f).eval x = f.eval (x + 1) - f.eval x := by
  simp [fwdDiff, Polynomial.eval_comp]

private lemma fwdDiff_add (f g : ℤ[X]) : fwdDiff (f + g) = fwdDiff f + fwdDiff g := by
  simp only [fwdDiff, add_comp]
  ring

private lemma fwdDiff_C_mul (a : ℤ) (f : ℤ[X]) : fwdDiff (C a * f) = C a * fwdDiff f := by
  simp only [fwdDiff, mul_comp, C_comp]
  ring

private lemma fwdDiff_C (a : ℤ) : fwdDiff (C a) = 0 := by
  simp [fwdDiff]

private lemma natDegree_fwdDiff_lt {f : ℤ[X]} (hf : 0 < f.natDegree) :
    (fwdDiff f).natDegree < f.natDegree := by
  set n := f.natDegree
  have hdeg1 : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
  have hmon1 : (X + 1 : ℤ[X]).Monic := by monicity!
  have hcomp_deg : (f.comp (X + 1)).natDegree = n := by
    rw [Polynomial.natDegree_comp, hdeg1, mul_one]
  have hlead : ((f.comp (X + 1)).coeff n) = f.coeff n := by
    have hlc : (f.comp (X + 1)).leadingCoeff = f.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [hdeg1]; omega), hmon1.leadingCoeff, one_pow, mul_one]
    calc (f.comp (X + 1)).coeff n = (f.comp (X + 1)).leadingCoeff := by
          rw [Polynomial.leadingCoeff, hcomp_deg]
      _ = f.leadingCoeff := hlc
      _ = f.coeff n := rfl
  have hle : (f.comp (X + 1) - f).natDegree ≤ n :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le hcomp_deg.le le_rfl)
  by_cases h0 : fwdDiff f = 0
  · rw [h0, Polynomial.natDegree_zero]; exact hf
  · refine lt_of_le_of_ne hle ?_
    intro heq
    have hne : (fwdDiff f).coeff n ≠ 0 := by
      rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
    apply hne
    rw [fwdDiff, Polynomial.coeff_sub, hlead, sub_self]

private lemma fwdDiff_X_pow_coeff (n : ℕ) :
    ∃ r : ℤ[X], (r = 0 ∨ r.natDegree < n) ∧
      fwdDiff (X ^ (n + 1)) = C ((n + 1 : ℕ) : ℤ) * X ^ n + r := by
  have hbin : (X + 1 : ℤ[X]) ^ (n + 1) =
      ∑ k ∈ Finset.range (n + 2), C (((n + 1).choose k : ℕ) : ℤ) * X ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm, C_eq_natCast]
  have hsplit : (X + 1 : ℤ[X]) ^ (n + 1) - X ^ (n + 1) =
      C ((n + 1 : ℕ) : ℤ) * X ^ n +
        ∑ k ∈ Finset.range n, C (((n + 1).choose k : ℕ) : ℤ) * X ^ k := by
    rw [hbin, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.choose_succ_self_right,
      add_sub_cancel_right]
    ring
  refine ⟨∑ k ∈ Finset.range n, C (((n + 1).choose k : ℕ) : ℤ) * X ^ k, ?_, ?_⟩
  · cases n with
    | zero => left; simp
    | succ m =>
      right
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      change (Finset.range (m + 1)).sup
        (fun k ↦ (C (((m + 1 + 1).choose k : ℕ) : ℤ) * X ^ k).natDegree) < m + 1
      rw [Finset.sup_lt_iff (Nat.succ_pos m)]
      intro k hk
      have hk' : k < m + 1 := Finset.mem_range.mp hk
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by rw [Polynomial.natDegree_X_pow]; exact hk')
  · simpa [fwdDiff, pow_comp] using hsplit

private lemma fwdDiff_iter_add (k : ℕ) (p q : ℤ[X]) :
    fwdDiff^[k] (p + q) = fwdDiff^[k] p + fwdDiff^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, fwdDiff_add]

private lemma fwdDiff_iter_C_mul (k : ℕ) (a : ℤ) (p : ℤ[X]) :
    fwdDiff^[k] (C a * p) = C a * fwdDiff^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fwdDiff_C_mul]

private lemma fwdDiff_iter_zero (k : ℕ) : fwdDiff^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [fwdDiff]

private lemma fwdDiff_iter_zero_of_lt (k : ℕ) :
    ∀ p : ℤ[X], p.natDegree < k → fwdDiff^[k] p = 0 := by
  induction k with
  | zero => intro p hp; omega
  | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply]
      by_cases hp0 : p.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hp0, fwdDiff_C, fwdDiff_iter_zero]
      · exact ih (fwdDiff p) (lt_of_lt_of_le (natDegree_fwdDiff_lt (Nat.pos_of_ne_zero hp0))
          (Nat.lt_succ_iff.mp hp))

private lemma fwdDiff_iter_monic :
    ∀ (n : ℕ) (f : ℤ[X]), f.Monic → f.natDegree = n →
      (fwdDiff^[n] f) = C (n.factorial : ℤ) := by
  intro n
  induction n with
  | zero =>
      intro f hf hdeg
      simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, map_one]
      exact Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
  | succ n ih =>
      intro f hf hdeg
      let g : ℤ[X] := f - X ^ (n + 1)
      have hf_eq : f = X ^ (n + 1) + g := by simp [g]
      have hg_deg : g.natDegree ≤ n := by
        by_cases hg0 : g = 0
        · simp [hg0]
        · have hle : g.natDegree ≤ n + 1 := by
            refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg.le ?_)
            rw [Polynomial.natDegree_X_pow]
          have hne : g.natDegree ≠ n + 1 := by
            intro heq
            have hcoeff : g.coeff (n + 1) = 0 := by
              rw [Polynomial.coeff_sub, ← hdeg, ← Polynomial.leadingCoeff, hf.leadingCoeff,
                Polynomial.coeff_X_pow_self, sub_self]
            exact Polynomial.leadingCoeff_ne_zero.mpr hg0
              (by rw [Polynomial.leadingCoeff, heq]; exact hcoeff)
          omega
      obtain ⟨r, hr_deg, hXr⟩ := fwdDiff_X_pow_coeff n
      have hfg_diff : fwdDiff f = C ((n + 1 : ℕ) : ℤ) * X ^ n + (r + fwdDiff g) := by
        rw [hf_eq, fwdDiff_add, hXr, add_assoc]
      have hr_zero : fwdDiff^[n] r = 0 := by
        rcases hr_deg with rfl | hlt
        · exact fwdDiff_iter_zero n
        · exact fwdDiff_iter_zero_of_lt n r hlt
      have hdg_zero : fwdDiff^[n] (fwdDiff g) = 0 := by
        by_cases hg0 : g.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hg0, fwdDiff_C, fwdDiff_iter_zero]
        · exact fwdDiff_iter_zero_of_lt n (fwdDiff g)
            (lt_of_lt_of_le (natDegree_fwdDiff_lt (Nat.pos_of_ne_zero hg0)) hg_deg)
      have hrem_zero : fwdDiff^[n] (r + fwdDiff g) = 0 := by
        rw [fwdDiff_iter_add, hr_zero, hdg_zero, add_zero]
      rw [Function.iterate_succ_apply, hfg_diff, fwdDiff_iter_add, fwdDiff_iter_C_mul, hrem_zero,
        add_zero, ih (X ^ n) (monic_X_pow n) (natDegree_X_pow n), ← map_mul, Nat.factorial_succ,
        Nat.cast_mul]

private lemma dvd_eval_fwdDiff_iter {d : ℤ} {f : ℤ[X]} (h : ∀ x : ℤ, d ∣ f.eval x) :
    ∀ k : ℕ, ∀ x : ℤ, d ∣ (fwdDiff^[k] f).eval x := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', eval_fwdDiff]
      exact dvd_sub (ih (x + 1)) (ih x)

/-- If an integer `d` divides `f.eval x` for every `x : ℤ`, where `f ∈ ℤ[X]` is monic of degree
`n`, then `d ∣ n!`. -/
theorem dvd_factorial_of_forall_eval_dvd {f : ℤ[X]} (hf : f.Monic) {d : ℤ}
    (hd : ∀ x : ℤ, d ∣ f.eval x) : d ∣ (f.natDegree.factorial : ℤ) := by
  have h := dvd_eval_fwdDiff_iter hd f.natDegree 0
  rw [fwdDiff_iter_monic f.natDegree f hf rfl, Polynomial.eval_C] at h
  exact h

end FiniteDifference

/-! ### Core arithmetic invariants `I(K)`, `i(θ)`, and `i(K)` -/

section Invariants

variable {K : Type*} [Field K] [NumberField K]

private def mapIntegralPrimitiveElement {L : Type*} [Field L] [NumberField L]
    (e : K ≃+* L) (θ : IntegralPrimitiveElement K) : IntegralPrimitiveElement L :=
  ⟨NumberField.RingOfIntegers.mapRingEquiv e θ.1, by
    let φ : K ≃ₐ[ℚ] L := e.toRatAlgEquiv
    have hcoe : ((NumberField.RingOfIntegers.mapRingEquiv e θ.1 : 𝓞 L) : L) =
        φ ((θ.1 : 𝓞 K) : K) := rfl
    rw [hcoe, eq_top_iff]
    rintro y -
    have hy : φ.symm y ∈ Algebra.adjoin ℚ {((θ.1 : 𝓞 K) : K)} := by
      rw [θ.2]
      exact Algebra.mem_top
    have hmem : φ (φ.symm y) ∈ (Algebra.adjoin ℚ {((θ.1 : 𝓞 K) : K)}).map φ.toAlgHom :=
      ⟨φ.symm y, hy, rfl⟩
    rwa [φ.apply_symm_apply, ← Algebra.adjoin_image, Set.image_singleton] at hmem⟩

private lemma index_mapIntegralPrimitiveElement {L : Type*} [Field L] [NumberField L]
    (e : K ≃+* L) (θ : IntegralPrimitiveElement K) :
    (mapIntegralPrimitiveElement e θ).index = θ.index := by
  rw [IntegralPrimitiveElement.index_def, IntegralPrimitiveElement.index_def]
  let ψ : 𝓞 K ≃ₐ[ℤ] 𝓞 L := (NumberField.RingOfIntegers.mapRingEquiv e).toIntAlgEquiv
  have hadj : (mapIntegralPrimitiveElement e θ).adjoin = θ.adjoin.map ψ.toAlgHom := by
    calc (mapIntegralPrimitiveElement e θ).adjoin
        = Algebra.adjoin ℤ {ψ.toAlgHom θ.1} := (mapIntegralPrimitiveElement e θ).adjoin_def
      _ = Algebra.adjoin ℤ (ψ.toAlgHom '' {θ.1}) := by rw [Set.image_singleton]
      _ = (Algebra.adjoin ℤ {θ.1}).map ψ.toAlgHom := by rw [Algebra.adjoin_image]
      _ = θ.adjoin.map ψ.toAlgHom := by rw [← θ.adjoin_def]
  rw [hadj]
  exact Nat.card_congr (Submodule.Quotient.equiv θ.adjoin.toSubmodule
    (θ.adjoin.toSubmodule.map ψ.toLinearEquiv.toLinearMap) ψ.toLinearEquiv rfl).symm.toEquiv

variable (K) in
/-- The **field index** $I(K) = \gcd_{\theta \in \widehat{\mathcal{O}_K}} [\mathcal{O}_K :
\mathbb{Z}[\theta]]$ of a number field `K`. -/
def fieldIndex : ℕ :=
  (Submodule.IsPrincipal.generator
    (Ideal.span { n : ℤ | ∃ θ : IntegralPrimitiveElement K, (θ.index : ℤ) = n })).natAbs

/-- A natural number `d` divides `fieldIndex K` if and only if it divides the index `θ.index` of
every integral primitive element `θ` of `K`. -/
theorem dvd_fieldIndex_iff {d : ℕ} :
    d ∣ fieldIndex K ↔ ∀ θ : IntegralPrimitiveElement K, d ∣ θ.index := by
  let S : Set ℤ := { n : ℤ | ∃ θ : IntegralPrimitiveElement K, (θ.index : ℤ) = n }
  let g : ℤ := Submodule.IsPrincipal.generator (Ideal.span S)
  have hspan : Ideal.span S = Ideal.span {g} :=
    (Submodule.IsPrincipal.span_singleton_generator (Ideal.span S)).symm
  calc d ∣ fieldIndex K ↔ (d : ℤ) ∣ g := by
        rw [fieldIndex, ← Int.natCast_dvd]
    _ ↔ Ideal.span {g} ≤ Ideal.span {(d : ℤ)} := Ideal.span_singleton_le_span_singleton.symm
    _ ↔ Ideal.span S ≤ Ideal.span {(d : ℤ)} := by rw [hspan]
    _ ↔ S ⊆ Ideal.span {(d : ℤ)} := Ideal.span_le
    _ ↔ ∀ n ∈ S, (d : ℤ) ∣ n := by
        simp only [Set.subset_def, SetLike.mem_coe, Ideal.mem_span_singleton]
    _ ↔ ∀ θ : IntegralPrimitiveElement K, d ∣ θ.index := by
        refine ⟨fun h θ ↦ Int.natCast_dvd_natCast.mp (h _ ⟨θ, rfl⟩), ?_⟩
        rintro h n ⟨θ, rfl⟩
        exact Int.natCast_dvd_natCast.mpr (h θ)

/-- `fieldIndex K` divides `θ.index` for every integral primitive element `θ`. -/
theorem fieldIndex_dvd_index (θ : IntegralPrimitiveElement K) : fieldIndex K ∣ θ.index :=
  dvd_fieldIndex_iff.mp dvd_rfl θ

variable (K) in
/-- The field index `I(K)` is strictly positive. -/
theorem fieldIndex_pos : 0 < fieldIndex K := by
  obtain ⟨θ₀⟩ := nonempty_integralPrimitiveElement K
  exact Nat.pos_of_dvd_of_pos (fieldIndex_dvd_index θ₀) θ₀.index_pos

/-- A natural number `p` divides `fieldIndex K` if and only if `p` is a common index divisor
(`TauCeti.NumberField.IsCommonIndexDivisor p K`). -/
theorem dvd_fieldIndex_iff_isCommonIndexDivisor {p : ℕ} :
    p ∣ fieldIndex K ↔ IsCommonIndexDivisor p K := by
  rw [dvd_fieldIndex_iff, isCommonIndexDivisor_iff]

/-- `fieldIndex` is invariant under field ring isomorphisms. -/
theorem fieldIndex_congr {L : Type*} [Field L] [NumberField L] (e : K ≃+* L) :
    fieldIndex K = fieldIndex L := by
  apply Nat.dvd_antisymm
  · rw [dvd_fieldIndex_iff]
    intro η
    have h := fieldIndex_dvd_index (mapIntegralPrimitiveElement e.symm η)
    rwa [index_mapIntegralPrimitiveElement] at h
  · rw [dvd_fieldIndex_iff]
    intro θ
    have h := fieldIndex_dvd_index (mapIntegralPrimitiveElement e θ)
    rwa [index_mapIntegralPrimitiveElement] at h

/-- The ideal in `ℤ` generated by all integer values `F_θ(x)` for `x : ℤ`. -/
private def elemPolyValIdeal (θ : 𝓞 K) : Ideal ℤ :=
  Ideal.span (Set.range fun x : ℤ ↦ (charpolyInt θ).eval x)

/-- The common divisor $i(\theta) = \gcd_{x \in \mathbb{Z}} F_\theta(x)$ of the integer values of
the characteristic polynomial of an algebraic integer $\theta \in \mathcal{O}_K$. -/
def elemPolyValGcd (θ : 𝓞 K) : ℕ :=
  (Submodule.IsPrincipal.generator (elemPolyValIdeal θ)).natAbs

/-- A natural number `d` divides `elemPolyValGcd θ` if and only if `d` divides `F_θ(x)` for every
integer `x`. -/
theorem dvd_elemPolyValGcd_iff (θ : 𝓞 K) {d : ℕ} :
    d ∣ elemPolyValGcd θ ↔ ∀ x : ℤ, (d : ℤ) ∣ (charpolyInt θ).eval x := by
  have hspan : Ideal.span {Submodule.IsPrincipal.generator (elemPolyValIdeal θ)} =
      elemPolyValIdeal θ := Ideal.span_singleton_generator _
  rw [elemPolyValGcd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs,
    ← Ideal.span_singleton_le_span_singleton, hspan, elemPolyValIdeal, Ideal.span_le]
  constructor
  · intro h x
    exact Ideal.mem_span_singleton.mp (h ⟨x, rfl⟩)
  · intro h y hy
    rcases hy with ⟨x, rfl⟩
    exact Ideal.mem_span_singleton.mpr (h x)

/-- `elemPolyValGcd θ` divides `F_θ(x)` for every `x : ℤ`. -/
theorem elemPolyValGcd_dvd_eval (θ : 𝓞 K) (x : ℤ) :
    (elemPolyValGcd θ : ℤ) ∣ (charpolyInt θ).eval x :=
  (dvd_elemPolyValGcd_iff θ).mp dvd_rfl x

/-- For every algebraic integer `θ`, `elemPolyValGcd θ` divides `[K : ℚ]!`. -/
theorem elemPolyValGcd_dvd_factorial (θ : 𝓞 K) :
    elemPolyValGcd θ ∣ (Module.finrank ℚ K).factorial := by
  have h := dvd_factorial_of_forall_eval_dvd (charpolyInt_monic θ) (elemPolyValGcd_dvd_eval θ)
  rw [charpolyInt_natDegree] at h
  exact Int.natCast_dvd_natCast.mp h

/-- `elemPolyValGcd θ` is strictly positive. -/
theorem elemPolyValGcd_pos (θ : 𝓞 K) : 0 < elemPolyValGcd θ :=
  Nat.pos_of_dvd_of_pos (elemPolyValGcd_dvd_factorial θ) (Nat.factorial_pos _)

/-- `elemPolyValGcd` is invariant under field ring isomorphisms. -/
theorem elemPolyValGcd_mapRingEquiv {L : Type*} [Field L] [NumberField L]
    (e : K ≃+* L) (θ : 𝓞 K) :
    elemPolyValGcd (NumberField.RingOfIntegers.mapRingEquiv e θ) = elemPolyValGcd θ := by
  apply Nat.dvd_antisymm
  · rw [dvd_elemPolyValGcd_iff]
    intro x
    rw [← charpolyInt_mapRingEquiv e θ]
    exact elemPolyValGcd_dvd_eval (NumberField.RingOfIntegers.mapRingEquiv e θ) x
  · rw [dvd_elemPolyValGcd_iff]
    intro x
    rw [charpolyInt_mapRingEquiv e θ]
    exact elemPolyValGcd_dvd_eval θ x

variable (K) in
/-- The Gunji–McQuillan invariant $i(K) = \mathrm{lcm}_{\theta \in \widehat{\mathcal{O}_K}}
i(\theta)$ of a number field `K`. -/
def fieldPolyValGcd : ℕ := by
  classical
  exact ((Module.finrank ℚ K).factorial.divisors.filter fun m ↦
    ∃ θ : IntegralPrimitiveElement K, elemPolyValGcd θ.1 = m).lcm id

/-- `elemPolyValGcd θ` divides `fieldPolyValGcd K` for every integral primitive element `θ`. -/
theorem elemPolyValGcd_dvd_fieldPolyValGcd (θ : IntegralPrimitiveElement K) :
    elemPolyValGcd θ.1 ∣ fieldPolyValGcd K := by
  classical
  have hmem : elemPolyValGcd θ.1 ∈ (Module.finrank ℚ K).factorial.divisors.filter fun m ↦
      ∃ η : IntegralPrimitiveElement K, elemPolyValGcd η.1 = m := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨elemPolyValGcd_dvd_factorial θ.1, (Nat.factorial_pos _).ne'⟩, ⟨θ, rfl⟩⟩
  simpa [fieldPolyValGcd] using Finset.dvd_lcm (f := id) hmem

/-- `fieldPolyValGcd K` divides `m` if and only if `elemPolyValGcd θ` divides `m` for every
integral primitive element `θ`. -/
theorem fieldPolyValGcd_dvd_iff {m : ℕ} :
    fieldPolyValGcd K ∣ m ↔ ∀ θ : IntegralPrimitiveElement K, elemPolyValGcd θ.1 ∣ m := by
  classical
  constructor
  · intro h θ
    exact (elemPolyValGcd_dvd_fieldPolyValGcd θ).trans h
  · intro h
    rw [fieldPolyValGcd, Finset.lcm_dvd_iff]
    intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨_, θ, rfl⟩ := hb
    exact h θ

variable (K) in
/-- `fieldPolyValGcd K` divides `[K : ℚ]!`. -/
theorem fieldPolyValGcd_dvd_factorial :
    fieldPolyValGcd K ∣ (Module.finrank ℚ K).factorial :=
  fieldPolyValGcd_dvd_iff.mpr fun θ ↦ elemPolyValGcd_dvd_factorial θ.1

variable (K) in
/-- `fieldPolyValGcd K` is strictly positive. -/
theorem fieldPolyValGcd_pos : 0 < fieldPolyValGcd K :=
  Nat.pos_of_dvd_of_pos (fieldPolyValGcd_dvd_factorial K) (Nat.factorial_pos _)

private lemma prime_pow_dvd_lcm_iff {p : ℕ} (hp : p.Prime) {k a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    p ^ k ∣ Nat.lcm a b ↔ p ^ k ∣ a ∨ p ^ k ∣ b := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha hb),
    hp.pow_dvd_iff_le_factorization ha, hp.pow_dvd_iff_le_factorization hb,
    Nat.factorization_lcm ha hb, Finsupp.sup_apply, le_sup_iff]

/-- For a prime `p` and exponent `k`, `p ^ k ∣ fieldPolyValGcd K` if and only if there exists an
integral primitive element `θ` with `p ^ k ∣ elemPolyValGcd θ`. -/
theorem prime_pow_dvd_fieldPolyValGcd_iff {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ^ k ∣ fieldPolyValGcd K ↔ ∃ θ : IntegralPrimitiveElement K, p ^ k ∣ elemPolyValGcd θ.1 := by
  classical
  constructor
  · intro hdvd
    by_contra hno
    push Not at hno
    set S := (Module.finrank ℚ K).factorial.divisors.filter fun m ↦
      ∃ θ : IntegralPrimitiveElement K, elemPolyValGcd θ.1 = m
    have hpos : ∀ b ∈ S, b ≠ 0 := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨_, θ, rfl⟩ := hb
      exact (elemPolyValGcd_pos θ.1).ne'
    have hfin : ∀ b ∈ S, ¬ p ^ k ∣ b := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨_, θ, rfl⟩ := hb
      exact hno θ
    have hkpos : 0 < k := by
      by_contra hk0
      have hk : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk
      obtain ⟨θ⟩ := nonempty_integralPrimitiveElement K
      exact hno θ (one_dvd _)
    have hnot : ¬ p ^ k ∣ S.lcm id := by
      clear hdvd
      revert hpos hfin
      induction S using Finset.induction_on with
      | empty =>
          intro _ _
          simp only [Finset.lcm_empty]
          exact fun h1 ↦ hp.not_dvd_one ((dvd_pow_self p hkpos.ne').trans h1)
      | @insert a s ha ih =>
          intro hpos hfin
          rw [Finset.lcm_insert]
          have ha0 : a ≠ 0 := hpos a (Finset.mem_insert_self a s)
          have hspos : ∀ b ∈ s, b ≠ 0 := fun b hb ↦ hpos b (Finset.mem_insert_of_mem hb)
          have hslcm0 : s.lcm id ≠ 0 := by
            intro h0
            rw [Finset.lcm_eq_zero_iff] at h0
            obtain ⟨b, hb, hb0⟩ := h0
            exact hspos b hb hb0
          rw [id_eq]
          change ¬ p ^ k ∣ Nat.lcm a (s.lcm id)
          rw [prime_pow_dvd_lcm_iff hp ha0 hslcm0]
          rintro (h1 | h2)
          · exact hfin a (Finset.mem_insert_self a s) h1
          · exact ih hspos (fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)) h2
    exact hnot hdvd
  · rintro ⟨θ, hθ⟩
    exact hθ.trans (elemPolyValGcd_dvd_fieldPolyValGcd θ)

/-- A prime `p` divides `fieldPolyValGcd K` if and only if it divides `elemPolyValGcd θ` for some
integral primitive element `θ`. -/
theorem prime_dvd_fieldPolyValGcd_iff {p : ℕ} (hp : p.Prime) :
    p ∣ fieldPolyValGcd K ↔ ∃ θ : IntegralPrimitiveElement K, p ∣ elemPolyValGcd θ.1 := by
  simpa using prime_pow_dvd_fieldPolyValGcd_iff (K := K) hp 1

/-- `fieldPolyValGcd` is invariant under field ring isomorphisms. -/
theorem fieldPolyValGcd_congr {L : Type*} [Field L] [NumberField L] (e : K ≃+* L) :
    fieldPolyValGcd K = fieldPolyValGcd L := by
  apply Nat.dvd_antisymm
  · rw [fieldPolyValGcd_dvd_iff]
    intro θ
    rw [← elemPolyValGcd_mapRingEquiv e θ.1]
    exact elemPolyValGcd_dvd_fieldPolyValGcd (mapIntegralPrimitiveElement e θ)
  · rw [fieldPolyValGcd_dvd_iff]
    intro η
    rw [← elemPolyValGcd_mapRingEquiv e.symm η.1]
    exact elemPolyValGcd_dvd_fieldPolyValGcd (mapIntegralPrimitiveElement e.symm η)

end Invariants

/-! ### Primitive perturbation modulo any positive integer -/

section Perturbation

variable {K : Type*} [Field K] [NumberField K]

/-- Given any algebraic integer `α ∈ 𝓞 K` and any positive integer `m`, there exists an integral
primitive element `θ` of `K` congruent to `α` modulo `m • 𝓞 K`. -/
theorem exists_primitive_congruent (α : 𝓞 K) {m : ℕ} (hm : 0 < m) :
    ∃ θ : IntegralPrimitiveElement K, (m : 𝓞 K) ∣ (θ.1 - α) := by
  classical
  obtain ⟨γ⟩ := nonempty_integralPrimitiveElement K
  have hfin : Finite (IntermediateField ℚ K) :=
    Field.finite_intermediateField_of_exists_primitive_element ℚ K
      (Field.exists_primitive_element ℚ K)
  by_contra hno
  push Not at hno
  let elem : ℕ → 𝓞 K := fun k ↦ α + (k : 𝓞 K) * (m : 𝓞 K) * γ.1
  let F : ℕ → IntermediateField ℚ K := fun k ↦
    IntermediateField.adjoin ℚ {((elem k : 𝓞 K) : K)}
  obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite F
  have hmem₁ : ((elem k₁ : 𝓞 K) : K) ∈ F k₁ :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hmem₂ : ((elem k₂ : 𝓞 K) : K) ∈ F k₁ := by
    rw [heq]; exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have hdiff : ((k₁ : K) - (k₂ : K)) * (m : K) * (γ.1 : K) ∈ F k₁ := by
    have hsub := (F k₁).sub_mem hmem₁ hmem₂
    have heq_sub : ((elem k₁ : 𝓞 K) : K) - ((elem k₂ : 𝓞 K) : K) =
        ((k₁ : K) - (k₂ : K)) * (m : K) * (γ.1 : K) := by
      simp only [elem, map_add, map_mul, map_natCast]
      ring
    rwa [heq_sub] at hsub
  have hc0 : (((k₁ : ℚ) - (k₂ : ℚ)) * (m : ℚ)) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne)) (Nat.cast_ne_zero.mpr hm.ne')
  have hγ_mem : (γ.1 : K) ∈ F k₁ := by
    have hsmul : (((k₁ : ℚ) - (k₂ : ℚ)) * (m : ℚ))⁻¹ •
        (((k₁ : K) - (k₂ : K)) * (m : K) * (γ.1 : K)) ∈ F k₁ :=
      (F k₁).toSubalgebra.smul_mem hdiff _
    have hsimp : (((k₁ : ℚ) - (k₂ : ℚ)) * (m : ℚ))⁻¹ •
        (((k₁ : K) - (k₂ : K)) * (m : K) * (γ.1 : K)) = (γ.1 : K) := by
      rw [Algebra.smul_def, ← mul_assoc]
      have hcast : algebraMap ℚ K (((k₁ : ℚ) - (k₂ : ℚ)) * (m : ℚ))⁻¹ *
          (((k₁ : K) - (k₂ : K)) * (m : K)) = 1 := by
        have h1 : (((k₁ : K) - (k₂ : K)) * (m : K)) =
            algebraMap ℚ K (((k₁ : ℚ) - (k₂ : ℚ)) * (m : ℚ)) := by
          simp
        rw [h1, ← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [hcast, one_mul]
    rwa [hsimp] at hsmul
  have htop_le : (⊤ : IntermediateField ℚ K) ≤ F k₁ := by
    have hγ_top : IntermediateField.adjoin ℚ {(γ.1 : K)} = ⊤ :=
      (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
        (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr γ.2
    rw [← hγ_top]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hγ_mem)
  have hFtop : F k₁ = ⊤ := top_le_iff.mp htop_le
  have hprim : Algebra.adjoin ℚ {((elem k₁ : 𝓞 K) : K)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (IsAlgebraic.of_finite ℚ _)]
    change (F k₁).toSubalgebra = ⊤
    rw [hFtop]
    rfl
  exact hno ⟨elem k₁, hprim⟩
    ⟨(k₁ : 𝓞 K) * γ.1, by simp [elem, mul_comm, mul_left_comm]⟩

/-- If two algebraic integers `θ, α ∈ 𝓞 K` are congruent modulo `m • 𝓞 K`, then their
characteristic polynomials have congruent values modulo `m` at every integer `x`. -/
theorem charpolyInt_eval_modEq_of_dvd_sub {θ α : 𝓞 K} {m : ℕ} (h : (m : 𝓞 K) ∣ (θ - α)) (x : ℤ) :
    (m : ℤ) ∣ ((charpolyInt θ).eval x - (charpolyInt α).eval x) := by
  classical
  obtain ⟨c, hc⟩ := h
  have hθ : θ = α + (m : 𝓞 K) * c := eq_add_of_sub_eq' hc
  let b := NumberField.RingOfIntegers.basis K
  rw [charpolyInt_eval, charpolyInt_eval, Algebra.norm_apply, Algebra.norm_apply,
    ← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hdet (A : Matrix (Free.ChooseBasisIndex ℤ (𝓞 K)) (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ) :
      ((A.det : ℤ) : ZMod m) = (A.map (Int.castRingHom (ZMod m))).det := by
    rw [← eq_intCast (Int.castRingHom (ZMod m)), RingHom.map_det]
    rfl
  rw [hdet, hdet]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, hθ]
  have hdiff : Algebra.lmul ℤ (𝓞 K) ((x : 𝓞 K) - (α + (m : 𝓞 K) * c)) (b j) =
      Algebra.lmul ℤ (𝓞 K) ((x : 𝓞 K) - α) (b j) - (m : ℤ) • (c * b j) := by
    change ((x : 𝓞 K) - (α + (m : 𝓞 K) * c)) * b j =
      ((x : 𝓞 K) - α) * b j - (m : ℤ) • (c * b j)
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [hdiff, map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    map_sub, map_mul]
  simp

/-- For any algebraic integer `α ∈ 𝓞 K` (not necessarily primitive) and any prime power `p ^ k`,
if `p ^ k ∣ elemPolyValGcd α`, then `p ^ k ∣ fieldPolyValGcd K`. -/
theorem prime_pow_dvd_fieldPolyValGcd_of_nonprimitive {α : 𝓞 K} {p : ℕ} (hp : p.Prime) {k : ℕ}
    (h : p ^ k ∣ elemPolyValGcd α) : p ^ k ∣ fieldPolyValGcd K := by
  obtain ⟨θ, hθ⟩ := exists_primitive_congruent α (pow_pos hp.pos k)
  refine (prime_pow_dvd_fieldPolyValGcd_iff hp k).mpr ⟨θ, ?_⟩
  rw [dvd_elemPolyValGcd_iff]
  intro x
  have h1 : ((p ^ k : ℕ) : ℤ) ∣ (charpolyInt α).eval x :=
    (dvd_elemPolyValGcd_iff α).mp h x
  have h2 : ((p ^ k : ℕ) : ℤ) ∣ ((charpolyInt θ.1).eval x - (charpolyInt α).eval x) :=
    charpolyInt_eval_modEq_of_dvd_sub hθ x
  have h3 := dvd_add h2 h1
  simpa using h3

end Perturbation

end Papers.arxiv_1801_02231
