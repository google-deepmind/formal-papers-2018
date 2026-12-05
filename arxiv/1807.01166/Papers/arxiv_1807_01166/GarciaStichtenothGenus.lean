module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Satyanarayana V.
   Lokam, Sai Vikneshwar Mani Jayaraman, "$\epsilon$-MSR Codes: Contacting Fewer Code Blocks for
   Exact Repair", arXiv:1807.01166 (v1), https://arxiv.org/abs/1807.01166. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Exact Genus of the Second Garcia–Stichtenoth Tower

This module proves the exact closed-form genus formula for the `n`-th level
`FunctionField.GarciaStichtenoth.fullField K r n` of the second Garcia–Stichtenoth tower over a
finite field `K` of cardinality `r ^ 2`:

`TauCeti.genus K (FunctionField.GarciaStichtenoth.fullField K r n) =`
`(r ^ ((n + 2) / 2) - 1) * (r ^ ((n + 1) / 2) - 1)`,

directly from `PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower` and `TauCeti`
(via the inductive 4-case place classification of Garcia--Stichtenoth 1996, Theorem 2.10, and the
additive Artin--Schreier Hurwitz genus formula).

This paper-local leaf adapts the genus proof for the canonical
`FunctionField.GarciaStichtenoth.fullField` carrier without importing
`PaperLib.FieldTheory.FunctionField.GarciaStichtenothGenus` or
`PaperLib.NumberTheory.FunctionField.DrinfeldVladut`, because on the current tree those upstream
modules fail to compile (transitively via `ArtinSchreier.lean:366` and `ZetaSeries.lean:201,826`,
plus a `TauCeti` signature mismatch in `case3_fibre_splitting`), while existing `PaperLib/`
files remain untouched during paper revisits.

All results are proved under standard Lean axioms.

## Main declarations

* `gsGenus`, `gsGenus_def`, `gsGenus_zero`, `gsGenus_le`, `gsGenus_strictMono`: closed-form
  genus expression and basic arithmetic properties.
* `genus_fullField_eq`: exact genus of `FunctionField.GarciaStichtenoth.fullField K r n`.
-/

public section

namespace Papers.arxiv_1807_01166

open FunctionField.GarciaStichtenoth
open Polynomial
open scoped BigOperators

universe u

section GenusFormulaArithmetic

/-- Closed-form genus formula `(r ^ ((n + 2) / 2) - 1) * (r ^ ((n + 1) / 2) - 1)` for the
`n`-th level `F_n = K(x_0, ..., x_n)` of the second Garcia–Stichtenoth tower over
`|K| = r ^ 2`. -/
def gsGenus (r n : ℕ) : ℕ :=
  (r ^ ((n + 2) / 2) - 1) * (r ^ ((n + 1) / 2) - 1)

/-- Definitional formula for `gsGenus`. -/
theorem gsGenus_def (r n : ℕ) :
    gsGenus r n = (r ^ ((n + 2) / 2) - 1) * (r ^ ((n + 1) / 2) - 1) := by
  rw [gsGenus]

/-- Base value at level zero: `gsGenus r 0 = 0`. -/
@[simp]
theorem gsGenus_zero (r : ℕ) : gsGenus r 0 = 0 := by simp [gsGenus_def]

/-- Coarse upper bound `gsGenus r n ≤ r ^ (n + 1)`. -/
theorem gsGenus_le (r n : ℕ) : gsGenus r n ≤ r ^ (n + 1) := by
  rw [gsGenus_def]
  calc (r ^ ((n + 2) / 2) - 1) * (r ^ ((n + 1) / 2) - 1)
      ≤ r ^ ((n + 2) / 2) * r ^ ((n + 1) / 2) := Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 1)
    _ = r ^ (n + 1) := by rw [← pow_add]; congr 1; omega

/-- For `r ≥ 2`, the genus sequence `n ↦ gsGenus r (n + 1)` is strictly increasing. -/
theorem gsGenus_strictMono {r : ℕ} (hr : 2 ≤ r) :
    StrictMono (fun n ↦ gsGenus r (n + 1)) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [gsGenus_def, gsGenus_def]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (m + m + 1 + 2) / 2 = m + 1 by omega,
        show (m + m + 1 + 1) / 2 = m + 1 by omega,
        show (m + m + 1 + 1 + 2) / 2 = m + 2 by omega]
    have hlt : r ^ (m + 1) < r ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpos : 0 < r ^ (m + 1) - 1 := by
      have : 2 ≤ r ^ (m + 1) := le_trans hr (Nat.le_self_pow (by omega) r)
      omega
    exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  · rw [show (2 * m + 1 + 1 + 2) / 2 = m + 2 by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1 + 1 + 2) / 2 = m + 2 by omega]
    have hlt : r ^ (m + 1) < r ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hpos : 0 < r ^ (m + 2) - 1 := by
      have : 2 ≤ r ^ (m + 2) := le_trans hr (Nat.le_self_pow (by omega) r)
      omega
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

private theorem two_mul_gsGenus_succ_sub_two {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    2 * (gsGenus r (n + 1) : ℤ) - 2 =
      r * (2 * (gsGenus r n : ℤ) - 2) + 2 * (r - 1 : ℤ) * (r ^ (n / 2 + 1) : ℤ) := by
  have hpow (k : ℕ) : 1 ≤ r ^ k := Nat.one_le_pow k r hr
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> simp only [gsGenus_def]
  · rw [show (m + m + 2) / 2 = m + 1 by omega, show (m + m + 1) / 2 = m by omega,
      show (m + m + 1 + 2) / 2 = m + 1 by omega, show (m + m) / 2 + 1 = m + 1 by omega]
    push_cast [hpow m, hpow (m + 1)]; rw [pow_succ' (r : ℤ) m]; ring
  · rw [show (2 * m + 1 + 2) / 2 = m + 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1 + 2) / 2 = m + 2 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    push_cast [hpow (m + 1), hpow (m + 2)]; rw [pow_succ' (r : ℤ) (m + 1)]; ring

end GenusFormulaArithmetic

section AlgebraAndPlaceHelpers

open TauCeti (Place Divisor)
open TauCeti.AlgebraicGeometry (WeilDivisor)

private theorem pow_eq_mul_pow_sub_one {A : Type*} [CommRing A] (a : A) {r : ℕ}
    (hr : 1 ≤ r) : a ^ r = a * a ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]

private theorem pow_add_self_eq_mul {A : Type*} [CommRing A] (a : A) {r : ℕ}
    (hr : 1 ≤ r) : a ^ r + a = a * (a ^ (r - 1) + 1) := by
  rw [pow_eq_mul_pow_sub_one a hr]; ring

private theorem gen_ne_zero {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r) {n : ℕ}
    (j : Fin (n + 1)) : gen K r n j ≠ 0 := fun h0 ↦ (towerGen_transcendental K hr j.1).ne_zero
  (by simpa [coe_gen] using congrArg (fun z : fullField K r n ↦ (z : Ambient K)) h0)

private theorem gen_sub_algebraMap_ne_zero {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r) {n : ℕ}
    (j : Fin (n + 1)) (c : K) : gen K r n j - algebraMap K (fullField K r n) c ≠ 0 := fun h0 ↦
  towerGen_transcendental K hr j.1 ((by
    simpa [coe_gen, sub_eq_zero] using congrArg (fun z : fullField K r n ↦ (z : Ambient K)) h0 :
      towerGen K r j.1 = algebraMap K (Ambient K) c) ▸ isAlgebraic_algebraMap c)

private theorem gen_pow_sub_one_add_one_ne_zero {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r)
    {n : ℕ} (j : Fin (n + 1)) : gen K r n j ^ (r - 1) + 1 ≠ 0 := fun h0 ↦
  towerGen_pow_sub_one_add_one_ne_zero K hr j.1
    (by simpa [coe_gen] using congrArg (fun z : fullField K r n ↦ (z : Ambient K)) h0)

private theorem gen_step_eq {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r) {n j : ℕ}
    (hj : j + 1 ≤ n) :
    gen K r n ⟨j + 1, Nat.lt_succ_of_le hj⟩ ^ r + gen K r n ⟨j + 1, Nat.lt_succ_of_le hj⟩ =
      gen K r n ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ ^ r /
        (gen K r n ⟨j, Nat.lt_succ_of_le (Nat.le_of_succ_le hj)⟩ ^ (r - 1) + 1) :=
  Subtype.ext (by simp [coe_gen, towerGen_succ_eq K hr j])

private noncomputable def stepRHS (K : Type u) [Field K] (r n : ℕ) : fullField K r n :=
  gen K r n (Fin.last n) ^ r / (gen K r n (Fin.last n) ^ (r - 1) + 1)

private theorem stepRHS_ne_zero {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r) (n : ℕ) :
    stepRHS K r n ≠ 0 :=
  div_ne_zero (pow_ne_zero r (gen_ne_zero hr _)) (gen_pow_sub_one_add_one_ne_zero hr _)

private theorem step_aeval {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) [Fintype (fullFieldTraceKernel K hr n)] :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    aeval (gen K r (n + 1) (Fin.last (n + 1))) (fullFieldTraceKernel K hr n).additivePolynomial =
      algebraMap (fullField K r n) (fullField K r (n + 1)) (stepRHS K r n) := by
  intro _; rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X]
  exact gen_succ_eq K (two_le_of_card_eq_sq hr) n

private theorem neg_sq_pow_eq_neg_sq {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {v : K} (hv : v ^ r + v = 0) : (-v ^ 2) ^ r = -v ^ 2 := by
  have hvr : v ^ r = -v := eq_neg_of_add_eq_zero_left hv
  rcases Nat.even_or_odd r with he | ho
  · obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
    have hp2 : p = 2 := (hp.dvd_iff_eq Nat.prime_two.ne_one).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp (hr_eq ▸ he)))
    have : CharP K 2 := hp2 ▸ hchar; have h20 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    have hneg (x : K) : -x = x := by linear_combination -x * h20
    rw [hneg (v ^ 2), ← pow_mul, mul_comm 2 r, pow_mul, hvr, neg_sq]
  · rw [ho.neg_pow, ← pow_mul, mul_comm 2 r, pow_mul, hvr, neg_sq]

private theorem ord_add_one_of_ord_neg {K F : Type*} [Field K] [Field F] [Algebra K F]
    {P : Place K F} {x : F} {r : ℕ} (hr : 2 ≤ r) (hx0 : x ≠ 0) (hx : P.ord x < 0) :
    P.ord (x ^ (r - 1) + 1) = ((r - 1 : ℕ) : ℤ) * P.ord x := by
  have hpow := P.ord_pow x (r - 1)
  have hneg : P.ord (x ^ (r - 1)) < 0 :=
    hpow ▸ mul_neg_of_pos_of_neg (by exact_mod_cast (by omega : 0 < r - 1)) hx
  rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hx0) one_ne_zero (by rw [P.ord_one]; omega),
    P.ord_one, hpow]; omega

private theorem ord_add_one_of_ord_pos {K F : Type*} [Field K] [Field F] [Algebra K F]
    {P : Place K F} {x : F} {r : ℕ} (hr : 2 ≤ r) (hx0 : x ≠ 0) (hx : 0 < P.ord x) :
    P.ord (x ^ (r - 1) + 1) = 0 := by
  have hpos : 0 < P.ord (x ^ (r - 1)) :=
    P.ord_pow x (r - 1) ▸ mul_pos (by exact_mod_cast (by omega : 0 < r - 1)) hx
  rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hx0) one_ne_zero (by rw [P.ord_one]; omega),
    P.ord_one]; omega

private theorem ord_eq_of_sub_mem_of_ord_neg {K F : Type*} [Field K] [Field F] [Algebra K F]
    {P : Place K F} {x t : F} (ht0 : t ≠ 0) (ht : P.ord t < 0) (hmem : x - t ∈ P.integers) :
    P.ord x = P.ord t := by
  rcases eq_or_ne (x - t) 0 with hd0 | hdne
  · rw [sub_eq_zero.mp hd0]
  · have hnn := P.mem_integers_iff_ord_nonneg.mp hmem
    rw [show x = (x - t) + t by ring, P.ord_add_eq_min_of_ord_ne hdne ht0 (by omega)]; omega

private noncomputable def restrictStep {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P' : Place K (fullField K r (n + 1))) :
    Place K (fullField K r n) :=
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  let _ := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
  P'.restrict K (fullField K r n)

private noncomputable def ramificationIdxStep {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P' : Place K (fullField K r (n + 1))) : ℕ :=
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
  Place.ramificationIdx (fullField K r n) P'

private theorem ord_restrictStep_gen {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P' : Place K (fullField K r (n + 1)))
    (j : Fin (n + 1)) : P'.ord (gen K r (n + 1) j.castSucc) =
      (ramificationIdxStep hr P' : ℤ) * (restrictStep hr P').ord (gen K r n j) := by
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  rw [show j.castSucc = Fin.castLE (Nat.succ_le_succ (Nat.le_succ n)) j from rfl,
    ← gen_castSucc K (Nat.le_succ n) j]
  exact Place.ord_algebraMap_restrict K (fullField K r n) P' (gen K r n j)

private theorem finite_setOf_restrictStep_eq {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P : Place K (fullField K r n)) :
    {P' : Place K (fullField K r (n + 1)) | restrictStep hr P' = P}.Finite := by
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_finiteDimensional_succ K hr n
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  exact Place.finite_setOf_restrict_eq K (fullField K r n) P

private theorem sum_degree_fibre_eq_mul_of_ramificationIdx_eq_one {K : Type u} [Field K]
    [Fintype K] {r : ℕ} (hr : Fintype.card K = r ^ 2) {n : ℕ}
    (P : Place K (fullField K r n)) (hram : ∀ P' : Place K (fullField K r (n + 1)),
      restrictStep hr P' = P → ramificationIdxStep hr P' = 1) :
    ∑ P' ∈ (finite_setOf_restrictStep_eq hr P).toFinset, P'.degree = r * P.degree := by
  classical
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_finiteDimensional_succ K hr n
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  have hdeg := Divisor.degree_conorm_of_finrank_eq_one K (fullField K r (n + 1))
    (fullField_isFunctionField K hr n) (Module.finrank_self K) (WeilDivisor.ofPoint P)
  rw [Divisor.conorm_ofPoint, Divisor.degree_eq_weightedDegree,
    WeilDivisor.weightedDegree_ofFinsetWithMultiplicity, fullField_succ_finrank K hr n,
    Divisor.degree_ofPoint] at hdeg
  exact_mod_cast (by
    rw [Nat.cast_mul, ← hdeg]
    refine Finset.sum_congr (by
      ext P'; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; rfl) fun P' hP' ↦ ?_
    change (P'.degree : ℤ) = (ramificationIdxStep hr P' : ℤ) * (P'.degree : ℤ)
    rw [hram P' ((Set.Finite.mem_toFinset _).mp hP'), Nat.cast_one, one_mul] :
    (∑ P' ∈ (finite_setOf_restrictStep_eq hr P).toFinset, (P'.degree : ℤ)) =
      ((r * P.degree : ℕ) : ℤ))

private theorem step_unram_and_gen_last_sub_mem {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P' : Place K (fullField K r (n + 1)))
    (w : fullField K r n) (hw : stepRHS K r n - (w ^ r + w) ∈ (restrictStep hr P').integers) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    ramificationIdxStep hr P' = 1 ∧ gen K r (n + 1) (Fin.last (n + 1)) -
      algebraMap (fullField K r n) (fullField K r (n + 1)) w ∈ P'.integers := by
  classical
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_finiteDimensional_succ K hr n
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  have := fullField_isSeparable_succ K hr n
  have hr2 := two_le_of_card_eq_sq hr; let V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  refine ⟨Place.ramificationIdx_eq_one_of_exists_sub_aeval_additivePolynomial_mem_integers
    K (fullField K r n) V (isAlgebraic_fullFieldTraceKernel K hr n) (adjoin_gen_eq_top K r n)
    (step_aeval hr n) ⟨w, by
      rwa [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X]⟩, ?_⟩
  have haev : aeval (gen K r (n + 1) (Fin.last (n + 1)) -
      algebraMap (fullField K r n) (fullField K r (n + 1)) w) (X ^ r + X : K[X]) =
      algebraMap (fullField K r n) (fullField K r (n + 1)) (stepRHS K r n - (w ^ r + w)) := by
    have h := AddSubgroup.aeval_additivePolynomial_sub V (gen K r (n + 1) (Fin.last (n + 1)))
      (algebraMap (fullField K r n) (fullField K r (n + 1)) w)
    rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X, map_add,
      map_pow, aeval_X, gen_succ_eq K hr2 n, aeval_algebraMap_apply, map_add, map_pow, aeval_X,
      ← map_sub] at h
    rw [map_add, map_pow, aeval_X]; exact h
  have hnat : (X ^ r + X : K[X]).natDegree ≠ 0 := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X, degree_X_pow]; exact_mod_cast
      (by omega : 1 < r)), natDegree_X_pow]; omega
  exact P'.mem_integers_of_aeval_mem_integers hnat
    (haev ▸ (Place.mem_integers_restrict_iff K (fullField K r n) (P' := P') _).mp hw)

end AlgebraAndPlaceHelpers

section CaseClassification

open TauCeti (Place)

private def IsCase1 (K : Type u) [Field K] (r n : ℕ) (P : Place K (fullField K r n)) : Prop :=
  P.ord (gen K r n 0) = 0 ∧ P.ord (gen K r n 0 ^ (r - 1) + 1) = 0

private def IsCase2 (K : Type u) [Field K] (r n : ℕ) (P : Place K (fullField K r n)) : Prop :=
  P.ord (stepRHS K r n) = -1

private def IsCase3 (K : Type u) [Field K] (r n : ℕ) (P : Place K (fullField K r n)) : Prop :=
  P.degree = 1 ∧ ∀ j : Fin (n + 1), P.ord (gen K r n j) = (r ^ j.1 : ℤ)

private def IsCase4At {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n k : ℕ) (P : Place K (fullField K r n)) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ n < 2 * k ∧
    (∀ j : Fin (n + 1), j.1 < k → P.ord (gen K r n j) = (r ^ j.1 : ℤ)) ∧
    ∃ v : traceKernel K hr, v.1 ≠ 0 ∧
      (∀ hkn : k ≤ n, P.ord (gen K r n ⟨k, Nat.lt_succ_of_le hkn⟩ -
        algebraMap K (fullField K r n) v.1) = (r ^ k : ℤ)) ∧
      ∀ hlt : k < n, gen K r n (Fin.last n) -
        (-algebraMap K (fullField K r n) (v.1 ^ 2) / gen K r n ⟨2 * k - n, by omega⟩) ∈
        P.integers

private theorem ord_stepRHS_eq_neg_one_of_ord_gen_last_eq_neg_one {K : Type u} [Field K]
    {r : ℕ} (hr : 2 ≤ r) {n : ℕ} {P : Place K (fullField K r n)}
    (hx : P.ord (gen K r n (Fin.last n)) = -1) : IsCase2 K r n P := by
  set x := gen K r n (Fin.last n)
  have hden := ord_add_one_of_ord_neg hr (gen_ne_zero hr _) (by rw [hx]; omega)
  change P.ord (x ^ r / (x ^ (r - 1) + 1)) = -1
  rw [P.ord_div (pow_ne_zero r (gen_ne_zero hr _)) (gen_pow_sub_one_add_one_ne_zero hr _),
    P.ord_pow, hden, hx]; omega

private theorem isCase1_forall_ord_eq_zero {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r)
    {n : ℕ} {P : Place K (fullField K r n)} (h1 : IsCase1 K r n P) :
    ∀ j : ℕ, (hj : j < n + 1) →
      P.ord (gen K r n ⟨j, hj⟩) = 0 ∧ P.ord (gen K r n ⟨j, hj⟩ ^ (r - 1) + 1) = 0
  | 0, _ => h1
  | j + 1, hj => by
    have ih := isCase1_forall_ord_eq_zero hr h1 j (Nat.lt_of_succ_lt hj)
    set y := gen K r n ⟨j + 1, hj⟩; have hy0 : y ≠ 0 := gen_ne_zero hr _
    have hu_ord : P.ord (y ^ r + y) = 0 := by
      rw [gen_step_eq (K := K) hr (Nat.lt_succ_iff.mp hj), P.ord_div
        (pow_ne_zero r (gen_ne_zero hr _)) (gen_pow_sub_one_add_one_ne_zero hr _),
        P.ord_pow, ih.1, ih.2, mul_zero, sub_zero]
    have hy_ord : P.ord y = 0 := by
      have hr2Z : (2 : ℤ) ≤ r := by exact_mod_cast hr
      by_contra hne0
      have hne : P.ord (y ^ r) ≠ P.ord y := by
        rw [P.ord_pow]; intro h; rcases lt_or_gt_of_ne hne0 with h1 | h1 <;> nlinarith
      rw [P.ord_add_eq_min_of_ord_ne (pow_ne_zero r hy0) hy0 hne, P.ord_pow] at hu_ord
      rcases lt_or_gt_of_ne hne0 with hlt | hgt <;>
        [rw [min_eq_left (by nlinarith)] at hu_ord;
         rw [min_eq_right (by nlinarith)] at hu_ord] <;> nlinarith
    rw [pow_add_self_eq_mul y (by omega), P.ord_mul hy0 (gen_pow_sub_one_add_one_ne_zero hr _),
      hy_ord, zero_add] at hu_ord; exact ⟨hy_ord, hu_ord⟩

private theorem isCase1_stepRHS_mem {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r)
    {n : ℕ} {P : Place K (fullField K r n)} (h1 : IsCase1 K r n P) :
    stepRHS K r n ∈ P.integers := by
  have hlast := isCase1_forall_ord_eq_zero hr h1 n (Nat.lt_succ_self n)
  rw [Place.mem_integers_iff_ord_nonneg, stepRHS, show Fin.last n = ⟨n, Nat.lt_succ_self n⟩ from
    rfl, P.ord_div (pow_ne_zero r (gen_ne_zero hr _)) (gen_pow_sub_one_add_one_ne_zero hr _),
    P.ord_pow, hlast.1, hlast.2]; simp

private theorem isCase3_stepRHS_ord {K : Type u} [Field K] {r : ℕ} (hr : 2 ≤ r)
    {n : ℕ} {P : Place K (fullField K r n)} (h3 : IsCase3 K r n P) :
    P.ord (stepRHS K r n) = (r ^ (n + 1) : ℤ) := by
  set x := gen K r n (Fin.last n)
  have hx : P.ord x = (r ^ n : ℤ) := by simpa [x] using h3.2 (Fin.last n)
  have hden := ord_add_one_of_ord_pos hr (gen_ne_zero hr _)
    (by rw [hx]; exact_mod_cast pow_pos (by omega : 0 < r) n)
  rw [stepRHS, P.ord_div (pow_ne_zero r (gen_ne_zero hr _))
    (gen_pow_sub_one_add_one_ne_zero hr _), P.ord_pow, hx, hden, sub_zero, pow_succ' (r : ℤ) n]

private theorem isCase4At_ord_k {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n k : ℕ} {P : Place K (fullField K r n)}
    (h4 : IsCase4At hr n k P) :
    1 ≤ k ∧ k ≤ n ∧ n < 2 * k ∧
      ∀ hkn : k ≤ n, P.ord (gen K r n ⟨k, Nat.lt_succ_of_le hkn⟩) = 0 := by
  have hr2 := two_le_of_card_eq_sq hr; obtain ⟨hk1, hkn, hn2k, -, v, hv0, hvord, -⟩ := h4
  refine ⟨hk1, hkn, hn2k, fun hkn' ↦ ?_⟩
  set x := gen K r n ⟨k, Nat.lt_succ_of_le hkn'⟩; set c := algebraMap K (fullField K r n) v.1
  have hpos : 0 < P.ord (x - c) := by
    rw [hvord hkn']; exact_mod_cast pow_pos (by omega : 0 < r) k
  have hxd0 : x - c ≠ 0 := gen_sub_algebraMap_ne_zero hr2 _ v.1
  rw [show x = (x - c) + c by ring, P.ord_add_eq_min_of_ord_ne hxd0
    ((_root_.map_ne_zero _).mpr hv0) (by rw [P.ord_algebraMap]; omega), P.ord_algebraMap]; omega

private theorem isCase4At_ord_gen_last_of_lt {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n k : ℕ} {P : Place K (fullField K r n)}
    (h4 : IsCase4At hr n k P) (hlt : k < n) :
    P.ord (gen K r n (Fin.last n)) = -(r ^ (2 * k - n) : ℤ) := by
  have hr2 := two_le_of_card_eq_sq hr
  obtain ⟨hk1, -, hn2k, hlt_ord, v, hv0, -, htail⟩ := h4; set m := 2 * k - n
  have hvc0 : -algebraMap K (fullField K r n) (v.1 ^ 2) ≠ 0 :=
    neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hv0))
  have ht_ord : P.ord (-algebraMap K (fullField K r n) (v.1 ^ 2) / gen K r n ⟨m, by omega⟩) =
      -(r ^ m : ℤ) := by
    rw [P.ord_div hvc0 (gen_ne_zero hr2 _), P.ord_neg, P.ord_algebraMap,
      hlt_ord ⟨m, by omega⟩ (by dsimp [m]; omega), zero_sub]
  exact (ord_eq_of_sub_mem_of_ord_neg (div_ne_zero hvc0 (gen_ne_zero hr2 _))
    (ht_ord ▸ neg_lt_zero.mpr (by exact_mod_cast pow_pos (by omega : 0 < r) m))
    (htail hlt)).trans ht_ord

private theorem isCase4At_eq_sum_ord {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} {P : Place K (fullField K r n)}
    {v : traceKernel K hr} (hvord : P.ord (gen K r n (Fin.last n) -
      algebraMap K (fullField K r n) v.1) = (r ^ n : ℤ)) :
    let x := gen K r n (Fin.last n); let vc := algebraMap K (fullField K r n) v.1
    let δ := x - vc
    x ^ r = -vc + δ ^ r ∧ x ^ r + x = δ * (δ ^ (r - 1) + 1) ∧
      P.ord (x ^ r + x) = (r ^ n : ℤ) := by
  have hr2 := two_le_of_card_eq_sq hr
  set x := gen K r n (Fin.last n); set vc := algebraMap K (fullField K r n) v.1; set δ := x - vc
  have hδ0 : δ ≠ 0 := gen_sub_algebraMap_ne_zero hr2 _ v.1
  obtain ⟨p, m, hp, hchar, -, hr_eq⟩ := exists_charP_prime_pow_of_card_eq_sq hr
  have : CharP K p := hchar; have : ExpChar K p := ExpChar.prime hp
  have : ExpChar (fullField K r n) p :=
    expChar_of_injective_algebraMap (algebraMap K (fullField K r n)).injective p
  have hvr : vc ^ r = -vc := by
    have hv1 := congrArg (algebraMap K (fullField K r n)) ((mem_traceKernel_iff hr v.1).mp v.2)
    simp only [map_add, map_pow, map_zero] at hv1; exact eq_neg_of_add_eq_zero_left hv1
  have hxr : x ^ r = -vc + δ ^ r := by
    have h := add_pow_expChar_pow vc δ p m; rw [← hr_eq] at h
    rw [show x = vc + δ by dsimp only [δ]; ring, h, hvr]
  have h1 : x ^ r + x = δ ^ r + δ := by rw [hxr]; dsimp only [δ]; ring
  have hδ_ne : P.ord (δ ^ r) ≠ P.ord δ := by
    rw [P.ord_pow, hvord]; have hr2Z : (2 : ℤ) ≤ r := Int.ofNat_le.mpr hr2
    have hpos : (0 : ℤ) < (r ^ n : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < r) n
    nlinarith
  refine ⟨hxr, by rw [h1, pow_add_self_eq_mul δ (by omega)], ?_⟩
  rw [h1, P.ord_add_eq_min_of_ord_ne (pow_ne_zero r hδ0) hδ0 hδ_ne, P.ord_pow, hvord]
  exact min_eq_right
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ r)))

private theorem isCase4At_ord_stepRHS_neg_two_le {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n k : ℕ} {P : Place K (fullField K r n)}
    (h4 : IsCase4At hr n k P) : P.ord (stepRHS K r n) ≤ -2 := by
  have hr2 := two_le_of_card_eq_sq hr; have h4' := h4
  obtain ⟨hk1, hkn, hn2k, -, v, hv0, hvord, -⟩ := h4
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · have hxk : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (k + 1)) = Fin.last k := rfl
    obtain ⟨-, -, hord_sum⟩ := isCase4At_eq_sum_ord hr (by simpa [hxk] using hvord hkn)
    have hord_x := (isCase4At_ord_k hr h4').2.2.2 hkn; rw [hxk] at hord_x
    rw [pow_add_self_eq_mul (gen K r k (Fin.last k)) (by omega), P.ord_mul (gen_ne_zero hr2 _)
      (gen_pow_sub_one_add_one_ne_zero hr2 _), hord_x, zero_add] at hord_sum
    rw [stepRHS, P.ord_div (pow_ne_zero r (gen_ne_zero hr2 _))
      (gen_pow_sub_one_add_one_ne_zero hr2 _), P.ord_pow, hord_x, hord_sum]
    linarith [show (2 : ℤ) ≤ r ^ k from
      Int.ofNat_le.mpr (le_trans hr2 (Nat.le_self_pow (by omega : k ≠ 0) r))]
  · have hord_xn := isCase4At_ord_gen_last_of_lt hr h4' hkn_lt; set m := 2 * k - n
    have hden := ord_add_one_of_ord_neg hr2 (gen_ne_zero hr2 _)
      (hord_xn ▸ neg_lt_zero.mpr (by exact_mod_cast pow_pos (by omega : 0 < r) m))
    rw [stepRHS, P.ord_div (pow_ne_zero r (gen_ne_zero hr2 _))
      (gen_pow_sub_one_add_one_ne_zero hr2 _), P.ord_pow, hden, hord_xn,
      show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 from by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r)]
    linarith [show (2 : ℤ) ≤ r ^ m from
      Int.ofNat_le.mpr (le_trans hr2 (Nat.le_self_pow (by omega : m ≠ 0) r))]

private theorem cases_disjoint_at_level {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) (P : Place K (fullField K r n)) :
    (IsCase1 K r n P → ¬IsCase2 K r n P ∧ ¬IsCase3 K r n P ∧ ∀ k, ¬IsCase4At hr n k P) ∧
    (IsCase2 K r n P → ¬IsCase3 K r n P ∧ ∀ k, ¬IsCase4At hr n k P) ∧
    (IsCase3 K r n P → ∀ k, ¬IsCase4At hr n k P) ∧
    (∀ k₁ k₂, IsCase4At hr n k₁ P → IsCase4At hr n k₂ P → k₁ = k₂) := by
  have hr2 := two_le_of_card_eq_sq hr
  have hnotlt {a b : ℕ} (ha : IsCase4At hr n a P) (hb : IsCase4At hr n b P) (hlt : a < b) :
      False := by
    obtain ⟨-, hna, -, h0⟩ := isCase4At_ord_k hr ha
    have hk := hb.2.2.2.1 ⟨a, by omega⟩ hlt; change P.ord (gen K r n ⟨a, _⟩) = _ at hk
    rw [h0 hna] at hk; exact (pow_pos (by omega : 0 < r) a).ne' (by exact_mod_cast hk.symm)
  refine ⟨fun h1 ↦ ⟨fun h2 ↦ ?_, fun h3 ↦ ?_, fun k hk ↦ ?_⟩,
    fun h2 ↦ ⟨fun h3 ↦ ?_, fun k hk ↦ ?_⟩, fun h3 k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · have := P.mem_integers_iff_ord_nonneg.mp (isCase1_stepRHS_mem hr2 h1)
    change P.ord (stepRHS K r n) = -1 at h2; omega
  · have h0 := h3.2 0; rw [h1.1] at h0; simp at h0
  · obtain ⟨hk1, -, -, hlt, -⟩ := hk; have h0 := hlt 0 hk1; rw [h1.1] at h0; simp at h0
  · have hs := isCase3_stepRHS_ord hr2 h3; change P.ord (stepRHS K r n) = -1 at h2
    have : (0 : ℤ) < (r ^ (n + 1) : ℤ) := by exact_mod_cast pow_pos (by omega : 0 < r) (n + 1)
    omega
  · have := isCase4At_ord_stepRHS_neg_two_le hr hk; change P.ord (stepRHS K r n) = -1 at h2; omega
  · obtain ⟨-, hkn, -, h0⟩ := isCase4At_ord_k hr hk
    have h3k := h3.2 ⟨k, Nat.lt_succ_of_le hkn⟩; dsimp only at h3k; rw [h0 hkn] at h3k
    exact (pow_pos (by omega : 0 < r) k).ne' (by exact_mod_cast h3k.symm)
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    exacts [hnotlt hk₁ hk₂ hlt, hnotlt hk₂ hk₁ hgt]

private theorem isCase4At_reduced_mem {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n k : ℕ} {P : Place K (fullField K r n)}
    (h4 : IsCase4At hr n k P) :
    ∃ v : traceKernel K hr, v.1 ≠ 0 ∧ P.ord (gen K r n ⟨k, Nat.lt_succ_of_le h4.2.1⟩ -
      algebraMap K (fullField K r n) v.1) = (r ^ k : ℤ) ∧
      ∃ (hm : 2 * k - 1 - n < n + 1),
        let w : fullField K r n :=
          -algebraMap K (fullField K r n) (v.1 ^ 2) / gen K r n ⟨2 * k - 1 - n, hm⟩
        stepRHS K r n - (w ^ r + w) ∈ P.integers := by
  have hr2 := two_le_of_card_eq_sq hr; have h4' := h4
  obtain ⟨hk1, hkn, hn2k, hlt, v, hv0, hvord, htail⟩ := h4
  refine ⟨v, hv0, hvord hkn, by omega, ?_⟩; dsimp only; set m := 2 * k - 1 - n
  have hm0 : m < n + 1 := by dsimp [m]; omega
  have hm1 : m + 1 < n + 1 := by dsimp [m]; omega
  set xm := gen K r n ⟨m, hm0⟩; set xm1 := gen K r n ⟨m + 1, hm1⟩
  set V := algebraMap K (fullField K r n) v.1; set V2 := algebraMap K (fullField K r n) (v.1 ^ 2)
  set w := -V2 / xm
  have hxm0 : xm ≠ 0 := gen_ne_zero hr2 _; have hxm10 : xm1 ≠ 0 := gen_ne_zero hr2 _
  have hV2_pow : (-V2) ^ r = -V2 := by
    rw [show -V2 = algebraMap K (fullField K r n) (-v.1 ^ 2) by simp [V2], ← map_pow,
      neg_sq_pow_eq_neg_sq hr ((mem_traceKernel_iff hr v.1).mp v.2)]
  have hwr : w ^ r + w = -V2 / (xm1 ^ r + xm1) := by
    have hstep := gen_step_eq (K := K) hr2 (by dsimp [m]; omega : m + 1 ≤ n)
    change xm1 ^ r + xm1 = xm ^ r / (xm ^ (r - 1) + 1) at hstep
    dsimp only [w]; rw [div_pow, hV2_pow, hstep]
    field_simp [hxm0, gen_pow_sub_one_add_one_ne_zero hr2 ⟨m, hm0⟩]
    rw [pow_eq_mul_pow_sub_one xm (by omega)]; ring
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · set x := gen K r k (Fin.last k); set δ := x - V
    have hx0 : x ≠ 0 := gen_ne_zero hr2 _
    have hδ0 : δ ≠ 0 := gen_sub_algebraMap_ne_zero hr2 _ v.1
    have hδ_ord : P.ord δ = (r ^ k : ℤ) := by
      simpa [δ, x, V, show (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (k + 1)) = Fin.last k from rfl]
        using hvord hkn
    obtain ⟨hxr, hx_pow_add, -⟩ := isCase4At_eq_sum_ord hr hδ_ord
    have hdiff_eq : stepRHS K r k - (w ^ r + w) =
        (-V + V * δ ^ (r - 1) + δ ^ r) / (δ ^ (r - 1) + 1) := by
      rw [hwr, show xm1 = x from congrArg (gen K r k) (Fin.ext (by dsimp [m]; omega))]
      change x ^ r / (x ^ (r - 1) + 1) - -V2 / (x ^ r + x) = _
      rw [neg_div, sub_neg_eq_add, show x ^ r / (x ^ (r - 1) + 1) = x ^ (r + 1) / (x ^ r + x) by
          rw [pow_succ', pow_add_self_eq_mul x (by omega), mul_div_mul_left _ _ hx0], ← add_div,
        show x ^ (r + 1) + V2 = δ * (-V + V * δ ^ (r - 1) + δ ^ r) by
          rw [show V2 = V ^ 2 by simp [V2, V], pow_succ, hxr,
            show x = V + δ by dsimp [δ]; ring, pow_eq_mul_pow_sub_one δ (by omega)]; ring,
        hx_pow_add, mul_div_mul_left _ _ hδ0]
    have hδ_pos : (0 : ℤ) < P.ord δ := hδ_ord ▸ by exact_mod_cast pow_pos (by omega : 0 < r) k
    have hδm := P.mem_integers_iff_ord_nonneg.mpr hδ_pos.le
    have hVm := P.algebraMap_mem_integers v.1
    rw [hdiff_eq, div_eq_mul_inv]
    exact mul_mem (add_mem (add_mem (neg_mem hVm) (mul_mem hVm (pow_mem hδm _))) (pow_mem hδm _))
      (P.mem_integers_iff_ord_nonneg.mpr
        (by rw [P.ord_inv, ord_add_one_of_ord_pos hr2 hδ0 hδ_pos, neg_zero]))
  · set x := gen K r n (Fin.last n); have hx_ne : x ≠ 0 := gen_ne_zero hr2 _
    have hx_den_ne := gen_pow_sub_one_add_one_ne_zero (K := K) hr2 (Fin.last n)
    have hxm1_den0 := gen_pow_sub_one_add_one_ne_zero (K := K) hr2 ⟨m + 1, hm1⟩
    have htail_mem := htail hkn_lt
    rw [show (⟨2 * k - n, by omega⟩ : Fin (n + 1)) = ⟨m + 1, hm1⟩ from
      Fin.ext (by dsimp [m]; omega)] at htail_mem
    have hord_x : P.ord x = -(r ^ (m + 1) : ℤ) := by
      rw [isCase4At_ord_gen_last_of_lt hr h4' hkn_lt]; congr 2; dsimp [m]; omega
    have hpos_r : (0 : ℤ) < (r ^ (m + 1) : ℤ) := by
      exact_mod_cast pow_pos (by omega : 0 < r) (m + 1)
    have hux_mem : stepRHS K r n - x ∈ P.integers := by
      have hden_ord := ord_add_one_of_ord_neg hr2 hx_ne (hord_x ▸ neg_lt_zero.mpr hpos_r)
      rw [show stepRHS K r n - x = -x / (x ^ (r - 1) + 1) by
          change x ^ r / (x ^ (r - 1) + 1) - x = -x / (x ^ (r - 1) + 1)
          rw [eq_div_iff hx_den_ne, sub_mul, div_mul_cancel₀ _ hx_den_ne,
            (pow_add_self_eq_mul x (by omega)).symm]; ring,
        Place.mem_integers_iff_ord_nonneg, P.ord_div (neg_ne_zero.mpr hx_ne) hx_den_ne, P.ord_neg,
        hden_ord, hord_x, show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 from
          by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ r)]
      have h2r : (2 : ℤ) ≤ r := Int.ofNat_le.mpr hr2; nlinarith
    have htail_diff_mem : (-V2 / xm1) - (w ^ r + w) ∈ P.integers := by
      have hxm1_pos : 0 < P.ord xm1 := (hlt ⟨m + 1, hm1⟩ (by dsimp [m]; omega)).symm ▸ hpos_r
      rw [show (-V2 / xm1) - (w ^ r + w) = -V2 * xm1 ^ (r - 2) / (xm1 ^ (r - 1) + 1) by
          rw [hwr, pow_add_self_eq_mul xm1 (by omega)]; nth_rw 2 [neg_div]
          rw [sub_neg_eq_add, show -V2 / xm1 = (-V2 * (xm1 ^ (r - 1) + 1)) /
              (xm1 * (xm1 ^ (r - 1) + 1)) from (mul_div_mul_right _ _ hxm1_den0).symm, ← add_div,
            show -V2 * (xm1 ^ (r - 1) + 1) + V2 = xm1 * (-V2 * xm1 ^ (r - 2)) by
              rw [show xm1 ^ (r - 1) = xm1 * xm1 ^ (r - 2) by
                rw [← pow_succ', show r - 2 + 1 = r - 1 by omega]]; ring,
            mul_div_mul_left _ _ hxm10], div_eq_mul_inv]
      exact mul_mem (mul_mem (neg_mem (P.algebraMap_mem_integers (v.1 ^ 2)))
        (pow_mem (P.mem_integers_iff_ord_nonneg.mpr hxm1_pos.le) _))
        (P.mem_integers_iff_ord_nonneg.mpr
          (by rw [P.ord_inv, ord_add_one_of_ord_pos hr2 hxm10 hxm1_pos, neg_zero]))
    rw [show stepRHS K r n - (w ^ r + w) =
      (stepRHS K r n - x) + (x - (-V2 / xm1)) + ((-V2 / xm1) - (w ^ r + w)) by ring]
    exact add_mem (add_mem hux_mem htail_mem) htail_diff_mem

end CaseClassification

section FibreSplittingAndBaseCase

open TauCeti (Place)
open IsLocalRing (residue)

private theorem case3_fibre_splitting {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} {P : Place K (fullField K r n)}
    (h3 : IsCase3 K r n P) :
    ∃ Q : traceKernel K hr → Place K (fullField K r (n + 1)), Function.Injective Q ∧
      Set.range Q = {P' : Place K (fullField K r (n + 1)) | restrictStep hr P' = P} ∧
      (∀ v : traceKernel K hr, (Q v).degree = 1) ∧ IsCase3 K r (n + 1) (Q 0) ∧
      ∀ v : traceKernel K hr, v ≠ 0 → IsCase4At hr (n + 1) (n + 1) (Q v) := by
  classical
  have hr2 := two_le_of_card_eq_sq hr; let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_finiteDimensional_succ K hr n
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  set y := gen K r (n + 1) (Fin.last (n + 1)); set u := stepRHS K r n
  have hu_pos : 0 < P.ord u :=
    (isCase3_stepRHS_ord hr2 h3).symm ▸ by exact_mod_cast pow_pos (by omega : 0 < r) (n + 1)
  set φ : P.integers[X] := X ^ r + X - C ⟨u, P.mem_integers_iff_ord_nonneg.mpr hu_pos.le⟩
  have hφ_min : φ.map (algebraMap P.integers (fullField K r n)) =
      minpoly (fullField K r n) y := by
    rw [minpoly_gen_succ K hr n]; simp [φ, u, stepRHS, ValuationSubring.algebraMap_apply]
  have hres_u : residue P.integers ⟨u, P.mem_integers_iff_ord_nonneg.mpr hu_pos.le⟩ = 0 :=
    (P.residue_eq_zero_iff_ord_pos (stepRHS_ne_zero hr2 n)).mpr hu_pos
  have hφ_red : φ.map (residue P.integers) = X ^ r + X := by simp [φ, hres_u]
  have hg_step (v : traceKernel K hr) : ∃ P' : Place K (fullField K r (n + 1)),
      restrictStep hr P' = P ∧
        P'.valuation (y - algebraMap K (fullField K r (n + 1)) v.1) < 1 := by
    set g : P.integers[X] := X - C (algebraMap K P.integers v.1)
    have hg_map : g.map (residue P.integers) = X - C (algebraMap K P.ResidueField v.1) := by
      simp [g, IsScalarTower.algebraMap_apply K P.integers P.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    obtain ⟨P', hP'res, hP'val, -⟩ := Place.exists_restrict_eq_of_irreducible_map_residue
      (k' := K) (fullField_isFunctionField K hr n) P y hφ_min
      (hg_map ▸ irreducible_X_sub_C _) (by
        rw [hφ_red, hg_map, dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, eval_X, ← map_pow,
          ← map_add, (mem_traceKernel_iff hr v.1).mp v.2, map_zero])
    exact ⟨P', hP'res,
      by rwa [map_sub, Place.integersEval_X, Place.integersEval_algebraMap] at hP'val⟩
  choose Q hQres hQval using hg_step
  have hQinj : Function.Injective Q := fun v w hvw ↦ Subtype.ext
    (Place.eq_of_valuation_sub_lt_one (P := Q v) (hQval v) (hvw ▸ hQval w))
  have hrange : Set.range Q = {P' | restrictStep hr P' = P} := by
    simpa [restrictStep] using Place.image_eq_setOf_restrict_eq (k' := K)
      (F' := fullField K r (n + 1)) K (fullField K r n) Q (s := Finset.univ)
      (fun v _ ↦ hQres v) hQinj.injOn
      (by rw [Finset.card_univ, card_traceKernel hr, fullField_succ_finrank K hr n])
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank (k' := K)
    (F' := fullField K r (n + 1)) K (fullField K r n) P (Finset.univ.image Q) fun P' hP' ↦ by
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP'; exact hQres v
  rw [Finset.sum_image (fun v _ w _ h ↦ hQinj h), fullField_succ_finrank K hr n] at hsum
  have hle : ∀ v ∈ (Finset.univ : Finset (traceKernel K hr)),
      1 ≤ Place.ramificationIdx (fullField K r n) (Q v) *
        Place.relativeDegree K (fullField K r n) (Q v) := fun v _ ↦
    Nat.mul_pos (Place.ramificationIdx_pos _ _) (Place.one_le_relativeDegree K _ _)
  have h_one (v : traceKernel K hr) : Place.ramificationIdx (fullField K r n) (Q v) *
      Place.relativeDegree K (fullField K r n) (Q v) = 1 :=
    ((Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle)
      (hsum.trans_eq (by rw [Finset.sum_const, Finset.card_univ, card_traceKernel hr,
        smul_eq_mul, mul_one]))) v (Finset.mem_univ v)).symm
  have hram (v) : ramificationIdxStep hr (Q v) = 1 := Nat.eq_one_of_mul_eq_one_right (h_one v)
  have hdeg (v) : (Q v).degree = 1 := by
    have hmul := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict (k' := K)
      (F' := fullField K r (n + 1)) K (fullField K r n) (Q v)
    change Module.finrank K K * (Q v).degree =
      Place.relativeDegree K (fullField K r n) (Q v) * (restrictStep hr (Q v)).degree at hmul
    rw [Module.finrank_self, one_mul, Nat.eq_one_of_mul_eq_one_left (h_one v), hQres v, h3.1,
      mul_one] at hmul; exact hmul
  have hord_diff (v : traceKernel K hr) :
      (Q v).ord (y - algebraMap K (fullField K r (n + 1)) v.1) = (r ^ (n + 1) : ℤ) := by
    have hprod : ∏ w : traceKernel K hr, (y - algebraMap K (fullField K r (n + 1)) w.1) =
        algebraMap (fullField K r n) (fullField K r (n + 1)) u := by
      have ha : aeval y (traceKernel K hr).additivePolynomial = y ^ r + y := by
        rw [additivePolynomial_traceKernel hr, map_add, map_pow, aeval_X]
      rw [AddSubgroup.aeval_additivePolynomial] at ha; exact ha.trans (gen_succ_eq K hr2 n)
    have hord_rhs : (Q v).ord (algebraMap (fullField K r n) (fullField K r (n + 1)) u) =
        (r ^ (n + 1) : ℤ) := by
      rw [Place.ord_algebraMap_restrict K (fullField K r n) (Q v) u]
      change (ramificationIdxStep hr (Q v) : ℤ) * (restrictStep hr (Q v)).ord u = _
      rw [hram v, Nat.cast_one, one_mul, hQres v, isCase3_stepRHS_ord hr2 h3]
    rw [← hord_rhs, ← hprod, (Q v).ord_prod _ fun w _ ↦ gen_sub_algebraMap_ne_zero hr2 _ w.1,
      Finset.sum_eq_single v _ fun h ↦ absurd (Finset.mem_univ v) h]
    intro w _ hwv
    have hpos_v : 0 < (Q v).ord (y - algebraMap K (fullField K r (n + 1)) v.1) :=
      ((Q v).valuation_lt_one_iff_ord_pos (gen_sub_algebraMap_ne_zero hr2 _ v.1)).mp (hQval v)
    rw [show y - algebraMap K (fullField K r (n + 1)) w.1 =
        (y - algebraMap K (fullField K r (n + 1)) v.1) +
          algebraMap K (fullField K r (n + 1)) (v.1 - w.1) by rw [map_sub]; ring,
      (Q v).ord_add_eq_min_of_ord_ne (gen_sub_algebraMap_ne_zero hr2 _ v.1)
        ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr fun h ↦ hwv (Subtype.ext h.symm)))
        (by rw [Place.ord_algebraMap]; exact hpos_v.ne'),
      Place.ord_algebraMap, min_eq_right (by dsimp only [y] at hpos_v; exact hpos_v.le)]
  refine ⟨Q, hQinj, hrange, hdeg, ⟨hdeg 0, Fin.lastCases (by simpa [y] using hord_diff 0)
    fun j ↦ by rw [ord_restrictStep_gen hr (Q 0) j, hram 0, Nat.cast_one, one_mul, hQres 0]
               exact h3.2 j⟩, fun v hv0 ↦ ⟨by omega, le_rfl, by omega, fun j hj ↦ by
    rw [show j = (⟨j.1, hj⟩ : Fin (n + 1)).castSucc from rfl, ord_restrictStep_gen hr (Q v),
      hram v, Nat.cast_one, one_mul, hQres v]; exact h3.2 _,
    v, fun h ↦ hv0 (Subtype.ext h), fun _ ↦ hord_diff v, fun hlt ↦ by omega⟩⟩

private noncomputable def poleFinset {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) : Finset (Place K (fullField K r n)) :=
  let _ := Classical.decEq (Place K (fullField K r n))
  (Place.finite_setOf_ord_neg (fullField_isFunctionField K hr n)
    (stepRHS K r n)).toFinset.filter (fun P ↦ P.ord (stepRHS K r n) = -1)

private theorem mem_poleFinset_iff {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) (P : Place K (fullField K r n)) :
    P ∈ poleFinset hr n ↔ IsCase2 K r n P := by
  classical
  rw [poleFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨And.right, fun h ↦ ⟨by change P.ord (stepRHS K r n) < 0; rw [h]; omega, h⟩⟩

private noncomputable def case3Finset {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) : Finset (Place K (fullField K r n)) :=
  let _ := Classical.decEq (Place K (fullField K r n))
  @Finset.filter _ (IsCase3 K r n) (Classical.decPred _)
    (Place.finite_setOf_ord_pos (fullField_isFunctionField K hr n) (gen K r n 0)).toFinset

private theorem mem_case3Finset_iff {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) (P : Place K (fullField K r n)) :
    P ∈ case3Finset hr n ↔ IsCase3 K r n P := by
  classical
  rw [case3Finset, @Finset.mem_filter _ _ (Classical.decPred _), Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  exact ⟨And.right, fun h ↦ ⟨by rw [h.2 0]; norm_num, h⟩⟩

private noncomputable def case4Finset {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n k : ℕ) : Finset (Place K (fullField K r n)) :=
  let _ := Classical.decEq (Place K (fullField K r n))
  @Finset.filter _ (IsCase4At hr n k) (Classical.decPred _)
    (Place.finite_setOf_ord_pos (fullField_isFunctionField K hr n) (gen K r n 0)).toFinset

private theorem mem_case4Finset_iff {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n k : ℕ) (P : Place K (fullField K r n)) :
    P ∈ case4Finset hr n k ↔ IsCase4At hr n k P := by
  classical
  rw [case4Finset, @Finset.mem_filter _ _ (Classical.decPred _), Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  exact ⟨And.right, fun h ↦ ⟨by rw [h.2.2.2.1 0 h.1]; norm_num, h⟩⟩

private theorem zero_cases_and_sums {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    (∀ P : Place K (fullField K r 0), IsCase1 K r 0 P ∨ IsCase2 K r 0 P ∨ IsCase3 K r 0 P) ∧
    ∑ P ∈ poleFinset hr 0, P.degree = r ^ (0 / 2 + 1) ∧ ∑ P ∈ case3Finset hr 0, P.degree = 1 := by
  classical
  have hr2 := two_le_of_card_eq_sq hr; set e := fullFieldZeroEquivRatFunc K r
  set f₀ : K[X] := X ^ (r - 1) + 1
  have hlt1 : (1 : K[X]).degree < (X ^ (r - 1) : K[X]).degree := by
    rw [degree_one, degree_X_pow]; exact_mod_cast (by omega : 0 < r - 1)
  have hf₀_deg : f₀.natDegree = r - 1 :=
    (natDegree_add_eq_left_of_degree_lt hlt1).trans (natDegree_X_pow _)
  have hf₀_mon : f₀.Monic := (monic_X_pow (r - 1)).add_of_left hlt1
  have hf₀_sq : Squarefree f₀ := Polynomial.Separable.squarefree ⟨1, X, by
    have hr1 : ((r - 1 : ℕ) : K) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), natCast_eq_zero_of_card_eq_sq hr,
        Nat.cast_one, zero_sub]
    have hderiv : f₀.derivative = -(X ^ (r - 2) : K[X]) := by
      simp only [f₀, derivative_add, derivative_X_pow, derivative_one, add_zero, hr1, map_neg,
        map_one, neg_mul, one_mul, show r - 1 - 1 = r - 2 by omega]
    rw [hderiv, one_mul, mul_neg, ← pow_succ', show r - 2 + 1 = r - 1 by omega]; simp [f₀]⟩
  have hf₀_X : ¬(X : K[X]) ∣ f₀ := fun h ↦ by
    have hev := eval_eq_zero_of_dvd_of_eval_eq_zero h eval_X
    simp [f₀, zero_pow (by omega : r - 1 ≠ 0)] at hev
  have he_f₀ : e (gen K r 0 0 ^ (r - 1) + 1) = algebraMap K[X] (RatFunc K) f₀ := by
    simp [e, f₀, RatFunc.algebraMap_X]
  have he_u : e (stepRHS K r 0) = RatFunc.X ^ r / algebraMap K[X] (RatFunc K) f₀ := by
    rw [stepRHS, show (Fin.last 0 : Fin (0 + 1)) = 0 from rfl, map_div₀, map_pow,
      fullFieldZeroEquivRatFunc_gen, he_f₀]
  have hord_u (P : Place K (fullField K r 0)) : P.ord (stepRHS K r 0) =
      (P.map e).ord (RatFunc.X ^ r / algebraMap K[X] (RatFunc K) f₀) := by
    rw [← he_u, ← Place.ord_map_apply e P]
  set S_nf := (UniqueFactorizationMonoid.normalizedFactors f₀).toFinset
  have hS_mem (q : K[X]) : q ∈ S_nf ↔ Irreducible q ∧ q.Monic ∧ q ∣ f₀ :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hf₀_mon.ne_zero)
  have hS_prod : ∑ q ∈ S_nf, q.natDegree = r - 1 := by
    have hnd :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf₀_mon.ne_zero).mp hf₀_sq
    rw [← hf₀_deg, ← show ∏ q ∈ S_nf, q = f₀ from by
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
          Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hf₀_mon.ne_zero,
          hf₀_mon.normalize_eq_self],
      natDegree_prod_of_monic S_nf _ fun q hq ↦ ((hS_mem q).mp hq).2.1]
  let P_inf : Place K (fullField K r 0) := (Place.infty K).map e.symm
  let P_X : Place K (fullField K r 0) :=
    (Place.adicOfIrreducible (irreducible_X (R := K))).map e.symm
  let g_nf : S_nf → Place K (fullField K r 0) :=
    fun q ↦ (Place.adicOfIrreducible ((hS_mem q.1).mp q.2).1).map e.symm
  have hP_inf : IsCase2 K r 0 P_inf := by
    rw [IsCase2, hord_u, Place.map_map_symm,
      (Place.infty K).ord_div (pow_ne_zero r RatFunc.X_ne_zero)
        (RatFunc.algebraMap_ne_zero hf₀_mon.ne_zero), (Place.infty K).ord_pow, Place.ord_infty,
      Place.ord_infty, RatFunc.intDegree_X, RatFunc.intDegree_polynomial, hf₀_deg]; omega
  have hg_nf_case2 (q : S_nf) : IsCase2 K r 0 (g_nf q) := by
    have hq := ((hS_mem q.1).mp q.2).1
    have hqX : ¬Associated q.1 X :=
      fun h ↦ hf₀_X (h.dvd_iff_dvd_left.mp ((hS_mem q.1).mp q.2).2.2)
    rw [IsCase2, hord_u, Place.map_map_symm,
      (Place.adicOfIrreducible hq).ord_div (pow_ne_zero r RatFunc.X_ne_zero)
        (RatFunc.algebraMap_ne_zero hf₀_mon.ne_zero), (Place.adicOfIrreducible hq).ord_pow,
      Place.ord_adicOfIrreducible_X_of_not_associated hq hqX,
      Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hf₀_sq]
    simp [((hS_mem q.1).mp q.2).2.2]
  have hP_X : IsCase3 K r 0 P_X := ⟨by simp [P_X, Place.degree_map], fun j ↦ by
    rw [Fin.eq_zero j, Place.ord_map, AlgEquiv.symm_symm, fullFieldZeroEquivRatFunc_gen,
      Place.ord_adicOfIrreducible_X_self]; simp⟩
  have hsplit (P : Place K (fullField K r 0)) :
      IsCase1 K r 0 P ∨ P = P_inf ∨ P ∈ Set.range g_nf ∨ P = P_X := by
    set Q := P.map e
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible Q with hinf | ⟨q, hq, hqeq⟩
    · exact Or.inr (Or.inl (by
        dsimp only [P_inf]; rw [← hinf]; exact (Place.map_map_symm (e := e.symm) P).symm))
    · by_cases hqX : Associated q X
      · exact Or.inr (Or.inr (Or.inr (by
          dsimp only [P_X]; rw [← hqeq.trans ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq
            irreducible_X).mpr hqX)]
          exact (Place.map_map_symm (e := e.symm) P).symm)))
      · by_cases hdvd : q ∣ f₀
        · have hassoc : Associated q (q * C q.leadingCoeff⁻¹) := associated_mul_unit_right q _
            (isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hq.ne_zero)).isUnit)
          have hmem_S : q * C q.leadingCoeff⁻¹ ∈ S_nf := (hS_mem _).mpr ⟨hassoc.irreducible hq,
            monic_mul_leadingCoeff_inv hq.ne_zero, hassoc.symm.dvd.trans hdvd⟩
          refine Or.inr (Or.inr (Or.inl ⟨⟨_, hmem_S⟩, by
            dsimp only [g_nf]
            rw [← hqeq.trans ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq _).mpr hassoc)]
            exact Place.map_map_symm (e := e.symm) P⟩))
        · refine Or.inl ⟨?_, ?_⟩
          · rw [← Place.ord_map_apply e P, fullFieldZeroEquivRatFunc_gen]; change Q.ord _ = 0
            rw [hqeq, Place.ord_adicOfIrreducible_X_of_not_associated hq hqX]
          · rw [← Place.ord_map_apply e P, he_f₀]; change Q.ord _ = 0
            rw [hqeq, Place.ord_adicOfIrreducible_algebraMap_of_squarefree hq hf₀_sq,
              ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
  have hg_inj : Function.Injective g_nf := fun q₁ q₂ hq ↦ by
    have hmap := congrArg (Place.map e) hq; simp only [g_nf, Place.map_map_symm] at hmap
    exact Subtype.ext (Polynomial.eq_of_monic_of_associated ((hS_mem q₁.1).mp q₁.2).2.1
      ((hS_mem q₂.1).mp q₂.2).2.1
      ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp hmap))
  have hinf_notMem : P_inf ∉ Finset.univ.image g_nf := fun h ↦ by
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h
    have hmap := congrArg (Place.map e) hq; simp only [P_inf, g_nf, Place.map_map_symm] at hmap
    exact Place.adicOfIrreducible_ne_infty ((hS_mem q.1).mp q.2).1 hmap
  have hpole_eq : poleFinset hr 0 = insert P_inf (Finset.univ.image g_nf) := by
    ext P; rw [mem_poleFinset_iff, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun hP ↦ ?_, by rintro (rfl | ⟨q, -, rfl⟩) <;> [exact hP_inf; exact hg_nf_case2 q]⟩
    rcases hsplit P with h1 | rfl | ⟨q, rfl⟩ | rfl
    exacts [absurd hP ((cases_disjoint_at_level hr 0 P).1 h1).1, Or.inl rfl,
      Or.inr ⟨q, Finset.mem_univ _, rfl⟩,
      absurd hP_X ((cases_disjoint_at_level hr 0 P_X).2.1 hP).1]
  have hcase3_eq : case3Finset hr 0 = {P_X} := by
    ext P; rw [mem_case3Finset_iff, Finset.mem_singleton]
    refine ⟨fun h3 ↦ ?_, by rintro rfl; exact hP_X⟩
    rcases hsplit P with h1 | rfl | ⟨q, rfl⟩ | rfl
    exacts [absurd h3 ((cases_disjoint_at_level hr 0 P).1 h1).2.1,
      absurd h3 ((cases_disjoint_at_level hr 0 P_inf).2.1 hP_inf).1,
      absurd h3 ((cases_disjoint_at_level hr 0 (g_nf q)).2.1 (hg_nf_case2 q)).1, rfl]
  refine ⟨fun P ↦ ?_, ?_, ?_⟩
  · rcases hsplit P with h1 | rfl | ⟨q, rfl⟩ | rfl
    exacts [Or.inl h1, Or.inr (Or.inl hP_inf),
      Or.inr (Or.inl (hg_nf_case2 q)), Or.inr (Or.inr hP_X)]
  · rw [hpole_eq, Finset.sum_insert hinf_notMem, Place.degree_map, Place.degree_infty,
      Finset.sum_image (fun a _ b _ hab ↦ hg_inj hab), Finset.sum_congr rfl (fun q _ ↦ (by
        dsimp only [g_nf]; rw [Place.degree_map, Place.degree_adicOfIrreducible] :
        (g_nf q).degree = q.1.natDegree)),
      Finset.sum_coe_sort S_nf fun q ↦ q.natDegree, hS_prod, Nat.zero_div, zero_add, pow_one]
    omega
  · rw [hcase3_eq, Finset.sum_singleton, Place.degree_map, Place.degree_adicOfIrreducible,
      natDegree_X]

end FibreSplittingAndBaseCase

section InductivePlaceCounting

open TauCeti (Place)

private theorem case1_lift {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P' : Place K (fullField K r (n + 1)))
    (h1 : IsCase1 K r n (restrictStep hr P')) : IsCase1 K r (n + 1) P' := by
  have hr2 := two_le_of_card_eq_sq hr
  let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  have hram := (step_unram_and_gen_last_sub_mem hr P' 0 (by
    rw [zero_pow (by omega : r ≠ 0), add_zero, sub_zero]; exact isCase1_stepRHS_mem hr2 h1)).1
  have he1 := ord_restrictStep_gen hr P' (0 : Fin (n + 1))
  change P'.ord (gen K r (n + 1) 0) = _ at he1; rw [hram, Nat.cast_one, one_mul, h1.1] at he1
  have he2 := Place.ord_algebraMap_restrict K (fullField K r n) P' (gen K r n 0 ^ (r - 1) + 1)
  change P'.ord _ = (ramificationIdxStep hr P' : ℤ) * (restrictStep hr P').ord _ at he2
  rw [show algebraMap (fullField K r n) (fullField K r (n + 1)) (gen K r n 0 ^ (r - 1) + 1) =
      gen K r (n + 1) 0 ^ (r - 1) + 1 by simp [gen_castSucc],
    hram, Nat.cast_one, one_mul, h1.2] at he2; exact ⟨he1, he2⟩

private theorem case2_lift {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P' : Place K (fullField K r (n + 1)))
    (h2 : IsCase2 K r n (restrictStep hr P')) :
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    let _ := fullField_isIntegral_mono K hr (Nat.le_succ n)
    P'.IsTotallyRamified (fullField K r n) ∧
      IsCase2 K r (n + 1) P' ∧ P'.degree = (restrictStep hr P').degree := by
  classical
  have hr2 := two_le_of_card_eq_sq hr; let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_finiteDimensional_succ K hr n
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  let V := fullFieldTraceKernel K hr n
  let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
  have hord : (P'.restrict K (fullField K r n)).ord (stepRHS K r n) = -1 := h2
  have htot := Place.isTotallyRamified_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one K
    (fullField K r n) V (isAlgebraic_fullFieldTraceKernel K hr n) (adjoin_gen_eq_top K r n)
    (step_aeval hr n) (by rw [hord]; omega) (by rw [hord]; simp)
  have hy_ord := Place.ord_eq_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one K (fullField K r n)
    V (isAlgebraic_fullFieldTraceKernel K hr n) (adjoin_gen_eq_top K r n) (step_aeval hr n)
    (by rw [hord]; omega) (by rw [hord]; simp)
  have hmul := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict (k' := K)
    (F' := fullField K r (n + 1)) K (fullField K r n) P'
  rw [Module.finrank_self, one_mul, Place.relativeDegree_eq_one_of_isTotallyRamified
    (k := K) (F := fullField K r n) htot, one_mul] at hmul
  exact ⟨htot, ord_stepRHS_eq_neg_one_of_ord_gen_last_eq_neg_one hr2 (by
    change (P'.restrict K (fullField K r n)).ord (stepRHS K r n) = -1 at hord
    rw [hy_ord, hord]), hmul⟩

private theorem case4_lift {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n k : ℕ} (P' : Place K (fullField K r (n + 1)))
    (h4 : IsCase4At hr n k (restrictStep hr P')) :
    if n + 1 < 2 * k then IsCase4At hr (n + 1) k P' else IsCase2 K r (n + 1) P' := by
  have hr2 := two_le_of_card_eq_sq hr; let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isIntegral_mono K hr (Nat.le_succ n)
  have h4' := h4; obtain ⟨hk1, hkn, hn2k, hlt, -⟩ := h4
  obtain ⟨v, hv0, hvord, hm, hw⟩ := isCase4At_reduced_mem hr h4'
  obtain ⟨hram, hmem'⟩ := step_unram_and_gen_last_sub_mem hr P' _ hw
  have hlt' (j : Fin (n + 2)) (hj : j.1 < k) : P'.ord (gen K r (n + 1) j) = (r ^ j.1 : ℤ) := by
    rw [show j = (⟨j.1, by omega⟩ : Fin (n + 1)).castSucc from rfl, ord_restrictStep_gen hr P',
      hram, Nat.cast_one, one_mul]; exact hlt _ hj
  have hmap_gen (m : ℕ) (hm1 : m < n + 1) (hm2 : m < n + 2) :
      algebraMap (fullField K r n) (fullField K r (n + 1))
        (-algebraMap K (fullField K r n) (v.1 ^ 2) / gen K r n ⟨m, hm1⟩) =
        -algebraMap K (fullField K r (n + 1)) (v.1 ^ 2) / gen K r (n + 1) ⟨m, hm2⟩ := by
    rw [map_div₀, map_neg, ← IsScalarTower.algebraMap_apply K (fullField K r n), gen_castSucc]
    rfl
  split_ifs with hn2k'
  · refine ⟨hk1, by omega, hn2k', hlt', v, hv0, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [← show algebraMap (fullField K r n) (fullField K r (n + 1))
          (gen K r n ⟨k, Nat.lt_succ_of_le hkn⟩ - algebraMap K (fullField K r n) v.1) =
          gen K r (n + 1) ⟨k, Nat.lt_succ_of_le (by omega : k ≤ n + 1)⟩ -
            algebraMap K (fullField K r (n + 1)) v.1 by
          rw [map_sub, gen_castSucc K (Nat.le_succ n),
            ← IsScalarTower.algebraMap_apply K (fullField K r n)]; rfl,
        Place.ord_algebraMap_restrict K (fullField K r n) P']
      change (ramificationIdxStep hr P' : ℤ) * _ = _
      rw [hram, Nat.cast_one, one_mul]; exact hvord
    · rw [hmap_gen (2 * k - 1 - n) hm (by omega), show (⟨2 * k - 1 - n, _⟩ : Fin (n + 2)) =
        ⟨2 * k - (n + 1), by omega⟩ from Fin.ext (by dsimp; omega)] at hmem'; exact hmem'
  · rw [hmap_gen (2 * k - 1 - n) hm (by omega),
      show (⟨2 * k - 1 - n, _⟩ : Fin (n + 2)) = 0 from Fin.ext (by dsimp; omega)] at hmem'
    have hvc : -algebraMap K (fullField K r (n + 1)) (v.1 ^ 2) ≠ 0 :=
      neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hv0))
    have ht_ord : P'.ord (-algebraMap K (fullField K r (n + 1)) (v.1 ^ 2) /
        gen K r (n + 1) 0) = -1 := by
      rw [P'.ord_div hvc (gen_ne_zero hr2 0), P'.ord_neg, P'.ord_algebraMap, hlt' 0 hk1]; simp
    exact ord_stepRHS_eq_neg_one_of_ord_gen_last_eq_neg_one hr2
      ((ord_eq_of_sub_mem_of_ord_neg (div_ne_zero hvc (gen_ne_zero hr2 0))
        (by rw [ht_ord]; omega) hmem').trans ht_ord)

private theorem lift_of_restrictStep_case3 {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} {P' : Place K (fullField K r (n + 1))}
    (h3 : IsCase3 K r n (restrictStep hr P')) :
    IsCase3 K r (n + 1) P' ∨ IsCase4At hr (n + 1) (n + 1) P' := by
  obtain ⟨Q, -, hrange, -, hQ0, hQv⟩ := case3_fibre_splitting hr h3
  obtain ⟨v, rfl⟩ := show P' ∈ Set.range Q from by rw [hrange]; rfl
  exact (eq_or_ne v 0).elim (fun hv ↦ Or.inl (hv ▸ hQ0)) fun hv ↦ Or.inr (hQv v hv)

private theorem places_partition_succ {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ}
    (ih : ∀ P : Place K (fullField K r n),
      IsCase1 K r n P ∨ IsCase2 K r n P ∨ IsCase3 K r n P ∨ ∃ k, IsCase4At hr n k P)
    (P' : Place K (fullField K r (n + 1))) : IsCase1 K r (n + 1) P' ∨
      IsCase2 K r (n + 1) P' ∨ IsCase3 K r (n + 1) P' ∨ ∃ k, IsCase4At hr (n + 1) k P' := by
  rcases ih (restrictStep hr P') with h1 | h2 | h3 | ⟨k, h4⟩
  · exact Or.inl (case1_lift hr P' h1)
  · exact Or.inr (Or.inl (case2_lift hr P' h2).2.1)
  · exact (lift_of_restrictStep_case3 hr h3).elim (Or.inr ∘ Or.inr ∘ Or.inl)
      fun h ↦ Or.inr (Or.inr (Or.inr ⟨n + 1, h⟩))
  · have h := case4_lift hr P' h4; split_ifs at h
    exacts [Or.inr (Or.inr (Or.inr ⟨k, h⟩)), Or.inr (Or.inl h)]

private theorem restrictStep_cases {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ}
    (ih : ∀ P : Place K (fullField K r n),
      IsCase1 K r n P ∨ IsCase2 K r n P ∨ IsCase3 K r n P ∨ ∃ k, IsCase4At hr n k P)
    (P' : Place K (fullField K r (n + 1))) :
    (IsCase3 K r (n + 1) P' → IsCase3 K r n (restrictStep hr P')) ∧
    (∀ k, IsCase4At hr (n + 1) k P' → if k = n + 1 then IsCase3 K r n (restrictStep hr P')
      else IsCase4At hr n k (restrictStep hr P')) ∧
    (IsCase2 K r (n + 1) P' → IsCase2 K r n (restrictStep hr P') ∨
      ∃ k, 2 * k = n + 1 ∧ IsCase4At hr n k (restrictStep hr P')) := by
  have hd := cases_disjoint_at_level hr (n + 1) P'
  rcases ih (restrictStep hr P') with h1 | h2 | h3 | ⟨k', h4'⟩
  · exact ⟨fun h ↦ absurd h (hd.1 (case1_lift hr P' h1)).2.1,
      fun k h ↦ absurd h ((hd.1 (case1_lift hr P' h1)).2.2 k),
      fun h ↦ absurd h (hd.1 (case1_lift hr P' h1)).1⟩
  · exact ⟨fun h ↦ absurd h (hd.2.1 (case2_lift hr P' h2).2.1).1,
      fun k h ↦ absurd h ((hd.2.1 (case2_lift hr P' h2).2.1).2 k), fun _ ↦ Or.inl h2⟩
  · refine ⟨fun _ ↦ h3, fun k hk ↦ ?_, fun h2 ↦ ?_⟩
    · split_ifs with hkeq; · exact h3
      rcases lift_of_restrictStep_case3 hr h3 with h3' | h4'
      exacts [absurd hk (hd.2.2.1 h3' k), absurd (hd.2.2.2 (n + 1) k h4' hk) (Ne.symm hkeq)]
    · rcases lift_of_restrictStep_case3 hr h3 with h3' | h4'
      exacts [absurd h3' (hd.2.1 h2).1, absurd h4' ((hd.2.1 h2).2 (n + 1))]
  · have h := case4_lift hr P' h4'; split_ifs at h
    · refine ⟨fun h3 ↦ absurd h (hd.2.2.1 h3 k'), fun k hk ↦ ?_,
        fun h2 ↦ absurd h ((hd.2.1 h2).2 k')⟩
      have heq := hd.2.2.2 k' k h hk; split_ifs
      exacts [False.elim (by have := h4'.2.1; omega), heq ▸ h4']
    · exact ⟨fun h3 ↦ absurd h3 (hd.2.1 h).1, fun k hk ↦ absurd hk ((hd.2.1 h).2 k),
        fun _ ↦ Or.inr ⟨k', by have := h4'.2.2.1; omega, h4'⟩⟩

private theorem sum_filter_case4_unram {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n k : ℕ} (S : Finset (Place K (fullField K r (n + 1))))
    {P : Place K (fullField K r n)} [DecidablePred fun P' ↦ restrictStep hr P' = P]
    (h4 : IsCase4At hr n k P) (hmem : ∀ P', restrictStep hr P' = P → P' ∈ S) :
    ∑ P' ∈ S.filter (fun P' ↦ restrictStep hr P' = P), P'.degree = r * P.degree := by
  have hfilt : S.filter (fun P' ↦ restrictStep hr P' = P) =
      (finite_setOf_restrictStep_eq hr P).toFinset := by
    ext P'; rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨And.right, fun hres ↦ ⟨hmem P' hres, hres⟩⟩
  obtain ⟨_, -, -, _, hw⟩ := isCase4At_reduced_mem hr h4
  rw [hfilt]; exact sum_degree_fibre_eq_mul_of_ramificationIdx_eq_one hr P fun P' hres ↦
    (step_unram_and_gen_last_sub_mem hr P' _ (by rwa [hres])).1

private theorem sum_case3_succ {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ}
    (ih_part : ∀ P : Place K (fullField K r n),
      IsCase1 K r n P ∨ IsCase2 K r n P ∨ IsCase3 K r n P ∨ ∃ k, IsCase4At hr n k P)
    (ih_case3 : ∑ P ∈ case3Finset hr n, P.degree = 1) :
    ∑ P' ∈ case3Finset hr (n + 1), P'.degree = 1 := by
  classical
  have hmaps : ∀ P' ∈ case3Finset hr (n + 1), restrictStep hr P' ∈ case3Finset hr n :=
    fun P' hP' ↦ (mem_case3Finset_iff hr n _).mpr
      ((restrictStep_cases hr ih_part P').1 ((mem_case3Finset_iff hr (n + 1) P').mp hP'))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.sum_congr rfl fun P hP ↦ ?_).trans ih_case3; rw [mem_case3Finset_iff] at hP
  obtain ⟨Q, -, hrange, hQdeg, hQ0, hQv⟩ := case3_fibre_splitting hr hP
  have hfilt : (case3Finset hr (n + 1)).filter (fun P' ↦ restrictStep hr P' = P) = {Q 0} := by
    ext P'; rw [Finset.mem_filter, mem_case3Finset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hP'3, hres⟩ ↦ ?_, by rintro rfl; exact ⟨hQ0, by
      change Q 0 ∈ {P' | restrictStep hr P' = P}; rw [← hrange]; exact ⟨0, rfl⟩⟩⟩
    obtain ⟨v, rfl⟩ := show P' ∈ Set.range Q from by rw [hrange]; exact hres
    exact (eq_or_ne v 0).elim (congrArg Q)
      fun hv0 ↦ absurd (hQv v hv0) ((cases_disjoint_at_level hr (n + 1) (Q v)).2.2.1 hP'3 _)
  rw [hfilt, Finset.sum_singleton, hQdeg 0, hP.1]

private theorem sum_case4_succ {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ}
    (ih_part : ∀ P : Place K (fullField K r n),
      IsCase1 K r n P ∨ IsCase2 K r n P ∨ IsCase3 K r n P ∨ ∃ k, IsCase4At hr n k P)
    (ih_case3 : ∑ P ∈ case3Finset hr n, P.degree = 1)
    (ih_case4 : ∀ k, 1 ≤ k → k ≤ n → n < 2 * k →
      ∑ P ∈ case4Finset hr n k, P.degree = (r - 1) * r ^ (n - k)) :
    ∀ k, 1 ≤ k → k ≤ n + 1 → n + 1 < 2 * k →
      ∑ P' ∈ case4Finset hr (n + 1) k, P'.degree = (r - 1) * r ^ (n + 1 - k) := by
  classical
  intro k hk1 hkn1 hn2k1; rcases eq_or_lt_of_le hkn1 with rfl | hk_le_n
  · have hmaps : ∀ P' ∈ case4Finset hr (n + 1) (n + 1), restrictStep hr P' ∈ case3Finset hr n :=
      fun P' hP' ↦ (mem_case3Finset_iff hr n _).mpr (by
        simpa using (restrictStep_cases hr ih_part P').2.1 (n + 1)
          ((mem_case4Finset_iff hr (n + 1) (n + 1) P').mp hP'))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Nat.sub_self, pow_zero, mul_one]
    have hterm : ∑ P ∈ case3Finset hr n, ∑ P' ∈ (case4Finset hr (n + 1) (n + 1)).filter
        (fun P' ↦ restrictStep hr P' = P), P'.degree =
        ∑ P ∈ case3Finset hr n, (r - 1) * P.degree := by
      refine Finset.sum_congr rfl fun P hP ↦ ?_; rw [mem_case3Finset_iff] at hP
      obtain ⟨Q, hQinj, hrange, hQdeg, hQ0, hQv⟩ := case3_fibre_splitting hr hP
      have hfilt : (case4Finset hr (n + 1) (n + 1)).filter (fun P' ↦ restrictStep hr P' = P) =
          (Finset.univ.erase (0 : traceKernel K hr)).image Q := by
        ext P'; rw [Finset.mem_filter, mem_case4Finset_iff, Finset.mem_image]
        refine ⟨fun ⟨hP'4, hres⟩ ↦ ?_, fun ⟨v, hv, hv_eq⟩ ↦ ?_⟩
        · obtain ⟨v, rfl⟩ := show P' ∈ Set.range Q from by rw [hrange]; exact hres
          rcases eq_or_ne v 0 with rfl | hv0
          · exact absurd hP'4 ((cases_disjoint_at_level hr (n + 1) (Q 0)).2.2.1 hQ0 _)
          · exact ⟨v, Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩, rfl⟩
        · subst hv_eq; refine ⟨hQv v (Finset.mem_erase.mp hv).1, ?_⟩
          change Q v ∈ {P' | restrictStep hr P' = P}; rw [← hrange]; exact ⟨v, rfl⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ hQinj hab), Finset.sum_congr rfl
        (fun v _ ↦ hQdeg v), Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_traceKernel hr, smul_eq_mul, mul_one, hP.1, mul_one]
    rw [hterm, ← Finset.mul_sum, ih_case3, mul_one]
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp hk_le_n
    have hmaps : ∀ P' ∈ case4Finset hr (n + 1) k, restrictStep hr P' ∈ case4Finset hr n k :=
      fun P' hP' ↦ (mem_case4Finset_iff hr n k _).mpr (by
        simpa [hk_le_n.ne] using (restrictStep_cases hr ih_part P').2.1 k
          ((mem_case4Finset_iff hr (n + 1) k P').mp hP'))
    have hterm : ∑ P ∈ case4Finset hr n k, ∑ P' ∈ (case4Finset hr (n + 1) k).filter
        (fun P' ↦ restrictStep hr P' = P), P'.degree = ∑ P ∈ case4Finset hr n k, r * P.degree :=
      Finset.sum_congr rfl fun P hP ↦ by
        rw [mem_case4Finset_iff] at hP
        refine sum_filter_case4_unram hr _ hP fun P' hres ↦
          (mem_case4Finset_iff hr (n + 1) k P').mpr ?_
        have h := case4_lift hr P' (hres ▸ hP); split_ifs at h; exact h
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, hterm, ← Finset.mul_sum,
      ih_case4 k hk1 hkn (by omega), show n + 1 - k = (n - k) + 1 by omega, pow_succ']; ring

private theorem sum_pole_fibre_of_case2 {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ} (P : Place K (fullField K r n))
    (hP : P ∈ poleFinset hr n) :
    let _ := Classical.decEq (Place K (fullField K r n))
    ∑ P' ∈ (poleFinset hr (n + 1)).filter (fun P' ↦ restrictStep hr P' = P), P'.degree =
      P.degree := by
  classical
  dsimp only; let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
  have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
  have := fullField_finiteDimensional_succ K hr n
  have := fullField_isIntegral_mono K hr (Nat.le_succ n); rw [mem_poleFinset_iff] at hP
  obtain ⟨P', hP'res⟩ := Place.restrict_surjective_of_finiteDimensional
    (fullField_isFunctionField K hr n) (fullField_isFunctionField K hr (n + 1)) P
  change restrictStep hr P' = P at hP'res
  obtain ⟨htot, hP'2, hP'deg⟩ := case2_lift hr P' (hP'res.symm ▸ hP)
  have hfilt : (poleFinset hr (n + 1)).filter (fun Q' ↦ restrictStep hr Q' = P) = {P'} := by
    ext Q'; rw [Finset.mem_filter, mem_poleFinset_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hQres⟩ ↦ Place.eq_of_isTotallyRamified (k := K) (F := fullField K r n)
      htot (hQres.trans hP'res.symm), by rintro rfl; exact ⟨hP'2, hP'res⟩⟩
  rw [hfilt, Finset.sum_singleton, hP'deg, hP'res]

private theorem sum_pole_succ {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) {n : ℕ}
    (ih_part : ∀ P : Place K (fullField K r n),
      IsCase1 K r n P ∨ IsCase2 K r n P ∨ IsCase3 K r n P ∨ ∃ k, IsCase4At hr n k P)
    (ih_pole : ∑ P ∈ poleFinset hr n, P.degree = r ^ (n / 2 + 1))
    (ih_case4 : ∀ k, 1 ≤ k → k ≤ n → n < 2 * k →
      ∑ P ∈ case4Finset hr n k, P.degree = (r - 1) * r ^ (n - k)) :
    ∑ P' ∈ poleFinset hr (n + 1), P'.degree = r ^ ((n + 1) / 2 + 1) := by
  classical
  have hr2 := two_le_of_card_eq_sq hr; rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmaps : ∀ P' ∈ poleFinset hr (m + m + 1), restrictStep hr P' ∈ poleFinset hr (m + m) :=
      fun P' hP' ↦ (mem_poleFinset_iff hr _ _).mpr (((restrictStep_cases hr ih_part P').2.2
        ((mem_poleFinset_iff hr _ _).mp hP')).elim id fun ⟨k, h2k, _⟩ ↦ by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_congr rfl fun P hP ↦ by convert sum_pole_fibre_of_case2 hr P hP, ih_pole]
    congr 1; omega
  · set k₀ := m + 1
    have hdisj : Disjoint (poleFinset hr (2 * m + 1)) (case4Finset hr (2 * m + 1) k₀) :=
      Finset.disjoint_left.mpr fun P hP hP4 ↦ ((cases_disjoint_at_level hr (2 * m + 1) P).2.1
        ((mem_poleFinset_iff hr _ _).mp hP)).2 k₀ ((mem_case4Finset_iff hr _ _ _).mp hP4)
    have hmaps : ∀ P' ∈ poleFinset hr (2 * m + 1 + 1),
        restrictStep hr P' ∈ poleFinset hr (2 * m + 1) ∪ case4Finset hr (2 * m + 1) k₀ := by
      intro P' hP'; rw [Finset.mem_union, mem_poleFinset_iff, mem_case4Finset_iff]
      rcases (restrictStep_cases hr ih_part P').2.2 ((mem_poleFinset_iff hr _ _).mp hP') with
        h2 | ⟨k, h2k, h4⟩
      · exact Or.inl h2
      · obtain rfl : k = k₀ := by dsimp [k₀]; omega
        exact Or.inr h4
    have hterm : ∑ P ∈ case4Finset hr (2 * m + 1) k₀,
        ∑ P' ∈ (poleFinset hr (2 * m + 1 + 1)).filter (fun P' ↦ restrictStep hr P' = P),
          P'.degree = ∑ P ∈ case4Finset hr (2 * m + 1) k₀, r * P.degree :=
      Finset.sum_congr rfl fun P hP ↦ by
        rw [mem_case4Finset_iff] at hP
        refine sum_filter_case4_unram hr _ hP fun P' hres ↦ (mem_poleFinset_iff hr _ P').mpr ?_
        have h := case4_lift hr P' (hres ▸ hP); split_ifs at h
        · exfalso; dsimp [k₀] at *; omega
        · exact h
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_union hdisj,
      Finset.sum_congr rfl fun P hP ↦ by convert sum_pole_fibre_of_case2 hr P hP, ih_pole, hterm,
      ← Finset.mul_sum, ih_case4 k₀ (by dsimp [k₀]; omega) (by dsimp [k₀]; omega)
        (by dsimp [k₀]; omega), show 2 * m + 1 - k₀ = m by dsimp [k₀]; omega,
      show (2 * m + 1) / 2 + 1 = m + 1 by omega, show (2 * m + 1 + 1) / 2 + 1 = m + 2 by omega]
    zify [show 1 ≤ r by omega]; rw [pow_succ' (r : ℤ) (m + 1), pow_succ' (r : ℤ) m]; ring

private theorem fullField_places_inductive {K : Type u} [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) :
    ∀ n : ℕ,
      (∀ P : Place K (fullField K r n),
        IsCase1 K r n P ∨ IsCase2 K r n P ∨ IsCase3 K r n P ∨ ∃ k, IsCase4At hr n k P) ∧
      (∑ P ∈ poleFinset hr n, P.degree = r ^ (n / 2 + 1)) ∧
      (∑ P ∈ case3Finset hr n, P.degree = 1) ∧
      (∀ k, 1 ≤ k → k ≤ n → n < 2 * k →
        ∑ P ∈ case4Finset hr n k, P.degree = (r - 1) * r ^ (n - k))
  | 0 => by
    obtain ⟨hpart, hpole, h3⟩ := zero_cases_and_sums hr
    exact ⟨fun P ↦ (hpart P).elim Or.inl fun h ↦ h.elim (Or.inr ∘ Or.inl)
      (Or.inr ∘ Or.inr ∘ Or.inl), hpole, h3, fun k hk1 hk0 _ ↦ by omega⟩
  | n + 1 => by
    obtain ⟨ih_part, ih_pole, ih_case3, ih_case4⟩ := fullField_places_inductive hr n
    exact ⟨places_partition_succ hr ih_part, sum_pole_succ hr ih_part ih_pole ih_case4,
      sum_case3_succ hr ih_part ih_case3, sum_case4_succ hr ih_part ih_case3 ih_case4⟩

end InductivePlaceCounting

section TowerGenus

open TauCeti (Place)

/-- Exact genus of the `n`-th level `FunctionField.GarciaStichtenoth.fullField K r n` of the
second Garcia–Stichtenoth tower over a finite field `K` of cardinality `r ^ 2`. -/
theorem genus_fullField_eq (K : Type*) [Field K] [Fintype K] {r : ℕ}
    (hr : Fintype.card K = r ^ 2) (n : ℕ) :
    TauCeti.genus K (FunctionField.GarciaStichtenoth.fullField K r n) = gsGenus r n := by
  induction n with
  | zero =>
    exact (TauCeti.genus_eq_of_ringEquiv (RingEquiv.refl K)
        (fullFieldZeroEquivRatFunc K r).toRingEquiv
        (fullFieldZeroEquivRatFunc K r).commutes).symm.trans
      ((TauCeti.genus_ratFunc K).trans (gsGenus_zero r).symm)
  | succ n ih =>
    classical
    have hr2 := two_le_of_card_eq_sq hr
    let _ := fullFieldAlgebra (K := K) (r := r) (Nat.le_succ n)
    have := fullField_isScalarTower (K := K) (r := r) (Nat.le_succ n)
    let V := fullFieldTraceKernel K hr n
    let _ : Fintype V := Fintype.ofEquiv _ (fullFieldTraceKernelEquiv K hr n)
    have hinf_mem : fullFieldInftyPlace K hr n ∈ poleFinset hr n :=
      (mem_poleFinset_iff hr n _).mpr (ord_stepRHS_eq_neg_one_of_ord_gen_last_eq_neg_one hr2
        (ord_fullFieldInftyPlace_gen_last K hr n))
    obtain ⟨hpart, hsum_pole, -, -⟩ := fullField_places_inductive hr n
    have ha0 : aeval (0 : fullField K r n) V.additivePolynomial = 0 := by
      rw [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X,
        zero_pow (by omega : r ≠ 0), add_zero]
    have hrh := TauCeti.two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles
      (k := K) (F := fullField K r n) (F' := fullField K r (n + 1)) (V := V)
      (fullField_isFunctionField K hr n) (fullField_isIntegrallyClosedIn K hr n)
      (isAlgebraic_fullFieldTraceKernel K hr n) (adjoin_gen_eq_top K r n) (step_aeval hr n)
      (poleFinset hr n) (fun _ ↦ 1) ⟨_, hinf_mem⟩
      (fun P hP ↦ ⟨0, by rw [ha0, sub_zero]; exact (mem_poleFinset_iff hr n P).mp hP,
        zero_lt_one, Nat.coprime_one_right _⟩) fun P hP ↦ by
        rw [mem_poleFinset_iff] at hP
        rcases hpart P with h1 | h2 | h3 | ⟨k, h4⟩
        · exact ⟨0, by rw [ha0, sub_zero]; exact isCase1_stepRHS_mem hr2 h1⟩
        · exact absurd h2 hP
        · exact ⟨0, by
            rw [ha0, sub_zero, Place.mem_integers_iff_ord_nonneg, isCase3_stepRHS_ord hr2 h3]
            exact_mod_cast (pow_pos (by omega : 0 < r) (n + 1)).le⟩
        · obtain ⟨v, -, -, hm, hw⟩ := isCase4At_reduced_mem hr h4
          refine ⟨-algebraMap K (fullField K r n) (v.1 ^ 2) / gen K r n ⟨2 * k - 1 - n, hm⟩, ?_⟩
          rwa [additivePolynomial_fullFieldTraceKernel K hr n, map_add, map_pow, aeval_X]
    have hsum_int : ∑ P ∈ poleFinset hr n, ((1 : ℤ) + 1) * (P.degree : ℤ) =
        2 * (r ^ (n / 2 + 1) : ℤ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, hsum_pole]; push_cast; ring
    rw [card_fullFieldTraceKernel K hr n, ih] at hrh
    change 2 * (TauCeti.genus K (fullField K r (n + 1)) : ℤ) - 2 = (r : ℤ) *
      (2 * (gsGenus r n : ℤ) - 2) +
        ((r : ℤ) - 1) * ∑ P ∈ poleFinset hr n, ((1 : ℤ) + 1) * (P.degree : ℤ) at hrh
    rw [hsum_int] at hrh; have := two_mul_gsGenus_succ_sub_two (by omega : 1 ≤ r) n
    exact_mod_cast (by linarith :
      (TauCeti.genus K (fullField K r (n + 1)) : ℤ) = (gsGenus r (n + 1) : ℤ))

end TowerGenus

end Papers.arxiv_1807_01166
