module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Ch. Venkaiah,
"Efficient Methods in Counting Generalized Necklaces", arXiv:1808.03155 (v1),
https://arxiv.org/abs/1808.03155. Original paper copyright (c) 2018 V. Ch. Venkaiah,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, algorithms, and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.Words.Necklace
public import PaperLib.InformationTheory.Coding.ConstacyclicCode

import Mathlib.RingTheory.IntegralDomain

/-!
# Generalized Necklaces and Burnside Enumeration Formulas

This module formalizes the algebraic models, finite group-action orbit bridges, and closed-form
Burnside enumeration formulas for the three categories of generalized necklaces studied in
V. Ch. Venkaiah, *Efficient Methods in Counting Generalized Necklaces* (`arXiv:1808.03155v1`,
Abstract, Section 1, and Section 2), together with the quasi-twisted code specialization hierarchy
and all concrete examples over `ZMod 5` and `ZMod 11`.

## Main definitions

* `Papers.arxiv_1808_03155.degreeLTPolyEquivWord`, `Papers.arxiv_1808_03155.FirstCategoryNecklace`,
  `Papers.arxiv_1808_03155.SecondCategoryNecklace`,
  `Papers.arxiv_1808_03155.ThirdCategoryNecklace`,
  `Papers.arxiv_1808_03155.secondCategoryNecklaceOneEquiv`,
  `Papers.arxiv_1808_03155.thirdCategoryNecklaceOneEquiv`.
* `Papers.arxiv_1808_03155.zeroSingletonEquivOption`,
  `Papers.arxiv_1808_03155.secondCategoryNecklaceEquivOption`,
  `Papers.arxiv_1808_03155.thirdCategoryNecklaceEquivOption`,
  `Papers.arxiv_1808_03155.constacyclicSecondMulAction`,
  `Papers.arxiv_1808_03155.constacyclicThirdMulAction`.
* `Papers.arxiv_1808_03155.moreauFormula`, `Papers.arxiv_1808_03155.paperUnrepairedNecklaceExpr`,
  `Papers.arxiv_1808_03155.bInnerSum`, `Papers.arxiv_1808_03155.bFormula`,
  `Papers.arxiv_1808_03155.dInnerSum`, `Papers.arxiv_1808_03155.dFormula`,
  `Papers.arxiv_1808_03155.eInnerSum`, `Papers.arxiv_1808_03155.eFormula`.

## Main results

* `Papers.arxiv_1808_03155.firstCategorySetoid_eq_eqvGen`,
  `Papers.arxiv_1808_03155.secondCategorySetoid_eq_eqvGen`,
  `Papers.arxiv_1808_03155.thirdCategorySetoid_eq_eqvGen`,
  `Papers.arxiv_1808_03155.orbitRel_constacyclicSecond_eq_nonzeroSecondCategorySetoid`,
  `Papers.arxiv_1808_03155.orbitRel_constacyclicThird_eq_nonzeroThirdCategorySetoid`.
* `Papers.arxiv_1808_03155.card_necklace_eq_moreauFormula`,
  `Papers.arxiv_1808_03155.erratum_necklace_unbound_m_counterexample`,
  `Papers.arxiv_1808_03155.card_firstCategoryNecklace_eq_bFormula`,
  `Papers.arxiv_1808_03155.card_secondCategoryNecklace_eq_dFormula`,
  `Papers.arxiv_1808_03155.card_thirdCategoryNecklace_eq_eFormula`,
  `Papers.arxiv_1808_03155.eFormula_one_eq_bFormula`,
  `Papers.arxiv_1808_03155.quasiTwistedCode_specializations`.

## Source correspondence (`arXiv:1808.03155v1`, `main.tex`)

* Abstract (lines 27–39) & Section 2 (lines 210–218): `eInnerSum`, `eFormula`,
  `card_thirdCategoryNecklace_eq_nat`, `card_thirdCategoryNecklace_eq_eFormula`.
* Section 1 (lines 53–90): `moreauFormula`, `card_necklace_eq_moreauFormula`,
  `erratum_necklace_unbound_m_counterexample`, `degreeLTPolyEquivWord`,
  `FirstCategoryNecklace`, `SecondCategoryNecklace`, `ThirdCategoryNecklace`.
* Section 1, eq. (1) (lines 175–188): `bFormula`, `card_firstCategoryNecklace_eq_bFormula`,
  `dFormula`, `card_secondCategoryNecklace_eq_dFormula`.
* Section 1 Examples 1–5 (lines 75–174) & Section 2 (lines 203–273):
  `quasiTwistedCode_specializations`, `card_firstCategoryNecklace_zmod_five_two`,
  `card_firstCategoryNecklace_zmod_eleven_two`, `card_secondCategoryNecklace_zmod_five_two`,
  `card_secondCategoryNecklace_zmod_eleven_two`, `eInnerSum_zmod_eleven_two`,
  `card_thirdCategoryNecklace_zmod_eleven_two`.

## Formalization notes

In `arXiv:1808.03155v1`, Section 1 (`main.tex` line 59), the displayed classical necklace formula
writes `N_q(n) = (1 / n) ∑_{d ∣ n} φ(m / d) q^d` with an unbound variable `m` in `φ(m / d)` in
place of `φ(n / d)`. `Papers.arxiv_1808_03155.card_necklace_eq_moreauFormula` proves the repaired
formula with `φ(n / d)`, while `Papers.arxiv_1808_03155.erratum_necklace_unbound_m_counterexample`
exhibits `q = 5` (`ZMod 5`), `n = 2`, and `m = 6` (where every divisor `d ∣ 2` divides `6` cleanly)
for which the literal expression evaluates to `30` whereas
`Fintype.card (Necklace (ZMod 5) 2) = 15`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1808_03155

/-! ### 1. Polynomial–word equivalence -/

/-- Canonical `R`-linear equivalence identifying `Polynomial.degreeLT R n` with length-`n` words
`Fin n → R` via `TauCeti.polyToCodeword` and `TauCeti.codewordToPoly`. -/
@[expose] noncomputable def degreeLTPolyEquivWord (R : Type*) [Semiring R] (n : ℕ) :
    Polynomial.degreeLT R n ≃ₗ[R] (Fin n → R) where
  toFun f := TauCeti.polyToCodeword n f.1
  map_add' f g := map_add (TauCeti.polyToCodeword n) f.1 g.1
  map_smul' r f := map_smul (TauCeti.polyToCodeword n) r f.1
  invFun v := ⟨TauCeti.codewordToPoly v,
    Polynomial.mem_degreeLT.mpr (TauCeti.degree_codewordToPoly_lt v)⟩
  left_inv f := Subtype.ext <|
    TauCeti.codewordToPoly_polyToCodeword_of_degree_lt (Polynomial.mem_degreeLT.mp f.2)
  right_inv v := TauCeti.polyToCodeword_codewordToPoly v

/-- Defining equation for `degreeLTPolyEquivWord`. -/
theorem degreeLTPolyEquivWord_def (R : Type*) [Semiring R] (n : ℕ) :
    degreeLTPolyEquivWord R n =
      { toFun := fun f ↦ TauCeti.polyToCodeword n f.1
        map_add' := (degreeLTPolyEquivWord R n).map_add'
        map_smul' := (degreeLTPolyEquivWord R n).map_smul'
        invFun := fun v ↦ ⟨TauCeti.codewordToPoly v,
          Polynomial.mem_degreeLT.mpr (TauCeti.degree_codewordToPoly_lt v)⟩
        left_inv := (degreeLTPolyEquivWord R n).left_inv
        right_inv := (degreeLTPolyEquivWord R n).right_inv } := rfl

@[simp, grind =]
theorem degreeLTPolyEquivWord_apply {R : Type*} [Semiring R] {n : ℕ}
    (f : Polynomial.degreeLT R n) :
    degreeLTPolyEquivWord R n f = TauCeti.polyToCodeword n f.1 := rfl

@[simp, grind =]
theorem degreeLTPolyEquivWord_symm_apply {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    ((degreeLTPolyEquivWord R n).symm v : R[X]) = TauCeti.codewordToPoly v := rfl

/-! ### 2. Three categories of generalized necklaces -/

section ShiftPowerHelpers

private lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {a : M} {N : ℕ} (hN : a ^ N = 1)
    (k : ℕ) : a ^ (k % N) = a ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [pow_add, pow_mul, hN, one_pow, mul_one]

private lemma exists_nat_pow_eq_zpow_of_pow_eq_one {G : Type*} [Group G] {a : G} {N : ℕ}
    (hN_pos : 0 < N) (hN : a ^ N = 1) (k : ℤ) :
    ∃ m : ℕ, m < N ∧ a ^ m = a ^ k := by
  have hNZ : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN_pos
  let m : ℕ := (k % (N : ℤ)).toNat
  have hm_cast : (m : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hNZ.ne')
  refine ⟨m, by exact_mod_cast hm_cast ▸ Int.emod_lt_of_pos k hNZ, ?_⟩
  have hk : k = (N : ℤ) * (k / (N : ℤ)) + (m : ℤ) :=
    hm_cast ▸ (Int.mul_ediv_add_emod k (N : ℤ)).symm
  have haZ : a ^ (N : ℤ) = 1 := by rw [zpow_natCast, hN]
  rw [hk, zpow_add, zpow_mul, haZ, one_zpow, one_mul, zpow_natCast]

private lemma constacyclicShiftEquiv_pow_card_units_mul {R : Type*} [Semiring R] [Fintype Rˣ]
    (n : ℕ) (c : Rˣ) :
    (TauCeti.constacyclicShiftEquiv R n c) ^ (Fintype.card Rˣ * n) = 1 := by
  ext v i; rw [TauCeti.constacyclicShiftEquiv_pow_mul, pow_card_eq_one, Units.val_one, mul_one]; rfl

private lemma exists_mem_range_constacyclicShiftEquiv_pow_eq_zpow {R : Type*} [Semiring R]
    [Fintype Rˣ] (n : ℕ) (c : Rˣ) (k : ℤ) :
    ∃ m ∈ Finset.range (Fintype.card Rˣ * n + 1),
      (TauCeti.constacyclicShiftEquiv R n c) ^ m =
        (TauCeti.constacyclicShiftEquiv R n c) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Finset.mem_range.mpr (by simp), by ext v i; exact Fin.elim0 i⟩
  · obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_pow_eq_zpow_of_pow_eq_one
      (Nat.mul_pos Fintype.card_pos hn) (constacyclicShiftEquiv_pow_card_units_mul n c) k
    exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt hm_lt), hm_eq⟩

private lemma exists_nat_constacyclicShiftEquiv_pow_eq_zpow {R : Type*} [Semiring R] {n : ℕ}
    {c : Rˣ} (hc : IsOfFinOrder c) (k : ℤ) :
    ∃ m : ℕ,
      (TauCeti.constacyclicShiftEquiv R n c) ^ m =
        (TauCeti.constacyclicShiftEquiv R n c) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by ext v i; exact Fin.elim0 i⟩
  · obtain ⟨m, _, hm_eq⟩ := exists_nat_pow_eq_zpow_of_pow_eq_one
      (Nat.mul_pos hc.orderOf_pos hn) (TauCeti.constacyclicShiftEquiv_pow_orderOf_mul R n c) k
    exact ⟨m, hm_eq⟩

private lemma exists_mem_Icc_constacyclicShiftEquiv_pow_eq_zpow {R : Type*} [Semiring R] {n : ℕ}
    (hn : 0 < n) {c : Rˣ} (hc : IsOfFinOrder c) (k : ℤ) :
    ∃ m ∈ Finset.Icc 1 (orderOf c * n),
      (TauCeti.constacyclicShiftEquiv R n c) ^ m =
        (TauCeti.constacyclicShiftEquiv R n c) ^ k := by
  have hN_pos : 0 < orderOf c * n := Nat.mul_pos hc.orderOf_pos hn
  have hN_one := TauCeti.constacyclicShiftEquiv_pow_orderOf_mul R n c
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_nat_pow_eq_zpow_of_pow_eq_one hN_pos hN_one k
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨orderOf c * n, Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩, by rw [hN_one, ← hm_eq, pow_zero]⟩
  · exact ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_lt.le⟩, hm_eq⟩

end ShiftPowerHelpers

/-! #### 2.1 First category of generalized necklaces -/

section FirstCategory

/-- The first-category generalized-necklace `Setoid` on `Fin n → R` over a semiring `R`, relating
`u` and `v` when `v` is obtained from `u` by `k` cyclic shifts and unit scaling `t : Rˣ`. -/
@[expose] def firstCategorySetoid (R : Type*) [Semiring R] (n : ℕ) : Setoid (Fin n → R) where
  r u v := ∃ (k : ℕ) (t : Rˣ), (t : R) • (((TauCeti.cyclicShiftEquiv R n) ^ k) u) = v
  iseqv :=
    { refl := fun u ↦ ⟨0, 1, by simp⟩
      symm := by
        rintro u v ⟨k, t, rfl⟩
        rcases n with _ | m
        · exact ⟨0, 1, Subsingleton.elim _ _⟩
        · refine ⟨(m + 1) * k - k, t⁻¹, ?_⟩
          have hadd : (m + 1) * k - k + k = (m + 1) * k :=
            Nat.sub_add_cancel (Nat.le_mul_of_pos_left k (Nat.succ_pos m))
          rw [LinearEquiv.map_smul, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_smul, ← mul_apply_eq_comp, ← pow_add, hadd, pow_mul,
            TauCeti.cyclicShiftEquiv_pow_self, one_pow]; rfl
      trans := by
        rintro u v w ⟨k₁, t₁, rfl⟩ ⟨k₂, t₂, rfl⟩
        exact ⟨k₂ + k₁, t₂ * t₁, by
          rw [LinearEquiv.map_smul, ← mul_smul, ← Units.val_mul, pow_add, mul_apply_eq_comp]⟩ }

/-- Defining equation for `firstCategorySetoid`. -/
theorem firstCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) :
    firstCategorySetoid R n =
      { r := fun u v ↦ ∃ (k : ℕ) (t : Rˣ), (t : R) • (((TauCeti.cyclicShiftEquiv R n) ^ k) u) = v
        iseqv := (firstCategorySetoid R n).iseqv } := rfl

@[simp, grind =]
theorem firstCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {u v : Fin n → R} :
    (firstCategorySetoid R n).r u v ↔
      ∃ (k : ℕ) (t : Rˣ), (t : R) • (((TauCeti.cyclicShiftEquiv R n) ^ k) u) = v := Iff.rfl

/-- `(firstCategorySetoid R n).r` coincides with the equivalence closure of single-step cyclic
shift, unit scalar multiplication, or their composite. -/
theorem firstCategorySetoid_eq_eqvGen (R : Type*) [Semiring R] (n : ℕ) :
    (firstCategorySetoid R n).r =
      Relation.EqvGen (fun u v ↦
        TauCeti.cyclicShift R n u = v ∨
          (∃ t : Rˣ, (t : R) • u = v) ∨
          (∃ t : Rˣ, (t : R) • TauCeti.cyclicShift R n u = v)) := by
  ext u v
  constructor
  · rintro ⟨k, t, rfl⟩
    have hshift :
        Relation.EqvGen
          (fun x y ↦
            TauCeti.cyclicShift R n x = y ∨
              (∃ s : Rˣ, (s : R) • x = y) ∨
              (∃ s : Rˣ, (s : R) • TauCeti.cyclicShift R n x = y))
          u (((TauCeti.cyclicShiftEquiv R n) ^ k) u) := by
      induction k with
      | zero => rw [pow_zero]; exact Relation.EqvGen.refl u
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl (by ext i; simp)))
    exact Relation.EqvGen.trans _ _ _ hshift
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨t, rfl⟩)))
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with h | ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨1, 1, by rw [pow_one, Units.val_one, one_smul, ← h]; ext i; simp⟩
      · exact ⟨0, t, by simpa using ht⟩
      · exact ⟨1, t, by rw [pow_one, ← ht]; ext i; simp⟩
    | refl x => exact (firstCategorySetoid R n).iseqv.refl x
    | symm _ _ _ ih => exact (firstCategorySetoid R n).iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (firstCategorySetoid R n).iseqv.trans ih₁ ih₂

/-- Bounded-shift characterization of `firstCategorySetoid R n` over `Finset.range (n + 1)`. -/
theorem firstCategorySetoid_rel_iff_exists_mem_range {R : Type*} [Semiring R] {n : ℕ}
    {u v : Fin n → R} :
    (firstCategorySetoid R n).r u v ↔
      ∃ k ∈ Finset.range (n + 1), ∃ t : Rˣ,
        (t : R) • (((TauCeti.cyclicShiftEquiv R n) ^ k) u) = v := by
  rw [firstCategorySetoid_rel_iff]
  refine ⟨?_, fun ⟨k, _, t, h⟩ ↦ ⟨k, t, h⟩⟩
  rintro ⟨k, t, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Finset.mem_range.mpr (by simp), t, Subsingleton.elim _ _⟩
  · refine ⟨k % n, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Nat.mod_lt k hn)), t, ?_⟩
    rw [pow_mod_eq_of_pow_eq_one (TauCeti.cyclicShiftEquiv_pow_self R n) k]

theorem firstCategorySetoid_rel_zero_left {R : Type*} [Semiring R] {n : ℕ} {v : Fin n → R} :
    (firstCategorySetoid R n).r 0 v ↔ v = 0 :=
  ⟨by rintro ⟨_, _, rfl⟩; simp, fun h ↦ h ▸ (firstCategorySetoid R n).iseqv.refl 0⟩

/-- Computable decidability of `(firstCategorySetoid R n).r` under
`[Fintype Rˣ] [DecidableEq R]`. -/
instance instDecidableRelFirstCategorySetoid {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R]
    (n : ℕ) : DecidableRel (firstCategorySetoid R n).r := fun _ _ ↦
  decidable_of_iff _ firstCategorySetoid_rel_iff_exists_mem_range.symm

/-- **First-category generalized necklaces** of length `n` over `R`: equivalence classes of words
`Fin n → R` under cyclic rotation and left multiplication by units `Rˣ`. -/
@[expose] def FirstCategoryNecklace (R : Type*) [Semiring R] (n : ℕ) : Type _ :=
  Quotient (firstCategorySetoid R n)

/-- Defining equation for `FirstCategoryNecklace`. -/
theorem firstCategoryNecklace_def (R : Type*) [Semiring R] (n : ℕ) :
    FirstCategoryNecklace R n = Quotient (firstCategorySetoid R n) := rfl

namespace FirstCategoryNecklace

/-- Quotient projection sending `v : Fin n → R` to its first-category necklace class. -/
@[expose] def mk {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) : FirstCategoryNecklace R n :=
  Quotient.mk (firstCategorySetoid R n) v

/-- Defining equation for `FirstCategoryNecklace.mk`. -/
theorem mk_def {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    FirstCategoryNecklace.mk v = Quotient.mk (firstCategorySetoid R n) v := rfl

@[simp, grind =]
theorem mk_eq_mk_iff {R : Type*} [Semiring R] {n : ℕ} {u v : Fin n → R} :
    FirstCategoryNecklace.mk u = FirstCategoryNecklace.mk v ↔
      ∃ (k : ℕ) (t : Rˣ), (t : R) • (((TauCeti.cyclicShiftEquiv R n) ^ k) u) = v :=
  Quotient.eq (r := firstCategorySetoid R n)

/-- Computable decidable equality on `FirstCategoryNecklace R n` under
`[Fintype Rˣ] [DecidableEq R]`. -/
instance instDecidableEq {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R] (n : ℕ) :
    DecidableEq (FirstCategoryNecklace R n) :=
  @Quotient.decidableEq _ (firstCategorySetoid R n) (instDecidableRelFirstCategorySetoid n)

/-- Finite-type instance on `FirstCategoryNecklace R n` over `[Fintype R]`. -/
noncomputable instance instFintype {R : Type*} [Semiring R] [Fintype R] (n : ℕ) :
    Fintype (FirstCategoryNecklace R n) := by
  classical exact Quotient.fintype (firstCategorySetoid R n)

end FirstCategoryNecklace

end FirstCategory

/-! #### 2.2 Second category of generalized necklaces -/

section SecondCategory

/-- The second-category generalized-necklace `Setoid` on `Fin n → R` attached to `c : Rˣ`, relating
`u` and `v` when `((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v` for some `k : ℤ`. -/
@[expose]
def secondCategorySetoid (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) : Setoid (Fin n → R) where
  r u v := ∃ k : ℤ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v
  iseqv :=
    { refl := fun u ↦ ⟨0, by simp⟩
      symm := by
        rintro u v ⟨k, rfl⟩
        exact ⟨-k, by rw [← mul_apply_eq_comp, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
      trans := by
        rintro u v w ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₂ + k₁, by rw [zpow_add, mul_apply_eq_comp]⟩ }

/-- Defining equation for `secondCategorySetoid`. -/
theorem secondCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    secondCategorySetoid R n c =
      { r := fun u v ↦ ∃ k : ℤ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v
        iseqv := (secondCategorySetoid R n c).iseqv } := rfl

@[simp]
theorem secondCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {u v : Fin n → R} :
    (secondCategorySetoid R n c).r u v ↔
      ∃ k : ℤ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v := Iff.rfl

/-- `(secondCategorySetoid R n c).r` coincides with the equivalence closure of the single-step
`c`-constacyclic shift `fun u v ↦ TauCeti.constacyclicShift R n c u = v`. -/
theorem secondCategorySetoid_eq_eqvGen (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    (secondCategorySetoid R n c).r =
      Relation.EqvGen (fun u v ↦ TauCeti.constacyclicShift R n c u = v) := by
  have hnat : ∀ (m : ℕ) (w : Fin n → R),
      Relation.EqvGen (fun x y ↦ TauCeti.constacyclicShift R n c x = y)
        w (((TauCeti.constacyclicShiftEquiv R n c) ^ m) w) := fun m ↦ by
    induction m with
    | zero => intro w; rw [pow_zero]; exact Relation.EqvGen.refl w
    | succ m ih =>
      intro w; rw [pow_succ', mul_apply_eq_comp]
      exact Relation.EqvGen.trans _ _ _ (ih w) (Relation.EqvGen.rel _ _ (by ext i; simp))
  ext u v
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat m u
    | negSucc m =>
      set w := ((TauCeti.constacyclicShiftEquiv R n c) ^ Int.negSucc m) u
      have hw : ((TauCeti.constacyclicShiftEquiv R n c) ^ (m + 1)) w = u := by
        rw [← zpow_natCast, ← mul_apply_eq_comp, ← zpow_add]
        have hsum : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        rw [hsum, zpow_zero]; rfl
      exact Relation.EqvGen.symm _ _ (hw ▸ hnat (m + 1) w)
  · intro h
    induction h with
    | rel x y hxy => exact ⟨1, by rw [zpow_one, ← hxy]; ext i; simp⟩
    | refl x => exact (secondCategorySetoid R n c).iseqv.refl x
    | symm _ _ _ ih => exact (secondCategorySetoid R n c).iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (secondCategorySetoid R n c).iseqv.trans ih₁ ih₂

/-- When `IsOfFinOrder c`, `(secondCategorySetoid R n c).r u v` reduces to `k : ℕ`. -/
theorem secondCategorySetoid_rel_iff_exists_nat_of_isOfFinOrder {R : Type*} [Semiring R] {n : ℕ}
    {c : Rˣ} (hc : IsOfFinOrder c) {u v : Fin n → R} :
    (secondCategorySetoid R n c).r u v ↔
      ∃ k : ℕ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v := by
  rw [secondCategorySetoid_rel_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(k : ℤ), by simpa using hk⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_constacyclicShiftEquiv_pow_eq_zpow (n := n) hc k
  exact ⟨m, by rw [hm, hk]⟩

/-- Over `[Finite R]`, `(secondCategorySetoid R n c).r u v` reduces to `k : ℕ`. -/
theorem secondCategorySetoid_rel_iff_exists_nat {R : Type*} [Semiring R] [Finite R] {n : ℕ}
    {c : Rˣ} {u v : Fin n → R} :
    (secondCategorySetoid R n c).r u v ↔
      ∃ k : ℕ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v :=
  secondCategorySetoid_rel_iff_exists_nat_of_isOfFinOrder (isOfFinOrder_of_finite c)

/-- Bounded-shift characterization of `secondCategorySetoid R n c` over `[Fintype Rˣ]`. -/
theorem secondCategorySetoid_rel_iff_exists_mem_range {R : Type*} [Semiring R] [Fintype Rˣ]
    {n : ℕ} {c : Rˣ} {u v : Fin n → R} :
    (secondCategorySetoid R n c).r u v ↔
      ∃ k ∈ Finset.range (Fintype.card Rˣ * n + 1),
        ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v := by
  rw [secondCategorySetoid_rel_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨(k : ℤ), by simpa using hk⟩⟩
  obtain ⟨m, hm_mem, hm⟩ := exists_mem_range_constacyclicShiftEquiv_pow_eq_zpow n c k
  exact ⟨m, hm_mem, by rw [hm, hk]⟩

theorem secondCategorySetoid_rel_zero_left {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {v : Fin n → R} : (secondCategorySetoid R n c).r 0 v ↔ v = 0 :=
  ⟨by rintro ⟨_, rfl⟩; simp, fun h ↦ h ▸ (secondCategorySetoid R n c).iseqv.refl 0⟩

/-- Computable decidability of `(secondCategorySetoid R n c).r` under
`[Fintype Rˣ] [DecidableEq R]`. -/
instance instDecidableRelSecondCategorySetoid {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R]
    (n : ℕ) (c : Rˣ) : DecidableRel (secondCategorySetoid R n c).r := fun _ _ ↦
  decidable_of_iff _ secondCategorySetoid_rel_iff_exists_mem_range.symm

/-- **Second-category generalized necklaces** of length `n` over `R` with shift constant `c : Rˣ`:
equivalence classes of words `Fin n → R` under `c`-constacyclic shifts. -/
@[expose] def SecondCategoryNecklace (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) : Type _ :=
  Quotient (secondCategorySetoid R n c)

/-- Defining equation for `SecondCategoryNecklace`. -/
theorem secondCategoryNecklace_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    SecondCategoryNecklace R n c = Quotient (secondCategorySetoid R n c) := rfl

namespace SecondCategoryNecklace

/-- Quotient projection sending `v : Fin n → R` to its second-category necklace class. -/
@[expose] def mk {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ} (v : Fin n → R) :
    SecondCategoryNecklace R n c :=
  Quotient.mk (secondCategorySetoid R n c) v

/-- Defining equation for `SecondCategoryNecklace.mk`. -/
theorem mk_def {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ} (v : Fin n → R) :
    SecondCategoryNecklace.mk (c := c) v = Quotient.mk (secondCategorySetoid R n c) v := rfl

@[simp, grind =]
theorem mk_eq_mk_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ} {u v : Fin n → R} :
    SecondCategoryNecklace.mk (c := c) u = SecondCategoryNecklace.mk (c := c) v ↔
      ∃ k : ℤ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u = v :=
  Quotient.eq (r := secondCategorySetoid R n c)

/-- Computable decidable equality on `SecondCategoryNecklace R n c` under
`[Fintype Rˣ] [DecidableEq R]`. -/
instance instDecidableEq {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R] (n : ℕ) (c : Rˣ) :
    DecidableEq (SecondCategoryNecklace R n c) :=
  @Quotient.decidableEq _ (secondCategorySetoid R n c) (instDecidableRelSecondCategorySetoid n c)

/-- Finite-type instance on `SecondCategoryNecklace R n c` over `[Fintype R]`. -/
noncomputable instance instFintype {R : Type*} [Semiring R] [Fintype R] (n : ℕ) (c : Rˣ) :
    Fintype (SecondCategoryNecklace R n c) := by
  classical exact Quotient.fintype (secondCategorySetoid R n c)

end SecondCategoryNecklace

/-- At unit `c = 1`, `SecondCategoryNecklace R n 1` is canonically equivalent to `Necklace R n`. -/
@[expose] def secondCategoryNecklaceOneEquiv (R : Type*) [Semiring R] (n : ℕ) :
    SecondCategoryNecklace R n 1 ≃ Necklace R n :=
  Quotient.congrRight fun u v ↦ by
    have hstep :
        (fun x y : Fin n → R ↦ TauCeti.constacyclicShift R n 1 x = y) =
          (fun x y : Fin n → R ↦ wordRotate n 1 x = y) := by
      funext x y; rw [TauCeti.constacyclicShift_one]
      have hx : TauCeti.cyclicShift R n x = wordRotate n 1 x := by
        ext i; rw [TauCeti.cyclicShift_apply, wordRotate_apply, pow_one]
      rw [hx]
    have hrel := congrFun (congrFun (secondCategorySetoid_eq_eqvGen R n 1) u) v
    have hneck := congrFun (congrFun (necklaceSetoid_eq_eqvGen R n) u) v
    rw [hstep, ← hneck] at hrel; exact Eq.to_iff hrel

@[simp, grind =]
theorem secondCategoryNecklaceOneEquiv_mk {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    secondCategoryNecklaceOneEquiv R n (SecondCategoryNecklace.mk v) = Necklace.mk v := rfl

@[simp, grind =]
theorem secondCategoryNecklaceOneEquiv_symm_mk {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    (secondCategoryNecklaceOneEquiv R n).symm (Necklace.mk v) = SecondCategoryNecklace.mk v := rfl

end SecondCategory

/-! #### 2.3 Third category of generalized necklaces -/

section ThirdCategory

/-- The third-category generalized-necklace `Setoid` on `Fin n → R` attached to `c : Rˣ`, relating
`u` and `v` when `v` is obtained from `u` by an integer power of the `c`-constacyclic shift and
left multiplication by `t : Rˣ`. -/
@[expose]
def thirdCategorySetoid (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) : Setoid (Fin n → R) where
  r u v := ∃ (k : ℤ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v
  iseqv :=
    { refl := fun u ↦ ⟨0, 1, by simp⟩
      symm := by
        rintro u v ⟨k, t, rfl⟩
        refine ⟨-k, t⁻¹, ?_⟩
        rw [LinearEquiv.map_smul, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_smul, ← mul_apply_eq_comp, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
      trans := by
        rintro u v w ⟨k₁, t₁, rfl⟩ ⟨k₂, t₂, rfl⟩
        exact ⟨k₂ + k₁, t₂ * t₁, by
          rw [LinearEquiv.map_smul, ← mul_smul, ← Units.val_mul, zpow_add, mul_apply_eq_comp]⟩ }

/-- Defining equation for `thirdCategorySetoid`. -/
theorem thirdCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    thirdCategorySetoid R n c =
      { r := fun u v ↦
          ∃ (k : ℤ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v
        iseqv := (thirdCategorySetoid R n c).iseqv } := rfl

@[simp]
theorem thirdCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {u v : Fin n → R} :
    (thirdCategorySetoid R n c).r u v ↔
      ∃ (k : ℤ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v := Iff.rfl

/-- `(thirdCategorySetoid R n c).r` coincides with the equivalence closure of single-step
`c`-constacyclic shift, unit scalar multiplication, or their composite. -/
theorem thirdCategorySetoid_eq_eqvGen (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    (thirdCategorySetoid R n c).r =
      Relation.EqvGen (fun u v ↦
        TauCeti.constacyclicShift R n c u = v ∨
          (∃ t : Rˣ, (t : R) • u = v) ∨
          (∃ t : Rˣ, (t : R) • TauCeti.constacyclicShift R n c u = v)) := by
  have hmono : ∀ {a b : Fin n → R},
      Relation.EqvGen (fun x y ↦ TauCeti.constacyclicShift R n c x = y) a b →
        Relation.EqvGen
          (fun x y ↦
            TauCeti.constacyclicShift R n c x = y ∨
              (∃ s : Rˣ, (s : R) • x = y) ∨
              (∃ s : Rˣ, (s : R) • TauCeti.constacyclicShift R n c x = y))
          a b := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (Or.inl h)
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  ext u v
  constructor
  · rintro ⟨k, t, rfl⟩
    have hsec : (secondCategorySetoid R n c).r u
        (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) := ⟨k, rfl⟩
    rw [secondCategorySetoid_eq_eqvGen] at hsec
    exact Relation.EqvGen.trans _ _ _ (hmono hsec)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨t, rfl⟩)))
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with h | ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨1, 1, by rw [zpow_one, Units.val_one, one_smul, ← h]; ext i; simp⟩
      · exact ⟨0, t, by simpa using ht⟩
      · exact ⟨1, t, by rw [zpow_one, ← ht]; ext i; simp⟩
    | refl x => exact (thirdCategorySetoid R n c).iseqv.refl x
    | symm _ _ _ ih => exact (thirdCategorySetoid R n c).iseqv.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact (thirdCategorySetoid R n c).iseqv.trans ih₁ ih₂

/-- When `IsOfFinOrder c`, `(thirdCategorySetoid R n c).r u v` reduces to `k : ℕ` and `t : Rˣ`. -/
theorem thirdCategorySetoid_rel_iff_exists_nat_of_isOfFinOrder {R : Type*} [Semiring R] {n : ℕ}
    {c : Rˣ} (hc : IsOfFinOrder c) {u v : Fin n → R} :
    (thirdCategorySetoid R n c).r u v ↔
      ∃ (k : ℕ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v := by
  rw [thirdCategorySetoid_rel_iff]
  refine ⟨fun ⟨k, t, hk⟩ ↦ ?_, fun ⟨k, t, hk⟩ ↦ ⟨(k : ℤ), t, by simpa using hk⟩⟩
  obtain ⟨m, hm⟩ := exists_nat_constacyclicShiftEquiv_pow_eq_zpow (n := n) hc k
  exact ⟨m, t, by rw [hm, hk]⟩

/-- Over `[Finite R]`, `(thirdCategorySetoid R n c).r u v` reduces to `k : ℕ` and `t : Rˣ`. -/
theorem thirdCategorySetoid_rel_iff_exists_nat {R : Type*} [Semiring R] [Finite R] {n : ℕ}
    {c : Rˣ} {u v : Fin n → R} :
    (thirdCategorySetoid R n c).r u v ↔
      ∃ (k : ℕ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v :=
  thirdCategorySetoid_rel_iff_exists_nat_of_isOfFinOrder (isOfFinOrder_of_finite c)

/-- Over `[Finite R]` with `0 < n`, `(thirdCategorySetoid R n c).r u v` reduces to
`k ∈ Finset.Icc 1 (orderOf c * n)` and `t : Rˣ`. -/
theorem thirdCategorySetoid_rel_iff_exists_mem_Icc {R : Type*} [Semiring R] [Finite R] {n : ℕ}
    (hn : 0 < n) {c : Rˣ} {u v : Fin n → R} :
    (thirdCategorySetoid R n c).r u v ↔
      ∃ k ∈ Finset.Icc 1 (orderOf c * n), ∃ t : Rˣ,
        (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v := by
  rw [thirdCategorySetoid_rel_iff]
  refine ⟨fun ⟨k, t, hk⟩ ↦ ?_, fun ⟨k, _, t, hk⟩ ↦ ⟨(k : ℤ), t, by simpa using hk⟩⟩
  obtain ⟨m, hm_mem, hm⟩ :=
    exists_mem_Icc_constacyclicShiftEquiv_pow_eq_zpow hn (isOfFinOrder_of_finite c) k
  exact ⟨m, hm_mem, t, by rw [hm, hk]⟩

/-- Bounded-shift characterization of `thirdCategorySetoid R n c` over `[Fintype Rˣ]`. -/
theorem thirdCategorySetoid_rel_iff_exists_mem_range {R : Type*} [Semiring R] [Fintype Rˣ]
    {n : ℕ} {c : Rˣ} {u v : Fin n → R} :
    (thirdCategorySetoid R n c).r u v ↔
      ∃ k ∈ Finset.range (Fintype.card Rˣ * n + 1), ∃ t : Rˣ,
        (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v := by
  rw [thirdCategorySetoid_rel_iff]
  refine ⟨fun ⟨k, t, hk⟩ ↦ ?_, fun ⟨k, _, t, hk⟩ ↦ ⟨(k : ℤ), t, by simpa using hk⟩⟩
  obtain ⟨m, hm_mem, hm⟩ := exists_mem_range_constacyclicShiftEquiv_pow_eq_zpow n c k
  exact ⟨m, hm_mem, t, by rw [hm, hk]⟩

theorem thirdCategorySetoid_rel_zero_left {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {v : Fin n → R} : (thirdCategorySetoid R n c).r 0 v ↔ v = 0 :=
  ⟨by rintro ⟨_, _, rfl⟩; simp, fun h ↦ h ▸ (thirdCategorySetoid R n c).iseqv.refl 0⟩

/-- Computable decidability of `(thirdCategorySetoid R n c).r` under
`[Fintype Rˣ] [DecidableEq R]`. -/
instance instDecidableRelThirdCategorySetoid {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R]
    (n : ℕ) (c : Rˣ) : DecidableRel (thirdCategorySetoid R n c).r := fun _ _ ↦
  decidable_of_iff _ thirdCategorySetoid_rel_iff_exists_mem_range.symm

/-- **Third-category generalized necklaces** of length `n` over `R` with shift constant `c : Rˣ`:
equivalence classes of words `Fin n → R` under `c`-constacyclic shifts and unit scalar
multiplication. -/
@[expose] def ThirdCategoryNecklace (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) : Type _ :=
  Quotient (thirdCategorySetoid R n c)

/-- Defining equation for `ThirdCategoryNecklace`. -/
theorem thirdCategoryNecklace_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    ThirdCategoryNecklace R n c = Quotient (thirdCategorySetoid R n c) := rfl

namespace ThirdCategoryNecklace

/-- Quotient projection sending `v : Fin n → R` to its third-category necklace class. -/
@[expose] def mk {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ} (v : Fin n → R) :
    ThirdCategoryNecklace R n c :=
  Quotient.mk (thirdCategorySetoid R n c) v

/-- Defining equation for `ThirdCategoryNecklace.mk`. -/
theorem mk_def {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ} (v : Fin n → R) :
    ThirdCategoryNecklace.mk (c := c) v = Quotient.mk (thirdCategorySetoid R n c) v := rfl

@[simp, grind =]
theorem mk_eq_mk_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ} {u v : Fin n → R} :
    ThirdCategoryNecklace.mk (c := c) u = ThirdCategoryNecklace.mk (c := c) v ↔
      ∃ (k : ℤ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u) = v :=
  Quotient.eq (r := thirdCategorySetoid R n c)

/-- Computable decidable equality on `ThirdCategoryNecklace R n c` under
`[Fintype Rˣ] [DecidableEq R]`. -/
instance instDecidableEq {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R] (n : ℕ) (c : Rˣ) :
    DecidableEq (ThirdCategoryNecklace R n c) :=
  @Quotient.decidableEq _ (thirdCategorySetoid R n c) (instDecidableRelThirdCategorySetoid n c)

/-- Finite-type instance on `ThirdCategoryNecklace R n c` over `[Fintype R]`. -/
noncomputable instance instFintype {R : Type*} [Semiring R] [Fintype R] (n : ℕ) (c : Rˣ) :
    Fintype (ThirdCategoryNecklace R n c) := by
  classical exact Quotient.fintype (thirdCategorySetoid R n c)

end ThirdCategoryNecklace

/-- At unit `c = 1`, `ThirdCategoryNecklace R n 1` is canonically equivalent to
`FirstCategoryNecklace R n`. -/
@[expose] def thirdCategoryNecklaceOneEquiv (R : Type*) [Semiring R] (n : ℕ) :
    ThirdCategoryNecklace R n 1 ≃ FirstCategoryNecklace R n :=
  Quotient.congrRight fun u v ↦ by
    have hrel := congrFun (congrFun (thirdCategorySetoid_eq_eqvGen R n 1) u) v
    have hfirst := congrFun (congrFun (firstCategorySetoid_eq_eqvGen R n) u) v
    rw [TauCeti.constacyclicShift_one, ← hfirst] at hrel; exact Eq.to_iff hrel

@[simp, grind =]
theorem thirdCategoryNecklaceOneEquiv_mk {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    thirdCategoryNecklaceOneEquiv R n (ThirdCategoryNecklace.mk v) = FirstCategoryNecklace.mk v :=
  rfl

@[simp, grind =]
theorem thirdCategoryNecklaceOneEquiv_symm_mk {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    (thirdCategoryNecklaceOneEquiv R n).symm (FirstCategoryNecklace.mk v) =
      ThirdCategoryNecklace.mk v := rfl

end ThirdCategory

/-! ### 3. Singleton zero-class splitting and finite group actions on nonzero words -/

section NonzeroZeroSplitting

/-- Canonical equivalence splitting off the singleton equivalence class `{0}` of a setoid `s` on
`α` whose zero class is `{0}` (`∀ v, s.r 0 v ↔ v = 0`). -/
@[expose] noncomputable def zeroSingletonEquivOption {α : Type*} [Zero α] (s : Setoid α)
    (h0 : ∀ v : α, s.r 0 v ↔ v = 0) :
    Quotient s ≃ Option (Quotient (Setoid.comap (Subtype.val : {v : α // v ≠ 0} → α) s)) where
  toFun := Quotient.lift
    (fun v : α ↦ @dite _ (v = 0) (Classical.propDecidable _) (fun _ ↦ none)
      (fun hv ↦ some (Quotient.mk (Setoid.comap Subtype.val s) ⟨v, hv⟩)))
    (fun u v huv ↦ by
      classical
      by_cases hu : u = 0
      · subst hu; simp [(h0 v).mp huv]
      · have hv : v ≠ 0 := fun hv0 ↦ hu ((h0 u).mp (s.iseqv.symm (hv0 ▸ huv)))
        simp only [hu, hv, ↓reduceDIte, Option.some.injEq]; exact Quotient.sound huv)
  invFun o := match o with
    | none => Quotient.mk s 0
    | some q => Quotient.lift (fun x : {v : α // v ≠ 0} ↦ Quotient.mk s x.1)
        (fun _ _ hxy ↦ Quotient.sound hxy) q
  left_inv := Quotient.ind fun v ↦ by
    classical
    change (match @dite _ (v = 0) (Classical.propDecidable _) (fun _ ↦ none)
        (fun hv ↦ some (Quotient.mk (Setoid.comap Subtype.val s) ⟨v, hv⟩)) with
      | none => Quotient.mk s 0
      | some q => Quotient.lift (fun x : {v : α // v ≠ 0} ↦ Quotient.mk s x.1) _ q) =
      Quotient.mk s v
    split_ifs with hv
    · exact congrArg (Quotient.mk s) hv.symm
    · rfl
  right_inv o := by
    classical
    cases o with
    | none =>
      change @dite _ ((0 : α) = 0) (Classical.propDecidable _) (fun _ ↦ none) _ = none; simp
    | some q =>
      refine Quotient.inductionOn q fun x ↦ ?_
      change @dite _ (x.1 = 0) (Classical.propDecidable _) (fun _ ↦ none)
        (fun hv ↦ some (Quotient.mk (Setoid.comap Subtype.val s) ⟨x.1, hv⟩)) = _
      simp [x.2]

/-- Restriction of `secondCategorySetoid R n c` to nonzero words `{v : Fin n → R // v ≠ 0}`. -/
@[expose] def nonzeroSecondCategorySetoid (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    Setoid {v : Fin n → R // v ≠ 0} :=
  Setoid.comap Subtype.val (secondCategorySetoid R n c)

/-- Defining equation for `nonzeroSecondCategorySetoid`. -/
theorem nonzeroSecondCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    nonzeroSecondCategorySetoid R n c = Setoid.comap Subtype.val (secondCategorySetoid R n c) := rfl

@[simp]
theorem nonzeroSecondCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {u v : {v : Fin n → R // v ≠ 0}} :
    (nonzeroSecondCategorySetoid R n c).r u v ↔
      ∃ k : ℤ, ((TauCeti.constacyclicShiftEquiv R n c) ^ k) u.1 = v.1 := Iff.rfl

/-- Finite-type instance on `Quotient (nonzeroSecondCategorySetoid R n c)` over `[Fintype R]`. -/
noncomputable instance instFintypeQuotientNonzeroSecondCategory {R : Type*} [Semiring R]
    [Fintype R] (n : ℕ) (c : Rˣ) : Fintype (Quotient (nonzeroSecondCategorySetoid R n c)) := by
  classical exact Quotient.fintype (nonzeroSecondCategorySetoid R n c)

/-- Canonical equivalence splitting off `{0}` from `SecondCategoryNecklace R n c`. -/
@[expose]
noncomputable def secondCategoryNecklaceEquivOption (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    SecondCategoryNecklace R n c ≃ Option (Quotient (nonzeroSecondCategorySetoid R n c)) :=
  zeroSingletonEquivOption (secondCategorySetoid R n c) fun _ ↦ secondCategorySetoid_rel_zero_left

@[simp]
theorem secondCategoryNecklaceEquivOption_mk_zero {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ) :
    secondCategoryNecklaceEquivOption R n c (SecondCategoryNecklace.mk 0) = none := by
  classical
  change @dite _ ((0 : Fin n → R) = 0) (Classical.propDecidable _) (fun _ ↦ none) _ = none; simp

/-- On `v ≠ 0`, `secondCategoryNecklaceEquivOption` produces `some` of its nonzero class. -/
theorem secondCategoryNecklaceEquivOption_mk_of_ne_zero {R : Type*} [Semiring R] {n : ℕ} (c : Rˣ)
    {v : Fin n → R} (hv : v ≠ 0) :
    secondCategoryNecklaceEquivOption R n c (SecondCategoryNecklace.mk v) =
      some (Quotient.mk (nonzeroSecondCategorySetoid R n c) ⟨v, hv⟩) := by
  classical
  change @dite _ (v = 0) (Classical.propDecidable _) (fun _ ↦ none)
    (fun hv' ↦ some (Quotient.mk (nonzeroSecondCategorySetoid R n c) ⟨v, hv'⟩)) = _
  simp [hv]

@[simp]
theorem secondCategoryNecklaceEquivOption_symm_none {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ) :
    (secondCategoryNecklaceEquivOption R n c).symm none = SecondCategoryNecklace.mk 0 := rfl

@[simp]
theorem secondCategoryNecklaceEquivOption_symm_some_mk {R : Type*} [Semiring R] {n : ℕ} (c : Rˣ)
    (x : {v : Fin n → R // v ≠ 0}) :
    (secondCategoryNecklaceEquivOption R n c).symm
        (some (Quotient.mk (nonzeroSecondCategorySetoid R n c) x)) =
      SecondCategoryNecklace.mk x.1 := rfl

/-- Over `[Fintype R]`, `Fintype.card (SecondCategoryNecklace R n c)` equals the number of nonzero
second-category classes plus `1`. -/
theorem card_secondCategoryNecklace_eq_card_nonzero_add_one {R : Type*} [Semiring R] [Fintype R]
    (n : ℕ) (c : Rˣ) :
    Fintype.card (SecondCategoryNecklace R n c) =
      Fintype.card (Quotient (nonzeroSecondCategorySetoid R n c)) + 1 := by
  rw [Fintype.card_congr (secondCategoryNecklaceEquivOption R n c), Fintype.card_option]

/-- Restriction of `thirdCategorySetoid R n c` to nonzero words `{v : Fin n → R // v ≠ 0}`. -/
@[expose] def nonzeroThirdCategorySetoid (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    Setoid {v : Fin n → R // v ≠ 0} :=
  Setoid.comap Subtype.val (thirdCategorySetoid R n c)

/-- Defining equation for `nonzeroThirdCategorySetoid`. -/
theorem nonzeroThirdCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    nonzeroThirdCategorySetoid R n c = Setoid.comap Subtype.val (thirdCategorySetoid R n c) := rfl

@[simp]
theorem nonzeroThirdCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {u v : {v : Fin n → R // v ≠ 0}} :
    (nonzeroThirdCategorySetoid R n c).r u v ↔
      ∃ (k : ℤ) (t : Rˣ), (t : R) • (((TauCeti.constacyclicShiftEquiv R n c) ^ k) u.1) = v.1 :=
  Iff.rfl

/-- Finite-type instance on `Quotient (nonzeroThirdCategorySetoid R n c)` over `[Fintype R]`. -/
noncomputable instance instFintypeQuotientNonzeroThirdCategory {R : Type*} [Semiring R] [Fintype R]
    (n : ℕ) (c : Rˣ) : Fintype (Quotient (nonzeroThirdCategorySetoid R n c)) := by
  classical exact Quotient.fintype (nonzeroThirdCategorySetoid R n c)

/-- Canonical equivalence splitting off `{0}` from `ThirdCategoryNecklace R n c`. -/
@[expose]
noncomputable def thirdCategoryNecklaceEquivOption (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    ThirdCategoryNecklace R n c ≃ Option (Quotient (nonzeroThirdCategorySetoid R n c)) :=
  zeroSingletonEquivOption (thirdCategorySetoid R n c) fun _ ↦ thirdCategorySetoid_rel_zero_left

@[simp]
theorem thirdCategoryNecklaceEquivOption_mk_zero {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ) :
    thirdCategoryNecklaceEquivOption R n c (ThirdCategoryNecklace.mk 0) = none := by
  classical
  change @dite _ ((0 : Fin n → R) = 0) (Classical.propDecidable _) (fun _ ↦ none) _ = none; simp

/-- On `v ≠ 0`, `thirdCategoryNecklaceEquivOption` produces `some` of its nonzero class. -/
theorem thirdCategoryNecklaceEquivOption_mk_of_ne_zero {R : Type*} [Semiring R] {n : ℕ} (c : Rˣ)
    {v : Fin n → R} (hv : v ≠ 0) :
    thirdCategoryNecklaceEquivOption R n c (ThirdCategoryNecklace.mk v) =
      some (Quotient.mk (nonzeroThirdCategorySetoid R n c) ⟨v, hv⟩) := by
  classical
  change @dite _ (v = 0) (Classical.propDecidable _) (fun _ ↦ none)
    (fun hv' ↦ some (Quotient.mk (nonzeroThirdCategorySetoid R n c) ⟨v, hv'⟩)) = _
  simp [hv]

@[simp]
theorem thirdCategoryNecklaceEquivOption_symm_none {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ) :
    (thirdCategoryNecklaceEquivOption R n c).symm none = ThirdCategoryNecklace.mk 0 := rfl

@[simp]
theorem thirdCategoryNecklaceEquivOption_symm_some_mk {R : Type*} [Semiring R] {n : ℕ} (c : Rˣ)
    (x : {v : Fin n → R // v ≠ 0}) :
    (thirdCategoryNecklaceEquivOption R n c).symm
        (some (Quotient.mk (nonzeroThirdCategorySetoid R n c) x)) =
      ThirdCategoryNecklace.mk x.1 := rfl

/-- Over `[Fintype R]`, `Fintype.card (ThirdCategoryNecklace R n c)` equals the number of nonzero
third-category classes plus `1`. -/
theorem card_thirdCategoryNecklace_eq_card_nonzero_add_one {R : Type*} [Semiring R] [Fintype R]
    (n : ℕ) (c : Rˣ) :
    Fintype.card (ThirdCategoryNecklace R n c) =
      Fintype.card (Quotient (nonzeroThirdCategorySetoid R n c)) + 1 := by
  rw [Fintype.card_congr (thirdCategoryNecklaceEquivOption R n c), Fintype.card_option]

end NonzeroZeroSplitting

section GroupActionBridges

/-- Finite cyclic group action of `Multiplicative (ZMod (orderOf c * n))` on nonzero words
`{v : Fin n → F // v ≠ 0}` over a finite field `F` (`n ≠ 0`). -/
@[expose, instance_reducible]
noncomputable def constacyclicSecondMulAction (F : Type*) [Field F] [Fintype F] (n : ℕ) [NeZero n]
    (c : Fˣ) : MulAction (Multiplicative (ZMod (orderOf c * n))) {v : Fin n → F // v ≠ 0} where
  smul g v :=
    ⟨((TauCeti.constacyclicShiftEquiv F n c) ^ g.toAdd.val) v.1,
      ((TauCeti.constacyclicShiftEquiv F n c) ^ g.toAdd.val).map_ne_zero_iff.mpr v.2⟩
  one_smul v := Subtype.ext <| by
    change ((TauCeti.constacyclicShiftEquiv F n c) ^ (0 : ZMod (orderOf c * n)).val) v.1 = v.1
    rw [ZMod.val_zero, pow_zero]; rfl
  mul_smul g₁ g₂ v := Subtype.ext <| by
    have : NeZero (orderOf c * n) :=
      ⟨(Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos (NeZero.pos n)).ne'⟩
    change ((TauCeti.constacyclicShiftEquiv F n c) ^ (g₁.toAdd + g₂.toAdd).val) v.1 =
      ((TauCeti.constacyclicShiftEquiv F n c) ^ g₁.toAdd.val)
        (((TauCeti.constacyclicShiftEquiv F n c) ^ g₂.toAdd.val) v.1)
    rw [ZMod.val_add,
      pow_mod_eq_of_pow_eq_one (TauCeti.constacyclicShiftEquiv_pow_orderOf_mul F n c), pow_add,
      mul_apply_eq_comp]

/-- Commuting finite group action of `Multiplicative (ZMod (orderOf c * n)) × Fˣ` on nonzero words
`{v : Fin n → F // v ≠ 0}` over a finite field `F` (`n ≠ 0`). -/
@[expose, instance_reducible]
noncomputable def constacyclicThirdMulAction (F : Type*) [Field F] [Fintype F] (n : ℕ) [NeZero n]
    (c : Fˣ) :
    MulAction (Multiplicative (ZMod (orderOf c * n)) × Fˣ) {v : Fin n → F // v ≠ 0} where
  smul p v :=
    ⟨(p.2 : F) • (((TauCeti.constacyclicShiftEquiv F n c) ^ p.1.toAdd.val) v.1),
      smul_ne_zero p.2.ne_zero
        (((TauCeti.constacyclicShiftEquiv F n c) ^ p.1.toAdd.val).map_ne_zero_iff.mpr v.2)⟩
  one_smul v := Subtype.ext <| by
    change ((1 : Fˣ) : F) •
      (((TauCeti.constacyclicShiftEquiv F n c) ^ (0 : ZMod (orderOf c * n)).val) v.1) = v.1
    rw [ZMod.val_zero, pow_zero, Units.val_one, one_smul]; rfl
  mul_smul p₁ p₂ v := Subtype.ext <| by
    have : NeZero (orderOf c * n) :=
      ⟨(Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos (NeZero.pos n)).ne'⟩
    change ((p₁.2 * p₂.2 : Fˣ) : F) •
      (((TauCeti.constacyclicShiftEquiv F n c) ^ (p₁.1.toAdd + p₂.1.toAdd).val) v.1) =
      (p₁.2 : F) • (((TauCeti.constacyclicShiftEquiv F n c) ^ p₁.1.toAdd.val)
        ((p₂.2 : F) • (((TauCeti.constacyclicShiftEquiv F n c) ^ p₂.1.toAdd.val) v.1)))
    rw [ZMod.val_add,
      pow_mod_eq_of_pow_eq_one (TauCeti.constacyclicShiftEquiv_pow_orderOf_mul F n c), pow_add,
      mul_apply_eq_comp, LinearEquiv.map_smul, ← mul_smul, Units.val_mul]

scoped[Papers.arxiv_1808_03155] attribute [instance]
  constacyclicSecondMulAction constacyclicThirdMulAction

@[simp, grind =]
theorem constacyclicSecondMulAction_smul_coe {F : Type*} [Field F] [Fintype F] {n : ℕ} [NeZero n]
    {c : Fˣ} (g : Multiplicative (ZMod (orderOf c * n))) (v : {v : Fin n → F // v ≠ 0}) :
    ((g • v : {v : Fin n → F // v ≠ 0}) : Fin n → F) =
      ((TauCeti.constacyclicShiftEquiv F n c) ^ g.toAdd.val) v.1 := rfl

@[simp, grind =]
theorem constacyclicThirdMulAction_smul_coe {F : Type*} [Field F] [Fintype F] {n : ℕ} [NeZero n]
    {c : Fˣ} (p : Multiplicative (ZMod (orderOf c * n)) × Fˣ) (v : {v : Fin n → F // v ≠ 0}) :
    ((p • v : {v : Fin n → F // v ≠ 0}) : Fin n → F) =
      (p.2 : F) • (((TauCeti.constacyclicShiftEquiv F n c) ^ p.1.toAdd.val) v.1) := rfl

/-- Over `[Field F] [Fintype F]` (`n ≠ 0`), the orbit relation of
`Multiplicative (ZMod (orderOf c * n))` on `{v : Fin n → F // v ≠ 0}` equals
`nonzeroSecondCategorySetoid F n c`. -/
theorem orbitRel_constacyclicSecond_eq_nonzeroSecondCategorySetoid (F : Type*) [Field F]
    [Fintype F] (n : ℕ) [NeZero n] (c : Fˣ) :
    MulAction.orbitRel (Multiplicative (ZMod (orderOf c * n))) {v : Fin n → F // v ≠ 0} =
      nonzeroSecondCategorySetoid F n c := by
  have : NeZero (orderOf c * n) :=
    ⟨(Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos (NeZero.pos n)).ne'⟩
  ext u v
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact (nonzeroSecondCategorySetoid F n c).iseqv.symm
      ⟨(g.toAdd.val : ℤ), by rw [zpow_natCast]; rfl⟩
  · intro huv
    obtain ⟨k, hk⟩ := secondCategorySetoid_rel_iff_exists_nat.mp
      ((nonzeroSecondCategorySetoid F n c).iseqv.symm huv)
    refine ⟨Multiplicative.ofAdd (k : ZMod (orderOf c * n)), Subtype.ext ?_⟩
    rw [constacyclicSecondMulAction_smul_coe, toAdd_ofAdd, ZMod.val_natCast,
      pow_mod_eq_of_pow_eq_one (TauCeti.constacyclicShiftEquiv_pow_orderOf_mul F n c), hk]

/-- Canonical equivalence between `Quotient (nonzeroSecondCategorySetoid F n c)` and the orbit
quotient of `Multiplicative (ZMod (orderOf c * n))` on `{v : Fin n → F // v ≠ 0}`. -/
@[expose]
noncomputable def nonzeroSecondCategoryEquivOrbitQuotient (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [NeZero n] (c : Fˣ) :
    Quotient (nonzeroSecondCategorySetoid F n c) ≃
      MulAction.orbitRel.Quotient (Multiplicative (ZMod (orderOf c * n)))
        {v : Fin n → F // v ≠ 0} :=
  Quotient.congrRight fun _ _ ↦ by
    rw [orbitRel_constacyclicSecond_eq_nonzeroSecondCategorySetoid]

/-- Over `[Field F] [Fintype F]` (`n ≠ 0`), the orbit relation of
`Multiplicative (ZMod (orderOf c * n)) × Fˣ` on `{v : Fin n → F // v ≠ 0}` equals
`nonzeroThirdCategorySetoid F n c`. -/
theorem orbitRel_constacyclicThird_eq_nonzeroThirdCategorySetoid (F : Type*) [Field F] [Fintype F]
    (n : ℕ) [NeZero n] (c : Fˣ) :
    MulAction.orbitRel (Multiplicative (ZMod (orderOf c * n)) × Fˣ) {v : Fin n → F // v ≠ 0} =
      nonzeroThirdCategorySetoid F n c := by
  have : NeZero (orderOf c * n) :=
    ⟨(Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos (NeZero.pos n)).ne'⟩
  ext u v
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨p, rfl⟩
    exact (nonzeroThirdCategorySetoid F n c).iseqv.symm
      ⟨(p.1.toAdd.val : ℤ), p.2, by rw [zpow_natCast]; rfl⟩
  · intro huv
    obtain ⟨k, t, hk⟩ := thirdCategorySetoid_rel_iff_exists_nat.mp
      ((nonzeroThirdCategorySetoid F n c).iseqv.symm huv)
    refine ⟨(Multiplicative.ofAdd (k : ZMod (orderOf c * n)), t), Subtype.ext ?_⟩
    rw [constacyclicThirdMulAction_smul_coe, toAdd_ofAdd, ZMod.val_natCast,
      pow_mod_eq_of_pow_eq_one (TauCeti.constacyclicShiftEquiv_pow_orderOf_mul F n c), hk]

/-- Canonical equivalence between `Quotient (nonzeroThirdCategorySetoid F n c)` and the orbit
quotient of `Multiplicative (ZMod (orderOf c * n)) × Fˣ` on `{v : Fin n → F // v ≠ 0}`. -/
@[expose]
noncomputable def nonzeroThirdCategoryEquivOrbitQuotient (F : Type*) [Field F] [Fintype F] (n : ℕ)
    [NeZero n] (c : Fˣ) :
    Quotient (nonzeroThirdCategorySetoid F n c) ≃
      MulAction.orbitRel.Quotient (Multiplicative (ZMod (orderOf c * n)) × Fˣ)
        {v : Fin n → F // v ≠ 0} :=
  Quotient.congrRight fun _ _ ↦ by
    rw [orbitRel_constacyclicThird_eq_nonzeroThirdCategorySetoid]

end GroupActionBridges

/-! ### 4. Closed-form Burnside enumeration formulas and erratum counterexample -/

/-! #### 4.1 Classical necklaces `N_q(n)` and unbound-`m` counterexample -/

section ClassicalMoreauAndErratum

/-- Moreau's rational closed-form expression `(1 / n) * ∑ d ∈ n.divisors, φ(n / d) * q ^ d` for the
number of `q`-ary classical necklaces of positive length `n`. -/
@[expose] def moreauFormula (q n : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (q : ℚ) ^ d

/-- Defining equation for `moreauFormula`. -/
theorem moreauFormula_def (q n : ℕ) :
    moreauFormula q n =
      (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (q : ℚ) ^ d := rfl

/-- For any finite alphabet `α` and `0 < n`, `(Fintype.card (Necklace α n) : ℚ)` equals
`moreauFormula (Fintype.card α) n`. -/
theorem card_necklace_eq_moreauFormula {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n) :
    (Fintype.card (Necklace α n) : ℚ) = moreauFormula (Fintype.card α) n :=
  card_necklace_eq_rat hn

/-- The literal unedited expression `(1 / n) * ∑ d ∈ n.divisors, φ(m / d) * q ^ d` printed in
Section 1 (`main.tex` line 59) with an unbound parameter `m` inside `φ(m / d)`. -/
@[expose] def paperUnrepairedNecklaceExpr (q n m : ℕ) : ℚ :=
  (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (Nat.totient (m / d) : ℚ) * (q : ℚ) ^ d

/-- Defining equation for `paperUnrepairedNecklaceExpr`. -/
theorem paperUnrepairedNecklaceExpr_def (q n m : ℕ) :
    paperUnrepairedNecklaceExpr q n m =
      (1 / (n : ℚ)) * ∑ d ∈ n.divisors, (Nat.totient (m / d) : ℚ) * (q : ℚ) ^ d := rfl

@[simp]
theorem paperUnrepairedNecklaceExpr_self (q n : ℕ) :
    paperUnrepairedNecklaceExpr q n n = moreauFormula q n := rfl

/-- **Source erratum counterexample (`arXiv:1808.03155v1`, Section 1, `main.tex` line 59)**:
over `ZMod 5` (`q = 5`) at length `n = 2 > 0`, taking `m = 6` makes `d ∣ m` hold for every divisor
`d ∈ (2 : ℕ).divisors` (so `m / d` is exact integer division without truncation), yet
`paperUnrepairedNecklaceExpr (Fintype.card (ZMod 5)) 2 6 = 30` while
`Fintype.card (Necklace (ZMod 5) 2) = 15`. -/
theorem erratum_necklace_unbound_m_counterexample :
    (∀ d ∈ (2 : ℕ).divisors, d ∣ 6) ∧
      (Fintype.card (Necklace (ZMod 5) 2) : ℚ) = 15 ∧
      paperUnrepairedNecklaceExpr (Fintype.card (ZMod 5)) 2 6 = 30 ∧
      paperUnrepairedNecklaceExpr (Fintype.card (ZMod 5)) 2 6 ≠
        (Fintype.card (Necklace (ZMod 5) 2) : ℚ) := by
  have hdvd : ∀ d ∈ (2 : ℕ).divisors, d ∣ 6 := by decide
  have hcard_nat : Fintype.card (Necklace (ZMod 5) 2) = 15 := by
    rw [card_necklace_prime Nat.prime_two, ZMod.card]; decide
  have hcard : (Fintype.card (Necklace (ZMod 5) 2) : ℚ) = 15 := by exact_mod_cast hcard_nat
  have hexpr : paperUnrepairedNecklaceExpr (Fintype.card (ZMod 5)) 2 6 = 30 := by
    rw [paperUnrepairedNecklaceExpr_def, ZMod.card, Nat.Prime.divisors Nat.prime_two,
      Finset.sum_pair (by decide)]
    have htot6 : Nat.totient (6 / 1) = 2 := by decide
    have htot3 : Nat.totient (6 / 2) = 2 := by decide
    rw [htot6, htot3]; norm_num
  exact ⟨hdvd, hcard, hexpr, by rw [hexpr, hcard]; norm_num⟩

end ClassicalMoreauAndErratum

/-! #### 4.2 Fixed-point count on nonzero words and reindexing helpers -/

section NonzeroFixedPointHelpers

private lemma card_nonzero_scaledFixedSubspace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} [NeZero n] (c t : Fˣ) (i : ℕ) :
    Fintype.card {w : TauCeti.constacyclicScaledFixedSubspace F n c t i // w ≠ 0} =
      if t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1 then
        Fintype.card F ^ Nat.gcd n i - 1
      else 0 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ]
  split_ifs with h
  · rw [TauCeti.card_constacyclicScaledFixedSubspace_of_eq_one h]
  · rw [TauCeti.card_constacyclicScaledFixedSubspace_of_ne_one h]

private lemma sum_zmod_eq_sum_Icc_of_zero_eq_last {N : ℕ} (hN : 0 < N) (f : ℕ → ℕ)
    (hf : f 0 = f N) :
    have : NeZero N := ⟨hN.ne'⟩
    (∑ g : Multiplicative (ZMod N), f g.toAdd.val) = ∑ i ∈ Finset.Icc 1 N, f i := by
  intro _
  rw [Multiplicative.toAdd.sum_comp (fun x : ZMod N ↦ f x.val)]
  have hrange : (∑ x : ZMod N, f x.val) = ∑ k ∈ Finset.range N, f k :=
    Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ h ↦ ZMod.val_injective N h)
      (fun k hk ↦ ⟨(k : ZMod N), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ ↦ rfl)
  rw [hrange]
  refine Finset.sum_bij (fun k _ ↦ if k = 0 then N else k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]
    split_ifs with hk0
    · exact ⟨hN, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero hk0, hk.le⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂; split_ifs at heq <;> omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.2 with rfl | hilt
    · exact ⟨0, Finset.mem_range.mpr hN, by simp⟩
    · exact ⟨i, Finset.mem_range.mpr hilt, by simp [show i ≠ 0 by omega]⟩
  · intro k _
    split_ifs with hk0
    · exact hk0 ▸ hf
    · rfl

end NonzeroFixedPointHelpers

/-! #### 4.3 Third-category formula `e(n, q)` -/

section ThirdCategoryFormula

/-- Inner Burnside sum in `e(n, q)` for third-category generalized necklaces of length `n` over `F`
with shift unit `c : Fˣ`:
`∑_{t ∈ Fˣ} ∑_{1 ≤ i ≤ ord(c)*n, t^(n/gcd(n,i)) * c^(i/gcd(n,i)) = 1} (|F|^gcd(n, i) - 1)`. -/
@[expose] noncomputable def eInnerSum (F : Type*) [Field F] [Fintype F] (n : ℕ) (c : Fˣ) : ℕ := by
  classical
  exact ∑ t : Fˣ,
    ∑ i ∈ (Finset.Icc 1 (orderOf c * n)).filter
      (fun i ↦ t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1),
      (Fintype.card F ^ Nat.gcd n i - 1)

/-- Defining sum formula for `eInnerSum`. -/
theorem eInnerSum_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (c : Fˣ) :
    eInnerSum F n c =
      ∑ t : Fˣ,
        ∑ i ∈ (Finset.Icc 1 (orderOf c * n)).filter
          (fun i ↦ t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1),
          (Fintype.card F ^ Nat.gcd n i - 1) := by
  unfold eInnerSum; convert rfl

/-- Closed-form rational expression `e(n, q)` counting third-category generalized necklaces of
positive length `n` over `F` with shift unit `c : Fˣ`. -/
@[expose] noncomputable def eFormula (F : Type*) [Field F] [Fintype F] (n : ℕ) (c : Fˣ) : ℚ :=
  ((eInnerSum F n c : ℚ) / (((Fintype.card F - 1 : ℕ) : ℚ) * (orderOf c : ℚ) * (n : ℚ))) + 1

/-- Defining equation for `eFormula`. -/
theorem eFormula_def (F : Type*) [Field F] [Fintype F] (n : ℕ) (c : Fˣ) :
    eFormula F n c =
      ((eInnerSum F n c : ℚ) /
        (((Fintype.card F - 1 : ℕ) : ℚ) * (orderOf c : ℚ) * (n : ℚ))) + 1 := rfl

/-- **Burnside multiplicative identity for third-category generalized necklaces**: for `0 < n`,
`(Fintype.card (ThirdCategoryNecklace F n c) - 1) * ((|F| - 1) * orderOf c * n) = eInnerSum F n c`.
-/
theorem card_thirdCategoryNecklace_sub_one_mul_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (c : Fˣ) :
    (Fintype.card (ThirdCategoryNecklace F n c) - 1) * ((Fintype.card F - 1) * orderOf c * n) =
      eInnerSum F n c := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  set N := orderOf c * n
  have hN_pos : 0 < N := Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos hn
  have : NeZero N := ⟨hN_pos.ne'⟩
  let G := Multiplicative (ZMod N) × Fˣ
  let X := {v : Fin n → F // v ≠ 0}
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  rw [Fintype.card_congr (nonzeroThirdCategoryEquivOrbitQuotient F n c).symm, Fintype.card_prod,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card N, Fintype.card_units,
    show N * (Fintype.card F - 1) = (Fintype.card F - 1) * orderOf c * n by dsimp [N]; ring]
    at hburn
  rw [card_thirdCategoryNecklace_eq_card_nonzero_add_one, Nat.add_sub_cancel, ← hburn,
    eInnerSum_def, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let f : ℕ → ℕ := fun k ↦
    if t ^ (n / Nat.gcd n k) * c ^ (k / Nat.gcd n k) = 1 then
      Fintype.card F ^ Nat.gcd n k - 1
    else 0
  have hfix : (∑ g : Multiplicative (ZMod N), Fintype.card (MulAction.fixedBy X (g, t))) =
      ∑ g : Multiplicative (ZMod N), f g.toAdd.val :=
    Finset.sum_congr rfl fun g _ ↦ by
      let eFix : MulAction.fixedBy X (g, t) ≃
          {w : TauCeti.constacyclicScaledFixedSubspace F n c t g.toAdd.val // w ≠ 0} :=
        { toFun := fun v ↦ ⟨⟨v.1.1, congrArg Subtype.val v.2⟩,
            fun h0 ↦ v.1.2 (congrArg Subtype.val h0)⟩
          invFun := fun w ↦ ⟨⟨w.1.1, fun h0 ↦ w.2 (Subtype.ext h0)⟩, Subtype.ext w.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eFix]; exact card_nonzero_scaledFixedSubspace c t g.toAdd.val
  have hf0 : f 0 = f N := by
    dsimp only [f]
    rw [Nat.gcd_zero_right, Nat.gcd_eq_left (dvd_mul_left n (orderOf c)), Nat.div_self hn,
      Nat.zero_div, Nat.mul_div_cancel (orderOf c) hn, pow_zero, pow_orderOf_eq_one]
  rw [hfix, sum_zmod_eq_sum_Icc_of_zero_eq_last hN_pos f hf0]
  dsimp only [f]; rw [Finset.sum_filter]

/-- **Exact divisibility for `eInnerSum`**: for `0 < n`, `(|F| - 1) * orderOf c * n` divides
`eInnerSum F n c`. -/
theorem dvd_eInnerSum {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    (Fintype.card F - 1) * orderOf c * n ∣ eInnerSum F n c :=
  ⟨Fintype.card (ThirdCategoryNecklace F n c) - 1, by
    rw [← card_thirdCategoryNecklace_sub_one_mul_eq hn c, mul_comm]⟩

/-- **Third-category generalized-necklace enumeration formula (`ℕ`)**: for `0 < n`,
`Fintype.card (ThirdCategoryNecklace F n c) = eInnerSum F n c / ((|F| - 1) * orderOf c * n) + 1`.
-/
theorem card_thirdCategoryNecklace_eq_nat {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (c : Fˣ) :
    Fintype.card (ThirdCategoryNecklace F n c) =
      eInnerSum F n c / ((Fintype.card F - 1) * orderOf c * n) + 1 := by
  have hden : 0 < (Fintype.card F - 1) * orderOf c * n :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt Fintype.one_lt_card)
      (isOfFinOrder_of_finite c).orderOf_pos) hn
  have hge1 : 1 ≤ Fintype.card (ThirdCategoryNecklace F n c) := by
    rw [card_thirdCategoryNecklace_eq_card_nonzero_add_one]; omega
  rw [← card_thirdCategoryNecklace_sub_one_mul_eq hn c, Nat.mul_div_cancel _ hden,
    Nat.sub_add_cancel hge1]

/-- **Third-category generalized-necklace enumeration formula `e(n, q)` (`ℚ`)**: for `0 < n`,
`(Fintype.card (ThirdCategoryNecklace F n c) : ℚ) = eFormula F n c`. -/
theorem card_thirdCategoryNecklace_eq_eFormula {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (c : Fˣ) :
    (Fintype.card (ThirdCategoryNecklace F n c) : ℚ) = eFormula F n c := by
  have hden_ne : (((Fintype.card F - 1 : ℕ) : ℚ) * (orderOf c : ℚ) * (n : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt Fintype.one_lt_card).ne')
      (Nat.cast_ne_zero.mpr (isOfFinOrder_of_finite c).orderOf_pos.ne'))
      (Nat.cast_ne_zero.mpr hn.ne')
  have hmul := card_thirdCategoryNecklace_sub_one_mul_eq hn c
  rw [card_thirdCategoryNecklace_eq_card_nonzero_add_one, Nat.add_sub_cancel] at hmul
  have hcast := congrArg (Nat.cast (R := ℚ)) hmul; push_cast at hcast
  rw [card_thirdCategoryNecklace_eq_card_nonzero_add_one, Nat.cast_add, Nat.cast_one,
    eFormula_def, ← hcast, mul_div_cancel_right₀ _ hden_ne]

end ThirdCategoryFormula

/-! #### 4.4 Second-category formula `d(n, q)` -/

section SecondCategoryFormula

/-- Inner Burnside sum in `d(n, q)` for second-category generalized necklaces of length `n` over `F`
with shift unit `c : Fˣ`: `∑_{1 ≤ i ≤ ord(c)*n, c^(i/gcd(n,i)) = 1} (|F|^gcd(n, i) - 1)`. -/
@[expose] noncomputable def dInnerSum (F : Type*) [Field F] [Fintype F] (n : ℕ) (c : Fˣ) : ℕ := by
  classical
  exact ∑ i ∈ (Finset.Icc 1 (orderOf c * n)).filter (fun i ↦ c ^ (i / Nat.gcd n i) = 1),
    (Fintype.card F ^ Nat.gcd n i - 1)

/-- Defining sum formula for `dInnerSum`. -/
theorem dInnerSum_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) (c : Fˣ) :
    dInnerSum F n c =
      ∑ i ∈ (Finset.Icc 1 (orderOf c * n)).filter (fun i ↦ c ^ (i / Nat.gcd n i) = 1),
        (Fintype.card F ^ Nat.gcd n i - 1) := by
  unfold dInnerSum; convert rfl

/-- Closed-form rational expression `d(n, q)` counting second-category generalized necklaces of
positive length `n` over `F` with shift unit `c : Fˣ`. -/
@[expose] noncomputable def dFormula (F : Type*) [Field F] [Fintype F] (n : ℕ) (c : Fˣ) : ℚ :=
  ((dInnerSum F n c : ℚ) / ((orderOf c : ℚ) * (n : ℚ))) + 1

/-- Defining equation for `dFormula`. -/
theorem dFormula_def (F : Type*) [Field F] [Fintype F] (n : ℕ) (c : Fˣ) :
    dFormula F n c = ((dInnerSum F n c : ℚ) / ((orderOf c : ℚ) * (n : ℚ))) + 1 := rfl

/-- **Burnside multiplicative identity for second-category generalized necklaces**: for `0 < n`,
`(Fintype.card (SecondCategoryNecklace F n c) - 1) * (orderOf c * n) = dInnerSum F n c`. -/
theorem card_secondCategoryNecklace_sub_one_mul_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (c : Fˣ) :
    (Fintype.card (SecondCategoryNecklace F n c) - 1) * (orderOf c * n) = dInnerSum F n c := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  set N := orderOf c * n
  have hN_pos : 0 < N := Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos hn
  have : NeZero N := ⟨hN_pos.ne'⟩
  let G := Multiplicative (ZMod N)
  let X := {v : Fin n → F // v ≠ 0}
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  rw [Fintype.card_congr (nonzeroSecondCategoryEquivOrbitQuotient F n c).symm,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card N] at hburn
  rw [card_secondCategoryNecklace_eq_card_nonzero_add_one, Nat.add_sub_cancel, ← hburn,
    dInnerSum_def]
  let f : ℕ → ℕ := fun k ↦
    if c ^ (k / Nat.gcd n k) = 1 then Fintype.card F ^ Nat.gcd n k - 1 else 0
  have hfix : (∑ g : G, Fintype.card (MulAction.fixedBy X g)) = ∑ g : G, f g.toAdd.val :=
    Finset.sum_congr rfl fun g _ ↦ by
      let eFix : MulAction.fixedBy X g ≃
          {w : TauCeti.constacyclicScaledFixedSubspace F n c 1 g.toAdd.val // w ≠ 0} :=
        { toFun := fun v ↦ ⟨⟨v.1.1, by
              rw [TauCeti.mem_constacyclicScaledFixedSubspace, Units.val_one, one_smul]
              exact congrArg Subtype.val v.2⟩,
            fun h0 ↦ v.1.2 (congrArg Subtype.val h0)⟩
          invFun := fun w ↦ ⟨⟨w.1.1, fun h0 ↦ w.2 (Subtype.ext h0)⟩, Subtype.ext <| by
            have hw := w.1.2
            rw [TauCeti.mem_constacyclicScaledFixedSubspace, Units.val_one, one_smul] at hw
            exact hw⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eFix]
      simpa only [f, one_pow, one_mul] using card_nonzero_scaledFixedSubspace c 1 g.toAdd.val
  have hf0 : f 0 = f N := by
    dsimp only [f]
    rw [Nat.gcd_zero_right, Nat.gcd_eq_left (dvd_mul_left n (orderOf c)), Nat.zero_div,
      Nat.mul_div_cancel (orderOf c) hn, pow_zero, pow_orderOf_eq_one]
  rw [hfix, sum_zmod_eq_sum_Icc_of_zero_eq_last hN_pos f hf0]
  dsimp only [f]; rw [Finset.sum_filter]

/-- **Exact divisibility for `dInnerSum`**: for `0 < n`, `orderOf c * n ∣ dInnerSum F n c`. -/
theorem dvd_dInnerSum {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) (c : Fˣ) :
    orderOf c * n ∣ dInnerSum F n c :=
  ⟨Fintype.card (SecondCategoryNecklace F n c) - 1, by
    rw [← card_secondCategoryNecklace_sub_one_mul_eq hn c, mul_comm]⟩

/-- **Second-category generalized-necklace enumeration formula (`ℕ`)**: for `0 < n`,
`Fintype.card (SecondCategoryNecklace F n c) = dInnerSum F n c / (orderOf c * n) + 1`. -/
theorem card_secondCategoryNecklace_eq_nat {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n)
    (c : Fˣ) :
    Fintype.card (SecondCategoryNecklace F n c) = dInnerSum F n c / (orderOf c * n) + 1 := by
  have hden : 0 < orderOf c * n := Nat.mul_pos (isOfFinOrder_of_finite c).orderOf_pos hn
  have hge1 : 1 ≤ Fintype.card (SecondCategoryNecklace F n c) := by
    rw [card_secondCategoryNecklace_eq_card_nonzero_add_one]; omega
  rw [← card_secondCategoryNecklace_sub_one_mul_eq hn c, Nat.mul_div_cancel _ hden,
    Nat.sub_add_cancel hge1]

/-- **Second-category generalized-necklace enumeration formula `d(n, q)` (`ℚ`)**: for `0 < n`,
`(Fintype.card (SecondCategoryNecklace F n c) : ℚ) = dFormula F n c`. -/
theorem card_secondCategoryNecklace_eq_dFormula {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) (c : Fˣ) :
    (Fintype.card (SecondCategoryNecklace F n c) : ℚ) = dFormula F n c := by
  have hden_ne : ((orderOf c : ℚ) * (n : ℚ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (isOfFinOrder_of_finite c).orderOf_pos.ne')
      (Nat.cast_ne_zero.mpr hn.ne')
  have hmul := card_secondCategoryNecklace_sub_one_mul_eq hn c
  rw [card_secondCategoryNecklace_eq_card_nonzero_add_one, Nat.add_sub_cancel] at hmul
  have hcast := congrArg (Nat.cast (R := ℚ)) hmul; push_cast at hcast
  rw [card_secondCategoryNecklace_eq_card_nonzero_add_one, Nat.cast_add, Nat.cast_one,
    dFormula_def, ← hcast, mul_div_cancel_right₀ _ hden_ne]

end SecondCategoryFormula

/-! #### 4.5 First-category formula `b(n, q)` via cyclic unit roots and `c = 1` specialization -/

section FirstCategoryFormula

/-- Inner divisor sum in `b(n, q)` for first-category generalized necklaces of length `n` over `F`:
`∑_{d ∣ n} φ(d) * gcd(d, |F| - 1) * (|F|^(n / d) - 1)`. -/
@[expose] def bInnerSum (F : Type*) [Fintype F] (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors,
    Nat.totient d * Nat.gcd d (Fintype.card F - 1) * (Fintype.card F ^ (n / d) - 1)

/-- Defining equation for `bInnerSum`. -/
theorem bInnerSum_def (F : Type*) [Fintype F] (n : ℕ) :
    bInnerSum F n =
      ∑ d ∈ n.divisors,
        Nat.totient d * Nat.gcd d (Fintype.card F - 1) * (Fintype.card F ^ (n / d) - 1) := rfl

/-- Closed-form rational expression `b(n, q)` counting first-category generalized necklaces of
positive length `n` over `F`. -/
@[expose] def bFormula (F : Type*) [Fintype F] (n : ℕ) : ℚ :=
  ((bInnerSum F n : ℚ) / (((Fintype.card F - 1 : ℕ) : ℚ) * (n : ℚ))) + 1

/-- Defining equation for `bFormula`. -/
theorem bFormula_def (F : Type*) [Fintype F] (n : ℕ) :
    bFormula F n = ((bInnerSum F n : ℚ) / (((Fintype.card F - 1 : ℕ) : ℚ) * (n : ℚ))) + 1 := rfl

/-- Over any finite field `F` and exponent `m : ℕ`, the number of units `t : Fˣ` satisfying
`t ^ m = 1` equals `Nat.gcd m (Fintype.card F - 1)`. -/
theorem card_units_pow_eq_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (Finset.univ.filter (fun t : Fˣ ↦ t ^ m = 1)).card = Nat.gcd m (Fintype.card F - 1) := by
  have hker := IsCyclic.card_powMonoidHom_ker (G := Fˣ) m
  rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, Nat.gcd_comm] at hker
  rw [← hker, Nat.card_eq_fintype_card]; symm
  refine Fintype.card_of_subtype (Finset.univ.filter (fun t : Fˣ ↦ t ^ m = 1)) fun t ↦ ?_
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ t), MonoidHom.mem_ker, powMonoidHom_apply]

/-- At `c = 1`, `eInnerSum F n 1` simplifies to the divisor sum `bInnerSum F n` for every `n : ℕ`.
-/
theorem eInnerSum_one_eq_bInnerSum (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    eInnerSum F n 1 = bInnerSum F n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eInnerSum_def, bInnerSum_def]
  · rw [eInnerSum_def, orderOf_one, one_mul]
    have hsimp_inner :
        (∑ t : Fˣ,
          ∑ i ∈ (Finset.Icc 1 n).filter
              (fun i ↦ t ^ (n / Nat.gcd n i) * 1 ^ (i / Nat.gcd n i) = 1),
            (Fintype.card F ^ Nat.gcd n i - 1)) =
        ∑ i ∈ Finset.Icc 1 n,
          Nat.gcd (n / Nat.gcd n i) (Fintype.card F - 1) * (Fintype.card F ^ Nat.gcd n i - 1) := by
      calc
        _ = ∑ t : Fˣ, ∑ i ∈ Finset.Icc 1 n,
              (if t ^ (n / Nat.gcd n i) = 1 then Fintype.card F ^ Nat.gcd n i - 1 else 0) :=
              Finset.sum_congr rfl fun t _ ↦ by
                rw [← Finset.sum_filter]; simp only [one_pow, mul_one]
        _ = ∑ i ∈ Finset.Icc 1 n, ∑ t : Fˣ,
              (if t ^ (n / Nat.gcd n i) = 1 then Fintype.card F ^ Nat.gcd n i - 1 else 0) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_units_pow_eq_one]
    rw [hsimp_inner, ← Finset.sum_fiberwise_of_maps_to
      (fun i (_ : i ∈ Finset.Icc 1 n) ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n i, hn.ne'⟩)]
    have hfib :
        (∑ g ∈ n.divisors,
          ∑ i ∈ (Finset.Icc 1 n).filter (fun i ↦ Nat.gcd n i = g),
            Nat.gcd (n / Nat.gcd n i) (Fintype.card F - 1) *
              (Fintype.card F ^ Nat.gcd n i - 1)) =
        ∑ g ∈ n.divisors,
          Nat.totient (n / g) * Nat.gcd (n / g) (Fintype.card F - 1) *
            (Fintype.card F ^ g - 1) :=
      Finset.sum_congr rfl fun g hg ↦ by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
          Finset.sum_const, smul_eq_mul,
          Nat.card_filter_Icc_gcd_eq_totient hn (Nat.dvd_of_mem_divisors hg), mul_assoc]
    rw [hfib, bInnerSum_def]
    let f : ℕ → ℕ → ℕ := fun d g ↦
      Nat.totient d * Nat.gcd d (Fintype.card F - 1) * (Fintype.card F ^ g - 1)
    exact (Nat.sum_divisorsAntidiagonal' f).symm.trans (Nat.sum_divisorsAntidiagonal f)

@[simp]
theorem eFormula_one_eq_bFormula (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    eFormula F n 1 = bFormula F n := by
  rw [eFormula_def, bFormula_def, eInnerSum_one_eq_bInnerSum, orderOf_one, Nat.cast_one, mul_one]

/-- **Burnside multiplicative identity for first-category generalized necklaces**: for `0 < n`,
`(Fintype.card (FirstCategoryNecklace F n) - 1) * ((|F| - 1) * n) = bInnerSum F n`. -/
theorem card_firstCategoryNecklace_sub_one_mul_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) :
    (Fintype.card (FirstCategoryNecklace F n) - 1) * ((Fintype.card F - 1) * n) =
      bInnerSum F n := by
  have h := card_thirdCategoryNecklace_sub_one_mul_eq (F := F) hn 1
  rw [Fintype.card_congr (thirdCategoryNecklaceOneEquiv F n), orderOf_one, mul_one,
    eInnerSum_one_eq_bInnerSum] at h; exact h

/-- **Exact divisibility for `bInnerSum`**: for `0 < n`, `(|F| - 1) * n ∣ bInnerSum F n`. -/
theorem dvd_bInnerSum {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    (Fintype.card F - 1) * n ∣ bInnerSum F n :=
  ⟨Fintype.card (FirstCategoryNecklace F n) - 1, by
    rw [← card_firstCategoryNecklace_sub_one_mul_eq hn, mul_comm]⟩

/-- **First-category generalized-necklace enumeration formula (`ℕ`)**: for `0 < n`,
`Fintype.card (FirstCategoryNecklace F n) = bInnerSum F n / ((|F| - 1) * n) + 1`. -/
theorem card_firstCategoryNecklace_eq_nat {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    Fintype.card (FirstCategoryNecklace F n) =
      bInnerSum F n / ((Fintype.card F - 1) * n) + 1 := by
  rw [← Fintype.card_congr (thirdCategoryNecklaceOneEquiv F n),
    card_thirdCategoryNecklace_eq_nat hn 1, eInnerSum_one_eq_bInnerSum, orderOf_one, mul_one]

/-- **First-category generalized-necklace enumeration formula `b(n, q)` (`ℚ`)**: for `0 < n`,
`(Fintype.card (FirstCategoryNecklace F n) : ℚ) = bFormula F n`. -/
theorem card_firstCategoryNecklace_eq_bFormula {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hn : 0 < n) :
    (Fintype.card (FirstCategoryNecklace F n) : ℚ) = bFormula F n := by
  rw [← Fintype.card_congr (thirdCategoryNecklaceOneEquiv F n),
    card_thirdCategoryNecklace_eq_eFormula hn 1, eFormula_one_eq_bFormula]

end FirstCategoryFormula

/-! ### 5. Quasi-twisted code specializations and concrete examples (`ZMod 5`, `ZMod 11`) -/

section QuasiTwistedAndExamples

/-- **Specialization hierarchy of quasi-twisted linear codes**: over any semiring `R`, an index-`p`
`c`-quasi-twisted code specializes at `p = 1` to `c`-constacyclic codes, at `c = 1` to index-`p`
quasi-cyclic codes, and at `(c, p) = (1, 1)` to cyclic codes. -/
theorem quasiTwistedCode_specializations {R : Type*} [Semiring R] {n : ℕ} (c : Rˣ) (p : ℕ)
    (C : TauCeti.LinearCode R (Fin n)) :
    (TauCeti.IsQuasiTwistedCode c 1 C ↔ TauCeti.IsConstacyclicCode c C) ∧
      (TauCeti.IsQuasiTwistedCode (1 : Rˣ) p C ↔ TauCeti.IsQuasiCyclicCode p C) ∧
      (TauCeti.IsQuasiTwistedCode (1 : Rˣ) 1 C ↔ TauCeti.IsCyclicCode C) :=
  ⟨TauCeti.isQuasiTwistedCode_one_right_iff_isConstacyclicCode,
    TauCeti.isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode,
    TauCeti.isQuasiTwistedCode_one_one_iff_isCyclicCode⟩

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The unit `3` in `(ZMod 11)ˣ` (inverse `4`), used as `λ = 3` in Examples 4, 5, and 6. -/
@[expose] def threeUnitZModEleven : (ZMod 11)ˣ := ⟨3, 4, by decide, by decide⟩

@[simp, grind =]
theorem coe_threeUnitZModEleven : (threeUnitZModEleven : ZMod 11) = 3 := rfl

/-- In `(ZMod 5)ˣ`, the unit `2` has multiplicative order `4`. -/
theorem orderOf_twoUnitZModFive : orderOf TauCeti.twoUnitZModFive = 4 := by
  refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm_lt hm_pos ↦ ?_⟩
  interval_cases m <;> decide

/-- In `(ZMod 11)ˣ`, the unit `3` (`threeUnitZModEleven`) has multiplicative order `5`. -/
theorem orderOf_threeUnitZModEleven : orderOf threeUnitZModEleven = 5 := by
  refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm_lt hm_pos ↦ ?_⟩
  interval_cases m <;> decide

/-- **Example 1 (`q = 5, n = 2`)**: `5` first-category generalized necklaces over `ZMod 5`. -/
theorem card_firstCategoryNecklace_zmod_five_two :
    Fintype.card (FirstCategoryNecklace (ZMod 5) 2) = 5 := by
  rw [card_firstCategoryNecklace_eq_nat (by decide), bInnerSum_def, ZMod.card,
    Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by decide)]; decide

/-- **Example 2 (`q = 11, n = 2`)**: `8` first-category generalized necklaces over `ZMod 11`. -/
theorem card_firstCategoryNecklace_zmod_eleven_two :
    Fintype.card (FirstCategoryNecklace (ZMod 11) 2) = 8 := by
  rw [card_firstCategoryNecklace_eq_nat (by decide), bInnerSum_def, ZMod.card,
    Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by decide)]; decide

/-- **Example 3 (`q = 5, n = 2, λ = 2`)**: `4` second-category generalized necklaces over `ZMod 5`.
-/
theorem card_secondCategoryNecklace_zmod_five_two :
    Fintype.card (SecondCategoryNecklace (ZMod 5) 2 TauCeti.twoUnitZModFive) = 4 := by
  rw [card_secondCategoryNecklace_eq_nat (by decide), dInnerSum_def, orderOf_twoUnitZModFive,
    ZMod.card]; decide

/-- **Example 4 (`q = 11, n = 2, λ = 3`)**: `14` second-category generalized necklaces over
`ZMod 11`. -/
theorem card_secondCategoryNecklace_zmod_eleven_two :
    Fintype.card (SecondCategoryNecklace (ZMod 11) 2 threeUnitZModEleven) = 14 := by
  rw [card_secondCategoryNecklace_eq_nat (by decide), dInnerSum_def, orderOf_threeUnitZModEleven,
    ZMod.card]; decide

/-- **Example 6 inner sum (`q = 11, n = 2, λ = 3`)**: `eInnerSum` evaluates to `700`. -/
theorem eInnerSum_zmod_eleven_two :
    eInnerSum (ZMod 11) 2 threeUnitZModEleven = 700 := by
  rw [eInnerSum_def, orderOf_threeUnitZModEleven, ZMod.card]; decide

/-- **Examples 5 and 6 (`q = 11, n = 2, λ = 3`)**: `8` third-category generalized necklaces over
`ZMod 11`. -/
theorem card_thirdCategoryNecklace_zmod_eleven_two :
    Fintype.card (ThirdCategoryNecklace (ZMod 11) 2 threeUnitZModEleven) = 8 := by
  rw [card_thirdCategoryNecklace_eq_nat (by decide), eInnerSum_zmod_eleven_two,
    orderOf_threeUnitZModEleven, ZMod.card]

end QuasiTwistedAndExamples

end Papers.arxiv_1808_03155
