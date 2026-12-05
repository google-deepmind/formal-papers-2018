module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sanhan M. S. Khasraw,
"What is the probability that two elements of a finite ring have product zero?",
arXiv:1810.13312 (v1), https://arxiv.org/abs/1810.13312. Original paper copyright (c) 2018
Sanhan M. S. Khasraw, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1810_13312.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp

/-!
# Bounds on the Zero-Product Probability of Finite Commutative Rings

This file formalizes general lower and upper bounds and exact specializations for the zero-product
probability `Papers.arxiv_1810_13312.Ring.zeroProdProb R` of a finite commutative ring `R`,
expressed in terms of the cardinality `Nat.card R`, the set of nonzero zero-divisors
`Papers.arxiv_1810_13312.Ring.nonZeroZeroDivisors R` (shown equal to
`(nonZeroDivisors R : Set R)ᶜ \ {0}`), and the cardinalities of element annihilator ideals
`(Ideal.span ({x} : Set R)).annihilator`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1810_13312`:

- `Ring.nonZeroZeroDivisors`, `Ring.mem_nonZeroZeroDivisors_iff`,
  `Ring.nonZeroZeroDivisors_eq_compl_nonZeroDivisors_diff_zero`,
  `Ring.zero_notMem_nonZeroZeroDivisors`, `Ring.one_notMem_nonZeroZeroDivisors`,
  `Ring.nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors`, `Ring.nonZeroZeroDivisors_eq_empty`:
  nonzero zero-divisors of a commutative monoid with zero and identification with
  `(nonZeroDivisors R : Set R)ᶜ \ {0}`.
- `Ring.annihilator_span_zero`, `Ring.card_annihilator_zero`,
  `Ring.two_le_card_annihilator_of_mem_nonZeroZeroDivisors`,
  `Ring.annihilator_span_singleton_eq_bot_of_ne_zero_of_notMem`,
  `Ring.card_annihilator_eq_one_of_ne_zero_of_notMem`,
  `Ring.two_mul_card_annihilator_le_card`, `Ring.card_nonZeroZeroDivisors_add_two_le_card`:
  elementwise annihilator cardinalities at `0`, on `Ring.nonZeroZeroDivisors R`, and outside
  `Ring.nonZeroZeroDivisors R`, together with the additive-index bound `2 * |Ann(x)| ≤ |R|` for
  `x ≠ 0` and the bound `|Z(R)| + 2 ≤ |R|` on nontrivial finite commutative monoids with zero.
- `Ring.nonZeroZeroDivisors_nonempty_iff_not_isDomain`,
  `Ring.nonZeroZeroDivisors_nonempty_of_not_isDomain`: nonemptiness of `Ring.nonZeroZeroDivisors R`
  for nontrivial commutative rings that are not integral domains.
- `Ring.maxZeroDivisorAnnihilatorCard`, `Ring.maxZeroDivisorAnnihilatorCard_def`,
  `Ring.maxZeroDivisorAnnihilatorCard_of_noZeroDivisors`,
  `Ring.le_maxZeroDivisorAnnihilatorCard`,
  `Ring.exists_mem_nonZeroZeroDivisors_card_annihilator_eq_max`,
  `Ring.two_le_maxZeroDivisorAnnihilatorCard`,
  `Ring.two_mul_maxZeroDivisorAnnihilatorCard_le_card`,
  `Ring.maxZeroDivisorAnnihilatorCard_eq_of_forall`: maximum annihilator cardinality across nonzero
  zero-divisors and its lower, upper, attainment, and constant-fiber properties.
- `Ring.card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one`: partition identity decomposing
  `Nat.card (Ring.zeroProdPairs R)` into contributions from `0`, `Ring.nonZeroZeroDivisors R`, and
  nonzero regular elements.
- `Ring.le_card_zeroProdPairs`, `Ring.le_zeroProdProb`: general lower bound
  `(2 * |R| + |Z(R)| - 1) / |R| ^ 2 ≤ Ring.zeroProdProb R`.
- `Ring.card_zeroProdPairs_le_of_max`, `Ring.zeroProdProb_le_of_max`,
  `Ring.zeroProdProb_le_of_forall_card_annihilator_le`: general upper bound
  `Ring.zeroProdProb R ≤ (2 * |R| + (m - 1) * |Z(R)| - 1) / |R| ^ 2`.
- `Ring.zeroProdProb_le_half_add_inv_card_sq`, `Ring.zeroProdProb_le_three_fourths`: universal
  upper bounds `Ring.zeroProdProb R ≤ 1 / 2 + 1 / |R| ^ 2` and `Ring.zeroProdProb R ≤ 3 / 4` on
  finite nontrivial commutative rings.
- `Ring.zeroProdProb_of_isDomain`: exact formula `(2 * |R| - 1) / |R| ^ 2` for finite integral
  domains.
- `Ring.card_zeroProdPairs_eq_of_forall_card_annihilator_eq`,
  `Ring.zeroProdProb_of_forall_card_annihilator_eq`: exact formula
  `(2 * |R| + (m - 1) * |Z(R)| - 1) / |R| ^ 2` when all nonzero zero-divisors have annihilator of
  size `m`.
- `Ring.zeroProdProb_zmod_two`, `Ring.not_isDomain_zmod_four`,
  `Ring.nonZeroZeroDivisors_zmod_four`, `Ring.card_nonZeroZeroDivisors_zmod_four`,
  `Ring.card_annihilator_two_zmod_four`, `Ring.maxZeroDivisorAnnihilatorCard_zmod_four`,
  `Ring.zeroProdProb_zmod_four`, `Ring.zeroProdProb_zmod_two_prod_zmod_two`: concrete sharpness and
  non-vacuity witnesses on `ZMod 2`, `ZMod 4`, and `ZMod 2 × ZMod 2`.

## Source correspondence

- Section 2 ("Bounds for P(R)", lines 92–146 of `arXiv:1810.13312v1`):
  - Theorem 2.1 (lines 95–104): elementwise annihilator counts at `0`, on `Z(R)`, and off `Z(R)`
    (`Ring.card_annihilator_zero`, `Ring.two_le_card_annihilator_of_mem_nonZeroZeroDivisors`,
    `Ring.card_annihilator_eq_one_of_ne_zero_of_notMem`), partition sum
    (`Ring.card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one`), and lower bound
    (`Ring.le_card_zeroProdPairs`, `Ring.le_zeroProdProb`).
  - Theorem 2.2 (lines 108–120): maximum nonzero zero-divisor annihilator size `m`
    (`Ring.maxZeroDivisorAnnihilatorCard`) and upper bound (`Ring.card_zeroProdPairs_le_of_max`,
    `Ring.zeroProdProb_le_of_max`, `Ring.zeroProdProb_le_of_forall_card_annihilator_le`).
  - Corollary 2.3 (lines 124–130): subgroup-index bound `m ≤ |R| / 2`
    (`Ring.two_mul_card_annihilator_le_card`,
    `Ring.two_mul_maxZeroDivisorAnnihilatorCard_le_card`), nonzero zero-divisor count bound
    `k ≤ |R| - 2` (`Ring.card_nonZeroZeroDivisors_add_two_le_card`), intermediate bound
    `P(R) ≤ 1 / 2 + 1 / |R| ^ 2` (`Ring.zeroProdProb_le_half_add_inv_card_sq`), and sharp universal
    bound `P(R) ≤ 3 / 4` (`Ring.zeroProdProb_le_three_fourths`, `Ring.zeroProdProb_zmod_two`,
    `Ring.zeroProdProb_zmod_two_prod_zmod_two`).
  - Corollary 2.4 (lines 134–139): integral-domain formula `P(R) = (2l - 1) / l^2`
    (`Ring.zeroProdProb_of_isDomain`).
  - Corollary 2.5 (lines 143–145): uniform-annihilator non-domain formula
    `P(R) = (2l + (m - 1)k - 1) / l^2` (`Ring.card_zeroProdPairs_eq_of_forall_card_annihilator_eq`,
    `Ring.zeroProdProb_of_forall_card_annihilator_eq`, `Ring.zeroProdProb_zmod_four`).
-/

public section

namespace Papers.arxiv_1810_13312

namespace Ring

section NonZeroZeroDivisors

/-- The set `Z(R)` of nonzero zero-divisors of a commutative monoid with zero `R`: elements
`x ≠ 0` for which there exists `y ≠ 0` satisfying `x * y = 0`. -/
@[expose] def nonZeroZeroDivisors (R : Type*) [CommMonoidWithZero R] : Set R :=
  {x : R | x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0}

/-- Membership characterization for `Ring.nonZeroZeroDivisors`. -/
theorem mem_nonZeroZeroDivisors_iff {R : Type*} [CommMonoidWithZero R] {x : R} :
    x ∈ nonZeroZeroDivisors R ↔ x ≠ 0 ∧ ∃ y ≠ 0, x * y = 0 :=
  Iff.rfl

/-- `Ring.nonZeroZeroDivisors R` equals the nonzero elements outside Mathlib's `nonZeroDivisors R`.
-/
theorem nonZeroZeroDivisors_eq_compl_nonZeroDivisors_diff_zero (R : Type*) [CommMonoidWithZero R] :
    nonZeroZeroDivisors R = (nonZeroDivisors R : Set R)ᶜ \ {0} := by
  ext x
  simp only [mem_nonZeroZeroDivisors_iff, Set.mem_sdiff, Set.mem_compl_iff, SetLike.mem_coe,
    mem_nonZeroDivisors_iff_right, Set.mem_singleton_iff, not_forall]
  constructor
  · rintro ⟨hx0, y, hy0, hxy⟩
    exact ⟨⟨y, mul_comm x y ▸ hxy, hy0⟩, hx0⟩
  · rintro ⟨⟨y, hyx, hy0⟩, hx0⟩
    exact ⟨hx0, y, hy0, mul_comm y x ▸ hyx⟩

/-- Zero is never a nonzero zero-divisor. -/
@[simp]
theorem zero_notMem_nonZeroZeroDivisors (R : Type*) [CommMonoidWithZero R] :
    (0 : R) ∉ nonZeroZeroDivisors R :=
  fun h ↦ h.1 rfl

/-- The multiplicative identity `1` is never a nonzero zero-divisor. -/
@[simp]
theorem one_notMem_nonZeroZeroDivisors (R : Type*) [CommMonoidWithZero R] :
    (1 : R) ∉ nonZeroZeroDivisors R := by
  rintro ⟨_, y, hy0, h1y⟩
  exact hy0 (by simpa using h1y)

/-- The set of nonzero zero-divisors is empty if and only if `NoZeroDivisors R` holds. -/
theorem nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors (R : Type*) [CommMonoidWithZero R] :
    nonZeroZeroDivisors R = ∅ ↔ NoZeroDivisors R := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [mem_nonZeroZeroDivisors_iff, not_and, not_exists]
  refine ⟨fun h ↦ ⟨fun {a b} hab ↦ ?_⟩,
    fun h x hx y hy hxy ↦ (h.eq_zero_or_eq_zero_of_mul_eq_zero hxy).elim hx hy⟩
  by_contra! hne
  exact h a hne.1 b hne.2 hab

/-- When `NoZeroDivisors R` holds, `Ring.nonZeroZeroDivisors R` is empty. -/
@[simp]
theorem nonZeroZeroDivisors_eq_empty (R : Type*) [CommMonoidWithZero R] [NoZeroDivisors R] :
    nonZeroZeroDivisors R = ∅ :=
  (nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors R).mpr ‹_›

end NonZeroZeroDivisors

section ElementAnnihilators

/-- In any semiring `R`, the annihilator ideal of the singleton `{0}` is the whole ring `⊤`. -/
theorem annihilator_span_zero (R : Type*) [Semiring R] :
    (Ideal.span ({(0 : R)} : Set R)).annihilator = ⊤ := by
  rw [Ideal.span_singleton_zero, Submodule.annihilator_bot]

/-- In any semiring `R`, the annihilator ideal of `0 : R` has cardinality equal to `Nat.card R`. -/
theorem card_annihilator_zero (R : Type*) [Semiring R] :
    Nat.card ↥(Ideal.span ({(0 : R)} : Set R)).annihilator = Nat.card R := by
  rw [annihilator_span_zero]
  exact Nat.card_congr (Equiv.Set.univ R)

/-- For any nonzero zero-divisor `x ∈ Ring.nonZeroZeroDivisors R` of a finite commutative semiring
`R`, the annihilator ideal of `x` has cardinality at least `2`. -/
theorem two_le_card_annihilator_of_mem_nonZeroZeroDivisors {R : Type*} [CommSemiring R] [Finite R]
    {x : R} (hx : x ∈ nonZeroZeroDivisors R) :
    2 ≤ Nat.card ↥(Ideal.span ({x} : Set R)).annihilator := by
  obtain ⟨_, y, hy0, hxy⟩ := mem_nonZeroZeroDivisors_iff.mp hx
  have hy_mem : y ∈ (Ideal.span ({x} : Set R)).annihilator := by
    rw [Ideal.span, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
    exact hxy
  have : Nontrivial ↥(Ideal.span ({x} : Set R)).annihilator :=
    ⟨⟨y, hy_mem⟩, ⟨0, zero_mem _⟩, ne_of_apply_ne Subtype.val hy0⟩
  exact Finite.one_lt_card

/-- In a commutative semiring `R`, if `x ≠ 0` and `x ∉ Ring.nonZeroZeroDivisors R`, then the
annihilator ideal of `x` is `⊥`. -/
theorem annihilator_span_singleton_eq_bot_of_ne_zero_of_notMem {R : Type*} [CommSemiring R]
    {x : R} (hx0 : x ≠ 0) (hxZ : x ∉ nonZeroZeroDivisors R) :
    (Ideal.span ({x} : Set R)).annihilator = ⊥ := by
  refine eq_bot_iff.mpr fun y hy ↦ ?_
  rw [Ideal.span, Submodule.mem_annihilator_span_singleton, smul_eq_mul] at hy
  rw [Submodule.mem_bot]
  by_contra hy0
  exact hxZ (mem_nonZeroZeroDivisors_iff.mpr ⟨hx0, y, hy0, mul_comm x y ▸ hy⟩)

/-- In a commutative semiring `R`, if `x ≠ 0` and `x ∉ Ring.nonZeroZeroDivisors R`, then the
annihilator ideal of `x` has cardinality `1`. -/
theorem card_annihilator_eq_one_of_ne_zero_of_notMem {R : Type*} [CommSemiring R] {x : R}
    (hx0 : x ≠ 0) (hxZ : x ∉ nonZeroZeroDivisors R) :
    Nat.card ↥(Ideal.span ({x} : Set R)).annihilator = 1 := by
  rw [annihilator_span_singleton_eq_bot_of_ne_zero_of_notMem hx0 hxZ]
  exact Nat.card_unique

/-- For any nonzero element `x ≠ 0` of a finite commutative ring `R`, the annihilator ideal of `x`
is a proper additive subgroup of `R`, hence satisfies
`2 * Nat.card ↥(Ideal.span ({x} : Set R)).annihilator ≤ Nat.card R`. -/
theorem two_mul_card_annihilator_le_card {R : Type*} [CommRing R] [Finite R] {x : R}
    (hx0 : x ≠ 0) :
    2 * Nat.card ↥(Ideal.span ({x} : Set R)).annihilator ≤ Nat.card R := by
  let H := (Ideal.span ({x} : Set R)).annihilator.toAddSubgroup
  have h1 : (1 : R) ∉ H := by
    intro hmem
    change (1 : R) ∈ (Ideal.span ({x} : Set R)).annihilator at hmem
    rw [Ideal.span, Submodule.mem_annihilator_span_singleton, one_smul] at hmem
    exact hx0 hmem
  have hq : Nontrivial (R ⧸ H) :=
    ⟨QuotientAddGroup.mk 1, 0, fun h ↦ h1 ((QuotientAddGroup.eq_zero_iff 1).mp h)⟩
  have hidx : 2 ≤ H.index := Finite.one_lt_card
  calc
    2 * Nat.card ↥(Ideal.span ({x} : Set R)).annihilator
      = 2 * Nat.card ↥H := rfl
    _ ≤ H.index * Nat.card ↥H := Nat.mul_le_mul_right _ hidx
    _ = Nat.card R := H.index_mul_card

/-- In any finite nontrivial commutative monoid with zero `R`, neither `0` nor `1` belongs to
`Ring.nonZeroZeroDivisors R`, so `Nat.card (Ring.nonZeroZeroDivisors R) + 2 ≤ Nat.card R`. -/
theorem card_nonZeroZeroDivisors_add_two_le_card (R : Type*) [CommMonoidWithZero R] [Finite R]
    [Nontrivial R] :
    Nat.card (nonZeroZeroDivisors R) + 2 ≤ Nat.card R := by
  classical
  let _ := Fintype.ofFinite R
  let Z := (nonZeroZeroDivisors R).toFinset
  have h0 : (0 : R) ∉ Z := by simp [Z]
  have h1 : (1 : R) ∉ Z := by simp [Z]
  have hdisj : Disjoint Z ({0, 1} : Finset R) := by
    rw [Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
    exact ⟨h0, h1⟩
  have hcard01 : ({0, 1} : Finset R).card = 2 := Finset.card_pair zero_ne_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card, ← Finset.card_univ,
    ← hcard01, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

/-- A nontrivial commutative ring `R` has a nonempty set of nonzero zero-divisors if and only if
`R` is not an integral domain. -/
theorem nonZeroZeroDivisors_nonempty_iff_not_isDomain {R : Type*} [CommRing R] [Nontrivial R] :
    (nonZeroZeroDivisors R).Nonempty ↔ ¬ IsDomain R := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors]
  exact not_congr
    ⟨fun h ↦ @NoZeroDivisors.to_isDomain R _ _ h, fun h ↦ @IsDomain.to_noZeroDivisors R _ h⟩

/-- If a nontrivial commutative ring `R` is not an integral domain, then
`Ring.nonZeroZeroDivisors R` is nonempty. -/
theorem nonZeroZeroDivisors_nonempty_of_not_isDomain {R : Type*} [CommRing R] [Nontrivial R]
    (hnd : ¬ IsDomain R) :
    (nonZeroZeroDivisors R).Nonempty :=
  nonZeroZeroDivisors_nonempty_iff_not_isDomain.mpr hnd

end ElementAnnihilators

section MaxAnnihilator

/-- The maximum cardinality of `(Ideal.span ({x} : Set R)).annihilator` as `x` ranges over the
nonzero zero-divisors `Ring.nonZeroZeroDivisors R` of `R` (evaluating to `0` when
`Ring.nonZeroZeroDivisors R` is empty or the set of cardinalities is unbounded above). -/
@[expose] noncomputable def maxZeroDivisorAnnihilatorCard (R : Type*) [CommSemiring R] : ℕ :=
  sSup ((fun x : R ↦ Nat.card ↥(Ideal.span ({x} : Set R)).annihilator) ''
    nonZeroZeroDivisors R)

/-- Unfolding equation for `Ring.maxZeroDivisorAnnihilatorCard`. -/
theorem maxZeroDivisorAnnihilatorCard_def (R : Type*) [CommSemiring R] :
    maxZeroDivisorAnnihilatorCard R =
      sSup ((fun x : R ↦ Nat.card ↥(Ideal.span ({x} : Set R)).annihilator) ''
        nonZeroZeroDivisors R) :=
  rfl

/-- When `NoZeroDivisors R` holds, `Ring.maxZeroDivisorAnnihilatorCard R = 0`. -/
@[simp]
theorem maxZeroDivisorAnnihilatorCard_of_noZeroDivisors (R : Type*) [CommSemiring R]
    [NoZeroDivisors R] :
    maxZeroDivisorAnnihilatorCard R = 0 := by
  simp [maxZeroDivisorAnnihilatorCard_def]

/-- In a finite commutative semiring `R`, every nonzero zero-divisor `x` has annihilator
cardinality at most `Ring.maxZeroDivisorAnnihilatorCard R`. -/
theorem le_maxZeroDivisorAnnihilatorCard {R : Type*} [CommSemiring R] [Finite R] {x : R}
    (hx : x ∈ nonZeroZeroDivisors R) :
    Nat.card ↥(Ideal.span ({x} : Set R)).annihilator ≤ maxZeroDivisorAnnihilatorCard R := by
  rw [maxZeroDivisorAnnihilatorCard_def]
  exact le_csSup ((Set.toFinite (nonZeroZeroDivisors R)).image _).bddAbove
    (Set.mem_image_of_mem _ hx)

/-- In a finite commutative semiring `R` with at least one nonzero zero-divisor, the maximum
`Ring.maxZeroDivisorAnnihilatorCard R` is attained at some `x ∈ Ring.nonZeroZeroDivisors R`. -/
theorem exists_mem_nonZeroZeroDivisors_card_annihilator_eq_max {R : Type*} [CommSemiring R]
    [Finite R] (h : (nonZeroZeroDivisors R).Nonempty) :
    ∃ x ∈ nonZeroZeroDivisors R,
      Nat.card ↥(Ideal.span ({x} : Set R)).annihilator = maxZeroDivisorAnnihilatorCard R := by
  rw [maxZeroDivisorAnnihilatorCard_def]
  exact Set.mem_image _ _ _ |>.mp <|
    (h.image _).csSup_mem ((Set.toFinite (nonZeroZeroDivisors R)).image _)

/-- In a finite commutative semiring `R` with `(Ring.nonZeroZeroDivisors R).Nonempty`,
`2 ≤ Ring.maxZeroDivisorAnnihilatorCard R`. -/
theorem two_le_maxZeroDivisorAnnihilatorCard {R : Type*} [CommSemiring R] [Finite R]
    (h : (nonZeroZeroDivisors R).Nonempty) :
    2 ≤ maxZeroDivisorAnnihilatorCard R := by
  obtain ⟨x, hx⟩ := h
  exact (two_le_card_annihilator_of_mem_nonZeroZeroDivisors hx).trans
    (le_maxZeroDivisorAnnihilatorCard hx)

/-- In any finite commutative ring `R`,
`2 * Ring.maxZeroDivisorAnnihilatorCard R ≤ Nat.card R`. -/
theorem two_mul_maxZeroDivisorAnnihilatorCard_le_card (R : Type*) [CommRing R] [Finite R] :
    2 * maxZeroDivisorAnnihilatorCard R ≤ Nat.card R := by
  rcases (nonZeroZeroDivisors R).eq_empty_or_nonempty with hemp | hne
  · simp [maxZeroDivisorAnnihilatorCard_def, hemp]
  · obtain ⟨x, hx, hcard⟩ := exists_mem_nonZeroZeroDivisors_card_annihilator_eq_max hne
    rw [← hcard]
    exact two_mul_card_annihilator_le_card (mem_nonZeroZeroDivisors_iff.mp hx).1

/-- In a nontrivial non-domain commutative ring `R`, if every nonzero zero-divisor has annihilator
cardinality `m`, then `Ring.maxZeroDivisorAnnihilatorCard R = m`. -/
theorem maxZeroDivisorAnnihilatorCard_eq_of_forall {R : Type*} [CommRing R] [Nontrivial R]
    (hnd : ¬ IsDomain R) {m : ℕ}
    (hm : ∀ x ∈ nonZeroZeroDivisors R,
      Nat.card ↥(Ideal.span ({x} : Set R)).annihilator = m) :
    maxZeroDivisorAnnihilatorCard R = m := by
  have hne := nonZeroZeroDivisors_nonempty_of_not_isDomain hnd
  have himg :
      (fun x : R ↦ Nat.card ↥(Ideal.span ({x} : Set R)).annihilator) ''
        nonZeroZeroDivisors R = {m} := by
    refine Set.ext fun k ↦ ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr (hm x hx)
    · intro hk
      rw [Set.mem_singleton_iff] at hk
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, hx, hk ▸ hm x hx⟩
  rw [maxZeroDivisorAnnihilatorCard_def, himg, csSup_singleton]

end MaxAnnihilator

section Bounds

/-- Partition identity for finite commutative semirings: adding
`Nat.card (Ring.nonZeroZeroDivisors R) + 1` to `Nat.card (Ring.zeroProdPairs R)` yields
`2 * Nat.card R` plus the sum of annihilator cardinalities over `Ring.nonZeroZeroDivisors R`. -/
theorem card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one (R : Type*) [CommSemiring R]
    [Finite R] :
    Nat.card (zeroProdPairs R) + Nat.card (nonZeroZeroDivisors R) + 1 =
      2 * Nat.card R +
        ∑ᶠ x : nonZeroZeroDivisors R,
          Nat.card ↥(Ideal.span ({(x : R)} : Set R)).annihilator := by
  classical
  let _ := Fintype.ofFinite R
  let f : R → ℕ := fun x ↦ Nat.card ↥(Ideal.span ({x} : Set R)).annihilator
  let Z : Finset R := (nonZeroZeroDivisors R).toFinset
  have h0Z : (0 : R) ∉ Z := by simp [Z]
  let S : Finset R := insert 0 Z
  have hS_card : S.card = 1 + Z.card := by
    rw [Finset.card_insert_of_notMem h0Z, add_comm]
  have hS_le : S.card ≤ Fintype.card R := Finset.card_le_univ S
  have hsum_split : ∑ x : R, f x = ∑ x ∈ S, f x + ∑ x ∈ Finset.univ \ S, f x := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hsum_S : ∑ x ∈ S, f x = Fintype.card R + ∑ x ∈ Z, f x := by
    rw [Finset.sum_insert h0Z]
    have hf0 : f 0 = Fintype.card R := by
      rw [show f 0 = Nat.card ↥(Ideal.span ({(0 : R)} : Set R)).annihilator from rfl,
        card_annihilator_zero R, Nat.card_eq_fintype_card]
    rw [hf0]
  have hsum_U : ∑ x ∈ Finset.univ \ S, f x = Fintype.card R - S.card := by
    have h1 : ∀ x ∈ Finset.univ \ S, f x = 1 := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Set.mem_toFinset, not_or] at hx
      exact card_annihilator_eq_one_of_ne_zero_of_notMem hx.2.1 hx.2.2
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hsum_Z :
      (∑ᶠ x : nonZeroZeroDivisors R, f x.1) = ∑ x ∈ Z, f x := by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype Z (fun _ ↦ Set.mem_toFinset) f).symm
  have hcard_pairs : Nat.card (zeroProdPairs R) = ∑ x : R, f x :=
    card_zeroProdPairs_eq_sum_card_annihilator R
  have hcard_R : Nat.card R = Fintype.card R := Nat.card_eq_fintype_card
  have hcard_Z : Nat.card (nonZeroZeroDivisors R) = Z.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  rw [hcard_pairs, hcard_R, hcard_Z, hsum_Z, hsum_split, hsum_S, hsum_U, hS_card]
  omega

/-- Lower bound on the number of zero-product pairs of a finite commutative semiring `R`:
`2 * Nat.card R + Nat.card (Ring.nonZeroZeroDivisors R) - 1 ≤ Nat.card (Ring.zeroProdPairs R)`. -/
theorem le_card_zeroProdPairs (R : Type*) [CommSemiring R] [Finite R] :
    2 * Nat.card R + Nat.card (nonZeroZeroDivisors R) - 1 ≤
      Nat.card (zeroProdPairs R) := by
  classical
  let _ := Fintype.ofFinite R
  have hpart := card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one R
  have hsum_ge :
      2 * Nat.card (nonZeroZeroDivisors R) ≤
        ∑ᶠ x : nonZeroZeroDivisors R,
          Nat.card ↥(Ideal.span ({(x : R)} : Set R)).annihilator := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x _ ↦ two_le_card_annihilator_of_mem_nonZeroZeroDivisors x.2
  omega

/-- General lower bound on the zero-product probability of a finite commutative semiring `R`:
`(2 * |R| + |Z(R)| - 1) / |R| ^ 2 ≤ Ring.zeroProdProb R`. -/
theorem le_zeroProdProb (R : Type*) [CommSemiring R] [Finite R] :
    (2 * (Nat.card R : ℚ) + (Nat.card (nonZeroZeroDivisors R) : ℚ) - 1) /
        (Nat.card R : ℚ) ^ 2 ≤
      zeroProdProb R := by
  have : Nonempty R := ⟨0⟩
  have hpos : 1 ≤ Nat.card R := Nat.card_pos
  have hle := le_card_zeroProdPairs R
  rw [zeroProdProb_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (Nat.card R : ℚ))
  have hcast :
      ((2 * Nat.card R + Nat.card (nonZeroZeroDivisors R) - 1 : ℕ) : ℚ) ≤
        (Nat.card (zeroProdPairs R) : ℚ) := by
    exact_mod_cast hle
  have h1 : 1 ≤ 2 * Nat.card R + Nat.card (nonZeroZeroDivisors R) := by omega
  rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
  exact hcast

/-- Upper bound on the number of zero-product pairs of a finite commutative semiring `R` in terms
of `Ring.maxZeroDivisorAnnihilatorCard R`. -/
theorem card_zeroProdPairs_le_of_max (R : Type*) [CommSemiring R] [Finite R] :
    Nat.card (zeroProdPairs R) ≤
      2 * Nat.card R +
        (maxZeroDivisorAnnihilatorCard R - 1) * Nat.card (nonZeroZeroDivisors R) - 1 := by
  classical
  let _ := Fintype.ofFinite R
  have : Nonempty R := ⟨0⟩
  have hR : 1 ≤ Nat.card R := Nat.card_pos
  have hpart := card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one R
  rcases (nonZeroZeroDivisors R).eq_empty_or_nonempty with hemp | hne
  · have hZ0 : Nat.card (nonZeroZeroDivisors R) = 0 := by simp [hemp]
    have hsum0 :
        (∑ᶠ x : nonZeroZeroDivisors R,
          Nat.card ↥(Ideal.span ({(x : R)} : Set R)).annihilator) = 0 := by
      have : IsEmpty (nonZeroZeroDivisors R) := Set.isEmpty_coe_sort.mpr hemp
      simp [finsum_eq_sum_of_fintype]
    rw [hZ0, hsum0] at hpart
    rw [hZ0]
    omega
  · have hm : 2 ≤ maxZeroDivisorAnnihilatorCard R := two_le_maxZeroDivisorAnnihilatorCard hne
    have hsum_le :
        (∑ᶠ x : nonZeroZeroDivisors R,
          Nat.card ↥(Ideal.span ({(x : R)} : Set R)).annihilator) ≤
          maxZeroDivisorAnnihilatorCard R * Nat.card (nonZeroZeroDivisors R) := by
      rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
        ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun x _ ↦ le_maxZeroDivisorAnnihilatorCard x.2
    have hexp :
        maxZeroDivisorAnnihilatorCard R * Nat.card (nonZeroZeroDivisors R) =
          (maxZeroDivisorAnnihilatorCard R - 1) * Nat.card (nonZeroZeroDivisors R) +
            Nat.card (nonZeroZeroDivisors R) := by
      have hm1 : maxZeroDivisorAnnihilatorCard R = (maxZeroDivisorAnnihilatorCard R - 1) + 1 := by
        omega
      conv_lhs => rw [hm1]
      ring
    omega

/-- General upper bound on the zero-product probability of a finite commutative semiring `R` in
terms of `Ring.maxZeroDivisorAnnihilatorCard R`:
`Ring.zeroProdProb R ≤ (2 * |R| + (m - 1) * |Z(R)| - 1) / |R| ^ 2`. -/
theorem zeroProdProb_le_of_max (R : Type*) [CommSemiring R] [Finite R] :
    zeroProdProb R ≤
      (2 * (Nat.card R : ℚ) +
        ((maxZeroDivisorAnnihilatorCard R : ℚ) - 1) *
          (Nat.card (nonZeroZeroDivisors R) : ℚ) - 1) /
        (Nat.card R : ℚ) ^ 2 := by
  have : Nonempty R := ⟨0⟩
  have hR : 1 ≤ Nat.card R := Nat.card_pos
  have hle := card_zeroProdPairs_le_of_max R
  rw [zeroProdProb_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (Nat.card R : ℚ))
  have hcast :
      (Nat.card (zeroProdPairs R) : ℚ) ≤
        ((2 * Nat.card R +
          (maxZeroDivisorAnnihilatorCard R - 1) *
            Nat.card (nonZeroZeroDivisors R) - 1 : ℕ) : ℚ) := by
    exact_mod_cast hle
  have h1 :
      1 ≤ 2 * Nat.card R +
        (maxZeroDivisorAnnihilatorCard R - 1) * Nat.card (nonZeroZeroDivisors R) := by
    omega
  rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] at hcast
  rcases (nonZeroZeroDivisors R).eq_empty_or_nonempty with hemp | hne
  · have hZ0 : Nat.card (nonZeroZeroDivisors R) = 0 := by simp [hemp]
    simpa [hZ0] using hcast
  · have hm1 : 1 ≤ maxZeroDivisorAnnihilatorCard R :=
      (by decide : 1 ≤ 2).trans (two_le_maxZeroDivisorAnnihilatorCard hne)
    rwa [Nat.cast_sub hm1, Nat.cast_one] at hcast

/-- Parametric upper bound on `Ring.zeroProdProb R` given any uniform upper bound `m` on the
annihilator cardinalities of nonzero zero-divisors. -/
theorem zeroProdProb_le_of_forall_card_annihilator_le {R : Type*} [CommSemiring R] [Finite R]
    {m : ℕ}
    (hm : ∀ x ∈ nonZeroZeroDivisors R,
      Nat.card ↥(Ideal.span ({x} : Set R)).annihilator ≤ m) :
    zeroProdProb R ≤
      (2 * (Nat.card R : ℚ) +
        ((m : ℚ) - 1) * (Nat.card (nonZeroZeroDivisors R) : ℚ) - 1) /
        (Nat.card R : ℚ) ^ 2 := by
  refine (zeroProdProb_le_of_max R).trans ?_
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg (Nat.card R : ℚ))
  rcases (nonZeroZeroDivisors R).eq_empty_or_nonempty with hemp | hne
  · have hZ0 : Nat.card (nonZeroZeroDivisors R) = 0 := by simp [hemp]
    simp [hZ0]
  · obtain ⟨x, hx, hcard⟩ := exists_mem_nonZeroZeroDivisors_card_annihilator_eq_max hne
    have hmax_le : (maxZeroDivisorAnnihilatorCard R : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast hcard ▸ hm x hx
    have hk_nonneg : (0 : ℚ) ≤ (Nat.card (nonZeroZeroDivisors R) : ℚ) := Nat.cast_nonneg _
    nlinarith

/-- For any finite nontrivial commutative ring `R`,
`Ring.zeroProdProb R ≤ 1 / 2 + 1 / (Nat.card R : ℚ) ^ 2`. -/
theorem zeroProdProb_le_half_add_inv_card_sq (R : Type*) [CommRing R] [Finite R] [Nontrivial R] :
    zeroProdProb R ≤ 1 / 2 + 1 / (Nat.card R : ℚ) ^ 2 := by
  have hl2 : (2 : ℚ) ≤ (Nat.card R : ℚ) := by exact_mod_cast (Finite.one_lt_card (α := R))
  have h2m_le :
      2 * (maxZeroDivisorAnnihilatorCard R : ℚ) ≤ (Nat.card R : ℚ) := by
    exact_mod_cast two_mul_maxZeroDivisorAnnihilatorCard_le_card R
  have hk_le :
      (Nat.card (nonZeroZeroDivisors R) : ℚ) + 2 ≤ (Nat.card R : ℚ) := by
    exact_mod_cast card_nonZeroZeroDivisors_add_two_le_card R
  have hk_nonneg : (0 : ℚ) ≤ (Nat.card (nonZeroZeroDivisors R) : ℚ) := Nat.cast_nonneg _
  set l : ℚ := (Nat.card R : ℚ)
  set k : ℚ := (Nat.card (nonZeroZeroDivisors R) : ℚ)
  set m : ℚ := (maxZeroDivisorAnnihilatorCard R : ℚ)
  have hl_pos : (0 : ℚ) < l := by linarith
  have hl_ne : l ≠ 0 := hl_pos.ne'
  have hnum_le : 2 * l + (m - 1) * k - 1 ≤ l ^ 2 / 2 + 1 := by
    rcases (nonZeroZeroDivisors R).eq_empty_or_nonempty with hemp | hne
    · have hk0 : k = 0 := by simp [k, hemp]
      rw [hk0, mul_zero, add_zero]
      have hsq : (0 : ℚ) ≤ (l - 2) ^ 2 := sq_nonneg (l - 2)
      linarith
    · have hm2 : (2 : ℚ) ≤ m := by
        change (2 : ℚ) ≤ (maxZeroDivisorAnnihilatorCard R : ℚ)
        exact_mod_cast two_le_maxZeroDivisorAnnihilatorCard hne
      have hmul : (m - 1) * k ≤ (l / 2 - 1) * (l - 2) :=
        mul_le_mul (by linarith) (by linarith) hk_nonneg (by linarith)
      linarith
  have hdiv : (2 * l + (m - 1) * k - 1) / l ^ 2 ≤ (l ^ 2 / 2 + 1) / l ^ 2 :=
    div_le_div_of_nonneg_right hnum_le (sq_nonneg l)
  have hrhs : (l ^ 2 / 2 + 1) / l ^ 2 = 1 / 2 + 1 / l ^ 2 := by
    field_simp
  exact (zeroProdProb_le_of_max R).trans (hrhs ▸ hdiv)

/-- Universal upper bound on the zero-product probability of any finite nontrivial commutative ring:
`Ring.zeroProdProb R ≤ 3 / 4`. -/
theorem zeroProdProb_le_three_fourths (R : Type*) [CommRing R] [Finite R] [Nontrivial R] :
    zeroProdProb R ≤ 3 / 4 := by
  have hl2 : (2 : ℚ) ≤ (Nat.card R : ℚ) := by exact_mod_cast (Finite.one_lt_card (α := R))
  have hsq_pos : (0 : ℚ) < (Nat.card R : ℚ) ^ 2 := by nlinarith
  have hsq : (4 : ℚ) ≤ (Nat.card R : ℚ) ^ 2 := by nlinarith
  have hinv : 1 / (Nat.card R : ℚ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hsq_pos (by norm_num)]
    linarith
  linarith [zeroProdProb_le_half_add_inv_card_sq R]

/-- For any finite integral domain `R`, the zero-product probability equals
`(2 * Nat.card R - 1) / (Nat.card R : ℚ) ^ 2`. -/
theorem zeroProdProb_of_isDomain (R : Type*) [CommRing R] [Finite R] [IsDomain R] :
    zeroProdProb R = (2 * (Nat.card R : ℚ) - 1) / (Nat.card R : ℚ) ^ 2 := by
  have hZ0 : (Nat.card (nonZeroZeroDivisors R) : ℚ) = 0 := by simp
  refine le_antisymm ?_ ?_
  · simpa [hZ0] using zeroProdProb_le_of_max R
  · simpa [hZ0] using le_zeroProdProb R

/-- In a finite nontrivial commutative ring `R` that is not an integral domain, if every nonzero
zero-divisor has annihilator of cardinality `m`, then `Nat.card (Ring.zeroProdPairs R)` equals
`2 * Nat.card R + (m - 1) * Nat.card (Ring.nonZeroZeroDivisors R) - 1`. -/
theorem card_zeroProdPairs_eq_of_forall_card_annihilator_eq (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] (hnd : ¬ IsDomain R) {m : ℕ}
    (hm : ∀ x ∈ nonZeroZeroDivisors R,
      Nat.card ↥(Ideal.span ({x} : Set R)).annihilator = m) :
    Nat.card (zeroProdPairs R) =
      2 * Nat.card R + (m - 1) * Nat.card (nonZeroZeroDivisors R) - 1 := by
  classical
  let _ := Fintype.ofFinite R
  obtain ⟨x₀, hx₀⟩ := nonZeroZeroDivisors_nonempty_of_not_isDomain hnd
  have hm2 : 2 ≤ m := hm x₀ hx₀ ▸ two_le_card_annihilator_of_mem_nonZeroZeroDivisors hx₀
  have hR : 1 ≤ Nat.card R := Nat.card_pos
  have hpart := card_zeroProdPairs_add_card_nonZeroZeroDivisors_add_one R
  have hsum_eq :
      (∑ᶠ x : nonZeroZeroDivisors R,
        Nat.card ↥(Ideal.span ({(x : R)} : Set R)).annihilator) =
        m * Nat.card (nonZeroZeroDivisors R) := by
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x _ ↦ hm x.1 x.2
  have hexp :
      m * Nat.card (nonZeroZeroDivisors R) =
        (m - 1) * Nat.card (nonZeroZeroDivisors R) +
          Nat.card (nonZeroZeroDivisors R) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1]
    ring
  omega

/-- In a finite nontrivial commutative ring `R` that is not an integral domain, if every nonzero
zero-divisor has annihilator of cardinality `m`, then `Ring.zeroProdProb R` equals
`(2 * |R| + (m - 1) * |Z(R)| - 1) / |R| ^ 2`. -/
theorem zeroProdProb_of_forall_card_annihilator_eq (R : Type*) [CommRing R] [Finite R]
    [Nontrivial R] (hnd : ¬ IsDomain R) {m : ℕ}
    (hm : ∀ x ∈ nonZeroZeroDivisors R,
      Nat.card ↥(Ideal.span ({x} : Set R)).annihilator = m) :
    zeroProdProb R =
      (2 * (Nat.card R : ℚ) +
        ((m : ℚ) - 1) * (Nat.card (nonZeroZeroDivisors R) : ℚ) - 1) /
        (Nat.card R : ℚ) ^ 2 := by
  obtain ⟨x₀, hx₀⟩ := nonZeroZeroDivisors_nonempty_of_not_isDomain hnd
  have hm1 : 1 ≤ m :=
    (by decide : 1 ≤ 2).trans (hm x₀ hx₀ ▸ two_le_card_annihilator_of_mem_nonZeroZeroDivisors hx₀)
  have hR : 1 ≤ Nat.card R := Nat.card_pos
  have h1 : 1 ≤ 2 * Nat.card R + (m - 1) * Nat.card (nonZeroZeroDivisors R) := by omega
  rw [zeroProdProb_def, card_zeroProdPairs_eq_of_forall_card_annihilator_eq R hnd hm,
    Nat.cast_sub h1, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_ofNat,
    Nat.cast_one]

end Bounds

section Witnesses

private theorem two_mem_nonZeroZeroDivisors_zmod_four :
    (2 : ZMod 4) ∈ nonZeroZeroDivisors (ZMod 4) :=
  ⟨by decide, 2, by decide, by decide⟩

/-- Sharpness witness on `ZMod 2`: the integral domain `ZMod 2` attains the universal upper bound
`Ring.zeroProdProb (ZMod 2) = 3 / 4`. -/
theorem zeroProdProb_zmod_two : zeroProdProb (ZMod 2) = 3 / 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [zeroProdProb_of_isDomain (ZMod 2), Nat.card_zmod]
  norm_num

/-- Non-vacuity witness: `ZMod 4` is not an integral domain. -/
theorem not_isDomain_zmod_four : ¬ IsDomain (ZMod 4) :=
  have : Fact (1 < 4) := ⟨by decide⟩
  nonZeroZeroDivisors_nonempty_iff_not_isDomain.mp ⟨2, two_mem_nonZeroZeroDivisors_zmod_four⟩

/-- The set of nonzero zero-divisors of `ZMod 4` is the singleton `{(2 : ZMod 4)}`. -/
theorem nonZeroZeroDivisors_zmod_four :
    nonZeroZeroDivisors (ZMod 4) = {(2 : ZMod 4)} := by
  ext x
  rw [mem_nonZeroZeroDivisors_iff, Set.mem_singleton_iff]
  revert x
  decide

/-- `ZMod 4` has exactly one nonzero zero-divisor (`Nat.card = 1`). -/
theorem card_nonZeroZeroDivisors_zmod_four :
    Nat.card (nonZeroZeroDivisors (ZMod 4)) = 1 := by
  rw [nonZeroZeroDivisors_zmod_four]
  exact Nat.card_unique

/-- In `ZMod 4`, the annihilator ideal of `2 : ZMod 4` has cardinality `2`. -/
theorem card_annihilator_two_zmod_four :
    Nat.card ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).annihilator = 2 := by
  have hle1 : 2 ≤ Nat.card ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).annihilator :=
    two_le_card_annihilator_of_mem_nonZeroZeroDivisors two_mem_nonZeroZeroDivisors_zmod_four
  have hle2 : 2 * Nat.card ↥(Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))).annihilator ≤ 4 := by
    simpa [Nat.card_zmod] using two_mul_card_annihilator_le_card (by decide : (2 : ZMod 4) ≠ 0)
  omega

/-- For `ZMod 4`, `Ring.maxZeroDivisorAnnihilatorCard (ZMod 4) = 2`. -/
theorem maxZeroDivisorAnnihilatorCard_zmod_four :
    maxZeroDivisorAnnihilatorCard (ZMod 4) = 2 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine maxZeroDivisorAnnihilatorCard_eq_of_forall not_isDomain_zmod_four fun x hx ↦ ?_
  rw [nonZeroZeroDivisors_zmod_four, Set.mem_singleton_iff] at hx
  subst hx
  exact card_annihilator_two_zmod_four

/-- Non-domain uniform-annihilator witness on `ZMod 4`: `Ring.zeroProdProb (ZMod 4) = 1 / 2`. -/
theorem zeroProdProb_zmod_four : zeroProdProb (ZMod 4) = 1 / 2 := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hm :
      ∀ x ∈ nonZeroZeroDivisors (ZMod 4),
        Nat.card ↥(Ideal.span ({x} : Set (ZMod 4))).annihilator = 2 := by
    intro x hx
    rw [nonZeroZeroDivisors_zmod_four, Set.mem_singleton_iff] at hx
    subst hx
    exact card_annihilator_two_zmod_four
  rw [zeroProdProb_of_forall_card_annihilator_eq (ZMod 4) not_isDomain_zmod_four hm,
    card_nonZeroZeroDivisors_zmod_four, Nat.card_zmod]
  norm_num

/-- Sharpness witness for the intermediate upper bound `1 / 2 + 1 / |R| ^ 2` on a non-domain of
order `4`: `Ring.zeroProdProb (ZMod 2 × ZMod 2) = 9 / 16`. -/
theorem zeroProdProb_zmod_two_prod_zmod_two :
    zeroProdProb (ZMod 2 × ZMod 2) = 9 / 16 := by
  rw [zeroProdProb_prod, zeroProdProb_zmod_two]
  norm_num

end Witnesses

end Ring

end Papers.arxiv_1810_13312
