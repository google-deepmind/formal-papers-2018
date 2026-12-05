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

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Zero-Product Probability of Finite Rings

This file defines the set of zero-product pairs `Papers.arxiv_1810_13312.Ring.zeroProdPairs R` and
the rational zero-product probability `Papers.arxiv_1810_13312.Ring.zeroProdProb R` of a ring (or,
more generally, a `MulZeroClass`), analogous to the group commuting probability `commProb`. It
establishes range bounds and characterizations of degenerate `P(R) = 1` rings, invariance under
multiplicative and ring equivalences, the fiberwise annihilator-cardinality sum formula over
commutative semirings, and multiplicativity under binary and finite indexed direct products.

## Main declarations

All declarations live in `namespace Papers.arxiv_1810_13312`:

- `Ring.zeroProdPairs`, `Ring.zeroProdPairs_def`, `Ring.mem_zeroProdPairs_iff`,
  `Ring.swap_mem_zeroProdPairs_iff`: ordered pairs `(x, y) ∈ R × R` satisfying `x * y = 0` and
  symmetry in commutative settings.
- `Ring.zeroProdProb`, `Ring.zeroProdProb_def`: rational probability
  `Nat.card (Ring.zeroProdPairs R) / (Nat.card R : ℚ) ^ 2`.
- `Ring.zeroProdProb_eq_zero_of_infinite`, `Ring.zeroProdProb_nonneg`, `Ring.zeroProdProb_pos`,
  `Ring.zeroProdProb_le_one`, `Ring.zeroProdProb_eq_one_iff`,
  `Ring.zeroProdProb_eq_one_of_forall_mul_eq_zero`, `Ring.zeroProdProb_of_subsingleton`,
  `Ring.zeroProdProb_lt_one`: nonnegativity, strict positivity on finite rings, upper bound `1`,
  and exact characterizations of the degenerate `P(R) = 1` cases.
- `MulEquiv.zeroProdPairsEquiv`, `MulEquiv.card_zeroProdPairs_eq`, `MulEquiv.zeroProdProb_eq`,
  `RingEquiv.card_zeroProdPairs_eq`, `RingEquiv.zeroProdProb_eq`: invariance under `≃*` and `≃+*`.
- `Ring.zeroProdPairsSigmaAnnihilatorEquiv`, `Ring.card_zeroProdPairs_eq_sum_card_annihilator`,
  `Ring.card_zeroProdPairs_eq_finsum_card_annihilator`: fiberwise decomposition of
  `Ring.zeroProdPairs R` over element annihilator ideals `(Ideal.span ({x} : Set R)).annihilator`.
- `Ring.zeroProdPairsProdEquiv`, `Ring.zeroProdProb_prod`, `Ring.zeroProdPairsPiEquiv`,
  `Ring.zeroProdProb_pi`, `Ring.zeroProdProb_fun`: multiplicativity of `Ring.zeroProdProb` across
  direct products and finite indexed products.

## Source correspondence

- Section 1 (Introduction, lines 79–91 of `arXiv:1810.13312v1`): definition of `Ann` and `P(R)`
  (`Ring.zeroProdPairs`, `Ring.zeroProdProb`), the annihilator-cardinality sum formula
  `|Ann| = ∑_{x ∈ R} |Ann(x)|` (`Ring.card_zeroProdPairs_eq_sum_card_annihilator`,
  `Ring.card_zeroProdPairs_eq_finsum_card_annihilator`), coordinate symmetry `(x, y) ↔ (y, x)`
  (`Ring.swap_mem_zeroProdPairs_iff`), and the degenerate `P(R) = 1` cases of the zero ring and
  rings with identically zero multiplication (`Ring.zeroProdProb_of_subsingleton`,
  `Ring.zeroProdProb_eq_one_iff`, `Ring.zeroProdProb_eq_one_of_forall_mul_eq_zero`,
  `Ring.zeroProdProb_lt_one`).
- Section 2, Theorem 2.6 (lines 150–162 of `arXiv:1810.13312v1`): product formula
  `P(R₁ × R₂) = P(R₁) P(R₂)` (`Ring.zeroProdProb_prod`) and its finite indexed generalization
  (`Ring.zeroProdProb_pi`) used in Section 3.
-/

public section

namespace Papers.arxiv_1810_13312

namespace Ring

/-- The set of ordered pairs `(x, y) ∈ R × R` whose product is zero (`x * y = 0`). -/
@[expose] def zeroProdPairs (R : Type*) [MulZeroClass R] : Set (R × R) :=
  {p : R × R | p.1 * p.2 = 0}

/-- Explicit set-builder characterization of `Ring.zeroProdPairs`. -/
theorem zeroProdPairs_def (R : Type*) [MulZeroClass R] :
    zeroProdPairs R = {p : R × R | p.1 * p.2 = 0} :=
  rfl

/-- A pair `p : R × R` belongs to `Ring.zeroProdPairs R` if and only if `p.1 * p.2 = 0`. -/
@[simp, grind =]
theorem mem_zeroProdPairs_iff {R : Type*} [MulZeroClass R] {p : R × R} :
    p ∈ zeroProdPairs R ↔ p.1 * p.2 = 0 :=
  Iff.rfl

/-- In a `CommMonoidWithZero`, membership in `Ring.zeroProdPairs` is symmetric under swapping
coordinates. -/
theorem swap_mem_zeroProdPairs_iff {R : Type*} [CommMonoidWithZero R] {x y : R} :
    (y, x) ∈ zeroProdPairs R ↔ (x, y) ∈ zeroProdPairs R := by
  simp [mul_comm]

/-- The probability that two elements chosen uniformly at random (with replacement) from `R` have
product zero, defined as `Nat.card (Ring.zeroProdPairs R) / (Nat.card R : ℚ) ^ 2`. -/
@[expose] noncomputable def zeroProdProb (R : Type*) [MulZeroClass R] : ℚ :=
  Nat.card (zeroProdPairs R) / (Nat.card R : ℚ) ^ 2

/-- Unfolding equation for `Ring.zeroProdProb` in terms of `Nat.card`. -/
theorem zeroProdProb_def (R : Type*) [MulZeroClass R] :
    zeroProdProb R = Nat.card (zeroProdPairs R) / (Nat.card R : ℚ) ^ 2 :=
  rfl

/-- On an infinite `MulZeroClass`, `Ring.zeroProdProb` evaluates to `0` since `Nat.card R = 0`. -/
@[simp]
theorem zeroProdProb_eq_zero_of_infinite (R : Type*) [MulZeroClass R] [Infinite R] :
    zeroProdProb R = 0 := by
  simp [zeroProdProb_def]

/-- The zero-product probability `Ring.zeroProdProb R` is always nonnegative. -/
theorem zeroProdProb_nonneg (R : Type*) [MulZeroClass R] : 0 ≤ zeroProdProb R :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- For any finite `MulZeroClass`, `Ring.zeroProdProb R` is strictly positive since
`(0, 0) ∈ Ring.zeroProdPairs R`. -/
theorem zeroProdProb_pos (R : Type*) [MulZeroClass R] [Finite R] : 0 < zeroProdProb R := by
  have : Nonempty R := ⟨0⟩
  have : Nonempty (zeroProdPairs R) := ⟨⟨(0, 0), zero_mul 0⟩⟩
  rw [zeroProdProb_def]
  exact div_pos (Nat.cast_pos.mpr Nat.card_pos)
    (pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2)

/-- For any finite `MulZeroClass`, `Ring.zeroProdProb R` is at most `1`. -/
theorem zeroProdProb_le_one (R : Type*) [MulZeroClass R] [Finite R] : zeroProdProb R ≤ 1 := by
  rw [zeroProdProb_def]
  refine div_le_one_of_le₀ ?_ (sq_nonneg (Nat.card R : ℚ))
  norm_cast
  rw [sq, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- For a finite `MulZeroClass` `R`, `Ring.zeroProdProb R = 1` if and only if every pair of
elements in `R` has product zero. -/
theorem zeroProdProb_eq_one_iff {R : Type*} [MulZeroClass R] [Finite R] :
    zeroProdProb R = 1 ↔ ∀ x y : R, x * y = 0 := by
  classical
  have : Nonempty R := ⟨0⟩
  let _ := Fintype.ofFinite R
  rw [zeroProdProb_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    div_eq_one_iff_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    ← Nat.cast_pow, Nat.cast_inj, sq, ← Fintype.card_prod, set_fintype_card_eq_univ_iff,
    Set.eq_univ_iff_forall, Prod.forall]
  rfl

/-- If every pair of elements in a finite `MulZeroClass` `R` has product zero, then
`Ring.zeroProdProb R = 1`. -/
theorem zeroProdProb_eq_one_of_forall_mul_eq_zero {R : Type*} [MulZeroClass R] [Finite R]
    (h : ∀ x y : R, x * y = 0) : zeroProdProb R = 1 :=
  zeroProdProb_eq_one_iff.mpr h

/-- A subsingleton `MulZeroClass` (the zero ring) has zero-product probability `1`. -/
@[simp]
theorem zeroProdProb_of_subsingleton (R : Type*) [MulZeroClass R] [Subsingleton R] :
    zeroProdProb R = 1 :=
  zeroProdProb_eq_one_of_forall_mul_eq_zero fun x y ↦ Subsingleton.elim (x * y) 0

/-- Any finite nontrivial `MulZeroOneClass` satisfies `Ring.zeroProdProb R < 1`, since
`1 * 1 = 1 ≠ 0`. -/
theorem zeroProdProb_lt_one (R : Type*) [MulZeroOneClass R] [Finite R] [Nontrivial R] :
    zeroProdProb R < 1 := by
  refine lt_of_le_of_ne (zeroProdProb_le_one R) fun h ↦ one_ne_zero (α := R) ?_
  simpa using zeroProdProb_eq_one_iff.mp h 1 1

end Ring

namespace MulEquiv

/-- A multiplicative equivalence `e : R ≃* S` between `MulZeroClass`es induces a bijection between
`Ring.zeroProdPairs R` and `Ring.zeroProdPairs S`. -/
@[expose] def zeroProdPairsEquiv {R S : Type*} [MulZeroClass R] [MulZeroClass S] (e : R ≃* S) :
    Ring.zeroProdPairs R ≃ Ring.zeroProdPairs S where
  toFun p := ⟨(e p.1.1, e p.1.2), by simp [← map_mul, Ring.mem_zeroProdPairs_iff.mp p.2]⟩
  invFun q :=
    ⟨(e.symm q.1.1, e.symm q.1.2), by simp [← map_mul, Ring.mem_zeroProdPairs_iff.mp q.2]⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Applying `MulEquiv.zeroProdPairsEquiv` acts coordinatewise via `e` on the underlying pair. -/
@[simp, grind =]
theorem zeroProdPairsEquiv_apply {R S : Type*} [MulZeroClass R] [MulZeroClass S]
    (e : R ≃* S) (p : Ring.zeroProdPairs R) :
    (zeroProdPairsEquiv e p).1 = (e p.1.1, e p.1.2) :=
  rfl

/-- Applying `(MulEquiv.zeroProdPairsEquiv e).symm` acts coordinatewise via `e.symm` on the
underlying pair. -/
@[simp, grind =]
theorem zeroProdPairsEquiv_symm_apply {R S : Type*} [MulZeroClass R] [MulZeroClass S]
    (e : R ≃* S) (q : Ring.zeroProdPairs S) :
    ((zeroProdPairsEquiv e).symm q).1 = (e.symm q.1.1, e.symm q.1.2) :=
  rfl

/-- Multiplicative equivalences preserve the cardinality of `Ring.zeroProdPairs`. -/
theorem card_zeroProdPairs_eq {R S : Type*} [MulZeroClass R] [MulZeroClass S] (e : R ≃* S) :
    Nat.card (Ring.zeroProdPairs R) = Nat.card (Ring.zeroProdPairs S) :=
  Nat.card_congr (zeroProdPairsEquiv e)

/-- Multiplicative equivalences preserve `Ring.zeroProdProb`. -/
theorem zeroProdProb_eq {R S : Type*} [MulZeroClass R] [MulZeroClass S] (e : R ≃* S) :
    Ring.zeroProdProb R = Ring.zeroProdProb S := by
  rw [Ring.zeroProdProb_def, Ring.zeroProdProb_def, card_zeroProdPairs_eq e,
    Nat.card_congr e.toEquiv]

end MulEquiv

namespace RingEquiv

/-- Ring equivalences preserve the cardinality of `Ring.zeroProdPairs`. -/
theorem card_zeroProdPairs_eq {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] (e : R ≃+* S) :
    Nat.card (Ring.zeroProdPairs R) = Nat.card (Ring.zeroProdPairs S) :=
  MulEquiv.card_zeroProdPairs_eq e.toMulEquiv

/-- Ring equivalences preserve `Ring.zeroProdProb`. -/
theorem zeroProdProb_eq {R S : Type*} [NonUnitalNonAssocSemiring R]
    [NonUnitalNonAssocSemiring S] (e : R ≃+* S) :
    Ring.zeroProdProb R = Ring.zeroProdProb S :=
  MulEquiv.zeroProdProb_eq e.toMulEquiv

end RingEquiv

namespace Ring

/-- For a commutative semiring `R`, `Ring.zeroProdPairs R` is in canonical bijection with the
dependent sum `(x : R) × ↥(Ideal.span ({x} : Set R)).annihilator` over first coordinates. -/
@[expose] def zeroProdPairsSigmaAnnihilatorEquiv (R : Type*) [CommSemiring R] :
    zeroProdPairs R ≃ (x : R) × ↥(Ideal.span ({x} : Set R)).annihilator where
  toFun p :=
    ⟨p.1.1, ⟨p.1.2, by
      rw [Ideal.span, Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm]
      exact p.2⟩⟩
  invFun q :=
    ⟨(q.1, q.2.1), by
      have h := (Submodule.mem_annihilator_span_singleton q.1 q.2.1).mp q.2.2
      rwa [smul_eq_mul, mul_comm] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First projection of `Ring.zeroProdPairsSigmaAnnihilatorEquiv`. -/
@[simp, grind =]
theorem zeroProdPairsSigmaAnnihilatorEquiv_apply_fst {R : Type*} [CommSemiring R]
    (p : zeroProdPairs R) :
    (zeroProdPairsSigmaAnnihilatorEquiv R p).1 = p.1.1 :=
  rfl

/-- Second projection of `Ring.zeroProdPairsSigmaAnnihilatorEquiv` coerced to `R`. -/
@[simp, grind =]
theorem zeroProdPairsSigmaAnnihilatorEquiv_apply_snd_coe {R : Type*} [CommSemiring R]
    (p : zeroProdPairs R) :
    ((zeroProdPairsSigmaAnnihilatorEquiv R p).2 : R) = p.1.2 :=
  rfl

/-- Inverse of `Ring.zeroProdPairsSigmaAnnihilatorEquiv` coerced to `R × R`. -/
@[simp, grind =]
theorem zeroProdPairsSigmaAnnihilatorEquiv_symm_apply {R : Type*} [CommSemiring R]
    (q : (x : R) × ↥(Ideal.span ({x} : Set R)).annihilator) :
    ((zeroProdPairsSigmaAnnihilatorEquiv R).symm q).1 = (q.1, q.2.1) :=
  rfl

/-- For a finite commutative semiring `R` equipped with a `Fintype` instance, the number of
zero-product pairs equals `∑ x : R, Nat.card ↥(Ideal.span ({x} : Set R)).annihilator`. -/
theorem card_zeroProdPairs_eq_sum_card_annihilator (R : Type*) [CommSemiring R] [Fintype R] :
    Nat.card (zeroProdPairs R) =
      ∑ x : R, Nat.card ↥(Ideal.span ({x} : Set R)).annihilator := by
  classical
  rw [Nat.card_congr (zeroProdPairsSigmaAnnihilatorEquiv R), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp_rw [Nat.card_eq_fintype_card]

/-- For a finite commutative semiring `R`, the number of zero-product pairs equals the finite sum
`∑ᶠ x : R, Nat.card ↥(Ideal.span ({x} : Set R)).annihilator`. -/
theorem card_zeroProdPairs_eq_finsum_card_annihilator (R : Type*) [CommSemiring R] [Finite R] :
    Nat.card (zeroProdPairs R) =
      ∑ᶠ x : R, Nat.card ↥(Ideal.span ({x} : Set R)).annihilator := by
  classical
  let _ := Fintype.ofFinite R
  rw [card_zeroProdPairs_eq_sum_card_annihilator R, finsum_eq_sum_of_fintype]

/-- The zero-product pairs of a direct product `R₁ × R₂` correspond bijectively to pairs of
zero-product pairs in `R₁` and `R₂`. -/
@[expose] def zeroProdPairsProdEquiv (R₁ R₂ : Type*) [MulZeroClass R₁] [MulZeroClass R₂] :
    zeroProdPairs (R₁ × R₂) ≃ zeroProdPairs R₁ × zeroProdPairs R₂ where
  toFun p :=
    (⟨(p.1.1.1, p.1.2.1), (Prod.ext_iff.mp p.2).1⟩,
     ⟨(p.1.1.2, p.1.2.2), (Prod.ext_iff.mp p.2).2⟩)
  invFun q := ⟨((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), Prod.ext q.1.2 q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- First factor of `Ring.zeroProdPairsProdEquiv` coerced to `R₁ × R₁`. -/
@[simp, grind =]
theorem zeroProdPairsProdEquiv_apply_fst {R₁ R₂ : Type*} [MulZeroClass R₁] [MulZeroClass R₂]
    (p : zeroProdPairs (R₁ × R₂)) :
    ((zeroProdPairsProdEquiv R₁ R₂ p).1).1 = (p.1.1.1, p.1.2.1) :=
  rfl

/-- Second factor of `Ring.zeroProdPairsProdEquiv` coerced to `R₂ × R₂`. -/
@[simp, grind =]
theorem zeroProdPairsProdEquiv_apply_snd {R₁ R₂ : Type*} [MulZeroClass R₁] [MulZeroClass R₂]
    (p : zeroProdPairs (R₁ × R₂)) :
    ((zeroProdPairsProdEquiv R₁ R₂ p).2).1 = (p.1.1.2, p.1.2.2) :=
  rfl

/-- Inverse of `Ring.zeroProdPairsProdEquiv` coerced to `(R₁ × R₂) × (R₁ × R₂)`. -/
@[simp, grind =]
theorem zeroProdPairsProdEquiv_symm_apply {R₁ R₂ : Type*} [MulZeroClass R₁] [MulZeroClass R₂]
    (q : zeroProdPairs R₁ × zeroProdPairs R₂) :
    ((zeroProdPairsProdEquiv R₁ R₂).symm q).1 = ((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)) :=
  rfl

/-- Multiplicativity of `Ring.zeroProdProb` on binary direct products:
`Ring.zeroProdProb (R₁ × R₂) = Ring.zeroProdProb R₁ * Ring.zeroProdProb R₂`. -/
theorem zeroProdProb_prod (R₁ R₂ : Type*) [MulZeroClass R₁] [MulZeroClass R₂] :
    zeroProdProb (R₁ × R₂) = zeroProdProb R₁ * zeroProdProb R₂ := by
  rw [zeroProdProb_def, zeroProdProb_def, zeroProdProb_def,
    Nat.card_congr (zeroProdPairsProdEquiv R₁ R₂), Nat.card_prod, Nat.card_prod,
    Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

/-- The zero-product pairs of an indexed product `∀ i, R i` correspond bijectively to indexed
families of zero-product pairs `∀ i, Ring.zeroProdPairs (R i)`. -/
@[expose] def zeroProdPairsPiEquiv {ι : Type*} (R : ι → Type*) [∀ i, MulZeroClass (R i)] :
    zeroProdPairs (∀ i, R i) ≃ ∀ i, zeroProdPairs (R i) where
  toFun p i := ⟨(p.1.1 i, p.1.2 i), congr_fun p.2 i⟩
  invFun q := ⟨(fun i ↦ (q i).1.1, fun i ↦ (q i).1.2), funext fun i ↦ (q i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate evaluation of `Ring.zeroProdPairsPiEquiv` coerced to `R i × R i`. -/
@[simp, grind =]
theorem zeroProdPairsPiEquiv_apply {ι : Type*} (R : ι → Type*) [∀ i, MulZeroClass (R i)]
    (p : zeroProdPairs (∀ i, R i)) (i : ι) :
    (zeroProdPairsPiEquiv R p i).1 = (p.1.1 i, p.1.2 i) :=
  rfl

/-- Inverse of `Ring.zeroProdPairsPiEquiv` coerced to `(∀ i, R i) × (∀ i, R i)`. -/
@[simp, grind =]
theorem zeroProdPairsPiEquiv_symm_apply {ι : Type*} (R : ι → Type*) [∀ i, MulZeroClass (R i)]
    (q : ∀ i, zeroProdPairs (R i)) :
    ((zeroProdPairsPiEquiv R).symm q).1 = (fun i ↦ (q i).1.1, fun i ↦ (q i).1.2) :=
  rfl

/-- Multiplicativity of `Ring.zeroProdProb` over finite indexed products:
`Ring.zeroProdProb (∀ i, R i) = ∏ i, Ring.zeroProdProb (R i)`. -/
theorem zeroProdProb_pi {ι : Type*} [Fintype ι] (R : ι → Type*) [∀ i, MulZeroClass (R i)] :
    zeroProdProb (∀ i, R i) = ∏ i, zeroProdProb (R i) := by
  simp_rw [zeroProdProb_def, Finset.prod_div_distrib, Finset.prod_pow, ← Nat.cast_prod,
    ← Nat.card_pi]
  rw [Nat.card_congr (zeroProdPairsPiEquiv R)]

/-- For a finite index type `ι`, the zero-product probability of the function space `ι → R` equals
`Ring.zeroProdProb R ^ Fintype.card ι`. -/
theorem zeroProdProb_fun (ι R : Type*) [Fintype ι] [MulZeroClass R] :
    zeroProdProb (ι → R) = zeroProdProb R ^ Fintype.card ι := by
  rw [zeroProdProb_pi, Finset.prod_const, Finset.card_univ]

end Ring

end Papers.arxiv_1810_13312
