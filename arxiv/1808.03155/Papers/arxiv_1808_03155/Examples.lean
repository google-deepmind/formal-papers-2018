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

public import Papers.arxiv_1808_03155.GeneralizedNecklaces

/-!
# Explicit Polynomial Orbit Decompositions for Generalized Necklace Examples

This module formalizes the first-degree polynomial representation `a * X + b` in
`Polynomial.degreeLT R 2`, the induced first-, second-, and third-category generalized-necklace
setoids on `Polynomial.degreeLT R n`, bounded orbit-generation operators at length `n = 2`, and
complete orbit-by-orbit verifications of all 39 explicit equivalence classes across Examples 1–5
together with the 15-element unit-equation solution set in Example 6 of V. Ch. Venkaiah,
*Efficient Methods in Counting Generalized Necklaces* (`arXiv:1808.03155v1`, Sections 1 and 2).

## Main definitions

* Polynomial representation and induced setoids: `Papers.arxiv_1808_03155.linPoly`,
  `Papers.arxiv_1808_03155.polyFirstCategorySetoid`,
  `Papers.arxiv_1808_03155.polyFirstCategoryQuotientEquiv`,
  `Papers.arxiv_1808_03155.polySecondCategorySetoid`,
  `Papers.arxiv_1808_03155.polySecondCategoryQuotientEquiv`,
  `Papers.arxiv_1808_03155.polyThirdCategorySetoid`,
  `Papers.arxiv_1808_03155.polyThirdCategoryQuotientEquiv`.
* Bounded orbit generators and explicit classes: `Papers.arxiv_1808_03155.polyFirstOrbit`,
  `Papers.arxiv_1808_03155.polySecondOrbit`, `Papers.arxiv_1808_03155.polyThirdOrbit`,
  `Papers.arxiv_1808_03155.ex1Classes`–`Papers.arxiv_1808_03155.ex5Classes`,
  `Papers.arxiv_1808_03155.ex6UnitPairs`.

## Main results

* `Papers.arxiv_1808_03155.degreeLTPolyEquivWord_linPoly`,
  `Papers.arxiv_1808_03155.constacyclicShift_linPoly`,
  `Papers.arxiv_1808_03155.cyclicShift_linPoly`, `Papers.arxiv_1808_03155.X_mul_linPoly_sub_eq`,
  `Papers.arxiv_1808_03155.mem_polyFirstOrbit_iff`,
  `Papers.arxiv_1808_03155.mem_polySecondOrbit_iff`,
  `Papers.arxiv_1808_03155.mem_polyThirdOrbit_iff`,
  `Papers.arxiv_1808_03155.orbits_partition_of_reps`.
* `Papers.arxiv_1808_03155.ex1_orbits`, `Papers.arxiv_1808_03155.ex1_partition`,
  `Papers.arxiv_1808_03155.ex2_orbits`, `Papers.arxiv_1808_03155.ex2_partition`,
  `Papers.arxiv_1808_03155.ex3_orbits`, `Papers.arxiv_1808_03155.ex3_partition`,
  `Papers.arxiv_1808_03155.ex4_orbits`, `Papers.arxiv_1808_03155.ex4_partition`,
  `Papers.arxiv_1808_03155.ex5_orbits`, `Papers.arxiv_1808_03155.ex5_partition`,
  `Papers.arxiv_1808_03155.ex5_classes_eq_unions_of_ex4`, `Papers.arxiv_1808_03155.ex6_unit_eqs`,
  `Papers.arxiv_1808_03155.ex6_unit_pairs_sum_eq_eInnerSum`.

## Source correspondence (`arXiv:1808.03155v1`, `main.tex`)

* Section 1, Examples 1–5 (lines 75–174): `linPoly`, `constacyclicShift_linPoly`,
  `polyFirstCategorySetoid`, `polySecondCategorySetoid`, `polyThirdCategorySetoid`,
  `ex1_partition`, `ex2_partition`, `ex3_partition`, `ex4_partition`, `ex5_partition`.
* Section 2, Example 6 unit equations (lines 252–268): `ex6UnitPairs`, `ex6_unit_eqs`,
  `ex6_unit_pairs_sum_eq_eInnerSum`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_1808_03155

/-! ### 1. First-degree polynomial representation and induced necklace setoids -/

section PolyFintype

/-- Finite-type instance on `Polynomial.degreeLT R n` over a finite semiring `R`. -/
@[expose, instance_reducible]
noncomputable def instFintypeDegreeLT (R : Type*) [Semiring R] [Fintype R] (n : ℕ) :
    Fintype (Polynomial.degreeLT R n) := by
  classical exact Fintype.ofEquiv (Fin n → R) (degreeLTPolyEquivWord R n).symm.toEquiv

scoped[Papers.arxiv_1808_03155] attribute [instance] instFintypeDegreeLT

/-- Over a finite semiring `R`, `Polynomial.degreeLT R n` has cardinality `|R| ^ n`. -/
@[simp]
theorem card_degreeLT (R : Type*) [Semiring R] [Fintype R] (n : ℕ) :
    Fintype.card (Polynomial.degreeLT R n) = Fintype.card R ^ n := by
  rw [Fintype.card_congr (degreeLTPolyEquivWord R n).toEquiv, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end PolyFintype

section LinPolySemiring

variable {R : Type*} [Semiring R]

/-- The first-degree polynomial `C a * X + C b` (`a * X + b`) in `Polynomial.degreeLT R 2`,
corresponding via `degreeLTPolyEquivWord R 2` to `![b, a]`. -/
@[expose] noncomputable def linPoly (a b : R) : Polynomial.degreeLT R 2 :=
  ⟨C a * X + C b, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    rintro (_ | _ | k) hm
    · omega
    · omega
    · simp⟩

theorem linPoly_def (a b : R) : linPoly a b = ⟨C a * X + C b, (linPoly a b).2⟩ := rfl

@[simp, grind =]
theorem coe_linPoly (a b : R) : ((linPoly a b : Polynomial.degreeLT R 2) : R[X]) = C a * X + C b :=
  rfl

@[simp]
theorem linPoly_zero_zero : linPoly (0 : R) 0 = 0 := Subtype.ext (by simp)

/-- Under `degreeLTPolyEquivWord R 2`, `linPoly a b` maps to `![b, a]`. -/
@[grind =]
theorem degreeLTPolyEquivWord_linPoly (a b : R) :
    degreeLTPolyEquivWord R 2 (linPoly a b) = ![b, a] := by
  ext ⟨_ | _ | k, hi⟩
  · simp [degreeLTPolyEquivWord_apply, TauCeti.polyToCodeword_apply, coe_linPoly]
  · simp [degreeLTPolyEquivWord_apply, TauCeti.polyToCodeword_apply, coe_linPoly]
  · omega

@[simp, grind =]
theorem degreeLTPolyEquivWord_symm_cons (b a : R) :
    (degreeLTPolyEquivWord R 2).symm ![b, a] = linPoly a b :=
  (degreeLTPolyEquivWord R 2).injective <| by
    rw [LinearEquiv.apply_symm_apply, degreeLTPolyEquivWord_linPoly]

@[simp, grind =]
theorem linPoly_eq_linPoly_iff {a₁ b₁ a₂ b₂ : R} :
    linPoly a₁ b₁ = linPoly a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hw := congrArg (degreeLTPolyEquivWord R 2) h
  rw [degreeLTPolyEquivWord_linPoly, degreeLTPolyEquivWord_linPoly] at hw
  exact ⟨congrFun hw 1, congrFun hw 0⟩

@[simp]
theorem smul_linPoly (r a b : R) : r • linPoly a b = linPoly (r * a) (r * b) := by
  apply (degreeLTPolyEquivWord R 2).injective
  rw [map_smul, degreeLTPolyEquivWord_linPoly, degreeLTPolyEquivWord_linPoly]
  ext ⟨_ | _ | k, hi⟩
  · simp
  · simp
  · omega

@[simp, grind =]
theorem constacyclicShiftEquiv_cons (c : Rˣ) (b a : R) :
    TauCeti.constacyclicShiftEquiv R 2 c ![b, a] = ![a * (c : R), b] := by
  ext ⟨_ | _ | k, hi⟩
  · exact TauCeti.constacyclicShift_apply_zero c ![b, a]
  · exact TauCeti.constacyclicShift_apply_succ c ![b, a] 0
  · omega

@[simp, grind =]
theorem constacyclicShift_cons (c : Rˣ) (b a : R) :
    TauCeti.constacyclicShift R 2 c ![b, a] = ![a * (c : R), b] :=
  constacyclicShiftEquiv_cons c b a

@[simp, grind =]
theorem cyclicShiftEquiv_cons (b a : R) : TauCeti.cyclicShiftEquiv R 2 ![b, a] = ![a, b] := by
  rw [← TauCeti.constacyclicShiftEquiv_one, constacyclicShiftEquiv_cons, Units.val_one, mul_one]

@[simp, grind =]
theorem cyclicShift_cons (b a : R) : TauCeti.cyclicShift R 2 ![b, a] = ![a, b] :=
  cyclicShiftEquiv_cons b a

/-- Transported along `degreeLTPolyEquivWord R 2`, `TauCeti.constacyclicShift R 2 c` sends
`linPoly a b` (`a * X + b`) to `linPoly b (a * c)` (`b * X + a * c`). -/
theorem constacyclicShift_linPoly (c : Rˣ) (a b : R) :
    (degreeLTPolyEquivWord R 2).symm
      (TauCeti.constacyclicShift R 2 c (degreeLTPolyEquivWord R 2 (linPoly a b))) =
      linPoly b (a * (c : R)) := by
  rw [degreeLTPolyEquivWord_linPoly, constacyclicShift_cons, degreeLTPolyEquivWord_symm_cons]

/-- Transported along `degreeLTPolyEquivWord R 2`, `TauCeti.cyclicShift R 2` sends `linPoly a b`
(`a * X + b`) to `linPoly b a` (`b * X + a`). -/
theorem cyclicShift_linPoly (a b : R) :
    (degreeLTPolyEquivWord R 2).symm
      (TauCeti.cyclicShift R 2 (degreeLTPolyEquivWord R 2 (linPoly a b))) = linPoly b a := by
  rw [degreeLTPolyEquivWord_linPoly, cyclicShift_cons, degreeLTPolyEquivWord_symm_cons]

end LinPolySemiring

section PolySetoids

/-- Over a finite semiring `R`, every element of `Polynomial.degreeLT R 2` has the form
`linPoly a b` for `(a, b) ∈ R × R`. -/
theorem univ_degreeLT_two_eq_image_linPoly (R : Type*) [Semiring R] [Fintype R] [DecidableEq R] :
    (Finset.univ : Finset (R × R)).image (fun ab ↦ linPoly ab.1 ab.2) = Finset.univ := by
  ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  refine ⟨(degreeLTPolyEquivWord R 2 p 1, degreeLTPolyEquivWord R 2 p 0),
    (degreeLTPolyEquivWord R 2).injective ?_⟩
  rw [degreeLTPolyEquivWord_linPoly]; ext ⟨_ | _ | k, hi⟩
  · rfl
  · rfl
  · omega

/-- Polynomial congruence identity `X * (a * X + b) - (b * X + a * c) = a * (X ^ 2 - c)`. -/
theorem X_mul_linPoly_sub_eq {R : Type*} [CommRing R] (c : Rˣ) (a b : R) :
    X * (linPoly a b : R[X]) - (linPoly b (a * (c : R)) : R[X]) = C a * (X ^ 2 - C (c : R)) := by
  rw [coe_linPoly, coe_linPoly, map_mul]; ring

/-- First-category generalized-necklace `Setoid` induced on `Polynomial.degreeLT R n`. -/
@[expose] noncomputable def polyFirstCategorySetoid (R : Type*) [Semiring R] (n : ℕ) :
    Setoid (Polynomial.degreeLT R n) :=
  Setoid.comap (degreeLTPolyEquivWord R n) (firstCategorySetoid R n)

theorem polyFirstCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) :
    polyFirstCategorySetoid R n =
      Setoid.comap (degreeLTPolyEquivWord R n) (firstCategorySetoid R n) := rfl

@[simp, grind =]
theorem polyFirstCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ}
    {p q : Polynomial.degreeLT R n} :
    (polyFirstCategorySetoid R n).r p q ↔
      (firstCategorySetoid R n).r (degreeLTPolyEquivWord R n p) (degreeLTPolyEquivWord R n q) :=
  Iff.rfl

/-- Canonical equivalence `Quotient (polyFirstCategorySetoid R n) ≃ FirstCategoryNecklace R n`. -/
@[expose] noncomputable def polyFirstCategoryQuotientEquiv (R : Type*) [Semiring R] (n : ℕ) :
    Quotient (polyFirstCategorySetoid R n) ≃ FirstCategoryNecklace R n :=
  Quotient.congr (degreeLTPolyEquivWord R n).toEquiv fun _ _ ↦ Iff.rfl

theorem polyFirstCategoryQuotientEquiv_def (R : Type*) [Semiring R] (n : ℕ) :
    polyFirstCategoryQuotientEquiv R n =
      Quotient.congr (degreeLTPolyEquivWord R n).toEquiv fun _ _ ↦ Iff.rfl := rfl

@[simp, grind =]
theorem polyFirstCategoryQuotientEquiv_mk {R : Type*} [Semiring R] {n : ℕ}
    (p : Polynomial.degreeLT R n) :
    polyFirstCategoryQuotientEquiv R n (Quotient.mk (polyFirstCategorySetoid R n) p) =
      FirstCategoryNecklace.mk (degreeLTPolyEquivWord R n p) := rfl

@[simp, grind =]
theorem polyFirstCategoryQuotientEquiv_symm_mk {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    (polyFirstCategoryQuotientEquiv R n).symm (FirstCategoryNecklace.mk v) =
      Quotient.mk (polyFirstCategorySetoid R n) ((degreeLTPolyEquivWord R n).symm v) := rfl

/-- Second-category generalized-necklace `Setoid` induced on `Polynomial.degreeLT R n`. -/
@[expose] noncomputable def polySecondCategorySetoid (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    Setoid (Polynomial.degreeLT R n) :=
  Setoid.comap (degreeLTPolyEquivWord R n) (secondCategorySetoid R n c)

theorem polySecondCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    polySecondCategorySetoid R n c =
      Setoid.comap (degreeLTPolyEquivWord R n) (secondCategorySetoid R n c) := rfl

@[simp]
theorem polySecondCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {p q : Polynomial.degreeLT R n} :
    (polySecondCategorySetoid R n c).r p q ↔
      (secondCategorySetoid R n c).r (degreeLTPolyEquivWord R n p) (degreeLTPolyEquivWord R n q) :=
  Iff.rfl

/-- Canonical equivalence `Quotient (polySecondCategorySetoid R n c) ≃ SecondCategoryNecklace R n c`
transported along `degreeLTPolyEquivWord R n`. -/
@[expose]
noncomputable def polySecondCategoryQuotientEquiv (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    Quotient (polySecondCategorySetoid R n c) ≃ SecondCategoryNecklace R n c :=
  Quotient.congr (degreeLTPolyEquivWord R n).toEquiv fun _ _ ↦ Iff.rfl

theorem polySecondCategoryQuotientEquiv_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    polySecondCategoryQuotientEquiv R n c =
      Quotient.congr (degreeLTPolyEquivWord R n).toEquiv fun _ _ ↦ Iff.rfl := rfl

@[simp, grind =]
theorem polySecondCategoryQuotientEquiv_mk {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    (p : Polynomial.degreeLT R n) :
    polySecondCategoryQuotientEquiv R n c (Quotient.mk (polySecondCategorySetoid R n c) p) =
      SecondCategoryNecklace.mk (degreeLTPolyEquivWord R n p) := rfl

@[simp, grind =]
theorem polySecondCategoryQuotientEquiv_symm_mk {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    (v : Fin n → R) :
    (polySecondCategoryQuotientEquiv R n c).symm (SecondCategoryNecklace.mk v) =
      Quotient.mk (polySecondCategorySetoid R n c) ((degreeLTPolyEquivWord R n).symm v) := rfl

/-- Third-category generalized-necklace `Setoid` induced on `Polynomial.degreeLT R n`. -/
@[expose] noncomputable def polyThirdCategorySetoid (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    Setoid (Polynomial.degreeLT R n) :=
  Setoid.comap (degreeLTPolyEquivWord R n) (thirdCategorySetoid R n c)

theorem polyThirdCategorySetoid_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    polyThirdCategorySetoid R n c =
      Setoid.comap (degreeLTPolyEquivWord R n) (thirdCategorySetoid R n c) := rfl

@[simp]
theorem polyThirdCategorySetoid_rel_iff {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    {p q : Polynomial.degreeLT R n} :
    (polyThirdCategorySetoid R n c).r p q ↔
      (thirdCategorySetoid R n c).r (degreeLTPolyEquivWord R n p) (degreeLTPolyEquivWord R n q) :=
  Iff.rfl

/-- Canonical equivalence `Quotient (polyThirdCategorySetoid R n c) ≃ ThirdCategoryNecklace R n c`
transported along `degreeLTPolyEquivWord R n`. -/
@[expose]
noncomputable def polyThirdCategoryQuotientEquiv (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    Quotient (polyThirdCategorySetoid R n c) ≃ ThirdCategoryNecklace R n c :=
  Quotient.congr (degreeLTPolyEquivWord R n).toEquiv fun _ _ ↦ Iff.rfl

theorem polyThirdCategoryQuotientEquiv_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    polyThirdCategoryQuotientEquiv R n c =
      Quotient.congr (degreeLTPolyEquivWord R n).toEquiv fun _ _ ↦ Iff.rfl := rfl

@[simp, grind =]
theorem polyThirdCategoryQuotientEquiv_mk {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    (p : Polynomial.degreeLT R n) :
    polyThirdCategoryQuotientEquiv R n c (Quotient.mk (polyThirdCategorySetoid R n c) p) =
      ThirdCategoryNecklace.mk (degreeLTPolyEquivWord R n p) := rfl

@[simp, grind =]
theorem polyThirdCategoryQuotientEquiv_symm_mk {R : Type*} [Semiring R] {n : ℕ} {c : Rˣ}
    (v : Fin n → R) :
    (polyThirdCategoryQuotientEquiv R n c).symm (ThirdCategoryNecklace.mk v) =
      Quotient.mk (polyThirdCategorySetoid R n c) ((degreeLTPolyEquivWord R n).symm v) := rfl

end PolySetoids

/-! ### 2. Bounded polynomial orbit generators and abstract partition machinery -/

section OrbitMachinery

private lemma pow_mod_eq_of_pow_eq_one' {M : Type*} [Monoid M] {a : M} {N : ℕ} (hN : a ^ N = 1)
    (k : ℕ) : a ^ (k % N) = a ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [pow_add, pow_mul, hN, one_pow, mul_one]

/-- Bounded first-category orbit of `p : Polynomial.degreeLT R 2`, generated over `Fin 2 × Rˣ`. -/
@[expose] noncomputable def polyFirstOrbit {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R]
    (p : Polynomial.degreeLT R 2) : Finset (Polynomial.degreeLT R 2) :=
  (Finset.univ : Finset (Fin 2 × Rˣ)).image fun kt ↦
    (degreeLTPolyEquivWord R 2).symm
      ((kt.2 : R) • (((TauCeti.cyclicShiftEquiv R 2) ^ kt.1.1) (degreeLTPolyEquivWord R 2 p)))

theorem polyFirstOrbit_def {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R]
    (p : Polynomial.degreeLT R 2) :
    polyFirstOrbit p = (Finset.univ : Finset (Fin 2 × Rˣ)).image fun kt ↦
      (degreeLTPolyEquivWord R 2).symm
        ((kt.2 : R) • (((TauCeti.cyclicShiftEquiv R 2) ^ kt.1.1) (degreeLTPolyEquivWord R 2 p))) :=
  rfl

/-- Membership in `polyFirstOrbit p` characterizes `(polyFirstCategorySetoid R 2).r p q`. -/
@[simp, grind =]
theorem mem_polyFirstOrbit_iff {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R]
    {p q : Polynomial.degreeLT R 2} :
    q ∈ polyFirstOrbit p ↔ (polyFirstCategorySetoid R 2).r p q := by
  rw [polyFirstOrbit_def, Finset.mem_image, polyFirstCategorySetoid_rel_iff,
    firstCategorySetoid_rel_iff]
  refine ⟨fun ⟨⟨k, t⟩, _, h⟩ ↦ ⟨k.1, t, by rw [← h, LinearEquiv.apply_symm_apply]⟩, ?_⟩
  rintro ⟨k, t, hk⟩
  refine ⟨(⟨k % 2, Nat.mod_lt k Nat.two_pos⟩, t), Finset.mem_univ _, ?_⟩
  apply (degreeLTPolyEquivWord R 2).injective
  rw [LinearEquiv.apply_symm_apply,
    pow_mod_eq_of_pow_eq_one' (TauCeti.cyclicShiftEquiv_pow_self R 2) k, hk]

@[simp]
theorem polyFirstOrbit_zero {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R] :
    polyFirstOrbit (0 : Polynomial.degreeLT R 2) = {0} := by
  ext q; rw [mem_polyFirstOrbit_iff, polyFirstCategorySetoid_rel_iff, map_zero,
    firstCategorySetoid_rel_zero_left, Finset.mem_singleton,
    map_eq_zero_iff _ (degreeLTPolyEquivWord R 2).injective]

/-- Bounded second-category orbit of `p : Polynomial.degreeLT R 2` for `c : Rˣ`, generated over
`Fin (orderOf c * 2)`. -/
@[expose] noncomputable def polySecondOrbit {R : Type*} [Semiring R] [DecidableEq R] (c : Rˣ)
    (p : Polynomial.degreeLT R 2) : Finset (Polynomial.degreeLT R 2) :=
  (Finset.univ : Finset (Fin (orderOf c * 2))).image fun k ↦
    (degreeLTPolyEquivWord R 2).symm
      (((TauCeti.constacyclicShiftEquiv R 2 c) ^ k.1) (degreeLTPolyEquivWord R 2 p))

theorem polySecondOrbit_def {R : Type*} [Semiring R] [DecidableEq R] (c : Rˣ)
    (p : Polynomial.degreeLT R 2) :
    polySecondOrbit c p = (Finset.univ : Finset (Fin (orderOf c * 2))).image fun k ↦
      (degreeLTPolyEquivWord R 2).symm
        (((TauCeti.constacyclicShiftEquiv R 2 c) ^ k.1) (degreeLTPolyEquivWord R 2 p)) := rfl

/-- When `IsOfFinOrder c`, membership in `polySecondOrbit c p` characterizes
`(polySecondCategorySetoid R 2 c).r p q`. -/
theorem mem_polySecondOrbit_iff_of_isOfFinOrder {R : Type*} [Semiring R] [DecidableEq R] {c : Rˣ}
    (hc : IsOfFinOrder c) {p q : Polynomial.degreeLT R 2} :
    q ∈ polySecondOrbit c p ↔ (polySecondCategorySetoid R 2 c).r p q := by
  rw [polySecondOrbit_def, Finset.mem_image, polySecondCategorySetoid_rel_iff,
    secondCategorySetoid_rel_iff_exists_nat_of_isOfFinOrder hc]
  refine ⟨fun ⟨k, _, h⟩ ↦ ⟨k.1, by rw [← h, LinearEquiv.apply_symm_apply]⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have hpos : 0 < orderOf c * 2 := Nat.mul_pos hc.orderOf_pos Nat.two_pos
  refine ⟨⟨k % (orderOf c * 2), Nat.mod_lt k hpos⟩, Finset.mem_univ _, ?_⟩
  apply (degreeLTPolyEquivWord R 2).injective
  rw [LinearEquiv.apply_symm_apply,
    pow_mod_eq_of_pow_eq_one' (TauCeti.constacyclicShiftEquiv_pow_orderOf_mul R 2 c) k, hk]

/-- Over a finite semiring `R`, membership in `polySecondOrbit c p` characterizes
`(polySecondCategorySetoid R 2 c).r p q`. -/
@[simp, grind =]
theorem mem_polySecondOrbit_iff {R : Type*} [Semiring R] [Finite R] [DecidableEq R] {c : Rˣ}
    {p q : Polynomial.degreeLT R 2} :
    q ∈ polySecondOrbit c p ↔ (polySecondCategorySetoid R 2 c).r p q :=
  mem_polySecondOrbit_iff_of_isOfFinOrder (isOfFinOrder_of_finite c)

@[simp]
theorem polySecondOrbit_zero {R : Type*} [Semiring R] [Finite R] [DecidableEq R] (c : Rˣ) :
    polySecondOrbit c (0 : Polynomial.degreeLT R 2) = {0} := by
  ext q; rw [mem_polySecondOrbit_iff, polySecondCategorySetoid_rel_iff, map_zero,
    secondCategorySetoid_rel_zero_left, Finset.mem_singleton,
    map_eq_zero_iff _ (degreeLTPolyEquivWord R 2).injective]

private lemma constacyclicShiftEquiv_two_mul_zpow {R : Type*} [CommSemiring R] (c : Rˣ) (q : ℤ)
    (u : Fin 2 → R) :
    (((TauCeti.constacyclicShiftEquiv R 2 c) ^ (2 * q)) u) = ((c ^ q : Rˣ) : R) • u := by
  have hnat : ∀ m : ℕ, ∀ w : Fin 2 → R,
      (((TauCeti.constacyclicShiftEquiv R 2 c) ^ (m * 2)) w) = ((c ^ m : Rˣ) : R) • w :=
    fun m w ↦ funext fun i ↦ by
      rw [TauCeti.constacyclicShiftEquiv_pow_mul, mul_comm, Pi.smul_apply, smul_eq_mul]
  cases q with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, show (2 : ℤ) * (m : ℤ) = ((m * 2 : ℕ) : ℤ) by omega, zpow_natCast,
      zpow_natCast, hnat]
  | negSucc m =>
    have hexp : 2 * Int.negSucc m = -(((m + 1) * 2 : ℕ) : ℤ) := by omega
    apply ((TauCeti.constacyclicShiftEquiv R 2 c) ^ ((m + 1) * 2)).injective
    rw [hexp, ← zpow_natCast (TauCeti.constacyclicShiftEquiv R 2 c) ((m + 1) * 2),
      ← mul_apply_eq_comp, ← zpow_add, add_neg_cancel, zpow_zero, zpow_natCast, hnat,
      ← mul_smul, ← Units.val_mul, ← zpow_natCast c (m + 1)]
    have hc : c ^ ((m + 1 : ℕ) : ℤ) * c ^ Int.negSucc m = 1 := by
      rw [← zpow_add, show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, zpow_zero]
    rw [hc, Units.val_one, one_smul]; rfl

/-- Bounded third-category orbit of `p : Polynomial.degreeLT R 2` for `c : Rˣ`, generated over
`Fin 2 × Rˣ` via `(constacyclicShiftEquiv R 2 c) ^ 2 = c • 1`. -/
@[expose]
noncomputable def polyThirdOrbit {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R] (c : Rˣ)
    (p : Polynomial.degreeLT R 2) : Finset (Polynomial.degreeLT R 2) :=
  (Finset.univ : Finset (Fin 2 × Rˣ)).image fun kt ↦
    (degreeLTPolyEquivWord R 2).symm
      ((kt.2 : R) • (((TauCeti.constacyclicShiftEquiv R 2 c) ^ kt.1.1)
        (degreeLTPolyEquivWord R 2 p)))

theorem polyThirdOrbit_def {R : Type*} [Semiring R] [Fintype Rˣ] [DecidableEq R] (c : Rˣ)
    (p : Polynomial.degreeLT R 2) :
    polyThirdOrbit c p = (Finset.univ : Finset (Fin 2 × Rˣ)).image fun kt ↦
      (degreeLTPolyEquivWord R 2).symm
        ((kt.2 : R) • (((TauCeti.constacyclicShiftEquiv R 2 c) ^ kt.1.1)
          (degreeLTPolyEquivWord R 2 p))) := rfl

/-- Over a commutative semiring `R`, membership in `polyThirdOrbit c p` characterizes
`(polyThirdCategorySetoid R 2 c).r p q`. -/
@[simp, grind =]
theorem mem_polyThirdOrbit_iff {R : Type*} [CommSemiring R] [Fintype Rˣ] [DecidableEq R] {c : Rˣ}
    {p q : Polynomial.degreeLT R 2} :
    q ∈ polyThirdOrbit c p ↔ (polyThirdCategorySetoid R 2 c).r p q := by
  rw [polyThirdOrbit_def, Finset.mem_image, polyThirdCategorySetoid_rel_iff,
    thirdCategorySetoid_rel_iff]
  refine ⟨fun ⟨⟨k, t⟩, _, h⟩ ↦ ⟨(k.1 : ℤ), t, by rw [← h, zpow_natCast,
    LinearEquiv.apply_symm_apply]⟩, ?_⟩
  rintro ⟨k, t, hk⟩
  let r : ℕ := (k % 2).toNat
  have hr_cast : (r : ℤ) = k % 2 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hr_lt : r < 2 := by have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2); omega
  refine ⟨(⟨r, hr_lt⟩, t * c ^ (k / 2)), Finset.mem_univ _, ?_⟩
  apply (degreeLTPolyEquivWord R 2).injective; rw [LinearEquiv.apply_symm_apply]
  have hk_eq : k = (r : ℤ) + 2 * (k / 2) := by have := Int.mul_ediv_add_emod k 2; omega
  rw [hk_eq, zpow_add, mul_apply_eq_comp, constacyclicShiftEquiv_two_mul_zpow, zpow_natCast,
    LinearEquiv.map_smul, ← mul_smul, ← Units.val_mul] at hk
  exact hk

@[simp]
theorem polyThirdOrbit_zero {R : Type*} [CommSemiring R] [Fintype Rˣ] [DecidableEq R] (c : Rˣ) :
    polyThirdOrbit c (0 : Polynomial.degreeLT R 2) = {0} := by
  ext q; rw [mem_polyThirdOrbit_iff, polyThirdCategorySetoid_rel_iff, map_zero,
    thirdCategorySetoid_rel_zero_left, Finset.mem_singleton,
    map_eq_zero_iff _ (degreeLTPolyEquivWord R 2).injective]

/-- Abstract setoid orbit-partition theorem on a finite type `α`: if `orb : α → Finset α` computes
exact `s`-equivalence classes (`∀ x y, y ∈ orb x ↔ s.r x y`), `reps : List α` satisfies
`reps.Pairwise fun x y ↦ x ∉ orb y`, and the orbit cardinalities over `reps` sum to
`Fintype.card α`, then `reps.map orb` consists of pairwise disjoint, duplicate-free classes whose
union `(reps.map orb).toFinset.biUnion id` equals `Finset.univ`, containing `orb x` for every
`x : α`, with `Nat.card (Quotient s) = reps.length`. -/
theorem orbits_partition_of_reps {α : Type*} [Fintype α] [DecidableEq α] (s : Setoid α)
    (orb : α → Finset α) (horb : ∀ x y : α, y ∈ orb x ↔ s.r x y) (reps : List α)
    (hdisj : reps.Pairwise (fun x y ↦ x ∉ orb y))
    (hsum : (reps.map (fun r ↦ (orb r).card)).sum = Fintype.card α) :
    (reps.map orb).Pairwise Disjoint ∧ (reps.map orb).Nodup ∧
      (reps.map orb).toFinset.biUnion id = Finset.univ ∧
      (∀ x : α, orb x ∈ reps.map orb) ∧ Nat.card (Quotient s) = reps.length := by
  have hself : ∀ x : α, x ∈ orb x := fun x ↦ (horb x x).mpr (s.iseqv.refl x)
  have horb_eq : ∀ {x y : α}, s.r x y → orb x = orb y := fun {x y} hxy ↦ by
    ext z; rw [horb, horb]
    exact ⟨fun hxz ↦ s.iseqv.trans (s.iseqv.symm hxy) hxz, fun hyz ↦ s.iseqv.trans hxy hyz⟩
  have hpair_disj : (reps.map orb).Pairwise Disjoint :=
    List.pairwise_map.mpr <| hdisj.imp fun {x y} hxy ↦ Finset.disjoint_left.mpr fun z hzx hzy ↦
      hxy ((horb y x).mpr (s.iseqv.trans ((horb y z).mp hzy) (s.iseqv.symm ((horb x z).mp hzx))))
  have hnodup : (reps.map orb).Nodup :=
    List.Pairwise.imp_of_mem (fun {u v} hu _ hdisj_uv huv ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu
      exact Finset.disjoint_left.mp hdisj_uv (hself r) (huv ▸ hself r)) hpair_disj
  have hset_disj : ((reps.map orb).toFinset : Set (Finset α)).PairwiseDisjoint id := by
    intro u hu v hv huv
    obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨r₂, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
      huv (horb_eq (s.iseqv.trans ((horb r₁ z).mp hz₁) (s.iseqv.symm ((horb r₂ z).mp hz₂))))
  have hunion : (reps.map orb).toFinset.biUnion id = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion hset_disj, List.sum_toFinset _ hnodup, List.map_map]; exact hsum
  have hmem_orb : ∀ x : α, ∃ r ∈ reps, x ∈ orb r := fun x ↦ by
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp (hunion.symm ▸ Finset.mem_univ x)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact ⟨r, hr, hxu⟩
  have hall_orb : ∀ x : α, orb x ∈ reps.map orb := fun x ↦ by
    obtain ⟨r, hr, hxr⟩ := hmem_orb x
    exact horb_eq (s.iseqv.symm ((horb r x).mp hxr)) ▸ List.mem_map_of_mem hr
  have hbij : Function.Bijective (fun i : Fin reps.length ↦ Quotient.mk s reps[i]) := by
    refine ⟨fun i j hij ↦ ?_, Quotient.ind fun x ↦ ?_⟩
    · have hrel : s.r reps[i] reps[j] := Quotient.exact hij
      rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
      · exact absurd ((horb _ _).mpr (s.iseqv.symm hrel))
          (List.pairwise_iff_get.mp hdisj i j hij_lt)
      · rfl
      · exact absurd ((horb _ _).mpr hrel) (List.pairwise_iff_get.mp hdisj j i hji_lt)
    · obtain ⟨r, hr, hxr⟩ := hmem_orb x; obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      exact ⟨i, Quotient.sound ((horb _ _).mp hxr)⟩
  exact ⟨hpair_disj, hnodup, hunion, hall_orb,
    by rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]⟩

end OrbitMachinery

/-! ### 3. Computable word-space reduction helpers for `decide` (`≤ 20` elements) -/

section WordSpaceHelpers

private noncomputable def wordEmb (R : Type*) [Semiring R] :
    Polynomial.degreeLT R 2 ↪ (Fin 2 → R) :=
  (degreeLTPolyEquivWord R 2).toEquiv.toEmbedding

@[simp]
private lemma wordEmb_linPoly {R : Type*} [Semiring R] (a b : R) :
    wordEmb R (linPoly a b) = ![b, a] :=
  degreeLTPolyEquivWord_linPoly a b

private lemma eq_of_wordEmb_map_eq {R : Type*} [Semiring R]
    {s t : Finset (Polynomial.degreeLT R 2)} (h : s.map (wordEmb R) = t.map (wordEmb R)) : s = t :=
  Finset.map_inj.mp h

private def wordFirstOrb {F : Type*} [Field F] [Fintype F] [DecidableEq F] (ab : F × F) :
    Finset (Fin 2 → F) :=
  (Finset.univ.erase (0 : F)).biUnion fun t ↦ {t • ![ab.2, ab.1], t • ![ab.1, ab.2]}

private def wordSecondOrb {R : Type*} [Semiring R] [DecidableEq R] (c : Rˣ) (m : ℕ)
    (ab : R × R) : Finset (Fin 2 → R) :=
  (Finset.range (m * 2)).image fun k ↦ ((TauCeti.constacyclicShiftEquiv R 2 c) ^ k) ![ab.2, ab.1]

private def wordThirdOrb {F : Type*} [Field F] [Fintype F] [DecidableEq F] (c : Fˣ) (ab : F × F) :
    Finset (Fin 2 → F) :=
  (Finset.univ.erase (0 : F)).biUnion fun t ↦ {t • ![ab.2, ab.1], t • ![ab.1 * (c : F), ab.2]}

private lemma map_wordEmb_fin_two_units_orbit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (e : (Fin 2 → F) ≃ₗ[F] (Fin 2 → F)) (a b : F) :
    (((Finset.univ : Finset (Fin 2 × Fˣ)).image fun kt ↦
      (degreeLTPolyEquivWord F 2).symm
        ((kt.2 : F) • ((e ^ kt.1.1) (degreeLTPolyEquivWord F 2 (linPoly a b))))).map
          (wordEmb F)) =
      (Finset.univ.erase (0 : F)).biUnion fun t ↦ {t • ![b, a], t • e ![b, a]} := by
  ext w
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion,
    Finset.mem_erase, ne_eq, and_true, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨⟨⟨_ | _ | k, hk⟩, t⟩, rfl⟩, rfl⟩
    · refine ⟨(t : F), t.ne_zero, Or.inl ?_⟩
      change degreeLTPolyEquivWord F 2 ((degreeLTPolyEquivWord F 2).symm _) = _
      rw [LinearEquiv.apply_symm_apply, pow_zero, degreeLTPolyEquivWord_linPoly]; rfl
    · refine ⟨(t : F), t.ne_zero, Or.inr ?_⟩
      change degreeLTPolyEquivWord F 2 ((degreeLTPolyEquivWord F 2).symm _) = _
      rw [LinearEquiv.apply_symm_apply, pow_one, degreeLTPolyEquivWord_linPoly]
    · omega
  · rintro ⟨x, hx, rfl | rfl⟩
    · refine ⟨_, ⟨(0, Units.mk0 x hx), rfl⟩, ?_⟩
      change degreeLTPolyEquivWord F 2 ((degreeLTPolyEquivWord F 2).symm _) = _
      rw [LinearEquiv.apply_symm_apply, Fin.val_zero, pow_zero, Units.val_mk0,
        degreeLTPolyEquivWord_linPoly]; rfl
    · refine ⟨_, ⟨(1, Units.mk0 x hx), rfl⟩, ?_⟩
      change degreeLTPolyEquivWord F 2 ((degreeLTPolyEquivWord F 2).symm _) = _
      rw [LinearEquiv.apply_symm_apply, Fin.val_one, pow_one, Units.val_mk0,
        degreeLTPolyEquivWord_linPoly]

private lemma map_wordEmb_polyFirstOrbit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b : F) : (polyFirstOrbit (linPoly a b)).map (wordEmb F) = wordFirstOrb (a, b) := by
  rw [polyFirstOrbit_def, map_wordEmb_fin_two_units_orbit, cyclicShiftEquiv_cons]; rfl

private lemma polyFirstOrbit_eq_of_map {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s : Finset (Polynomial.degreeLT F 2)) (a b : F)
    (h : s.map (wordEmb F) = wordFirstOrb (a, b)) : s = polyFirstOrbit (linPoly a b) :=
  eq_of_wordEmb_map_eq (h.trans (map_wordEmb_polyFirstOrbit a b).symm)

private lemma map_wordEmb_polySecondOrbit {R : Type*} [Semiring R] [DecidableEq R] {c : Rˣ}
    {m : ℕ} (hm : orderOf c = m) (a b : R) :
    (polySecondOrbit c (linPoly a b)).map (wordEmb R) = wordSecondOrb c m (a, b) := by
  ext w; rw [Finset.mem_map, wordSecondOrb, Finset.mem_image]
  constructor
  · rintro ⟨_, hq, rfl⟩
    rw [polySecondOrbit_def, Finset.mem_image] at hq; obtain ⟨k, _, rfl⟩ := hq
    refine ⟨k.1, Finset.mem_range.mpr (hm ▸ k.2), ?_⟩
    change _ = degreeLTPolyEquivWord R 2 ((degreeLTPolyEquivWord R 2).symm _)
    rw [LinearEquiv.apply_symm_apply, degreeLTPolyEquivWord_linPoly]
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(degreeLTPolyEquivWord R 2).symm
      (((TauCeti.constacyclicShiftEquiv R 2 c) ^ k) ![b, a]), ?_,
      (degreeLTPolyEquivWord R 2).apply_symm_apply _⟩
    rw [polySecondOrbit_def, Finset.mem_image]
    exact ⟨⟨k, hm.symm ▸ Finset.mem_range.mp hk⟩, Finset.mem_univ _,
      by rw [degreeLTPolyEquivWord_linPoly]⟩

private lemma polySecondOrbit_eq_of_map {R : Type*} [Semiring R] [DecidableEq R] {c : Rˣ} {m : ℕ}
    (hm : orderOf c = m) (s : Finset (Polynomial.degreeLT R 2)) (a b : R)
    (h : s.map (wordEmb R) = wordSecondOrb c m (a, b)) : s = polySecondOrbit c (linPoly a b) :=
  eq_of_wordEmb_map_eq (h.trans (map_wordEmb_polySecondOrbit hm a b).symm)

private lemma map_wordEmb_polyThirdOrbit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : Fˣ) (a b : F) :
    (polyThirdOrbit c (linPoly a b)).map (wordEmb F) = wordThirdOrb c (a, b) := by
  rw [polyThirdOrbit_def, map_wordEmb_fin_two_units_orbit, constacyclicShiftEquiv_cons]; rfl

private lemma polyThirdOrbit_eq_of_map {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (c : Fˣ) (s : Finset (Polynomial.degreeLT F 2)) (a b : F)
    (h : s.map (wordEmb F) = wordThirdOrb c (a, b)) : s = polyThirdOrbit c (linPoly a b) :=
  eq_of_wordEmb_map_eq (h.trans (map_wordEmb_polyThirdOrbit c a b).symm)

private lemma poly_partition_of_word_reps {R Q : Type*} [Semiring R] [Fintype R] [DecidableEq R]
    [Fintype Q] (s : Setoid (Polynomial.degreeLT R 2)) (eQ : Quotient s ≃ Q)
    (orb : Polynomial.degreeLT R 2 → Finset (Polynomial.degreeLT R 2))
    (horb : ∀ p q, q ∈ orb p ↔ s.r p q) (wordOrb : R × R → Finset (Fin 2 → R))
    (hword : ∀ ab : R × R, (orb (linPoly ab.1 ab.2)).map (wordEmb R) = wordOrb ab)
    (pairReps : List (R × R)) (classes : List (Finset (Polynomial.degreeLT R 2))) (cards : List ℕ)
    (hclasses : classes = (pairReps.map fun ab ↦ linPoly ab.1 ab.2).map orb)
    (hdisj : pairReps.Pairwise fun ab₁ ab₂ ↦ ![ab₁.2, ab₁.1] ∉ wordOrb ab₂)
    (hcards : pairReps.map (fun ab ↦ (wordOrb ab).card) = cards)
    (hsum : cards.sum = Fintype.card R ^ 2) :
    classes.Pairwise Disjoint ∧ classes.Nodup ∧ classes.toFinset.biUnion id = Finset.univ ∧
      classes.map Finset.card = cards ∧ (∀ p : Polynomial.degreeLT R 2, orb p ∈ classes) ∧
      Fintype.card Q = classes.length := by
  subst hclasses
  let reps := pairReps.map fun ab ↦ linPoly ab.1 ab.2
  have hdisj' : reps.Pairwise (fun x y ↦ x ∉ orb y) :=
    List.pairwise_map.mpr <| hdisj.imp fun {ab₁ ab₂} hnot hmem ↦
      hnot (hword ab₂ ▸ wordEmb_linPoly ab₁.1 ab₁.2 ▸ Finset.mem_map_of_mem (wordEmb R) hmem)
  have hcards' : (reps.map orb).map Finset.card = cards := by
    rw [List.map_map, List.map_map, ← hcards]
    refine List.map_congr_left fun ab _ ↦ ?_
    dsimp only [Function.comp_apply]; rw [← hword ab, Finset.card_map]
  have hsum' : (reps.map (fun r ↦ (orb r).card)).sum = Fintype.card (Polynomial.degreeLT R 2) := by
    have hmap : (reps.map orb).map Finset.card = reps.map (fun r ↦ (orb r).card) := List.map_map
    rw [← hmap, hcards', card_degreeLT, hsum]
  obtain ⟨hp, hn, hu, ha, hc⟩ := orbits_partition_of_reps s orb horb reps hdisj' hsum'
  exact ⟨hp, hn, hu, hcards', ha, by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr eQ, hc]; exact (List.length_map orb).symm⟩

end WordSpaceHelpers

/-! ### 4. Explicit orbit decompositions of Examples 1–5 and Example 6 unit equations -/

section ConcreteExamples

local instance instFactPrimeFiveEx : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeElevenEx : Fact (Nat.Prime 11) := ⟨by decide⟩

local macro "prove_poly_map " c:ident : tactic =>
  `(tactic| (rw [$c:ident]; simp only [map_insert, map_singleton, wordEmb_linPoly]; decide))

local macro "prove_poly_union " c:ident a:ident b:ident : tactic =>
  `(tactic| (rw [$c:ident, $a:ident, $b:ident]
             simp only [Finset.map_union, map_insert, map_singleton, wordEmb_linPoly]; decide))

/-! #### 4.1 Example 1 (`q = 5, n = 2`, first category) -/

/-- Equivalence class `E₁ = {1, x, 2, 2x, 4, 4x, 3, 3x}` over `ZMod 5` (Example 1). -/
@[expose] noncomputable def ex1Class1 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 0 1, linPoly 1 0, linPoly 0 2, linPoly 2 0, linPoly 0 4, linPoly 4 0,
   linPoly 0 3, linPoly 3 0}

/-- Equivalence class `E₂ = {x+1, 2x+2, 3x+3, 4x+4}` over `ZMod 5` (Example 1). -/
@[expose] noncomputable def ex1Class2 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 1 1, linPoly 2 2, linPoly 3 3, linPoly 4 4}

/-- Equivalence class `E₃` (orbit of `x + 2`) over `ZMod 5` (Example 1). -/
@[expose] noncomputable def ex1Class3 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 1 2, linPoly 2 1, linPoly 2 4, linPoly 3 1, linPoly 4 3, linPoly 4 2,
   linPoly 1 3, linPoly 3 4}

/-- Equivalence class `E₄ = {x+4, 4x+1, 2x+3, 3x+2}` over `ZMod 5` (Example 1). -/
@[expose] noncomputable def ex1Class4 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 1 4, linPoly 4 1, linPoly 2 3, linPoly 3 2}

/-- Singleton zero equivalence class `E₅ = {0}` over `ZMod 5` (Example 1). -/
@[expose] noncomputable def ex1Class5 : Finset (Polynomial.degreeLT (ZMod 5) 2) := {0}

/-- Ordered list `[E₁, E₂, E₃, E₄, E₅]` of the five first-category classes in Example 1. -/
@[expose] noncomputable def ex1Classes : List (Finset (Polynomial.degreeLT (ZMod 5) 2)) :=
  [ex1Class1, ex1Class2, ex1Class3, ex1Class4, ex1Class5]

theorem ex1Classes_def : ex1Classes = [ex1Class1, ex1Class2, ex1Class3, ex1Class4, ex1Class5] := rfl

/-- Exact orbit identification for each class `E₁, …, E₅` in Example 1 (`q = 5, n = 2`). -/
theorem ex1_orbits :
    ex1Class1 = polyFirstOrbit (linPoly (0 : ZMod 5) 1) ∧
      ex1Class2 = polyFirstOrbit (linPoly (1 : ZMod 5) 1) ∧
      ex1Class3 = polyFirstOrbit (linPoly (1 : ZMod 5) 2) ∧
      ex1Class4 = polyFirstOrbit (linPoly (1 : ZMod 5) 4) ∧
      ex1Class5 = polyFirstOrbit (linPoly (0 : ZMod 5) 0) :=
  ⟨polyFirstOrbit_eq_of_map ex1Class1 0 1 (by prove_poly_map ex1Class1),
    polyFirstOrbit_eq_of_map ex1Class2 1 1 (by prove_poly_map ex1Class2),
    polyFirstOrbit_eq_of_map ex1Class3 1 2 (by prove_poly_map ex1Class3),
    polyFirstOrbit_eq_of_map ex1Class4 1 4 (by prove_poly_map ex1Class4),
    by rw [ex1Class5, linPoly_zero_zero, polyFirstOrbit_zero]⟩

/-- Complete orbit-partition verification for Example 1 (`q = 5, n = 2`, first category). -/
theorem ex1_partition :
    ex1Classes.Pairwise Disjoint ∧ ex1Classes.Nodup ∧ ex1Classes.toFinset.biUnion id = Finset.univ ∧
      ex1Classes.map Finset.card = [8, 4, 8, 4, 1] ∧
      (∀ p : Polynomial.degreeLT (ZMod 5) 2, polyFirstOrbit p ∈ ex1Classes) ∧
      Fintype.card (FirstCategoryNecklace (ZMod 5) 2) = 5 :=
  poly_partition_of_word_reps (polyFirstCategorySetoid (ZMod 5) 2)
    (polyFirstCategoryQuotientEquiv (ZMod 5) 2) polyFirstOrbit (fun _ _ ↦ mem_polyFirstOrbit_iff)
    wordFirstOrb (fun ab ↦ map_wordEmb_polyFirstOrbit ab.1 ab.2)
    [(0, 1), (1, 1), (1, 2), (1, 4), (0, 0)] ex1Classes [8, 4, 8, 4, 1]
    (by rcases ex1_orbits with ⟨h1, h2, h3, h4, h5⟩; rw [ex1Classes_def, h1, h2, h3, h4, h5]; rfl)
    (by decide) (by decide) (by rw [ZMod.card]; decide)

/-! #### 4.2 Example 2 (`q = 11, n = 2`, first category) -/

/-- Equivalence class `E₁` (`20` nonzero monomials) over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class1 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 0 1, linPoly 1 0, linPoly 0 2, linPoly 2 0, linPoly 0 3, linPoly 3 0, linPoly 0 4,
   linPoly 4 0, linPoly 0 5, linPoly 5 0, linPoly 0 6, linPoly 6 0, linPoly 0 7, linPoly 7 0,
   linPoly 0 8, linPoly 8 0, linPoly 0 9, linPoly 9 0, linPoly 0 10, linPoly 10 0}

/-- Equivalence class `E₂ = {x+1, 2x+2, …, 10x+10}` over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class2 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 1, linPoly 2 2, linPoly 3 3, linPoly 4 4, linPoly 5 5, linPoly 6 6, linPoly 7 7,
   linPoly 8 8, linPoly 9 9, linPoly 10 10}

/-- Equivalence class `E₃` (orbit of `x + 2`) over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class3 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 2, linPoly 2 1, linPoly 2 4, linPoly 3 6, linPoly 4 8, linPoly 5 10, linPoly 6 1,
   linPoly 7 3, linPoly 8 5, linPoly 9 7, linPoly 10 9, linPoly 4 2, linPoly 6 3, linPoly 8 4,
   linPoly 10 5, linPoly 1 6, linPoly 3 7, linPoly 5 8, linPoly 7 9, linPoly 9 10}

/-- Equivalence class `E₄` (orbit of `x + 3`) over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class4 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 3, linPoly 3 1, linPoly 2 6, linPoly 3 9, linPoly 4 1, linPoly 5 4, linPoly 6 7,
   linPoly 7 10, linPoly 8 2, linPoly 9 5, linPoly 10 8, linPoly 6 2, linPoly 9 3, linPoly 1 4,
   linPoly 4 5, linPoly 7 6, linPoly 10 7, linPoly 2 8, linPoly 5 9, linPoly 8 10}

/-- Equivalence class `E₅` (orbit of `x + 5`) over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class5 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 5, linPoly 5 1, linPoly 2 10, linPoly 3 4, linPoly 4 9, linPoly 5 3, linPoly 6 8,
   linPoly 7 2, linPoly 8 7, linPoly 9 1, linPoly 10 6, linPoly 10 2, linPoly 4 3, linPoly 9 4,
   linPoly 3 5, linPoly 8 6, linPoly 2 7, linPoly 7 8, linPoly 1 9, linPoly 6 10}

/-- Equivalence class `E₆` (orbit of `x + 7`) over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class6 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 7, linPoly 7 1, linPoly 2 3, linPoly 3 10, linPoly 4 6, linPoly 5 2, linPoly 6 9,
   linPoly 7 5, linPoly 8 1, linPoly 9 8, linPoly 10 4, linPoly 3 2, linPoly 10 3, linPoly 6 4,
   linPoly 2 5, linPoly 9 6, linPoly 5 7, linPoly 1 8, linPoly 8 9, linPoly 4 10}

/-- Equivalence class `E₇` (orbit of `x + 10`) over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class7 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 10, linPoly 10 1, linPoly 2 9, linPoly 3 8, linPoly 4 7, linPoly 5 6, linPoly 6 5,
   linPoly 7 4, linPoly 8 3, linPoly 9 2}

/-- Singleton zero equivalence class `E₈ = {0}` over `ZMod 11` (Example 2). -/
@[expose] noncomputable def ex2Class8 : Finset (Polynomial.degreeLT (ZMod 11) 2) := {0}

/-- Ordered list `[E₁, …, E₈]` of the eight first-category classes in Example 2. -/
@[expose] noncomputable def ex2Classes : List (Finset (Polynomial.degreeLT (ZMod 11) 2)) :=
  [ex2Class1, ex2Class2, ex2Class3, ex2Class4, ex2Class5, ex2Class6, ex2Class7, ex2Class8]

theorem ex2Classes_def :
    ex2Classes =
      [ex2Class1, ex2Class2, ex2Class3, ex2Class4, ex2Class5, ex2Class6, ex2Class7, ex2Class8] :=
  rfl

/-- Exact orbit identification for each class `E₁, …, E₈` in Example 2 (`q = 11, n = 2`). -/
theorem ex2_orbits :
    ex2Class1 = polyFirstOrbit (linPoly (0 : ZMod 11) 1) ∧
      ex2Class2 = polyFirstOrbit (linPoly (1 : ZMod 11) 1) ∧
      ex2Class3 = polyFirstOrbit (linPoly (1 : ZMod 11) 2) ∧
      ex2Class4 = polyFirstOrbit (linPoly (1 : ZMod 11) 3) ∧
      ex2Class5 = polyFirstOrbit (linPoly (1 : ZMod 11) 5) ∧
      ex2Class6 = polyFirstOrbit (linPoly (1 : ZMod 11) 7) ∧
      ex2Class7 = polyFirstOrbit (linPoly (1 : ZMod 11) 10) ∧
      ex2Class8 = polyFirstOrbit (linPoly (0 : ZMod 11) 0) :=
  ⟨polyFirstOrbit_eq_of_map ex2Class1 0 1 (by prove_poly_map ex2Class1),
    polyFirstOrbit_eq_of_map ex2Class2 1 1 (by prove_poly_map ex2Class2),
    polyFirstOrbit_eq_of_map ex2Class3 1 2 (by prove_poly_map ex2Class3),
    polyFirstOrbit_eq_of_map ex2Class4 1 3 (by prove_poly_map ex2Class4),
    polyFirstOrbit_eq_of_map ex2Class5 1 5 (by prove_poly_map ex2Class5),
    polyFirstOrbit_eq_of_map ex2Class6 1 7 (by prove_poly_map ex2Class6),
    polyFirstOrbit_eq_of_map ex2Class7 1 10 (by prove_poly_map ex2Class7),
    by rw [ex2Class8, linPoly_zero_zero, polyFirstOrbit_zero]⟩

/-- Complete orbit-partition verification for Example 2 (`q = 11, n = 2`, first category). -/
theorem ex2_partition :
    ex2Classes.Pairwise Disjoint ∧ ex2Classes.Nodup ∧ ex2Classes.toFinset.biUnion id = Finset.univ ∧
      ex2Classes.map Finset.card = [20, 10, 20, 20, 20, 20, 10, 1] ∧
      (∀ p : Polynomial.degreeLT (ZMod 11) 2, polyFirstOrbit p ∈ ex2Classes) ∧
      Fintype.card (FirstCategoryNecklace (ZMod 11) 2) = 8 :=
  poly_partition_of_word_reps (polyFirstCategorySetoid (ZMod 11) 2)
    (polyFirstCategoryQuotientEquiv (ZMod 11) 2) polyFirstOrbit (fun _ _ ↦ mem_polyFirstOrbit_iff)
    wordFirstOrb (fun ab ↦ map_wordEmb_polyFirstOrbit ab.1 ab.2)
    [(0, 1), (1, 1), (1, 2), (1, 3), (1, 5), (1, 7), (1, 10), (0, 0)]
    ex2Classes [20, 10, 20, 20, 20, 20, 10, 1]
    (by rcases ex2_orbits with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        rw [ex2Classes_def, h1, h2, h3, h4, h5, h6, h7, h8]; rfl)
    (by decide) (by decide) (by rw [ZMod.card]; decide)

/-! #### 4.3 Example 3 (`q = 5, n = 2, λ = 2`, second category) -/

/-- Equivalence class `E₁ = {1, x, 2, 2x, 4, 4x, 3, 3x}` over `ZMod 5` (`λ = 2`, Example 3). -/
@[expose] noncomputable def ex3Class1 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 0 1, linPoly 1 0, linPoly 0 2, linPoly 2 0, linPoly 0 4, linPoly 4 0,
   linPoly 0 3, linPoly 3 0}

/-- Equivalence class `E₂` (orbit of `x + 1`) over `ZMod 5` (`λ = 2`, Example 3). -/
@[expose] noncomputable def ex3Class2 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 1 1, linPoly 1 2, linPoly 2 2, linPoly 2 4, linPoly 4 4, linPoly 4 3,
   linPoly 3 3, linPoly 3 1}

/-- Equivalence class `E₃` (orbit of `x + 3`) over `ZMod 5` (`λ = 2`, Example 3). -/
@[expose] noncomputable def ex3Class3 : Finset (Polynomial.degreeLT (ZMod 5) 2) :=
  {linPoly 1 3, linPoly 3 2, linPoly 2 1, linPoly 1 4, linPoly 4 2, linPoly 2 3,
   linPoly 3 4, linPoly 4 1}

/-- Singleton zero equivalence class `E₄ = {0}` over `ZMod 5` (`λ = 2`, Example 3). -/
@[expose] noncomputable def ex3Class4 : Finset (Polynomial.degreeLT (ZMod 5) 2) := {0}

/-- Ordered list `[E₁, E₂, E₃, E₄]` of the four second-category classes in Example 3. -/
@[expose] noncomputable def ex3Classes : List (Finset (Polynomial.degreeLT (ZMod 5) 2)) :=
  [ex3Class1, ex3Class2, ex3Class3, ex3Class4]

theorem ex3Classes_def : ex3Classes = [ex3Class1, ex3Class2, ex3Class3, ex3Class4] := rfl

/-- Exact orbit identification for each class `E₁, …, E₄` in Example 3 (`q = 5, n = 2, λ = 2`). -/
theorem ex3_orbits :
    ex3Class1 = polySecondOrbit TauCeti.twoUnitZModFive (linPoly (0 : ZMod 5) 1) ∧
      ex3Class2 = polySecondOrbit TauCeti.twoUnitZModFive (linPoly (1 : ZMod 5) 1) ∧
      ex3Class3 = polySecondOrbit TauCeti.twoUnitZModFive (linPoly (1 : ZMod 5) 3) ∧
      ex3Class4 = polySecondOrbit TauCeti.twoUnitZModFive (linPoly (0 : ZMod 5) 0) :=
  ⟨polySecondOrbit_eq_of_map orderOf_twoUnitZModFive ex3Class1 0 1 (by prove_poly_map ex3Class1),
    polySecondOrbit_eq_of_map orderOf_twoUnitZModFive ex3Class2 1 1 (by prove_poly_map ex3Class2),
    polySecondOrbit_eq_of_map orderOf_twoUnitZModFive ex3Class3 1 3 (by prove_poly_map ex3Class3),
    by rw [ex3Class4, linPoly_zero_zero, polySecondOrbit_zero]⟩

/-- Complete orbit-partition verification for Example 3 (`q = 5, n = 2, λ = 2`, second category). -/
theorem ex3_partition :
    ex3Classes.Pairwise Disjoint ∧ ex3Classes.Nodup ∧ ex3Classes.toFinset.biUnion id = Finset.univ ∧
      ex3Classes.map Finset.card = [8, 8, 8, 1] ∧
      (∀ p : Polynomial.degreeLT (ZMod 5) 2,
        polySecondOrbit TauCeti.twoUnitZModFive p ∈ ex3Classes) ∧
      Fintype.card (SecondCategoryNecklace (ZMod 5) 2 TauCeti.twoUnitZModFive) = 4 :=
  poly_partition_of_word_reps (polySecondCategorySetoid (ZMod 5) 2 TauCeti.twoUnitZModFive)
    (polySecondCategoryQuotientEquiv (ZMod 5) 2 TauCeti.twoUnitZModFive)
    (polySecondOrbit TauCeti.twoUnitZModFive) (fun _ _ ↦ mem_polySecondOrbit_iff)
    (wordSecondOrb TauCeti.twoUnitZModFive 4)
    (fun ab ↦ map_wordEmb_polySecondOrbit orderOf_twoUnitZModFive ab.1 ab.2)
    [(0, 1), (1, 1), (1, 3), (0, 0)] ex3Classes [8, 8, 8, 1]
    (by rcases ex3_orbits with ⟨h1, h2, h3, h4⟩; rw [ex3Classes_def, h1, h2, h3, h4]; rfl)
    (by decide) (by decide) (by rw [ZMod.card]; decide)

/-! #### 4.4 Example 4 (`q = 11, n = 2, λ = 3`, second category) -/

/-- Equivalence class `E₁` (orbit of `1`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class1 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 0 1, linPoly 1 0, linPoly 0 3, linPoly 3 0, linPoly 0 9, linPoly 9 0, linPoly 0 5,
   linPoly 5 0, linPoly 0 4, linPoly 4 0}

/-- Equivalence class `E₂` (orbit of `2`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class2 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 0 2, linPoly 2 0, linPoly 0 6, linPoly 6 0, linPoly 0 7, linPoly 7 0, linPoly 0 10,
   linPoly 10 0, linPoly 0 8, linPoly 8 0}

/-- Equivalence class `E₃` (orbit of `x + 1`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class3 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 1, linPoly 1 3, linPoly 3 3, linPoly 3 9, linPoly 9 9, linPoly 9 5, linPoly 5 5,
   linPoly 5 4, linPoly 4 4, linPoly 4 1}

/-- Equivalence class `E₄` (orbit of `x + 2`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class4 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 2, linPoly 2 3, linPoly 3 6, linPoly 6 9, linPoly 9 7, linPoly 7 5, linPoly 5 10,
   linPoly 10 4, linPoly 4 8, linPoly 8 1}

/-- Equivalence class `E₅` (orbit of `x + 4`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class5 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 4, linPoly 4 3, linPoly 3 1, linPoly 1 9, linPoly 9 3, linPoly 3 5, linPoly 5 9,
   linPoly 9 4, linPoly 4 5, linPoly 5 1}

/-- Equivalence class `E₆` (orbit of `x + 5`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class6 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 5, linPoly 5 3, linPoly 3 4, linPoly 4 9, linPoly 9 1}

/-- Equivalence class `E₇` (orbit of `x + 6`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class7 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 6, linPoly 6 3, linPoly 3 7, linPoly 7 9, linPoly 9 10, linPoly 10 5, linPoly 5 8,
   linPoly 8 4, linPoly 4 2, linPoly 2 1}

/-- Equivalence class `E₈` (orbit of `x + 7`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class8 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 7, linPoly 7 3, linPoly 3 10, linPoly 10 9, linPoly 9 8, linPoly 8 5, linPoly 5 2,
   linPoly 2 4, linPoly 4 6, linPoly 6 1}

/-- Equivalence class `E₉` (orbit of `x + 8`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class9 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 8, linPoly 8 3, linPoly 3 2, linPoly 2 9, linPoly 9 6, linPoly 6 5, linPoly 5 7,
   linPoly 7 4, linPoly 4 10, linPoly 10 1}

/-- Equivalence class `E₁₀` (orbit of `x + 10`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class10 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 10, linPoly 10 3, linPoly 3 8, linPoly 8 9, linPoly 9 2, linPoly 2 5, linPoly 5 6,
   linPoly 6 4, linPoly 4 7, linPoly 7 1}

/-- Equivalence class `E₁₁` (orbit of `2x + 2`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class11 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 2 2, linPoly 2 6, linPoly 6 6, linPoly 6 7, linPoly 7 7, linPoly 7 10, linPoly 10 10,
   linPoly 10 8, linPoly 8 8, linPoly 8 2}

/-- Equivalence class `E₁₂` (orbit of `2x + 7`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class12 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 2 7, linPoly 7 6, linPoly 6 10, linPoly 10 7, linPoly 7 8, linPoly 8 10, linPoly 10 2,
   linPoly 2 8, linPoly 8 6, linPoly 6 2}

/-- Equivalence class `E₁₃` (orbit of `2x + 10`) over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class13 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 2 10, linPoly 10 6, linPoly 6 8, linPoly 8 7, linPoly 7 2}

/-- Singleton zero equivalence class `E₁₄ = {0}` over `ZMod 11` (`λ = 3`, Example 4). -/
@[expose] noncomputable def ex4Class14 : Finset (Polynomial.degreeLT (ZMod 11) 2) := {0}

/-- Ordered list `[E₁, …, E₁₄]` of the fourteen second-category classes in Example 4. -/
@[expose] noncomputable def ex4Classes : List (Finset (Polynomial.degreeLT (ZMod 11) 2)) :=
  [ex4Class1, ex4Class2, ex4Class3, ex4Class4, ex4Class5, ex4Class6, ex4Class7,
   ex4Class8, ex4Class9, ex4Class10, ex4Class11, ex4Class12, ex4Class13, ex4Class14]

theorem ex4Classes_def :
    ex4Classes =
      [ex4Class1, ex4Class2, ex4Class3, ex4Class4, ex4Class5, ex4Class6, ex4Class7,
       ex4Class8, ex4Class9, ex4Class10, ex4Class11, ex4Class12, ex4Class13, ex4Class14] := rfl

/-- Exact orbit identification for each class `E₁, …, E₁₄` in Example 4 (`q = 11, n = 2, λ = 3`). -/
theorem ex4_orbits :
    ex4Class1 = polySecondOrbit threeUnitZModEleven (linPoly (0 : ZMod 11) 1) ∧
      ex4Class2 = polySecondOrbit threeUnitZModEleven (linPoly (0 : ZMod 11) 2) ∧
      ex4Class3 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 1) ∧
      ex4Class4 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 2) ∧
      ex4Class5 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 4) ∧
      ex4Class6 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 5) ∧
      ex4Class7 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 6) ∧
      ex4Class8 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 7) ∧
      ex4Class9 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 8) ∧
      ex4Class10 = polySecondOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 10) ∧
      ex4Class11 = polySecondOrbit threeUnitZModEleven (linPoly (2 : ZMod 11) 2) ∧
      ex4Class12 = polySecondOrbit threeUnitZModEleven (linPoly (2 : ZMod 11) 7) ∧
      ex4Class13 = polySecondOrbit threeUnitZModEleven (linPoly (2 : ZMod 11) 10) ∧
      ex4Class14 = polySecondOrbit threeUnitZModEleven (linPoly (0 : ZMod 11) 0) := by
  let o3 := orderOf_threeUnitZModEleven
  exact ⟨polySecondOrbit_eq_of_map o3 ex4Class1 0 1 (by prove_poly_map ex4Class1),
    polySecondOrbit_eq_of_map o3 ex4Class2 0 2 (by prove_poly_map ex4Class2),
    polySecondOrbit_eq_of_map o3 ex4Class3 1 1 (by prove_poly_map ex4Class3),
    polySecondOrbit_eq_of_map o3 ex4Class4 1 2 (by prove_poly_map ex4Class4),
    polySecondOrbit_eq_of_map o3 ex4Class5 1 4 (by prove_poly_map ex4Class5),
    polySecondOrbit_eq_of_map o3 ex4Class6 1 5 (by prove_poly_map ex4Class6),
    polySecondOrbit_eq_of_map o3 ex4Class7 1 6 (by prove_poly_map ex4Class7),
    polySecondOrbit_eq_of_map o3 ex4Class8 1 7 (by prove_poly_map ex4Class8),
    polySecondOrbit_eq_of_map o3 ex4Class9 1 8 (by prove_poly_map ex4Class9),
    polySecondOrbit_eq_of_map o3 ex4Class10 1 10 (by prove_poly_map ex4Class10),
    polySecondOrbit_eq_of_map o3 ex4Class11 2 2 (by prove_poly_map ex4Class11),
    polySecondOrbit_eq_of_map o3 ex4Class12 2 7 (by prove_poly_map ex4Class12),
    polySecondOrbit_eq_of_map o3 ex4Class13 2 10 (by prove_poly_map ex4Class13),
    by rw [ex4Class14, linPoly_zero_zero, polySecondOrbit_zero]⟩

/-- Complete orbit-partition verification for Example 4 (`q = 11, n = 2, λ = 3`). -/
theorem ex4_partition :
    ex4Classes.Pairwise Disjoint ∧ ex4Classes.Nodup ∧ ex4Classes.toFinset.biUnion id = Finset.univ ∧
      ex4Classes.map Finset.card = [10, 10, 10, 10, 10, 5, 10, 10, 10, 10, 10, 10, 5, 1] ∧
      (∀ p : Polynomial.degreeLT (ZMod 11) 2,
        polySecondOrbit threeUnitZModEleven p ∈ ex4Classes) ∧
      Fintype.card (SecondCategoryNecklace (ZMod 11) 2 threeUnitZModEleven) = 14 :=
  poly_partition_of_word_reps (polySecondCategorySetoid (ZMod 11) 2 threeUnitZModEleven)
    (polySecondCategoryQuotientEquiv (ZMod 11) 2 threeUnitZModEleven)
    (polySecondOrbit threeUnitZModEleven) (fun _ _ ↦ mem_polySecondOrbit_iff)
    (wordSecondOrb threeUnitZModEleven 5)
    (fun ab ↦ map_wordEmb_polySecondOrbit orderOf_threeUnitZModEleven ab.1 ab.2)
    [(0, 1), (0, 2), (1, 1), (1, 2), (1, 4), (1, 5), (1, 6),
     (1, 7), (1, 8), (1, 10), (2, 2), (2, 7), (2, 10), (0, 0)]
    ex4Classes [10, 10, 10, 10, 10, 5, 10, 10, 10, 10, 10, 10, 5, 1]
    (by rcases ex4_orbits with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
        rw [ex4Classes_def, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]; rfl)
    (by decide) (by decide) (by rw [ZMod.card]; decide)

/-! #### 4.5 Example 5 (`q = 11, n = 2, λ = 3`, third category) -/

/-- Equivalence class `E₁` (`20` nonzero monomials) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class1 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 0 1, linPoly 1 0, linPoly 0 3, linPoly 3 0, linPoly 0 9, linPoly 9 0, linPoly 0 5,
   linPoly 5 0, linPoly 0 4, linPoly 4 0, linPoly 0 2, linPoly 2 0, linPoly 0 6, linPoly 6 0,
   linPoly 0 7, linPoly 7 0, linPoly 0 10, linPoly 10 0, linPoly 0 8, linPoly 8 0}

/-- Equivalence class `E₂` (third-category orbit of `x + 1`) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class2 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 1, linPoly 1 3, linPoly 3 3, linPoly 3 9, linPoly 9 9, linPoly 9 5, linPoly 5 5,
   linPoly 5 4, linPoly 4 4, linPoly 4 1, linPoly 2 2, linPoly 2 6, linPoly 6 6, linPoly 6 7,
   linPoly 7 7, linPoly 7 10, linPoly 10 10, linPoly 10 8, linPoly 8 8, linPoly 8 2}

/-- Equivalence class `E₃` (third-category orbit of `x + 2`) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class3 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 2, linPoly 2 3, linPoly 3 6, linPoly 6 9, linPoly 9 7, linPoly 7 5, linPoly 5 10,
   linPoly 10 4, linPoly 4 8, linPoly 8 1, linPoly 1 7, linPoly 7 3, linPoly 3 10, linPoly 10 9,
   linPoly 9 8, linPoly 8 5, linPoly 5 2, linPoly 2 4, linPoly 4 6, linPoly 6 1}

/-- Equivalence class `E₄` (third-category orbit of `x + 4`) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class4 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 4, linPoly 4 3, linPoly 3 1, linPoly 1 9, linPoly 9 3, linPoly 3 5, linPoly 5 9,
   linPoly 9 4, linPoly 4 5, linPoly 5 1, linPoly 2 7, linPoly 7 6, linPoly 6 10, linPoly 10 7,
   linPoly 7 8, linPoly 8 10, linPoly 10 2, linPoly 2 8, linPoly 8 6, linPoly 6 2}

/-- Equivalence class `E₅` (third-category orbit of `x + 5`) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class5 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 5, linPoly 5 3, linPoly 3 4, linPoly 4 9, linPoly 9 1, linPoly 2 10, linPoly 10 6,
   linPoly 6 8, linPoly 8 7, linPoly 7 2}

/-- Equivalence class `E₆` (third-category orbit of `x + 6`) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class6 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 6, linPoly 6 3, linPoly 3 7, linPoly 7 9, linPoly 9 10, linPoly 10 5, linPoly 5 8,
   linPoly 8 4, linPoly 4 2, linPoly 2 1}

/-- Equivalence class `E₇` (third-category orbit of `x + 8`) over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class7 : Finset (Polynomial.degreeLT (ZMod 11) 2) :=
  {linPoly 1 8, linPoly 8 3, linPoly 3 2, linPoly 2 9, linPoly 9 6, linPoly 6 5, linPoly 5 7,
   linPoly 7 4, linPoly 4 10, linPoly 10 1, linPoly 1 10, linPoly 10 3, linPoly 3 8, linPoly 8 9,
   linPoly 9 2, linPoly 2 5, linPoly 5 6, linPoly 6 4, linPoly 4 7, linPoly 7 1}

/-- Singleton zero equivalence class `E₈ = {0}` over `ZMod 11` (`λ = 3`, Example 5). -/
@[expose] noncomputable def ex5Class8 : Finset (Polynomial.degreeLT (ZMod 11) 2) := {0}

/-- Ordered list `[E₁, …, E₈]` of the eight third-category classes in Example 5. -/
@[expose] noncomputable def ex5Classes : List (Finset (Polynomial.degreeLT (ZMod 11) 2)) :=
  [ex5Class1, ex5Class2, ex5Class3, ex5Class4, ex5Class5, ex5Class6, ex5Class7, ex5Class8]

theorem ex5Classes_def :
    ex5Classes =
      [ex5Class1, ex5Class2, ex5Class3, ex5Class4, ex5Class5, ex5Class6, ex5Class7, ex5Class8] :=
  rfl

/-- Exact orbit identification for each class `E₁, …, E₈` in Example 5 (`q = 11, n = 2, λ = 3`). -/
theorem ex5_orbits :
    ex5Class1 = polyThirdOrbit threeUnitZModEleven (linPoly (0 : ZMod 11) 1) ∧
      ex5Class2 = polyThirdOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 1) ∧
      ex5Class3 = polyThirdOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 2) ∧
      ex5Class4 = polyThirdOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 4) ∧
      ex5Class5 = polyThirdOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 5) ∧
      ex5Class6 = polyThirdOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 6) ∧
      ex5Class7 = polyThirdOrbit threeUnitZModEleven (linPoly (1 : ZMod 11) 8) ∧
      ex5Class8 = polyThirdOrbit threeUnitZModEleven (linPoly (0 : ZMod 11) 0) :=
  ⟨polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class1 0 1 (by prove_poly_map ex5Class1),
    polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class2 1 1 (by prove_poly_map ex5Class2),
    polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class3 1 2 (by prove_poly_map ex5Class3),
    polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class4 1 4 (by prove_poly_map ex5Class4),
    polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class5 1 5 (by prove_poly_map ex5Class5),
    polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class6 1 6 (by prove_poly_map ex5Class6),
    polyThirdOrbit_eq_of_map threeUnitZModEleven ex5Class7 1 8 (by prove_poly_map ex5Class7),
    by rw [ex5Class8, linPoly_zero_zero, polyThirdOrbit_zero]⟩

/-- Complete orbit-partition verification for Example 5 (`q = 11, n = 2, λ = 3`, third category). -/
theorem ex5_partition :
    ex5Classes.Pairwise Disjoint ∧ ex5Classes.Nodup ∧ ex5Classes.toFinset.biUnion id = Finset.univ ∧
      ex5Classes.map Finset.card = [20, 20, 20, 20, 10, 10, 20, 1] ∧
      (∀ p : Polynomial.degreeLT (ZMod 11) 2,
        polyThirdOrbit threeUnitZModEleven p ∈ ex5Classes) ∧
      Fintype.card (ThirdCategoryNecklace (ZMod 11) 2 threeUnitZModEleven) = 8 :=
  poly_partition_of_word_reps (polyThirdCategorySetoid (ZMod 11) 2 threeUnitZModEleven)
    (polyThirdCategoryQuotientEquiv (ZMod 11) 2 threeUnitZModEleven)
    (polyThirdOrbit threeUnitZModEleven) (fun _ _ ↦ mem_polyThirdOrbit_iff)
    (wordThirdOrb threeUnitZModEleven)
    (fun ab ↦ map_wordEmb_polyThirdOrbit threeUnitZModEleven ab.1 ab.2)
    [(0, 1), (1, 1), (1, 2), (1, 4), (1, 5), (1, 6), (1, 8), (0, 0)]
    ex5Classes [20, 20, 20, 20, 10, 10, 20, 1]
    (by rcases ex5_orbits with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        rw [ex5Classes_def, h1, h2, h3, h4, h5, h6, h7, h8]; rfl)
    (by decide) (by decide) (by rw [ZMod.card]; decide)

/-- Coarse-graining of the 14 second-category classes of Example 4 into the 8 third-category
classes of Example 5 under multiplication by units `(ZMod 11)ˣ`. -/
theorem ex5_classes_eq_unions_of_ex4 :
    ex5Class1 = ex4Class1 ∪ ex4Class2 ∧ ex5Class2 = ex4Class3 ∪ ex4Class11 ∧
      ex5Class3 = ex4Class4 ∪ ex4Class8 ∧ ex5Class4 = ex4Class5 ∪ ex4Class12 ∧
      ex5Class5 = ex4Class6 ∪ ex4Class13 ∧ ex5Class6 = ex4Class7 ∧
      ex5Class7 = ex4Class9 ∪ ex4Class10 ∧ ex5Class8 = ex4Class14 :=
  ⟨eq_of_wordEmb_map_eq (by prove_poly_union ex5Class1 ex4Class1 ex4Class2),
    eq_of_wordEmb_map_eq (by prove_poly_union ex5Class2 ex4Class3 ex4Class11),
    eq_of_wordEmb_map_eq (by prove_poly_union ex5Class3 ex4Class4 ex4Class8),
    eq_of_wordEmb_map_eq (by prove_poly_union ex5Class4 ex4Class5 ex4Class12),
    eq_of_wordEmb_map_eq (by prove_poly_union ex5Class5 ex4Class6 ex4Class13), rfl,
    eq_of_wordEmb_map_eq (by prove_poly_union ex5Class7 ex4Class9 ex4Class10), rfl⟩

/-! #### 4.6 Example 6 unit equations (`q = 11, n = 2, λ = 3`) -/

/-- The 15 pairs `(t, i)` in `{1, …, 10} × {1, …, 10}` satisfying
`t ^ (2 / gcd(2, i)) * 3 ^ (i / gcd(2, i)) ≡ 1 (mod 11)` in Example 6 (`q = 11, n = 2, λ = 3`). -/
@[expose] def ex6UnitPairs : Finset (ℕ × ℕ) :=
  {(1, 5), (1, 10), (2, 1), (3, 3), (3, 8), (4, 2), (4, 7), (5, 4), (5, 9),
   (6, 9), (7, 7), (8, 3), (9, 1), (9, 6), (10, 5)}

theorem ex6UnitPairs_def :
    ex6UnitPairs =
      {(1, 5), (1, 10), (2, 1), (3, 3), (3, 8), (4, 2), (4, 7), (5, 4), (5, 9),
       (6, 9), (7, 7), (8, 3), (9, 1), (9, 6), (10, 5)} := rfl

/-- `ex6UnitPairs` contains exactly `15` solution pairs. -/
theorem card_ex6UnitPairs : ex6UnitPairs.card = 15 := by decide

/-- Exact characterization of the unit-equation solutions in Example 6 (`q = 11, n = 2, λ = 3`):
the set of pairs `(t, i) ∈ Finset.Icc 1 10 ×ˢ Finset.Icc 1 10` satisfying
`(t : ZMod 11) ^ (2 / Nat.gcd 2 i) * (3 : ZMod 11) ^ (i / Nat.gcd 2 i) = 1` equals the 15-element
set `ex6UnitPairs`. -/
theorem ex6_unit_eqs :
    ((Finset.Icc 1 10 ×ˢ Finset.Icc 1 10).filter fun ti : ℕ × ℕ ↦
      (ti.1 : ZMod 11) ^ (2 / Nat.gcd 2 ti.2) *
        (3 : ZMod 11) ^ (ti.2 / Nat.gcd 2 ti.2) = 1) = ex6UnitPairs := by
  decide

/-- Summing `11 ^ Nat.gcd 2 i - 1` over the 15 solution pairs `(t, i) ∈ ex6UnitPairs` yields `700`,
matching `eInnerSum (ZMod 11) 2 threeUnitZModEleven`. -/
theorem ex6_unit_pairs_sum_eq_eInnerSum :
    (∑ ti ∈ ex6UnitPairs, (11 ^ Nat.gcd 2 ti.2 - 1)) = 700 ∧
      eInnerSum (ZMod 11) 2 threeUnitZModEleven =
        ∑ ti ∈ ex6UnitPairs, (11 ^ Nat.gcd 2 ti.2 - 1) := by
  have hsum : (∑ ti ∈ ex6UnitPairs, (11 ^ Nat.gcd 2 ti.2 - 1)) = 700 := by decide
  exact ⟨hsum, eInnerSum_zmod_eleven_two.trans hsum.symm⟩

end ConcreteExamples

end Papers.arxiv_1808_03155
