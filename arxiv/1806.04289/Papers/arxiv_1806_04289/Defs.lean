module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289. Original paper copyright (c) 2018-2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Parking Function Ideals, Skeleton Ideals, and Standard Monomials

This module formalizes the monomial ideals `M_n` and `M_n^{(k)}` (in particular the codimension-one
skeleton ideal `M_n^{(n-2)}`) in `MvPolynomial (Fin n) K`, their standard monomial bases in the
quotient algebra `MvPolynomial (Fin n) K ⧸ I`, and the exact combinatorial characterizations of
parking functions, `u`-vector parking functions, and spherical parking functions.

## Main declarations

- `standardMonomialExponents`, `monomialTruncate`, `quotientLinearEquiv`, `standardMonomialBasis`,
  `finrank_quotient_eq_natCard`, `finite_quotient_of_finite`: standard monomials of any monomial
  ideal `I` in `MvPolynomial σ R`, the canonical `R`-basis of `MvPolynomial σ R ⧸ I`, and its
  `Module.finrank`.
- `parkingGeneratorExp`, `parkingGeneratorMonomial`, `parkingFunctionIdeal`, `skeletonParkingIdeal`,
  `codimOneSkeletonIdeal`: the monomial generators `m_σ = ∏_{i ∈ σ} x_i^{n - |σ| + 1}`, the parking
  function ideal `M_n`, the `k`-skeleton ideal `M_n^{(k)}`, and `M_n^{(n-2)}`.
- `mem_standardMonomialExponents_parkingFunctionIdeal_iff_sort`,
  `mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort`,
  `mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort`: divisibility and
  sorted-rearrangement characterizations of standard monomials of `M_n`, `M_n^{(k)}`, and
  `M_n^{(n-2)}`.
- `IsVectorParkingFunction`, `skeletonWeightVector`,
  `standardMonomialExponentsSkeletonEquivVectorParking`: `u`-vector parking functions and the
  bijection with standard monomials of `M_n^{(k)}` (Lemma 2.1).
- `IsSphericalParkingFunction`, `sphericalParkingFunctions`, `sphericalDegree`,
  `isSphericalParkingFunction_iff_comp_sort`, `sphericalParkingEquivStandardMonomialDiff`:
  spherical parking functions, their sorted-rearrangement characterization, and bijection with
  `∂(stan_n^{n-2})` (Lemma 3.2).

## Source correspondence

- `Parking.tex` (arXiv:1806.04289v4):
  - Section 1 & Section 2 (`M_n`, `M_n^{(k)}`, standard monomials):
    `parkingGeneratorMonomial`, `parkingFunctionIdeal`, `skeletonParkingIdeal`,
    `standardMonomialBasis`, `finrank_quotient_parkingFunctionIdeal`.
  - Section 2, Lemma 2.1 (`stan_n^k` and `PF(u_{n, k})`):
    `IsVectorParkingFunction`, `skeletonWeightVector`,
    `standardMonomialExponentsSkeletonEquivVectorParking`, `sum_skeletonWeightVector_le`.
  - Section 3, Definition 3.1 & Lemma 3.2 (`∂(stan_n^{n-2})` rearrangement characterization):
    `codimOneSkeletonIdeal`, `IsSphericalParkingFunction`, `sphericalParkingFunctions`,
    `isSphericalParkingFunction_iff_comp_sort`, `sphericalParkingEquivStandardMonomialDiff`.
-/

public section

namespace Papers.arxiv_1806_04289

section MvPolynomialSection

open MvPolynomial

/-! ### 1. Standard Monomials and Canonical Quotient Basis for Monomial Ideals -/

section StandardMonomials

variable {σ R : Type*}

/-- The set of standard monomial exponent vectors of an ideal `I` in `MvPolynomial σ R`, i.e.,
exponents `α : σ →₀ ℕ` whose monic monomial `monomial α 1` does not lie in `I`. -/
@[expose] def standardMonomialExponents [CommSemiring R] (I : Ideal (MvPolynomial σ R)) :
    Set (σ →₀ ℕ) :=
  {α : σ →₀ ℕ | monomial α (1 : R) ∉ I}

/-- Definitional unfolding of `standardMonomialExponents`. -/
lemma standardMonomialExponents_def [CommSemiring R] (I : Ideal (MvPolynomial σ R)) :
    standardMonomialExponents I = {α : σ →₀ ℕ | monomial α (1 : R) ∉ I} := by rfl

/-- Membership characterization of `standardMonomialExponents`. -/
@[simp, grind =]
lemma mem_standardMonomialExponents_iff [CommSemiring R] {I : Ideal (MvPolynomial σ R)}
    {α : σ →₀ ℕ} :
    α ∈ standardMonomialExponents I ↔ monomial α (1 : R) ∉ I := Iff.rfl

/-- Complement relation between `standardMonomialExponents` and `monomialUpperSet`. -/
lemma standardMonomialExponents_eq_compl_monomialUpperSet [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) :
    standardMonomialExponents I = (monomialUpperSet I : Set (σ →₀ ℕ))ᶜ := by rfl

/-- Antitonicity of `standardMonomialExponents`: a smaller ideal has more standard monomials. -/
theorem standardMonomialExponents_subset_of_le [CommSemiring R] {I J : Ideal (MvPolynomial σ R)}
    (hIJ : I ≤ J) :
    standardMonomialExponents J ⊆ standardMonomialExponents I :=
  fun _ hα hI ↦ hα (hIJ hI)

/-- Over `[Nontrivial R]`, `α` is a standard monomial of `Ideal.span ((fun β ↦ monomial β 1) '' S)`
iff no generator `β ∈ S` satisfies `β ≤ α`. -/
theorem mem_standardMonomialExponents_span_monomial_iff [CommSemiring R] [Nontrivial R]
    {S : Set (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    α ∈ standardMonomialExponents
        (Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' S)) ↔
      ∀ β ∈ S, ¬ β ≤ α := by
  classical
  rw [mem_standardMonomialExponents_iff, mem_ideal_span_monomial_image]
  have hsupp : (monomial α (1 : R)).support = {α} := by
    rw [support_monomial, ite_eq_right one_ne_zero]
  rw [hsupp]
  simp only [Finset.mem_singleton, forall_eq, not_exists, not_and]

section Basis

variable [CommRing R]

/-- The `R`-submodule of `MvPolynomial σ R` supported on `standardMonomialExponents I`. -/
@[expose] noncomputable def standardMonomialSubmodule (I : Ideal (MvPolynomial σ R)) :
    Submodule R (MvPolynomial σ R) :=
  AddMonoidAlgebra.supported R R (standardMonomialExponents I)

/-- Definitional unfolding of `standardMonomialSubmodule`. -/
lemma standardMonomialSubmodule_def (I : Ideal (MvPolynomial σ R)) :
    standardMonomialSubmodule I =
      AddMonoidAlgebra.supported R R (standardMonomialExponents I) := by rfl

/-- Membership in `standardMonomialSubmodule I` in terms of polynomial support. -/
lemma mem_standardMonomialSubmodule_iff {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R} :
    f ∈ standardMonomialSubmodule I ↔ ∀ m ∈ f.support, m ∈ standardMonomialExponents I :=
  AddMonoidAlgebra.mem_supported

/-- Membership in `standardMonomialSubmodule I` in terms of coefficients. -/
lemma mem_standardMonomialSubmodule_iff_coeff {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R} :
    f ∈ standardMonomialSubmodule I ↔
      ∀ m : σ →₀ ℕ, m ∉ standardMonomialExponents I → f.coeff m = 0 :=
  AddMonoidAlgebra.mem_supported'

/-- The `R`-linear projection truncating a polynomial to its standard monomial terms relative to
`I`. -/
noncomputable def monomialTruncate (I : Ideal (MvPolynomial σ R)) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let _ := Classical.decPred fun m : σ →₀ ℕ ↦ m ∈ standardMonomialExponents I
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    (Submodule.subtype _ ∘ₗ Finsupp.restrictDom R R (standardMonomialExponents I)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- Coefficient evaluation of `monomialTruncate`. -/
theorem coeff_monomialTruncate (I : Ideal (MvPolynomial σ R))
    [DecidablePred fun m : σ →₀ ℕ ↦ m ∈ standardMonomialExponents I]
    (f : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (monomialTruncate I f).coeff m =
      if m ∈ standardMonomialExponents I then f.coeff m else 0 := by
  let _ := Classical.decPred fun d : σ →₀ ℕ ↦ d ∈ standardMonomialExponents I
  have hdef : (monomialTruncate I f).coeff =
      Finsupp.filter (fun d : σ →₀ ℕ ↦ d ∈ standardMonomialExponents I) f.coeff := by rfl
  rw [hdef, Finsupp.filter_apply]
  congr

/-- On a standard monomial exponent `m ∈ standardMonomialExponents I`, `monomialTruncate I f`
preserves the coefficient `f.coeff m`. -/
lemma coeff_monomialTruncate_of_mem {I : Ideal (MvPolynomial σ R)} (f : MvPolynomial σ R)
    {m : σ →₀ ℕ} (hm : m ∈ standardMonomialExponents I) :
    (monomialTruncate I f).coeff m = f.coeff m := by
  classical
  rw [coeff_monomialTruncate, ite_eq_left hm]

/-- On a non-standard exponent `m ∉ standardMonomialExponents I`, `monomialTruncate I f` has
coefficient `0`. -/
lemma coeff_monomialTruncate_of_notMem {I : Ideal (MvPolynomial σ R)} (f : MvPolynomial σ R)
    {m : σ →₀ ℕ} (hm : m ∉ standardMonomialExponents I) :
    (monomialTruncate I f).coeff m = 0 := by
  classical
  rw [coeff_monomialTruncate, ite_eq_right hm]

/-- Truncating any polynomial `f` lands in `standardMonomialSubmodule I`. -/
lemma monomialTruncate_mem_standardMonomialSubmodule (I : Ideal (MvPolynomial σ R))
    (f : MvPolynomial σ R) :
    monomialTruncate I f ∈ standardMonomialSubmodule I := by
  rw [mem_standardMonomialSubmodule_iff_coeff]
  exact fun _ hm ↦ coeff_monomialTruncate_of_notMem f hm

/-- `monomialTruncate I` fixes every element of `standardMonomialSubmodule I`. -/
lemma monomialTruncate_eq_self_of_mem {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (hf : f ∈ standardMonomialSubmodule I) :
    monomialTruncate I f = f := by
  classical
  ext m
  by_cases hm : m ∈ standardMonomialExponents I
  · exact coeff_monomialTruncate_of_mem f hm
  · rw [coeff_monomialTruncate_of_notMem f hm,
      (mem_standardMonomialSubmodule_iff_coeff.mp hf m hm).symm]

@[simp]
theorem monomialTruncate_monomialTruncate (I : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    monomialTruncate I (monomialTruncate I f) = monomialTruncate I f :=
  monomialTruncate_eq_self_of_mem (monomialTruncate_mem_standardMonomialSubmodule I f)

/-- For a monomial ideal `I`, the kernel of `monomialTruncate I` is `I` (as an `R`-submodule). -/
theorem ker_monomialTruncate {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    LinearMap.ker (monomialTruncate I) = I.restrictScalars R := by
  classical
  ext f
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, hI.mem_iff]
  constructor
  · intro h m hm
    by_contra hnot
    have hc : (monomialTruncate I f).coeff m = 0 := by rw [h]; rfl
    rw [coeff_monomialTruncate_of_mem f hnot] at hc
    exact (mem_support_iff.mp hm) hc
  · intro h
    ext m
    change (monomialTruncate I f).coeff m = 0
    by_cases hm : m ∈ standardMonomialExponents I
    · rw [coeff_monomialTruncate_of_mem f hm]
      by_contra hne
      exact hm (h m (mem_support_iff.mpr hne))
    · exact coeff_monomialTruncate_of_notMem f hm

/-- For a monomial ideal `I`, the canonical `R`-linear isomorphism
`(MvPolynomial σ R ⧸ I) ≃ₗ[R] standardMonomialSubmodule I`. -/
noncomputable def quotientLinearEquiv {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    (MvPolynomial σ R ⧸ I) ≃ₗ[R] standardMonomialSubmodule I :=
  LinearEquiv.ofLinearMap
    ((I.restrictScalars R).liftQ
      ((monomialTruncate I).codRestrict (standardMonomialSubmodule I)
        (monomialTruncate_mem_standardMonomialSubmodule I))
      (by rw [LinearMap.ker_codRestrict, ker_monomialTruncate hI]))
    ((I.restrictScalars R).mkQ ∘ₗ (standardMonomialSubmodule I).subtype)
    (LinearMap.ext fun g ↦ Subtype.ext (monomialTruncate_eq_self_of_mem g.2))
    (LinearMap.ext fun x ↦ by
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (monomialTruncate I f) = Submodule.Quotient.mk f
      rw [Submodule.Quotient.eq, Submodule.restrictScalars_mem, ← Submodule.restrictScalars_mem R,
        ← ker_monomialTruncate hI, LinearMap.mem_ker, map_sub, monomialTruncate_monomialTruncate,
        sub_self])

/-- Evaluating `hI.quotientLinearEquiv` on a quotient class gives `monomialTruncate I f`. -/
@[simp]
theorem coe_quotientLinearEquiv_mk {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (f : MvPolynomial σ R) :
    ((quotientLinearEquiv hI (Ideal.Quotient.mk I f)) : MvPolynomial σ R) =
      monomialTruncate I f := by rfl

/-- The inverse of `hI.quotientLinearEquiv` sends a standard polynomial to its quotient class. -/
@[simp]
theorem quotientLinearEquiv_symm_apply {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (g : standardMonomialSubmodule I) :
    (quotientLinearEquiv hI).symm g = Ideal.Quotient.mk I g.1 := by rfl

/-- `R`-linear equivalence `standardMonomialSubmodule I ≃ₗ[R] (standardMonomialExponents I →₀ R)`.
-/
@[expose] noncomputable def standardMonomialSubmoduleEquivFinsupp (I : Ideal (MvPolynomial σ R)) :
    standardMonomialSubmodule I ≃ₗ[R] (standardMonomialExponents I →₀ R) :=
  (LinearEquiv.ofEq _ _ (standardMonomialSubmodule_def I)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp (standardMonomialExponents I))

@[simp]
theorem standardMonomialSubmoduleEquivFinsupp_apply (I : Ideal (MvPolynomial σ R))
    (g : standardMonomialSubmodule I) (m : standardMonomialExponents I) :
    standardMonomialSubmoduleEquivFinsupp I g m = g.1.coeff m.1 := by rfl

@[simp]
theorem coe_standardMonomialSubmoduleEquivFinsupp_symm_single (I : Ideal (MvPolynomial σ R))
    (m : standardMonomialExponents I) (r : R) :
    ((standardMonomialSubmoduleEquivFinsupp I).symm (Finsupp.single m r) : MvPolynomial σ R) =
      monomial m.1 r := by
  ext d
  change (((Finsupp.supportedEquivFinsupp (R := R) (standardMonomialExponents I)).symm
    (Finsupp.single m r)).1 d) = (monomial m.1 r).coeff d
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rfl

/-- The canonical standard monomial `R`-basis of `MvPolynomial σ R ⧸ I` for any monomial ideal `I`,
indexed by `standardMonomialExponents I`. -/
noncomputable def standardMonomialBasis {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) :
    Module.Basis (standardMonomialExponents I) R (MvPolynomial σ R ⧸ I) :=
  Module.Basis.ofRepr <|
    (quotientLinearEquiv hI).trans (standardMonomialSubmoduleEquivFinsupp I)

/-- The `m`-th basis element of `standardMonomialBasis hI` is the coset of `monomial m.1 1`. -/
@[simp]
theorem standardMonomialBasis_apply {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (m : standardMonomialExponents I) :
    standardMonomialBasis hI m = Ideal.Quotient.mk I (monomial m.1 (1 : R)) := by
  change (quotientLinearEquiv hI).symm
    ((standardMonomialSubmoduleEquivFinsupp I).symm (Finsupp.single m 1)) =
    Ideal.Quotient.mk I (monomial m.1 1)
  rw [quotientLinearEquiv_symm_apply hI, coe_standardMonomialSubmoduleEquivFinsupp_symm_single]

/-- Coordinates of `Ideal.Quotient.mk I f` in `standardMonomialBasis hI` are `f.coeff m.1`. -/
@[simp]
theorem standardMonomialBasis_repr_mk_apply {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (f : MvPolynomial σ R) (m : standardMonomialExponents I) :
    (standardMonomialBasis hI).repr (Ideal.Quotient.mk I f) m = f.coeff m.1 := by
  change standardMonomialSubmoduleEquivFinsupp I
    (quotientLinearEquiv hI (Ideal.Quotient.mk I f)) m = f.coeff m.1
  rw [standardMonomialSubmoduleEquivFinsupp_apply, coe_quotientLinearEquiv_mk hI,
    coeff_monomialTruncate_of_mem f m.2]

/-- Over a field `K`, for any monomial ideal `I`, `Module.finrank K (MvPolynomial σ K ⧸ I)` equals
`Nat.card (standardMonomialExponents I)`. -/
theorem finrank_quotient_eq_natCard {K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    Module.finrank K (MvPolynomial σ K ⧸ I) = Nat.card (standardMonomialExponents I) := by
  rw [Module.finrank_eq_nat_card_basis (standardMonomialBasis hI)]

/-- When `standardMonomialExponents I` is finite, `MvPolynomial σ R ⧸ I` is a finite `R`-module. -/
theorem finite_quotient_of_finite {I : Ideal (MvPolynomial σ R)}
    (hI : IsMonomialIdeal I) (hfin : (standardMonomialExponents I).Finite) :
    Module.Finite R (MvPolynomial σ R ⧸ I) := by
  have _ : Finite (standardMonomialExponents I) := hfin
  exact Module.Finite.of_basis (standardMonomialBasis hI)

end Basis

end StandardMonomials

/-! ### 2. Parking Function Ideals and Skeleton Ideals -/

section ParkingIdeals

/-- For a subset `σ ⊆ Fin n`, the exponent vector of the parking generator monomial
`m_σ = ∏_{i ∈ σ} x_i^{n - |σ| + 1}`. -/
@[expose] noncomputable def parkingGeneratorExp {n : ℕ} (σ : Finset (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ σ then n - σ.card + 1 else 0)

/-- Definitional unfolding of `parkingGeneratorExp`. -/
lemma parkingGeneratorExp_def {n : ℕ} (σ : Finset (Fin n)) :
    parkingGeneratorExp σ =
      Finsupp.equivFunOnFinite.symm (fun i ↦ if i ∈ σ then n - σ.card + 1 else 0) := by rfl

/-- Evaluation of `parkingGeneratorExp σ` at coordinate `i`. -/
@[simp, grind =]
lemma parkingGeneratorExp_apply {n : ℕ} (σ : Finset (Fin n)) (i : Fin n) :
    parkingGeneratorExp σ i = if i ∈ σ then n - σ.card + 1 else 0 := by rfl

/-- Monomial generator `m_σ = ∏_{i ∈ σ} x_i^{n - |σ| + 1}` in `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def parkingGeneratorMonomial (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Finset (Fin n)) : MvPolynomial (Fin n) R :=
  ∏ i ∈ σ, (X i : MvPolynomial (Fin n) R) ^ (n - σ.card + 1)

/-- Definitional unfolding of `parkingGeneratorMonomial`. -/
lemma parkingGeneratorMonomial_def (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Finset (Fin n)) :
    parkingGeneratorMonomial R σ =
      ∏ i ∈ σ, (X i : MvPolynomial (Fin n) R) ^ (n - σ.card + 1) := by rfl

private lemma finset_prod_X_pow_eq_monomial (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Finset (Fin n)) (d : ℕ) :
    ∏ i ∈ σ, (X i : MvPolynomial (Fin n) R) ^ d =
      monomial (∑ i ∈ σ, Finsupp.single i d) (1 : R) := by
  classical
  induction σ using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, X_pow_eq_monomial, ih,
      monomial_mul_monomial, mul_one]

/-- Expresses `parkingGeneratorMonomial R σ` as `monomial (parkingGeneratorExp σ) 1`. -/
theorem parkingGeneratorMonomial_eq_monomial (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Finset (Fin n)) :
    parkingGeneratorMonomial R σ = monomial (parkingGeneratorExp σ) (1 : R) := by
  classical
  rw [parkingGeneratorMonomial_def, finset_prod_X_pow_eq_monomial]
  refine congrArg (fun e ↦ monomial e (1 : R)) (Finsupp.ext fun i ↦ ?_)
  rw [parkingGeneratorExp_apply, Finset.sum_apply']
  by_cases hi : i ∈ σ
  · rw [ite_eq_left hi, Finset.sum_eq_single i (fun j _ hji ↦ Finsupp.single_eq_of_ne hji.symm)
      (fun hnot ↦ (hnot hi).elim), Finsupp.single_eq_same]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj ↦ Finsupp.single_eq_of_ne (fun hij : i = j ↦ hi (hij ▸ hj))

/-- The exponent set of generators of the `k`-skeleton ideal `M_n^{(k)}`: nonempty subsets
`σ ⊆ Fin n` with `|σ| ≤ k + 1`. -/
noncomputable def skeletonGeneratorExps (n k : ℕ) : Set (Fin n →₀ ℕ) :=
  parkingGeneratorExp '' {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card ≤ k + 1}

/-- The `k`-skeleton parking function ideal `M_n^{(k)}` in `MvPolynomial (Fin n) R`, generated by
`m_σ` for all nonempty `σ ⊆ Fin n` with `|σ| ≤ k + 1`. -/
@[expose] noncomputable def skeletonParkingIdeal (R : Type*) [CommSemiring R] (n k : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (parkingGeneratorMonomial R '' {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card ≤ k + 1})

/-- Definitional unfolding of `skeletonParkingIdeal`. -/
lemma skeletonParkingIdeal_def (R : Type*) [CommSemiring R] (n k : ℕ) :
    skeletonParkingIdeal R n k =
      Ideal.span
        (parkingGeneratorMonomial R '' {σ : Finset (Fin n) | σ.Nonempty ∧ σ.card ≤ k + 1}) := by rfl

/-- The parking function ideal `M_n` in `MvPolynomial (Fin n) R`, generated by `m_σ` for all
nonempty subsets `σ ⊆ Fin n`. -/
@[expose] noncomputable def parkingFunctionIdeal (R : Type*) [CommSemiring R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (parkingGeneratorMonomial R '' {σ : Finset (Fin n) | σ.Nonempty})

/-- Definitional unfolding of `parkingFunctionIdeal`. -/
lemma parkingFunctionIdeal_def (R : Type*) [CommSemiring R] (n : ℕ) :
    parkingFunctionIdeal R n =
      Ideal.span (parkingGeneratorMonomial R '' {σ : Finset (Fin n) | σ.Nonempty}) := by rfl

/-- The codimension-one skeleton ideal `M_n^{(n-2)}` in `MvPolynomial (Fin n) R`, generated by
`m_σ` for all nonempty *proper* subsets `σ ⊂neq Fin n`. -/
@[expose] noncomputable def codimOneSkeletonIdeal (R : Type*) [CommSemiring R] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (parkingGeneratorMonomial R '' {σ : Finset (Fin n) | σ.Nonempty ∧ σ ≠ Finset.univ})

/-- Definitional unfolding of `codimOneSkeletonIdeal`. -/
lemma codimOneSkeletonIdeal_def (R : Type*) [CommSemiring R] (n : ℕ) :
    codimOneSkeletonIdeal R n =
      Ideal.span
        (parkingGeneratorMonomial R '' {σ : Finset (Fin n) | σ.Nonempty ∧ σ ≠ Finset.univ}) :=
  by rfl

/-- Monomial-span form of `skeletonParkingIdeal`. -/
lemma skeletonParkingIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (n k : ℕ) :
    skeletonParkingIdeal R n k =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : R)) '' skeletonGeneratorExps n k) := by
  rw [skeletonParkingIdeal_def, skeletonGeneratorExps, Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, parkingGeneratorMonomial_eq_monomial]

/-- Monomial-span form of `parkingFunctionIdeal`. -/
lemma parkingFunctionIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (n : ℕ) :
    parkingFunctionIdeal R n =
      Ideal.span
        ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : R)) ''
          (parkingGeneratorExp '' {σ : Finset (Fin n) | σ.Nonempty})) := by
  rw [parkingFunctionIdeal_def, Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, parkingGeneratorMonomial_eq_monomial]

/-- Monomial-span form of `codimOneSkeletonIdeal`. -/
lemma codimOneSkeletonIdeal_eq_span_monomial (R : Type*) [CommSemiring R] (n : ℕ) :
    codimOneSkeletonIdeal R n =
      Ideal.span
        ((fun α : Fin n →₀ ℕ ↦ monomial α (1 : R)) ''
          (parkingGeneratorExp '' {σ : Finset (Fin n) | σ.Nonempty ∧ σ ≠ Finset.univ})) := by
  rw [codimOneSkeletonIdeal_def, Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, parkingGeneratorMonomial_eq_monomial]

/-- `skeletonParkingIdeal R n k` is a monomial ideal. -/
theorem isMonomialIdeal_skeletonParkingIdeal (R : Type*) [CommSemiring R] (n k : ℕ) :
    IsMonomialIdeal (skeletonParkingIdeal R n k) :=
  skeletonParkingIdeal_eq_span_monomial R n k ▸ isMonomialIdeal_span_monomial_image _

/-- `parkingFunctionIdeal R n` is a monomial ideal. -/
theorem isMonomialIdeal_parkingFunctionIdeal (R : Type*) [CommSemiring R] (n : ℕ) :
    IsMonomialIdeal (parkingFunctionIdeal R n) :=
  parkingFunctionIdeal_eq_span_monomial R n ▸ isMonomialIdeal_span_monomial_image _

/-- `codimOneSkeletonIdeal R n` is a monomial ideal. -/
theorem isMonomialIdeal_codimOneSkeletonIdeal (R : Type*) [CommSemiring R] (n : ℕ) :
    IsMonomialIdeal (codimOneSkeletonIdeal R n) :=
  codimOneSkeletonIdeal_eq_span_monomial R n ▸ isMonomialIdeal_span_monomial_image _

/-- For `n ≥ 1`, `skeletonParkingIdeal R n (n - 1) = parkingFunctionIdeal R n`. -/
theorem skeletonParkingIdeal_sub_one_eq_parkingFunctionIdeal (R : Type*) [CommSemiring R]
    {n : ℕ} (hn : 1 ≤ n) :
    skeletonParkingIdeal R n (n - 1) = parkingFunctionIdeal R n := by
  rw [skeletonParkingIdeal_def, parkingFunctionIdeal_def]
  congr 2
  ext σ
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  have hle : σ.card ≤ n := by simpa using σ.card_le_univ
  omega

/-- For `n ≥ 2`, `skeletonParkingIdeal R n (n - 2) = codimOneSkeletonIdeal R n`. -/
theorem skeletonParkingIdeal_sub_two_eq_codimOneSkeletonIdeal (R : Type*) [CommSemiring R]
    {n : ℕ} (hn : 2 ≤ n) :
    skeletonParkingIdeal R n (n - 2) = codimOneSkeletonIdeal R n := by
  rw [skeletonParkingIdeal_def, codimOneSkeletonIdeal_def]
  congr 2
  ext σ
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  have hle : σ.card ≤ n := by simpa using σ.card_le_univ
  have hne_iff : σ ≠ Finset.univ ↔ σ.card < n := by
    constructor
    · intro hne
      have hss : σ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hne
      simpa using Finset.card_lt_card hss
    · intro hlt heq
      subst heq
      simp at hlt
  rw [hne_iff]
  omega

/-- The codimension-one skeleton ideal is contained in the full parking function ideal. -/
theorem codimOneSkeletonIdeal_le_parkingFunctionIdeal (R : Type*) [CommSemiring R] (n : ℕ) :
    codimOneSkeletonIdeal R n ≤ parkingFunctionIdeal R n := by
  rw [codimOneSkeletonIdeal_def, parkingFunctionIdeal_def]
  exact Ideal.span_mono (Set.image_mono fun _ h ↦ h.1)

/-- `M_n` is obtained from `M_n^{(n-2)}` by adjoining the single squarefree monomial
`m_{[n]} = ∏ i, x_i` (for `n ≥ 1`). -/
theorem parkingFunctionIdeal_eq_codimOneSkeletonIdeal_sup_prod_X (R : Type*) [CommSemiring R]
    {n : ℕ} (hn : 1 ≤ n) :
    parkingFunctionIdeal R n =
      codimOneSkeletonIdeal R n ⊔
        Ideal.span
          ({∏ i : Fin n, (X i : MvPolynomial (Fin n) R)} : Set (MvPolynomial (Fin n) R)) := by
  have huniv :
      parkingGeneratorMonomial R (Finset.univ : Finset (Fin n)) =
        ∏ i : Fin n, (X i : MvPolynomial (Fin n) R) := by
    rw [parkingGeneratorMonomial_def, Finset.card_univ, Fintype.card_fin, Nat.sub_self, zero_add]
    simp
  rw [← huniv, parkingFunctionIdeal_def, codimOneSkeletonIdeal_def, ← Ideal.span_union]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    by_cases h : σ = Finset.univ
    · exact Or.inr (by rw [h])
    · exact Or.inl ⟨σ, ⟨hσ, h⟩, rfl⟩
  · rintro (⟨σ, ⟨hσ, _⟩, rfl⟩ | rfl)
    · exact ⟨σ, hσ, rfl⟩
    · have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact ⟨Finset.univ, Finset.univ_nonempty, rfl⟩

/-! ### 3. Combinatorial Characterizations of Standard Monomials -/

/-- Divisibility characterization for `parkingGeneratorExp σ`: `parkingGeneratorExp σ ≤ α` iff
every coordinate `i ∈ σ` satisfies `n - |σ| + 1 ≤ α i`. -/
lemma parkingGeneratorExp_le_iff {n : ℕ} {σ : Finset (Fin n)} {α : Fin n →₀ ℕ} :
    parkingGeneratorExp σ ≤ α ↔ ∀ i ∈ σ, n - σ.card + 1 ≤ α i := by
  constructor
  · intro h i hi
    have hi' := h i
    simpa [parkingGeneratorExp_apply, hi] using hi'
  · intro h i
    rw [parkingGeneratorExp_apply]
    split_ifs with hi
    · exact h i hi
    · exact Nat.zero_le _

/-- Characterization of standard monomials of `skeletonParkingIdeal R n k` by threshold counts:
`α` is a standard monomial iff for every `1 ≤ r ≤ k + 1`, strictly fewer than `r` coordinates of
`α` are at least `n - r + 1`. -/
theorem mem_standardMonomialExponents_skeletonParkingIdeal_iff_card {R : Type*} [CommSemiring R]
    [Nontrivial R] {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ standardMonomialExponents (skeletonParkingIdeal R n k) ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ k + 1 →
        (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ α i).card < r := by
  classical
  rw [skeletonParkingIdeal_eq_span_monomial, mem_standardMonomialExponents_span_monomial_iff]
  constructor
  · intro h r hr1 hrk
    by_contra hge
    push Not at hge
    obtain ⟨σ, hσ_sub, hσ_card⟩ := Finset.exists_subset_card_eq hge
    have hσ_ne : σ.Nonempty := Finset.card_pos.mp (by omega)
    have hmem : parkingGeneratorExp σ ∈ skeletonGeneratorExps n k :=
      ⟨σ, ⟨hσ_ne, by omega⟩, rfl⟩
    refine h (parkingGeneratorExp σ) hmem (parkingGeneratorExp_le_iff.mpr fun i hi ↦ ?_)
    have hi' := (Finset.mem_filter.mp (hσ_sub hi)).2
    rw [hσ_card]
    exact hi'
  · intro h β hβ hdom
    rcases hβ with ⟨σ, ⟨hσ_ne, hσ_le⟩, rfl⟩
    have hdom' := parkingGeneratorExp_le_iff.mp hdom
    have hsub : σ ⊆ Finset.univ.filter fun i : Fin n ↦ n - σ.card + 1 ≤ α i := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdom' i hi⟩
    have hlt := h σ.card (Finset.card_pos.mpr hσ_ne) hσ_le
    exact (not_lt_of_ge (Finset.card_le_card hsub)) hlt

/-- Every coordinate of a standard monomial of `skeletonParkingIdeal R n k` is strictly less than
`n`. -/
theorem apply_lt_of_mem_standardMonomialExponents_skeletonParkingIdeal {R : Type*}
    [CommSemiring R] [Nontrivial R] {n k : ℕ} {α : Fin n →₀ ℕ}
    (hα : α ∈ standardMonomialExponents (skeletonParkingIdeal R n k)) (i : Fin n) :
    α i < n := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h1 := (mem_standardMonomialExponents_skeletonParkingIdeal_iff_card.mp hα) 1 le_rfl (by omega)
  have h0 : (Finset.univ.filter fun j : Fin n ↦ n - 1 + 1 ≤ α j).card = 0 := by omega
  have hemp := Finset.card_eq_zero.mp h0
  by_contra hge
  push Not at hge
  have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ n - 1 + 1 ≤ α j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty i hmem

/-- Sorted-rearrangement characterization of standard monomials of `skeletonParkingIdeal R n k`:
`α ∈ standardMonomialExponents (skeletonParkingIdeal R n k)` iff every coordinate satisfies
`α i < n` and the nondecreasing rearrangement `c = α ∘ Tuple.sort α` satisfies `c j ≤ j` for all
`j : Fin n` with `n - (k + 1) ≤ j.1`. -/
theorem mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort {R : Type*} [CommSemiring R]
    [Nontrivial R] {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ standardMonomialExponents (skeletonParkingIdeal R n k) ↔
      (∀ i : Fin n, α i < n) ∧
        ∀ j : Fin n, n - (k + 1) ≤ j.1 → α (Tuple.sort (⇑α) j) ≤ j.1 := by
  classical
  rw [mem_standardMonomialExponents_skeletonParkingIdeal_iff_card]
  have hsort_card : ∀ t : ℕ,
      (Finset.univ.filter fun i : Fin n ↦ t ≤ α i).card =
        (Finset.univ.filter fun i : Fin n ↦ t ≤ α (Tuple.sort (⇑α) i)).card := fun t ↦ by
    refine Finset.card_bij (fun i _ ↦ (Tuple.sort (⇑α)).symm i)
      (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ (Tuple.sort (⇑α)).symm.injective h)
      (fun i hi ↦ ⟨Tuple.sort (⇑α) i, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
  have hmono : Monotone (fun i : Fin n ↦ α (Tuple.sort (⇑α) i)) := Tuple.monotone_sort (⇑α)
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · have hn : 1 ≤ n := by have := i.2; omega
      have h1 := h 1 le_rfl (by omega)
      have hemp := Finset.card_eq_zero.mp (by omega :
        (Finset.univ.filter fun j : Fin n ↦ n - 1 + 1 ≤ α j).card = 0)
      by_contra hge
      push Not at hge
      have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ n - 1 + 1 ≤ α j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty i hmem
    · by_contra hgt
      push Not at hgt
      set r := n - j.1
      have hr1 : 1 ≤ r := by omega
      have hrk : r ≤ k + 1 := by omega
      have hlt := h r hr1 hrk
      rw [hsort_card] at hlt
      have hsub : (Finset.univ.filter fun i : Fin n ↦ j ≤ i) ⊆
          Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ α (Tuple.sort (⇑α) i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hle : α (Tuple.sort (⇑α) j) ≤ α (Tuple.sort (⇑α) i) := hmono hi
        have hnr : n - r = j.1 := by omega
        omega
      have hcard_ge : (Finset.univ.filter fun i : Fin n ↦ j ≤ i).card = r := by
        rw [← Finset.card_range r]
        refine Finset.card_bij (fun i _ ↦ i.1 - j.1)
          (fun i hi ↦ Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hi).2
            omega))
          (fun a ha b hb hab ↦ Fin.ext (by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            omega))
          (fun m hm ↦ ⟨⟨j.1 + m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.le_def]⟩, by simp⟩)
      have := (Finset.card_le_card hsub).trans_lt hlt
      omega
  · rintro ⟨hlt_n, hsort⟩ r hr1 hrk
    rw [hsort_card]
    by_cases hrn : r ≤ n
    · set j : Fin n := ⟨n - r, by omega⟩
      have hj_val : j.1 = n - r := by rfl
      have hsub : (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ α (Tuple.sort (⇑α) i)) ⊆
          Finset.univ.filter fun i : Fin n ↦ j < i := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hle
        push Not at hle
        have h1 : α (Tuple.sort (⇑α) i) ≤ α (Tuple.sort (⇑α) j) := hmono hle
        have h2 : α (Tuple.sort (⇑α) j) ≤ j.1 := hsort j (by omega)
        omega
      have hcard_gt : (Finset.univ.filter fun i : Fin n ↦ j < i).card = r - 1 := by
        rw [← Finset.card_range (r - 1)]
        refine Finset.card_bij (fun i _ ↦ i.1 - (j.1 + 1))
          (fun i hi ↦ Finset.mem_range.mpr (by
            have hi' : j.1 < i.1 := (Finset.mem_filter.mp hi).2
            omega))
          (fun a ha b hb hab ↦ Fin.ext (by
            have ha' : j.1 < a.1 := (Finset.mem_filter.mp ha).2
            have hb' : j.1 < b.1 := (Finset.mem_filter.mp hb).2
            omega))
          (fun m hm ↦ ⟨⟨j.1 + 1 + m, by
              have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change j.1 < j.1 + 1 + m; omega⟩, by simp⟩)
      have := Finset.card_le_card hsub
      omega
    · have hle_n : (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ α (Tuple.sort (⇑α) i)).card ≤
          n := by
        calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      omega

private lemma comp_sort_fin_val_eq {n : ℕ} (f : Fin n → Fin n) :
    (Fin.val ∘ f) ∘ Tuple.sort (Fin.val ∘ f) = Fin.val ∘ (f ∘ Tuple.sort f) :=
  Tuple.unique_monotone (f := Fin.val ∘ f) (Tuple.monotone_sort (Fin.val ∘ f))
    (Fin.val_strictMono.monotone.comp (Tuple.monotone_sort f))

/-- Exact characterization of standard monomials of `parkingFunctionIdeal R n` (for `n ≥ 1`):
`α` is a standard monomial of `M_n` iff `∀ i, α i < n` and its nondecreasing rearrangement
satisfies `c j ≤ j` for every `j : Fin n`. -/
theorem mem_standardMonomialExponents_parkingFunctionIdeal_iff_sort {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) {α : Fin n →₀ ℕ} :
    α ∈ standardMonomialExponents (parkingFunctionIdeal R n) ↔
      (∀ i : Fin n, α i < n) ∧ ∀ j : Fin n, α (Tuple.sort (⇑α) j) ≤ j.1 := by
  rw [← skeletonParkingIdeal_sub_one_eq_parkingFunctionIdeal R hn,
    mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
  have h0 : n - (n - 1 + 1) = 0 := by omega
  simp [h0]

/-- Explicit bijection between standard monomials of `parkingFunctionIdeal R n` and
`parkingFunctions n` (for `n ≥ 1`). -/
noncomputable def standardMonomialExponentsParkingEquiv {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) :
    standardMonomialExponents (parkingFunctionIdeal R n) ≃ Combinatorics.parkingFunctions n where
  toFun α :=
    ⟨fun i ↦ ⟨α.1 i, ((mem_standardMonomialExponents_parkingFunctionIdeal_iff_sort hn).mp α.2).1 i⟩,
      by
        rw [Combinatorics.mem_parkingFunctions, Combinatorics.isParkingFunction_iff_exists_perm_le]
        refine ⟨Tuple.sort (⇑α.1), fun j ↦ ?_⟩
        exact ((mem_standardMonomialExponents_parkingFunctionIdeal_iff_sort hn).mp α.2).2 j⟩
  invFun x :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (x.1 i).1), by
      rw [mem_standardMonomialExponents_parkingFunctionIdeal_iff_sort hn]
      refine ⟨fun i ↦ (x.1 i).2, fun j ↦ ?_⟩
      have hx := (Combinatorics.isParkingFunction_iff_comp_sort_le x.1).mp
        (Combinatorics.mem_parkingFunctions.mp x.2)
      have hval := congrFun (comp_sort_fin_val_eq x.1) j
      change ((Fin.val ∘ x.1) ∘ Tuple.sort (Fin.val ∘ x.1)) j ≤ j.1
      rw [hval]
      exact hx j⟩
  left_inv α := by ext i; rfl
  right_inv x := by ext i; rfl

/-- For `n ≥ 1`, the number of standard monomials of `M_n` is `(n + 1) ^ (n - 1)`. -/
theorem natCard_standardMonomialExponents_parkingFunctionIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (standardMonomialExponents (parkingFunctionIdeal R n)) = (n + 1) ^ (n - 1) := by
  rw [Nat.card_congr (standardMonomialExponentsParkingEquiv (R := R) hn),
    Nat.card_eq_fintype_card, Fintype.card_coe, Combinatorics.card_parkingFunctions]

/-- Over a field `K`, for `n ≥ 1`, `Module.finrank K (MvPolynomial (Fin n) K ⧸ M_n) =
(n + 1) ^ (n - 1)`. -/
theorem finrank_quotient_parkingFunctionIdeal {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (MvPolynomial (Fin n) K ⧸ parkingFunctionIdeal K n) = (n + 1) ^ (n - 1) := by
  rw [finrank_quotient_eq_natCard (isMonomialIdeal_parkingFunctionIdeal K n),
    natCard_standardMonomialExponents_parkingFunctionIdeal hn]

/-- Exact characterization of standard monomials of `codimOneSkeletonIdeal R n` (for `n ≥ 2`):
`α` is a standard monomial of `M_n^{(n-2)}` iff `∀ i, α i < n` and its nondecreasing rearrangement
satisfies `c j ≤ j` for all `j : Fin n` with `1 ≤ j.1`. -/
theorem mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) {α : Fin n →₀ ℕ} :
    α ∈ standardMonomialExponents (codimOneSkeletonIdeal R n) ↔
      (∀ i : Fin n, α i < n) ∧ ∀ j : Fin n, 1 ≤ j.1 → α (Tuple.sort (⇑α) j) ≤ j.1 := by
  rw [← skeletonParkingIdeal_sub_two_eq_codimOneSkeletonIdeal R hn,
    mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort]
  refine and_congr Iff.rfl (forall_congr' fun j ↦ ?_)
  have h1 : n - (n - 2 + 1) = 1 := by omega
  simp [h1]

/-- `standardMonomialExponents (skeletonParkingIdeal R n k)` is finite for all `n, k : ℕ`. -/
theorem finite_standardMonomialExponents_skeletonParkingIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] (n k : ℕ) :
    (standardMonomialExponents (skeletonParkingIdeal R n k)).Finite := by
  have hsub : standardMonomialExponents (skeletonParkingIdeal R n k) ⊆
      Set.range (fun f : Fin n → Fin n ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1)) := by
    intro α hα
    refine ⟨fun i ↦ ⟨α i, apply_lt_of_mem_standardMonomialExponents_skeletonParkingIdeal hα i⟩,
      ?_⟩
    ext i
    rfl
  exact (Set.finite_range _).subset hsub

/-- Over any nontrivial commutative ring `R`, `MvPolynomial (Fin n) R ⧸ skeletonParkingIdeal R n k`
is a finite `R`-module. -/
theorem finite_quotient_skeletonParkingIdeal (R : Type*) [CommRing R] [Nontrivial R] (n k : ℕ) :
    Module.Finite R (MvPolynomial (Fin n) R ⧸ skeletonParkingIdeal R n k) :=
  finite_quotient_of_finite (isMonomialIdeal_skeletonParkingIdeal R n k)
    (finite_standardMonomialExponents_skeletonParkingIdeal n k)

/-- For `n ≥ 2`, `standardMonomialExponents (codimOneSkeletonIdeal R n)` is finite. -/
theorem finite_standardMonomialExponents_codimOneSkeletonIdeal {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    (standardMonomialExponents (codimOneSkeletonIdeal R n)).Finite := by
  have hsub : standardMonomialExponents (codimOneSkeletonIdeal R n) ⊆
      Set.range (fun f : Fin n → Fin n ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1)) := by
    intro α hα
    have hlt := ((mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort hn).mp hα).1
    refine ⟨fun i ↦ ⟨α i, hlt i⟩, ?_⟩
    ext i
    rfl
  exact (Set.finite_range _).subset hsub

/-- Over any nontrivial commutative ring `R`, for `n ≥ 2`,
`MvPolynomial (Fin n) R ⧸ codimOneSkeletonIdeal R n` is a finite `R`-module. -/
theorem finite_quotient_codimOneSkeletonIdeal (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 2 ≤ n) :
    Module.Finite R (MvPolynomial (Fin n) R ⧸ codimOneSkeletonIdeal R n) :=
  finite_quotient_of_finite (isMonomialIdeal_codimOneSkeletonIdeal R n)
    (finite_standardMonomialExponents_codimOneSkeletonIdeal hn)

/-- For `n ≥ 2`, `standardMonomialExponents (codimOneSkeletonIdeal R n)` is the disjoint union of
`standardMonomialExponents (parkingFunctionIdeal R n)` and the set `ℳ_n^+` of standard monomials
of `M_n^{(n-2)}` with all coordinates `≥ 1` (equivalently, divisible by `x_1 ⋯ x_n`). -/
theorem mem_standardMonomialExponents_codimOneSkeletonIdeal_not_parking_iff {R : Type*}
    [CommSemiring R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) {α : Fin n →₀ ℕ} :
    (α ∈ standardMonomialExponents (codimOneSkeletonIdeal R n) ∧
        α ∉ standardMonomialExponents (parkingFunctionIdeal R n)) ↔
      (α ∈ standardMonomialExponents (codimOneSkeletonIdeal R n) ∧ ∀ i : Fin n, 1 ≤ α i) := by
  rw [mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort hn,
    mem_standardMonomialExponents_parkingFunctionIdeal_iff_sort (by omega)]
  constructor
  · rintro ⟨⟨hlt, hge1⟩, hnot⟩
    refine ⟨⟨hlt, hge1⟩, fun i ↦ ?_⟩
    by_contra h0
    have hi0 : α i = 0 := by omega
    refine hnot ⟨hlt, fun j ↦ ?_⟩
    by_cases hj : j.1 = 0
    · have hmin : α (Tuple.sort (⇑α) j) ≤ α i := by
        have hle : j ≤ (Tuple.sort (⇑α)).symm i := by
          simp only [Fin.le_def, hj]
          exact Nat.zero_le _
        simpa using Tuple.monotone_sort (⇑α) hle
      omega
    · exact hge1 j (by omega)
  · rintro ⟨⟨hlt, hge1⟩, hpos⟩
    refine ⟨⟨hlt, hge1⟩, fun ⟨_, hall⟩ ↦ ?_⟩
    have h0 : α (Tuple.sort (⇑α) ⟨0, by omega⟩) ≤ 0 := hall ⟨0, by omega⟩
    have h1 := hpos (Tuple.sort (⇑α) ⟨0, by omega⟩)
    omega

end ParkingIdeals

end MvPolynomialSection

/-! ### 4. Spherical Parking Functions and `u`-Vector Parking Functions -/

section CombinatoricsSection

open Combinatorics MvPolynomial

/-- A preference vector `x : Fin n → Fin n` is a *spherical parking function* of length `n` if its
nondecreasing rearrangement `c = x ∘ Tuple.sort x` satisfies `c 0 = 1` and `c j ≤ j` for all
`j : Fin n` with `1 ≤ j.1` (equivalently, `x` is the exponent vector of a standard monomial of
`M_n^{(n-2)}` that is not a parking function). -/
@[expose] def IsSphericalParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, 1 ≤ (x i).1) ∧ ∀ j : Fin n, 1 ≤ j.1 → (x (Tuple.sort x j)).1 ≤ j.1

/-- Definitional unfolding of `IsSphericalParkingFunction`. -/
lemma isSphericalParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsSphericalParkingFunction x =
      ((∀ i : Fin n, 1 ≤ (x i).1) ∧ ∀ j : Fin n, 1 ≤ j.1 → (x (Tuple.sort x j)).1 ≤ j.1) := by rfl

/-- Decidability instance for `IsSphericalParkingFunction`. -/
instance instDecidableIsSphericalParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsSphericalParkingFunction x) := by
  rw [isSphericalParkingFunction_def]
  infer_instance

/-- Exact rearrangement characterization of spherical parking functions: for `n ≥ 2`, `x` is a
spherical parking function iff its nondecreasing rearrangement `c = x ∘ Tuple.sort x` satisfies
`c 0 = 1` and `c j ≤ j` for all `1 ≤ j`. -/
theorem isSphericalParkingFunction_iff_comp_sort {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin n) :
    IsSphericalParkingFunction x ↔
      (x (Tuple.sort x ⟨0, by omega⟩)).1 = 1 ∧
        ∀ j : Fin n, 1 ≤ j.1 → (x (Tuple.sort x j)).1 ≤ j.1 := by
  rw [isSphericalParkingFunction_def]
  have hmono := Tuple.monotone_sort x
  constructor
  · rintro ⟨hpos, hge1⟩
    refine ⟨?_, hge1⟩
    have h0_ge : 1 ≤ (x (Tuple.sort x ⟨0, by omega⟩)).1 := hpos _
    have h1_le : (x (Tuple.sort x ⟨1, hn⟩)).1 ≤ 1 := hge1 ⟨1, hn⟩ le_rfl
    have h01 : (x (Tuple.sort x ⟨0, by omega⟩)).1 ≤ (x (Tuple.sort x ⟨1, hn⟩)).1 :=
      hmono (show (⟨0, by omega⟩ : Fin n) ≤ ⟨1, hn⟩ by simp [Fin.le_def])
    omega
  · rintro ⟨hc0, hge1⟩
    refine ⟨fun i ↦ ?_, hge1⟩
    have hle : (⟨0, by omega⟩ : Fin n) ≤ (Tuple.sort x).symm i := by
      simp [Fin.le_def]
    have hmi := hmono hle
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmi
    have : (x (Tuple.sort x ⟨0, by omega⟩)).1 ≤ (x i).1 := hmi
    omega

/-- Threshold-count characterization of `IsSphericalParkingFunction`: for `n ≥ 2`, `x` is a
spherical parking function iff `∀ i, 1 ≤ (x i).1` and for every `1 ≤ r ≤ n - 1`, strictly fewer
than `r` coordinates of `x` are at least `n - r + 1`. -/
theorem isSphericalParkingFunction_iff_card {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin n) :
    IsSphericalParkingFunction x ↔
      (∀ i : Fin n, 1 ≤ (x i).1) ∧
        ∀ r : ℕ, 1 ≤ r → r ≤ n - 1 →
          (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ (x i).1).card < r := by
  let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ (x i).1)
  have hval : ∀ j : Fin n, α (Tuple.sort (⇑α) j) = (x (Tuple.sort x j)).1 := fun j ↦
    congrFun (Tuple.unique_monotone (f := Fin.val ∘ x) (Tuple.monotone_sort (Fin.val ∘ x))
      (Fin.val_strictMono.monotone.comp (Tuple.monotone_sort x))) j
  have h1 := mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort
    (R := ℚ) (n := n) (k := n - 2) (α := α)
  have h2 := mem_standardMonomialExponents_skeletonParkingIdeal_iff_card
    (R := ℚ) (n := n) (k := n - 2) (α := α)
  have hiff := h1.symm.trans h2
  have hsub1 : n - (n - 2 + 1) = 1 := by omega
  have hsub2 : n - 2 + 1 = n - 1 := by omega
  rw [hsub1, hsub2] at hiff
  simp_rw [hval] at hiff
  rw [isSphericalParkingFunction_def]
  refine and_congr Iff.rfl ?_
  have hlt : ∀ i : Fin n, α i < n := fun i ↦ (x i).2
  simpa [α, hlt] using hiff

/-- Spherical parking functions are invariant under permuting coordinates. -/
@[simp, grind =]
theorem isSphericalParkingFunction_comp_equiv {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    IsSphericalParkingFunction (x ∘ σ) ↔ IsSphericalParkingFunction x := by
  rw [isSphericalParkingFunction_iff_card hn, isSphericalParkingFunction_iff_card hn]
  refine and_congr ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
    (forall_congr' fun r ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_)
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ (x (σ i)).1).card =
        (Finset.univ.filter fun i : Fin n ↦ n - r + 1 ≤ (x i).1).card :=
    Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)
  simp only [Function.comp_apply, hcard]

/-- The finset of spherical parking functions of length `n`. -/
@[expose] def sphericalParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsSphericalParkingFunction

/-- Definitional unfolding of `sphericalParkingFunctions`. -/
lemma sphericalParkingFunctions_def (n : ℕ) :
    sphericalParkingFunctions n = Finset.univ.filter IsSphericalParkingFunction := by rfl

/-- Membership characterization for `sphericalParkingFunctions`. -/
@[simp, grind =]
lemma mem_sphericalParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ sphericalParkingFunctions n ↔ IsSphericalParkingFunction x := by
  simp [sphericalParkingFunctions_def]

/-- Explicit bijection between spherical parking functions of length `n` and the set `ℳ_n^+` of
standard monomials of `M_n^{(n-2)}` that are not standard monomials of `M_n` (for `n ≥ 2`). -/
noncomputable def sphericalParkingEquivStandardMonomialDiff (R : Type*) [CommSemiring R]
    [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    sphericalParkingFunctions n ≃
      {α : Fin n →₀ ℕ //
        α ∈ standardMonomialExponents (codimOneSkeletonIdeal R n) ∧
        α ∉ standardMonomialExponents (parkingFunctionIdeal R n)} where
  toFun x :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (x.1 i).1), by
      rw [mem_standardMonomialExponents_codimOneSkeletonIdeal_not_parking_iff hn,
        mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort hn]
      have hx := mem_sphericalParkingFunctions.mp x.2
      refine ⟨⟨fun i ↦ (x.1 i).2, fun j hj ↦ ?_⟩, hx.1⟩
      have hval := congrFun (Tuple.unique_monotone (f := Fin.val ∘ x.1)
        (Tuple.monotone_sort (Fin.val ∘ x.1))
        (Fin.val_strictMono.monotone.comp (Tuple.monotone_sort x.1))) j
      change ((Fin.val ∘ x.1) ∘ Tuple.sort (Fin.val ∘ x.1)) j ≤ j.1
      rw [hval]
      exact hx.2 j hj⟩
  invFun α :=
    ⟨fun i ↦ ⟨α.1 i,
        ((mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort hn).mp
          α.2.1).1 i⟩, by
      rw [mem_sphericalParkingFunctions, isSphericalParkingFunction_def]
      have hα := (mem_standardMonomialExponents_codimOneSkeletonIdeal_not_parking_iff
        hn).mp α.2
      have hsort := (mem_standardMonomialExponents_codimOneSkeletonIdeal_iff_sort
        hn).mp hα.1
      let f : Fin n → Fin n := fun i ↦ ⟨α.1 i, hsort.1 i⟩
      refine ⟨hα.2, fun j hj ↦ ?_⟩
      have hval : (⇑α.1 ∘ Tuple.sort ⇑α.1) j = (⇑α.1 ∘ Tuple.sort f) j := congrFun
        (Tuple.unique_monotone (f := ⇑α.1) (Tuple.monotone_sort ⇑α.1)
          (Fin.val_strictMono.monotone.comp (Tuple.monotone_sort f))) j
      change (⇑α.1 ∘ Tuple.sort f) j ≤ j.1
      rw [← hval]
      exact hsort.2 j hj⟩
  left_inv x := by ext i; rfl
  right_inv α := by ext i; rfl

/-- Cardinality decomposition of the standard monomials of `M_n^{(n-2)}` into parking functions
plus spherical parking functions (for `n ≥ 2`). -/
theorem natCard_standardMonomialExponents_codimOneSkeletonIdeal_eq_add {R : Type*}
    [CommSemiring R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (standardMonomialExponents (codimOneSkeletonIdeal R n)) =
      (n + 1) ^ (n - 1) + (sphericalParkingFunctions n).card := by
  classical
  set A := standardMonomialExponents (codimOneSkeletonIdeal R n)
  set B := standardMonomialExponents (parkingFunctionIdeal R n)
  have hBA : B ⊆ A :=
    standardMonomialExponents_subset_of_le
      (codimOneSkeletonIdeal_le_parkingFunctionIdeal R n)
  have hfinA : A.Finite :=
    finite_standardMonomialExponents_codimOneSkeletonIdeal hn
  have hfinB : B.Finite := hfinA.subset hBA
  have hfinDiff : (A \ B).Finite := hfinA.sdiff
  have hunion : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
  have hdisj : Disjoint B (A \ B) := disjoint_sdiff_self_right
  have hncard : A.ncard = B.ncard + (A \ B).ncard := by
    conv_lhs => rw [← hunion]
    exact Set.ncard_union_eq hdisj hfinB hfinDiff
  have hcardB : B.ncard = (n + 1) ^ (n - 1) := by
    rw [← Nat.card_coe_set_eq]
    exact natCard_standardMonomialExponents_parkingFunctionIdeal (by omega)
  have hcardDiff : (A \ B).ncard = (sphericalParkingFunctions n).card := by
    rw [← Nat.card_coe_set_eq]
    let e : (A \ B : Set (Fin n →₀ ℕ)) ≃
        {α : Fin n →₀ ℕ // α ∈ A ∧ α ∉ B} := Equiv.refl _
    rw [Nat.card_congr e, ← Nat.card_congr (sphericalParkingEquivStandardMonomialDiff R hn),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_coe_set_eq, hncard, hcardB, hcardDiff]

/-- Yan's `u`-vector parking function predicate: a sequence `a : Fin n → ℕ` is a `u`-parking
function if its nondecreasing rearrangement `c = a ∘ Tuple.sort a` satisfies `c j < ∑_{i ≤ j} u i`
for all `j : Fin n`. -/
@[expose] def IsVectorParkingFunction {n : ℕ} (u : Fin n → ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ j : Fin n, a (Tuple.sort a j) < ∑ i ∈ Finset.univ.filter (· ≤ j), u i

/-- Definitional unfolding of `IsVectorParkingFunction`. -/
lemma isVectorParkingFunction_def {n : ℕ} (u : Fin n → ℕ) (a : Fin n → ℕ) :
    IsVectorParkingFunction u a =
      ∀ j : Fin n, a (Tuple.sort a j) < ∑ i ∈ Finset.univ.filter (· ≤ j), u i := by rfl

/-- When `u = fun _ ↦ 1`, `IsVectorParkingFunction u` recovers ordinary parking functions
`IsParkingFunction` on `Fin n → Fin n` (and in fact `skeletonWeightVector n (n - 1) = fun _ ↦ 1`
for `1 ≤ n`). -/
theorem isVectorParkingFunction_const_one_iff_isParkingFunction {n : ℕ} (a : Fin n → Fin n) :
    IsVectorParkingFunction (fun _ ↦ 1) (fun i ↦ (a i).1) ↔ IsParkingFunction a := by
  have hsum : ∀ j : Fin n, (∑ _i ∈ Finset.univ.filter (· ≤ j), (1 : ℕ)) = j.1 + 1 := fun j ↦ by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_range (j.1 + 1)]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩,
        rfl⟩)
  rw [isVectorParkingFunction_def, isParkingFunction_iff_comp_sort_le]
  refine forall_congr' fun j ↦ ?_
  have hval : (a (Tuple.sort (fun i ↦ (a i).1) j)).1 = (a (Tuple.sort a j)).1 :=
    congrFun (Tuple.unique_monotone (f := Fin.val ∘ a) (Tuple.monotone_sort (Fin.val ∘ a))
      (Fin.val_strictMono.monotone.comp (Tuple.monotone_sort a))) j
  rw [hsum j, hval, Fin.le_def]
  omega

/-- The weight vector `u_{n, k} = (n - k, 0, …, 0, 1, …, 1)`, with `n - k - 1` zeros followed by
`k` ones. -/
@[expose] def skeletonWeightVector (n k : ℕ) : Fin n → ℕ :=
  fun i ↦
    if i.1 = 0 then n - k
    else if i.1 < n - k then 0
    else 1

/-- Prefix sum of `skeletonWeightVector n k` up to index `j : Fin n` (for `k < n`). -/
theorem sum_skeletonWeightVector_le {n k : ℕ} (hk : k < n) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (· ≤ j), skeletonWeightVector n k i =
      if j.1 < n - k then n - k else j.1 + 1 := by
  have hrange :
      ∑ i ∈ Finset.univ.filter (· ≤ j), skeletonWeightVector n k i =
        ∑ m ∈ Finset.range (j.1 + 1),
          if m = 0 then n - k else if m < n - k then 0 else 1 := by
    refine Finset.sum_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩,
        rfl⟩)
      (fun i _ ↦ rfl)
  rw [hrange]
  have haux : ∀ d : ℕ, d < n →
      ∑ m ∈ Finset.range (d + 1),
        (if m = 0 then n - k else if m < n - k then 0 else 1) =
        if d < n - k then n - k else d + 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      have hpos : 0 < n - k := by omega
      simp [hpos]
    | succ d ih =>
      intro hd
      rw [Finset.sum_range_succ, ih (by omega)]
      by_cases h1 : d + 1 < n - k
      · have h2 : d < n - k := by omega
        simp [h1, h2]
      · by_cases h2 : d < n - k
        · have heq : d + 1 = n - k := by omega
          have hne : n - k ≠ 0 := by omega
          simp [h2, heq, hne]
        · simp [h1, h2]
  exact haux j.1 j.2

/-- For `k < n`, standard monomials of the `k`-skeleton ideal `M_n^{(k)}` are in exact bijection
with `u_{n, k}`-vector parking functions. -/
noncomputable def standardMonomialExponentsSkeletonEquivVectorParking (R : Type*) [CommSemiring R]
    [Nontrivial R] {n k : ℕ} (hk : k < n) :
    standardMonomialExponents (skeletonParkingIdeal R n k) ≃
      {a : Fin n → ℕ // IsVectorParkingFunction (skeletonWeightVector n k) a} where
  toFun α :=
    ⟨⇑α.1, fun j ↦ by
      rw [sum_skeletonWeightVector_le hk j]
      have hsort := (mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort.mp
        α.2)
      split_ifs with hj
      · have hle : α.1 (Tuple.sort (⇑α.1) j) ≤
            α.1 (Tuple.sort (⇑α.1) ⟨n - (k + 1), by omega⟩) :=
          Tuple.monotone_sort (⇑α.1) (show j ≤ ⟨n - (k + 1), by omega⟩ by simp [Fin.le_def]; omega)
        have hbd : α.1 (Tuple.sort (⇑α.1) ⟨n - (k + 1), by omega⟩) ≤ n - (k + 1) :=
          hsort.2 ⟨n - (k + 1), by omega⟩ (by simp)
        omega
      · have hbd := hsort.2 j (by omega)
        omega⟩
  invFun a :=
    ⟨Finsupp.equivFunOnFinite.symm a.1, by
      rw [mem_standardMonomialExponents_skeletonParkingIdeal_iff_sort]
      have hfun : ⇑(Finsupp.equivFunOnFinite.symm a.1) = a.1 := by rfl
      have ha : ∀ j : Fin n, a.1 (Tuple.sort a.1 j) <
          if j.1 < n - k then n - k else j.1 + 1 := fun j ↦ by
        simpa [sum_skeletonWeightVector_le hk j] using a.2 j
      refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
      · rw [hfun]
        have hle : a.1 i ≤ a.1 (Tuple.sort a.1 ⟨n - 1, by omega⟩) := by
          have hidx : (Tuple.sort a.1).symm i ≤ ⟨n - 1, by omega⟩ := by
            simp only [Fin.le_def]
            omega
          simpa using Tuple.monotone_sort a.1 hidx
        have hlast := ha ⟨n - 1, by omega⟩
        change a.1 (Tuple.sort a.1 ⟨n - 1, by omega⟩) <
          if n - 1 < n - k then n - k else (n - 1) + 1 at hlast
        split_ifs at hlast with hlt
        · omega
        · omega
      · rw [hfun]
        have hj' := ha j
        split_ifs at hj' with hlt
        · omega
        · omega⟩
  left_inv α := by ext i; rfl
  right_inv a := by ext i; rfl

/-- The degree (sum of entries) of a spherical parking function `x : Fin n → Fin n`. -/
@[expose] def sphericalDegree {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, (x i).1

/-- Definitional unfolding of `sphericalDegree`. -/
lemma sphericalDegree_def {n : ℕ} (x : Fin n → Fin n) :
    sphericalDegree x = ∑ i : Fin n, (x i).1 := by rfl

end CombinatoricsSection

end Papers.arxiv_1806_04289
