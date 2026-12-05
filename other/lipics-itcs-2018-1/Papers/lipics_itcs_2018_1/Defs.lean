/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Ankit Garg, Rafael
   Oliveira, Avi Wigderson, "Barriers for Rank Methods in Arithmetic Complexity",
   lipics-itcs-2018-1, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2018.1. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.LinearAlgebra.TensorProduct.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions for Barriers for Rank Methods in Arithmetic Complexity

This module provides the core definitions and semantic API for the formalization of
Efremenko, Garg, Oliveira, and Wigderson (ITCS 2018), *Barriers for Rank Methods in
Arithmetic Complexity*:

- Section 1.1: Sub-additive measures, `S`-complexity `c_S(f)`, rank methods `μ_L`,
  and set-maximum measures.
- Section 1.2 / A.2: Tensor space `Ten_{n,d}(F)` (built directly on `Matrix.outerProd`
  and `Matrix.cpRank` from `PaperLib.LinearAlgebra.TensorProduct.Rank`), polynomial space
  `poly_{n,d}(F)` (`MvPolynomial.restrictTotalDegree`), and Waring powers of affine forms.
- Definition 5: Homogeneous components `H_t` and `H_{\le t}` for polynomials and matrices.
- Definition 6: Homogeneous set-multilinear polynomials and components `H_S^{SM}`.
- Definition 8: Rank of a set of matrices `rank(ℳ)` and symbolic rank over `F(x)`.
- Definition 12: Coefficient space `𝒞(M(x))` of polynomial matrices and vectors.
- Definition 15: Set-multilinear rank `sm-rank(M(x))`.
-/

public section

namespace Papers.lipics_itcs_2018_1

/-! ### Section 1.1: Sub-Additive Measures, `S`-Complexity, and Rank Methods -/

section SubadditiveMeasures

variable {V : Type*}

/-- A sub-additive measure `μ : V → ℕ` on an additive commutative monoid (Section 1.1):
`μ(0) = 0` and `μ(g + h) ≤ μ(g) + μ(h)` for all `g, h`. -/
def IsSubadditiveMeasure [AddCommMonoid V] (μ : V → ℕ) : Prop :=
  μ 0 = 0 ∧ ∀ g h : V, μ (g + h) ≤ μ g + μ h

theorem isSubadditiveMeasure_iff [AddCommMonoid V] {μ : V → ℕ} :
    IsSubadditiveMeasure μ ↔ μ 0 = 0 ∧ ∀ g h : V, μ (g + h) ≤ μ g + μ h := by
  rfl

theorem IsSubadditiveMeasure.map_zero [AddCommMonoid V] {μ : V → ℕ}
    (hμ : IsSubadditiveMeasure μ) : μ 0 = 0 :=
  hμ.1

theorem IsSubadditiveMeasure.add_le [AddCommMonoid V] {μ : V → ℕ}
    (hμ : IsSubadditiveMeasure μ) (g h : V) : μ (g + h) ≤ μ g + μ h :=
  hμ.2 g h

theorem IsSubadditiveMeasure.sum_le [AddCommMonoid V] {μ : V → ℕ}
    (hμ : IsSubadditiveMeasure μ) {ι : Type*} (s : Finset ι) (f : ι → V) :
    μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hμ.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hμ.add_le _ _).trans (Nat.add_le_add_left ih _)

/-- `HasSDecomp S f s` means `f` can be written as a sum of `s` elements from `S`. -/
def HasSDecomp [AddCommMonoid V] (S : Set V) (f : V) (s : ℕ) : Prop :=
  ∃ g : Fin s → V, (∀ i, g i ∈ S) ∧ f = ∑ i : Fin s, g i

theorem hasSDecomp_iff [AddCommMonoid V] {S : Set V} {f : V} {s : ℕ} :
    HasSDecomp S f s ↔ ∃ g : Fin s → V, (∀ i, g i ∈ S) ∧ f = ∑ i : Fin s, g i := by
  rfl

/-- The `S`-complexity `c_S(f)` (Section 1.1): the smallest `s : ℕ` such that `f` is a sum of `s`
elements of `S` (or `0` if no such decomposition exists). -/
noncomputable def sComplexity [AddCommMonoid V] (S : Set V) (f : V) : ℕ :=
  sInf {s : ℕ | HasSDecomp S f s}

theorem sComplexity_le_of_hasSDecomp [AddCommMonoid V] {S : Set V} {f : V} {s : ℕ}
    (h : HasSDecomp S f s) : sComplexity S f ≤ s :=
  Nat.sInf_le h

theorem hasSDecomp_sComplexity [AddCommMonoid V] {S : Set V} {f : V}
    (h : ∃ s, HasSDecomp S f s) : HasSDecomp S f (sComplexity S f) :=
  Nat.sInf_mem (show {s : ℕ | HasSDecomp S f s}.Nonempty from h)

/-- The maximum of a `ℕ`-valued measure `μ` over a set `T` (Section 1.1, `μ(T) = max_{g ∈ T} μ(g)`).
Returns `0` if `T` is empty or `μ '' T` is unbounded above. -/
noncomputable def setMeasure (μ : V → ℕ) (T : Set V) : ℕ :=
  sSup (μ '' T)

theorem le_setMeasure {μ : V → ℕ} {T : Set V} {g : V}
    (hbdd : BddAbove (μ '' T)) (hg : g ∈ T) : μ g ≤ setMeasure μ T :=
  le_csSup hbdd ⟨g, hg, rfl⟩

theorem setMeasure_le {μ : V → ℕ} {T : Set V} {b : ℕ} (h : ∀ g ∈ T, μ g ≤ b) :
    setMeasure μ T ≤ b := by
  by_cases hne : (μ '' T).Nonempty
  · exact csSup_le hne (by rintro _ ⟨g, hg, rfl⟩; exact h g hg)
  · simp [setMeasure, Set.not_nonempty_iff_eq_empty.mp hne]

/-- The rank measure `μ_L(f) = rank(L(f))` induced by a linear map `L : V →ₗ[F] Matrix (Fin m)
(Fin m) F` (Section 1.1). -/
noncomputable def rankMeasure {F : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    (L : V →ₗ[F] Matrix (Fin m) (Fin m) F) (f : V) : ℕ :=
  (L f).rank

theorem rankMeasure_apply {F : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    (L : V →ₗ[F] Matrix (Fin m) (Fin m) F) (f : V) :
    rankMeasure L f = (L f).rank := by
  rfl

theorem bddAbove_rankMeasure_image {F : Type*} [Field F] [AddCommGroup V] [Module F V] {m : ℕ}
    (L : V →ₗ[F] Matrix (Fin m) (Fin m) F) (T : Set V) :
    BddAbove (rankMeasure L '' T) := by
  refine ⟨m, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  exact (Matrix.rank_le_width (L f)).trans (by simp)

end SubadditiveMeasures

/-! ### Section 1.2 & A.2: Tensor Space `Ten_{n,d}(F)` and Polynomial Space `poly_{n,d}(F)` -/

section Models

/-- The space `Ten_{n,d}(F)` of `d`-dimensional tensors of side `n` over `F`, represented as
coordinate arrays `((_ : Fin d) → Fin n) → F` matching `Matrix.outerProd` and `Matrix.cpRank`
from `PaperLib.LinearAlgebra.TensorProduct.Rank`. -/
abbrev TensorSpace (F : Type*) (n d : ℕ) : Type _ :=
  ((_ : Fin d) → Fin n) → F

/-- The set of rank-one tensors `u₁ ⊗ ⋯ ⊗ u_d` in `Ten_{n,d}(F)`. -/
def rankOneTensors (F : Type*) [CommSemiring F] (n d : ℕ) : Set (TensorSpace F n d) :=
  Set.range (Matrix.outerProd (ι := Fin d) (Θ := fun _ ↦ Fin n) (R := F))

theorem mem_rankOneTensors_iff {F : Type*} [CommSemiring F] {n d : ℕ} {T : TensorSpace F n d} :
    T ∈ rankOneTensors F n d ↔
      ∃ u : (k : Fin d) → Fin n → F, Matrix.outerProd u = T := by
  rfl

theorem outerProd_mem_rankOneTensors {F : Type*} [CommSemiring F] {n d : ℕ}
    (u : (k : Fin d) → Fin n → F) :
    Matrix.outerProd u ∈ rankOneTensors F n d := by
  exact ⟨u, rfl⟩

/-- The space `poly_{n,d}(F)` of `n`-variate polynomials over `F` of total degree at most `d`. -/
abbrev PolySpace (F : Type*) [CommSemiring F] (n d : ℕ) : Type _ :=
  MvPolynomial.restrictTotalDegree (Fin n) F d

/-- The affine linear form `a₀ + ∑ i, a_i X_i` in `MvPolynomial (Fin n) F`. -/
noncomputable def affineLinearForm {F : Type*} [CommSemiring F] {n : ℕ}
    (a : Fin (n + 1) → F) : MvPolynomial (Fin n) F :=
  MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i

theorem affineLinearForm_eq {F : Type*} [CommSemiring F] {n : ℕ} (a : Fin (n + 1) → F) :
    affineLinearForm a =
      MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i := by
  rfl

theorem totalDegree_affineLinearForm_le {F : Type*} [CommSemiring F] {n : ℕ}
    (a : Fin (n + 1) → F) : (affineLinearForm a).totalDegree ≤ 1 := by
  unfold affineLinearForm
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · simp [MvPolynomial.totalDegree_C]
  · suffices ∀ s : Finset (Fin n),
        (∑ i ∈ s, MvPolynomial.C (a i.succ) * MvPolynomial.X i).totalDegree ≤ 1 from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
      calc (MvPolynomial.C (a i.succ) * MvPolynomial.X i).totalDegree
          ≤ (MvPolynomial.C (a i.succ)).totalDegree +
              (MvPolynomial.X (R := F) i).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := Nat.add_le_add (by simp [MvPolynomial.totalDegree_C]) (by
            rw [MvPolynomial.X]
            exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp))
        _ = 1 := by omega

/-- The `d`-th power of an affine linear form as an element of `PolySpace F n d`. -/
noncomputable def affinePower {F : Type*} [CommSemiring F] {n d : ℕ}
    (a : Fin (n + 1) → F) : PolySpace F n d :=
  ⟨(affineLinearForm a) ^ d, by
    rw [MvPolynomial.mem_restrictTotalDegree]
    calc ((affineLinearForm a) ^ d).totalDegree
        ≤ d * (affineLinearForm a).totalDegree := MvPolynomial.totalDegree_pow _ _
      _ ≤ d * 1 := Nat.mul_le_mul_left d (totalDegree_affineLinearForm_le a)
      _ = d := Nat.mul_one d⟩

theorem coe_affinePower {F : Type*} [CommSemiring F] {n d : ℕ} (a : Fin (n + 1) → F) :
    (affinePower (d := d) a : MvPolynomial (Fin n) F) = (affineLinearForm a) ^ d := by
  rfl

/-- The simple set `S` for Waring rank (Section 1.2): `d`-th powers of affine linear forms in
`PolySpace F n d`. -/
noncomputable def waringPowers (F : Type*) [CommSemiring F] (n d : ℕ) : Set (PolySpace F n d) :=
  Set.range (affinePower (F := F) (n := n) (d := d))

theorem mem_waringPowers_iff {F : Type*} [CommSemiring F] {n d : ℕ} {p : PolySpace F n d} :
    p ∈ waringPowers F n d ↔ ∃ a : Fin (n + 1) → F, affinePower (d := d) a = p := by
  rfl

theorem affinePower_mem_waringPowers {F : Type*} [CommSemiring F] {n d : ℕ}
    (a : Fin (n + 1) → F) :
    affinePower (d := d) a ∈ waringPowers F n d := by
  exact ⟨a, rfl⟩

end Models

/-! ### Definition 5: Homogeneous Components of Polynomials and Matrices -/

section HomogeneousComponents

variable {σ R : Type*} [CommSemiring R]

/-- Definition 5 (`H_{\le t}[f]`): the sum of homogeneous components of `f` up to degree `t`. -/
noncomputable def homogeneousLe (t : ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ∑ i ∈ Finset.range (t + 1), MvPolynomial.homogeneousComponent i

theorem homogeneousLe_apply (t : ℕ) (f : MvPolynomial σ R) :
    homogeneousLe t f = ∑ i ∈ Finset.range (t + 1), MvPolynomial.homogeneousComponent i f := by
  simp [homogeneousLe]

theorem coeff_homogeneousLe (t : ℕ) (f : MvPolynomial σ R) (e : σ →₀ ℕ) :
    (homogeneousLe t f).coeff e = if Finsupp.degree e ≤ t then f.coeff e else 0 := by
  rw [homogeneousLe_apply, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases h : Finsupp.degree e ≤ t
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (Finsupp.degree e)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hlt : b < t + 1 := Finset.mem_range.mp hb
    have hne : Finsupp.degree e ≠ b := by omega
    simp [hne]

/-- Definition 5 (`H_t[M]`): entrywise homogeneous component of degree `t` of a polynomial
matrix. -/
noncomputable def matrixHomogeneous {m k : Type*} (t : ℕ) (M : Matrix m k (MvPolynomial σ R)) :
    Matrix m k (MvPolynomial σ R) :=
  M.map (MvPolynomial.homogeneousComponent t)

theorem matrixHomogeneous_apply {m k : Type*} (t : ℕ) (M : Matrix m k (MvPolynomial σ R))
    (i : m) (j : k) :
    matrixHomogeneous t M i j = MvPolynomial.homogeneousComponent t (M i j) := by
  rfl

/-- Definition 5 (`H_{\le t}[M]`): entrywise homogeneous part of degree at most `t` of a
polynomial matrix. -/
noncomputable def matrixHomogeneousLe {m k : Type*} (t : ℕ) (M : Matrix m k (MvPolynomial σ R)) :
    Matrix m k (MvPolynomial σ R) :=
  M.map (homogeneousLe t)

theorem matrixHomogeneousLe_apply {m k : Type*} (t : ℕ) (M : Matrix m k (MvPolynomial σ R))
    (i : m) (j : k) :
    matrixHomogeneousLe t M i j = homogeneousLe t (M i j) := by
  rfl

end HomogeneousComponents

/-! ### Definition 6: Homogeneous Set-Multilinear Components -/

section SetMultilinear

variable {d n : ℕ} {R : Type*} [CommSemiring R]

/-- A monomial exponent `e` on partitioned variables `Fin d × Fin n` is homogeneous set-multilinear
with respect to a subpartition `S ⊆ Fin d` if it contains exactly one variable from each block
`j ∈ S` and zero variables from blocks `j ∉ S`. -/
def IsSetMultilinearMonomial (S : Finset (Fin d)) (e : (Fin d × Fin n) →₀ ℕ) : Prop :=
  ∀ j : Fin d, ∑ k : Fin n, e (j, k) = if j ∈ S then 1 else 0

theorem isSetMultilinearMonomial_iff {S : Finset (Fin d)} {e : (Fin d × Fin n) →₀ ℕ} :
    IsSetMultilinearMonomial S e ↔
      ∀ j : Fin d, ∑ k : Fin n, e (j, k) = if j ∈ S then 1 else 0 := by
  rfl

instance instDecidablePredIsSetMultilinearMonomial (S : Finset (Fin d)) :
    DecidablePred (IsSetMultilinearMonomial (n := n) S) := fun e ↦
  decidable_of_iff (∀ j : Fin d, ∑ k : Fin n, e (j, k) = if j ∈ S then 1 else 0)
    isSetMultilinearMonomial_iff.symm

theorem IsSetMultilinearMonomial.degree_eq_card {S : Finset (Fin d)} {e : (Fin d × Fin n) →₀ ℕ}
    (he : IsSetMultilinearMonomial S e) :
    Finsupp.degree e = S.card := by
  have hsum : Finsupp.degree e = ∑ p : Fin d × Fin n, e p := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (by simp)
  rw [hsum, Fintype.sum_prod_type]
  have hhe : ∀ j : Fin d, ∑ k : Fin n, e (j, k) = if j ∈ S then 1 else 0 :=
    isSetMultilinearMonomial_iff.mp he
  simp_rw [hhe]
  simp

/-- A polynomial `f : MvPolynomial (Fin d × Fin n) R` is homogeneous set-multilinear with respect
to `S ⊆ Fin d` if every monomial in its support satisfies `IsSetMultilinearMonomial S`. -/
def IsSetMultilinear (S : Finset (Fin d)) (f : MvPolynomial (Fin d × Fin n) R) : Prop :=
  ∀ e ∈ f.support, IsSetMultilinearMonomial S e

theorem isSetMultilinear_iff {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin n) R} :
    IsSetMultilinear S f ↔ ∀ e ∈ f.support, IsSetMultilinearMonomial S e := by
  rfl

theorem IsSetMultilinear.isHomogeneous {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin n) R}
    (hf : IsSetMultilinear S f) : f.IsHomogeneous S.card := by
  intro e he
  have hdeg := (hf e (MvPolynomial.mem_support_iff.mpr he)).degree_eq_card
  simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply] using hdeg

theorem isSetMultilinear_zero (S : Finset (Fin d)) :
    IsSetMultilinear S (0 : MvPolynomial (Fin d × Fin n) R) := by
  intro e he
  simp at he

theorem IsSetMultilinear.add {S : Finset (Fin d)} {f g : MvPolynomial (Fin d × Fin n) R}
    (hf : IsSetMultilinear S f) (hg : IsSetMultilinear S g) :
    IsSetMultilinear S (f + g) := by
  intro e he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h | h
  · exact hf e h
  · exact hg e h

theorem IsSetMultilinear.smul {S : Finset (Fin d)} {f : MvPolynomial (Fin d × Fin n) R} (c : R)
    (hf : IsSetMultilinear S f) : IsSetMultilinear S (c • f) := by
  intro e he
  exact hf e (MvPolynomial.support_smul he)

private lemma coeff_setMultilinearSum (S : Finset (Fin d)) (p : MvPolynomial (Fin d × Fin n) R)
    (e : (Fin d × Fin n) →₀ ℕ) :
    (∑ x ∈ p.support.filter (IsSetMultilinearMonomial S),
      MvPolynomial.monomial x (p.coeff x)).coeff e =
      if IsSetMultilinearMonomial S e then p.coeff e else 0 := by
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : IsSetMultilinearMonomial S e
  · simp only [he, ↓reduceIte]
    by_cases hp : e ∈ p.support
    · rw [Finset.sum_eq_single e]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨hp, he⟩))
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hp).symm
      · intro b hb
        have hbe : b ≠ e := fun h ↦ hp (h ▸ (Finset.mem_filter.mp hb).1)
        simp [hbe]
  · simp only [he, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbe : b ≠ e := fun h ↦ he (h ▸ (Finset.mem_filter.mp hb).2)
    simp [hbe]

/-- Definition 6 (`H_S^{SM}[f]`): the homogeneous set-multilinear component of `f` corresponding
to subpartition `S ⊆ Fin d`. -/
noncomputable def setMultilinearComponent (S : Finset (Fin d)) :
    MvPolynomial (Fin d × Fin n) R →ₗ[R] MvPolynomial (Fin d × Fin n) R where
  toFun f := ∑ e ∈ f.support.filter (IsSetMultilinearMonomial S),
    MvPolynomial.monomial e (f.coeff e)
  map_add' f g := by
    ext e
    change (∑ x ∈ (f + g).support.filter (IsSetMultilinearMonomial S),
      MvPolynomial.monomial x ((f + g).coeff x)).coeff e =
      ((∑ x ∈ f.support.filter (IsSetMultilinearMonomial S),
        MvPolynomial.monomial x (f.coeff x)) +
      (∑ x ∈ g.support.filter (IsSetMultilinearMonomial S),
        MvPolynomial.monomial x (g.coeff x))).coeff e
    rw [coeff_setMultilinearSum, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    simp only [Finsupp.add_apply, coeff_setMultilinearSum]
    split_ifs <;> simp
  map_smul' c f := by
    ext e
    change (∑ x ∈ (c • f).support.filter (IsSetMultilinearMonomial S),
      MvPolynomial.monomial x ((c • f).coeff x)).coeff e =
      (c • ∑ x ∈ f.support.filter (IsSetMultilinearMonomial S),
        MvPolynomial.monomial x (f.coeff x)).coeff e
    rw [coeff_setMultilinearSum, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
      coeff_setMultilinearSum]
    split_ifs <;> simp

theorem coeff_setMultilinearComponent (S : Finset (Fin d))
    (f : MvPolynomial (Fin d × Fin n) R) (e : (Fin d × Fin n) →₀ ℕ) :
    (setMultilinearComponent S f).coeff e =
      if IsSetMultilinearMonomial S e then f.coeff e else 0 :=
  coeff_setMultilinearSum S f e

theorem isSetMultilinear_setMultilinearComponent (S : Finset (Fin d))
    (f : MvPolynomial (Fin d × Fin n) R) :
    IsSetMultilinear S (setMultilinearComponent S f) := by
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_setMultilinearComponent] at he
  by_contra hnot
  simp [hnot] at he

theorem setMultilinearComponent_eq_self {S : Finset (Fin d)}
    {f : MvPolynomial (Fin d × Fin n) R} (hf : IsSetMultilinear S f) :
    setMultilinearComponent S f = f := by
  ext e
  rw [coeff_setMultilinearComponent]
  split_ifs with he
  · rfl
  · by_contra hne
    exact he (hf e (MvPolynomial.mem_support_iff.mpr (Ne.symm hne)))

/-- Entrywise homogeneous set-multilinear component of a polynomial matrix. -/
noncomputable def matrixSetMultilinearComponent {m k : Type*} (S : Finset (Fin d))
    (M : Matrix m k (MvPolynomial (Fin d × Fin n) R)) :
    Matrix m k (MvPolynomial (Fin d × Fin n) R) :=
  M.map (setMultilinearComponent S)

theorem matrixSetMultilinearComponent_apply {m k : Type*} (S : Finset (Fin d))
    (M : Matrix m k (MvPolynomial (Fin d × Fin n) R)) (i : m) (j : k) :
    matrixSetMultilinearComponent S M i j = setMultilinearComponent S (M i j) := by
  rfl

end SetMultilinear

/-! ### Definition 8: Rank of a Set of Matrices and Symbolic Rank -/

section MatrixSetRank

variable {m k : ℕ} {σ F : Type*} [Field F]

/-- Definition 8 (`rank(ℳ) = max_{M ∈ ℳ} rank(M)`): maximum rank over `F` among matrices in a set
`ℳ ⊆ Mat_{m × k}(F)`. -/
noncomputable def matrixSetRank (ℳ : Set (Matrix (Fin m) (Fin k) F)) : ℕ :=
  sSup (Matrix.rank '' ℳ)

theorem bddAbove_rank_image (ℳ : Set (Matrix (Fin m) (Fin k) F)) :
    BddAbove (Matrix.rank '' ℳ) := by
  refine ⟨k, ?_⟩
  rintro _ ⟨M, _, rfl⟩
  exact (Matrix.rank_le_width M).trans (by simp)

theorem rank_le_matrixSetRank {ℳ : Set (Matrix (Fin m) (Fin k) F)}
    {M : Matrix (Fin m) (Fin k) F} (hM : M ∈ ℳ) :
    M.rank ≤ matrixSetRank ℳ :=
  le_csSup (bddAbove_rank_image ℳ) ⟨M, hM, rfl⟩

theorem matrixSetRank_le_iff {ℳ : Set (Matrix (Fin m) (Fin k) F)} {r : ℕ} :
    matrixSetRank ℳ ≤ r ↔ ∀ M ∈ ℳ, M.rank ≤ r := by
  constructor
  · intro h M hM
    exact (rank_le_matrixSetRank hM).trans h
  · intro h
    by_cases hne : (Matrix.rank '' ℳ).Nonempty
    · exact csSup_le hne (by rintro _ ⟨M, hM, rfl⟩; exact h M hM)
    · simp [matrixSetRank, Set.not_nonempty_iff_eq_empty.mp hne]

theorem exists_rank_eq_matrixSetRank {ℳ : Set (Matrix (Fin m) (Fin k) F)} (hne : ℳ.Nonempty) :
    ∃ M ∈ ℳ, M.rank = matrixSetRank ℳ := by
  have himg : (Matrix.rank '' ℳ).Nonempty := hne.image _
  have hmem : sSup (Matrix.rank '' ℳ) ∈ Matrix.rank '' ℳ :=
    Nat.sSup_mem himg (bddAbove_rank_image ℳ)
  rcases hmem with ⟨M, hM, hr⟩
  exact ⟨M, hM, hr⟩

theorem matrixSetRank_mono {ℳ₁ ℳ₂ : Set (Matrix (Fin m) (Fin k) F)} (h : ℳ₁ ⊆ ℳ₂) :
    matrixSetRank ℳ₁ ≤ matrixSetRank ℳ₂ :=
  matrixSetRank_le_iff.mpr fun _ hM ↦ rank_le_matrixSetRank (h hM)

/-- Symbolic rank of a polynomial matrix `M(x) ∈ Mat_{m × k}(F[x])` over the rational function
field `F(x) = FractionRing (MvPolynomial σ F)` (Section A.2). -/
noncomputable def symbolicRank (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))).rank

theorem symbolicRank_eq (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    symbolicRank M =
      (M.map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))).rank := by
  rfl

/-- Evaluation `M(a) ∈ Mat_{m × k}(F)` of a polynomial matrix `M(x)` at `a : σ → F`. -/
noncomputable def evalMatrix (a : σ → F) (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    Matrix (Fin m) (Fin k) F :=
  M.map (MvPolynomial.eval a)

theorem evalMatrix_apply (a : σ → F) (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F))
    (i : Fin m) (j : Fin k) :
    evalMatrix a M i j = MvPolynomial.eval a (M i j) := by
  rfl

end MatrixSetRank

/-! ### Definition 12: Coefficient Space of Polynomial Matrices and Vectors -/

section CoefficientSpace

variable {m k : ℕ} {σ F : Type*} [Field F]

/-- The matrix coefficient `M_e ∈ Mat_{m × k}(F)` of the monomial `x^e` in `M(x)`. -/
noncomputable def coeffMatrix (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) (e : σ →₀ ℕ) :
    Matrix (Fin m) (Fin k) F :=
  Matrix.of fun i j ↦ (M i j).coeff e

theorem coeffMatrix_apply (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) (e : σ →₀ ℕ)
    (i : Fin m) (j : Fin k) :
    coeffMatrix M e i j = (M i j).coeff e := by
  rfl

/-- Definition 12 (`𝒞(M(x))`): the coefficient space of a polynomial matrix `M(x)`, spanned over
`F` by all monomial coefficient matrices `M_e`. -/
noncomputable def coeffSpace (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    Submodule F (Matrix (Fin m) (Fin k) F) :=
  Submodule.span F (Set.range (coeffMatrix M))

theorem coeffSpace_eq (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    coeffSpace M = Submodule.span F (Set.range (coeffMatrix M)) := by
  rfl

theorem coeffMatrix_mem_coeffSpace (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) (e : σ →₀ ℕ) :
    coeffMatrix M e ∈ coeffSpace M :=
  Submodule.subset_span ⟨e, rfl⟩

/-- The vector coefficient `v_e ∈ F^m` of the monomial `x^e` in a vector of polynomials
`v(x) ∈ F[x]^m`. -/
noncomputable def vecCoeff (v : Fin m → MvPolynomial σ F) (e : σ →₀ ℕ) : Fin m → F :=
  fun i ↦ (v i).coeff e

theorem vecCoeff_apply (v : Fin m → MvPolynomial σ F) (e : σ →₀ ℕ) (i : Fin m) :
    vecCoeff v e i = (v i).coeff e := by
  rfl

/-- The coefficient space `𝒞(v(x)) ⊆ F^m` of a vector of polynomials `v(x) ∈ F[x]^m`. -/
noncomputable def vecCoeffSpace (v : Fin m → MvPolynomial σ F) : Submodule F (Fin m → F) :=
  Submodule.span F (Set.range (vecCoeff v))

theorem vecCoeffSpace_eq (v : Fin m → MvPolynomial σ F) :
    vecCoeffSpace v = Submodule.span F (Set.range (vecCoeff v)) := by
  rfl

theorem vecCoeff_mem_vecCoeffSpace (v : Fin m → MvPolynomial σ F) (e : σ →₀ ℕ) :
    vecCoeff v e ∈ vecCoeffSpace v :=
  Submodule.subset_span ⟨e, rfl⟩

/-- The subspace `span(U ⊗ V) ⊆ Mat_{m × k}(F)` spanned by outer products `u ⊗ v` with
`u ∈ U` and `v ∈ V` (Proposition 11). -/
def outerProdSpan (U : Submodule F (Fin m → F)) (V : Submodule F (Fin k → F)) :
    Submodule F (Matrix (Fin m) (Fin k) F) :=
  Submodule.span F {A | ∃ u ∈ U, ∃ v ∈ V, A = Matrix.vecMulVec u v}

theorem outerProdSpan_eq (U : Submodule F (Fin m → F)) (V : Submodule F (Fin k → F)) :
    outerProdSpan U V = Submodule.span F {A | ∃ u ∈ U, ∃ v ∈ V, A = Matrix.vecMulVec u v} := by
  rfl

theorem vecMulVec_mem_outerProdSpan {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {u : Fin m → F} {v : Fin k → F} (hu : u ∈ U) (hv : v ∈ V) :
    Matrix.vecMulVec u v ∈ outerProdSpan U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

end CoefficientSpace

/-! ### Definition 15: Set-Multilinear Rank -/

section SetMultilinearRank

variable {m d n : ℕ} {F : Type*} [Field F]

/-- `HasSetMultilinearDecomp M r` asserts that `M(x) ∈ Mat_m(F[x])` admits a set-multilinear
rank-`r` decomposition `M(x) = ∑_{i=1}^r f_i(x) ⊗ g_i(x)` where for each `i`, there is a
subpartition `S_i ⊆ Fin d` with `f_i` homogeneous set-multilinear for `S_i` and `g_i` homogeneous
set-multilinear for `S_iᶜ` (Definition 15). -/
def HasSetMultilinearDecomp (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F))
    (r : ℕ) : Prop :=
  ∃ (S : Fin r → Finset (Fin d))
    (f g : Fin r → Fin m → MvPolynomial (Fin d × Fin n) F),
    (∀ i a, IsSetMultilinear (S i) (f i a)) ∧
    (∀ i a, IsSetMultilinear (S i)ᶜ (g i a)) ∧
    M = ∑ i : Fin r, Matrix.vecMulVec (f i) (g i)

theorem hasSetMultilinearDecomp_iff
    {M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F)} {r : ℕ} :
    HasSetMultilinearDecomp M r ↔
      ∃ (S : Fin r → Finset (Fin d))
        (f g : Fin r → Fin m → MvPolynomial (Fin d × Fin n) F),
        (∀ i a, IsSetMultilinear (S i) (f i a)) ∧
        (∀ i a, IsSetMultilinear (S i)ᶜ (g i a)) ∧
        M = ∑ i : Fin r, Matrix.vecMulVec (f i) (g i) := by
  rfl

/-- Definition 15 (`sm-rank(M(x))`): the smallest `r : ℕ` for which `M(x)` has a set-multilinear
decomposition of length `r`. -/
noncomputable def smRank (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F)) : ℕ :=
  sInf {r : ℕ | HasSetMultilinearDecomp M r}

theorem smRank_le_of_hasSetMultilinearDecomp
    {M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F)} {r : ℕ}
    (h : HasSetMultilinearDecomp M r) : smRank M ≤ r :=
  Nat.sInf_le h

theorem hasSetMultilinearDecomp_smRank
    {M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin d × Fin n) F)}
    (h : ∃ r, HasSetMultilinearDecomp M r) : HasSetMultilinearDecomp M (smRank M) :=
  Nat.sInf_mem (show {r : ℕ | HasSetMultilinearDecomp M r}.Nonempty from h)

end SetMultilinearRank

end Papers.lipics_itcs_2018_1
