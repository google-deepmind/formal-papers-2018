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

public import Papers.lipics_itcs_2018_1.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Coefficient Spaces and Dimension Bounds

This module proves the basic properties of coefficient spaces of polynomial matrices and vectors
from Appendix A.3 of Efremenko, Garg, Oliveira, and Wigderson (ITCS 2018), *Barriers for Rank
Methods in Arithmetic Complexity*, together with the homogeneous degree dimension bound used for
Waring rank:

- Subadditivity of `coeffSpace` and `matrixSetRank` over sums of polynomial matrices.
- Outer-product containment `coeffSpace (f ⊗ g) ≤ outerProdSpan (vecCoeffSpace f)
  (vecCoeffSpace g)` and the corresponding rank bound.
- Proposition 13: `dim 𝒞(f) ≤ n ^ |S|` for homogeneous set-multilinear vectors `f` on subpartition
  `S`, and `dim 𝒞(f) ≤ n ^ d` for `S = Finset.univ`.
- Corollary 14: `rank 𝒞(f ⊗ g) ≤ min (n ^ |S_f|) (n ^ |S_g|)`.
- Homogeneous polynomial coefficient space bound `dim 𝒞(f) ≤ Nat.choose (n + k) k` and the
  resulting outer-product rank bound.
-/

public section

namespace Papers.lipics_itcs_2018_1

/-! ### Basic Coefficient Space and Matrix-Set Rank Properties -/

section BasicCoeffSpaces

theorem coeffMatrix_add {m k : ℕ} {σ F : Type*} [Field F]
    (M N : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) (e : σ →₀ ℕ) :
    coeffMatrix (M + N) e = coeffMatrix M e + coeffMatrix N e := by
  ext i j
  simp [coeffMatrix_apply]

theorem coeffMatrix_sum {ι : Type*} (s : Finset ι) {m k : ℕ} {σ F : Type*} [Field F]
    (M : ι → Matrix (Fin m) (Fin k) (MvPolynomial σ F)) (e : σ →₀ ℕ) :
    coeffMatrix (∑ i ∈ s, M i) e = ∑ i ∈ s, coeffMatrix (M i) e := by
  ext i j
  simp [coeffMatrix_apply, Matrix.sum_apply]

theorem coeffSpace_sum_le_iSup {ι : Type*} (s : Finset ι) {m k : ℕ} {σ F : Type*} [Field F]
    (M : ι → Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    coeffSpace (∑ i ∈ s, M i) ≤ ⨆ i ∈ s, coeffSpace (M i) := by
  rw [coeffSpace_eq, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  rw [coeffMatrix_sum]
  exact Submodule.sum_mem _ fun i hi ↦
    Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi (coeffMatrix_mem_coeffSpace (M i) e))

private lemma rank_add_le {m k : ℕ} {F : Type*} [Field F]
    (A B : Matrix (Fin m) (Fin k) F) :
    (A + B).rank ≤ A.rank + B.rank := by
  have hrange : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    have hmul : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [hmul]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono := Submodule.finrank_mono hrange
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank F (LinearMap.range (A + B).mulVecLin) ≤
    Module.finrank F (LinearMap.range A.mulVecLin) +
      Module.finrank F (LinearMap.range B.mulVecLin)
  omega

theorem matrixSetRank_sup_le {m k : ℕ} {F : Type*} [Field F]
    (ℳ₁ ℳ₂ : Submodule F (Matrix (Fin m) (Fin k) F)) :
    matrixSetRank ((ℳ₁ ⊔ ℳ₂ : Submodule F (Matrix (Fin m) (Fin k) F)) :
        Set (Matrix (Fin m) (Fin k) F)) ≤
      matrixSetRank (ℳ₁ : Set (Matrix (Fin m) (Fin k) F)) +
        matrixSetRank (ℳ₂ : Set (Matrix (Fin m) (Fin k) F)) := by
  rw [matrixSetRank_le_iff]
  intro M hM
  rcases Submodule.mem_sup.mp hM with ⟨A, hA, B, hB, rfl⟩
  exact (rank_add_le A B).trans
    (Nat.add_le_add (rank_le_matrixSetRank hA) (rank_le_matrixSetRank hB))

private lemma matrixSetRank_iSup_le {ι : Type*} (s : Finset ι) {m k : ℕ} {F : Type*} [Field F]
    (ℳ : ι → Submodule F (Matrix (Fin m) (Fin k) F)) :
    matrixSetRank ((⨆ i ∈ s, ℳ i : Submodule F (Matrix (Fin m) (Fin k) F)) :
        Set (Matrix (Fin m) (Fin k) F)) ≤
      ∑ i ∈ s, matrixSetRank (ℳ i : Set (Matrix (Fin m) (Fin k) F)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, matrixSetRank_le_iff]
    intro M hM
    have hzero : M = 0 := by
      simpa using hM
    simp [hzero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hiSup : (⨆ i ∈ insert a s, ℳ i) = ℳ a ⊔ ⨆ i ∈ s, ℳ i := by
      simp [iSup_or, iSup_sup_eq]
    rw [hiSup]
    exact (matrixSetRank_sup_le _ _).trans (Nat.add_le_add_left ih _)

theorem matrixSetRank_coeffSpace_sum_le {ι : Type*} (s : Finset ι) {m k : ℕ} {σ F : Type*}
    [Field F] (M : ι → Matrix (Fin m) (Fin k) (MvPolynomial σ F)) :
    matrixSetRank (coeffSpace (∑ i ∈ s, M i) : Set (Matrix (Fin m) (Fin k) F)) ≤
      ∑ i ∈ s, matrixSetRank (coeffSpace (M i) : Set (Matrix (Fin m) (Fin k) F)) :=
  (matrixSetRank_mono (coeffSpace_sum_le_iSup s M)).trans
    (matrixSetRank_iSup_le s fun i ↦ coeffSpace (M i))

theorem coeffSpace_vecMulVec_le {m k : ℕ} {σ F : Type*} [Field F]
    (f : Fin m → MvPolynomial σ F) (g : Fin k → MvPolynomial σ F) :
    coeffSpace (Matrix.vecMulVec f g) ≤ outerProdSpan (vecCoeffSpace f) (vecCoeffSpace g) := by
  classical
  rw [coeffSpace_eq, Submodule.span_le]
  rintro _ ⟨e, rfl⟩
  have hEq : coeffMatrix (Matrix.vecMulVec f g) e =
      ∑ x ∈ Finset.antidiagonal e, Matrix.vecMulVec (vecCoeff f x.1) (vecCoeff g x.2) := by
    ext i j
    simp [coeffMatrix_apply, Matrix.vecMulVec_apply, MvPolynomial.coeff_mul, Matrix.sum_apply,
      vecCoeff_apply]
  rw [hEq]
  exact Submodule.sum_mem _ fun x _ ↦
    vecMulVec_mem_outerProdSpan (vecCoeff_mem_vecCoeffSpace f x.1)
      (vecCoeff_mem_vecCoeffSpace g x.2)

private lemma range_mulVecLin_le_of_mem_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {A : Matrix (Fin m) (Fin k) F} (hA : A ∈ outerProdSpan U V) :
    LinearMap.range A.mulVecLin ≤ U := by
  rw [outerProdSpan_eq] at hA
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨u, hu, v, _, rfl⟩ _ ⟨x, rfl⟩
    have hmul : (Matrix.vecMulVec u v).mulVecLin x = (dotProduct v x) • u := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm,
        mul_comm]
    rw [hmul]
    exact U.smul_mem _ hu
  · rintro _ ⟨x, rfl⟩
    simp
  · rintro B C _ _ hB hC _ ⟨x, rfl⟩
    have hmul : (B + C).mulVecLin x = B.mulVecLin x + C.mulVecLin x := by
      simp
    rw [hmul]
    exact U.add_mem (hB ⟨x, rfl⟩) (hC ⟨x, rfl⟩)
  · rintro c B _ hB _ ⟨x, rfl⟩
    have hmul : (c • B).mulVecLin x = c • B.mulVecLin x := by
      simp
    rw [hmul]
    exact U.smul_mem c (hB ⟨x, rfl⟩)

private lemma transpose_mem_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {A : Matrix (Fin m) (Fin k) F} (hA : A ∈ outerProdSpan U V) :
    A.transpose ∈ outerProdSpan V U := by
  rw [outerProdSpan_eq] at hA
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    have htr : (Matrix.vecMulVec u v).transpose = Matrix.vecMulVec v u := by
      ext j i
      simp [Matrix.vecMulVec_apply, mul_comm]
    rw [htr]
    exact vecMulVec_mem_outerProdSpan hv hu
  · simp
  · intro B C _ _ hB hC
    rw [Matrix.transpose_add]
    exact Submodule.add_mem _ hB hC
  · intro c B _ hB
    rw [Matrix.transpose_smul]
    exact Submodule.smul_mem _ c hB

private lemma rank_le_finrank_left_of_mem_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {A : Matrix (Fin m) (Fin k) F} (hA : A ∈ outerProdSpan U V) :
    A.rank ≤ Module.finrank F U :=
  Submodule.finrank_mono (range_mulVecLin_le_of_mem_outerProdSpan hA)

private lemma rank_le_finrank_right_of_mem_outerProdSpan {m k : ℕ} {F : Type*} [Field F]
    {U : Submodule F (Fin m → F)} {V : Submodule F (Fin k → F)}
    {A : Matrix (Fin m) (Fin k) F} (hA : A ∈ outerProdSpan U V) :
    A.rank ≤ Module.finrank F V := by
  rw [← Matrix.rank_transpose]
  exact rank_le_finrank_left_of_mem_outerProdSpan (transpose_mem_outerProdSpan hA)

theorem matrixSetRank_coeffSpace_vecMulVec_le {m k : ℕ} {σ F : Type*} [Field F]
    (f : Fin m → MvPolynomial σ F) (g : Fin k → MvPolynomial σ F) :
    matrixSetRank (coeffSpace (Matrix.vecMulVec f g) : Set (Matrix (Fin m) (Fin k) F)) ≤
      min (Module.finrank F (vecCoeffSpace f)) (Module.finrank F (vecCoeffSpace g)) := by
  rw [matrixSetRank_le_iff]
  intro A hA
  have hmem := coeffSpace_vecMulVec_le f g hA
  exact le_min (rank_le_finrank_left_of_mem_outerProdSpan hmem)
    (rank_le_finrank_right_of_mem_outerProdSpan hmem)

end BasicCoeffSpaces

/-! ### Proposition 13 & Corollary 14: Set-Multilinear Coefficient Space Bounds -/

section SetMultilinearBounds

private noncomputable def setMultilinearMonomial {d n : ℕ} (S : Finset (Fin d))
    (φ : S → Fin n) : (Fin d × Fin n) →₀ ℕ :=
  ∑ j : S, Finsupp.single (j.1, φ j) 1

private lemma exists_setMultilinearMonomial_eq {d n : ℕ} {S : Finset (Fin d)}
    {e : (Fin d × Fin n) →₀ ℕ} (he : IsSetMultilinearMonomial S e) :
    ∃ φ : S → Fin n, setMultilinearMonomial S φ = e := by
  have hex : ∀ j : S, ∃ k : Fin n, e (j.1, k) ≠ 0 := by
    intro j
    have hsum : ∑ k : Fin n, e (j.1, k) = 1 := by
      simpa [j.2] using isSetMultilinearMonomial_iff.mp he j.1
    have hne : ∑ k : Fin n, e (j.1, k) ≠ 0 := by omega
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨k, hk⟩
  choose φ hφ using hex
  refine ⟨φ, ?_⟩
  ext ⟨j, k⟩
  have hsum_apply : ∀ s : Finset S,
      (∑ j' ∈ s, Finsupp.single (j'.1, φ j') (1 : ℕ)) (j, k) =
        ∑ j' ∈ s, (Finsupp.single (j'.1, φ j') (1 : ℕ)) (j, k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
  rw [setMultilinearMonomial, hsum_apply]
  by_cases hj : j ∈ S
  · have hsum : ∑ k' : Fin n, e (j, k') = 1 := by
      simpa [hj] using isSetMultilinearMonomial_iff.mp he j
    have hφ_eq : e (j, φ ⟨j, hj⟩) = 1 := by
      have hle : e (j, φ ⟨j, hj⟩) ≤ ∑ k' : Fin n, e (j, k') :=
        Finset.single_le_sum (f := fun k' ↦ e (j, k')) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      have hne : e (j, φ ⟨j, hj⟩) ≠ 0 := hφ ⟨j, hj⟩
      omega
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · by_cases hk : k = φ ⟨j, hj⟩
      · subst hk
        simp [hφ_eq]
      · have hpair : (j, k) ≠ (j, φ ⟨j, hj⟩) := fun h ↦ hk (Prod.mk.inj h).2
        change (Finsupp.single (j, φ ⟨j, hj⟩) 1) (j, k) = e (j, k)
        rw [Finsupp.single_eq_of_ne hpair]
        have hle : e (j, k) + e (j, φ ⟨j, hj⟩) ≤ ∑ k' : Fin n, e (j, k') := by
          have hsub : ({k, φ ⟨j, hj⟩} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le := Finset.sum_le_sum_of_subset hsub (f := fun k' ↦ e (j, k'))
          simpa [Finset.sum_pair hk] using hsum_le
        omega
    · intro j' _ hj'
      have hne : (j, k) ≠ (j'.1, φ j') := fun h ↦ hj' (Subtype.ext (Prod.mk.inj h).1.symm)
      exact Finsupp.single_eq_of_ne hne
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · have hsum : ∑ k' : Fin n, e (j, k') = 0 := by
      simpa [hj] using isSetMultilinearMonomial_iff.mp he j
    have he0 : e (j, k) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum) k (Finset.mem_univ _)
    rw [he0]
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hne : (j, k) ≠ (j'.1, φ j') := fun h ↦ hj ((Prod.mk.inj h).1.symm ▸ j'.2)
    exact Finsupp.single_eq_of_ne hne

private lemma finrank_span_range_le_card {ι V F : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype ι] (g : ι → V) :
    Module.finrank F (Submodule.span F (Set.range g)) ≤ Fintype.card ι := by
  classical
  calc Module.finrank F (Submodule.span F (Set.range g))
      ≤ (Set.range g).toFinset.card := finrank_span_le_card (Set.range g)
    _ = (Finset.univ.image g).card := by
        congr 1
        ext x
        simp
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = Fintype.card ι := Finset.card_univ

/-- Proposition 13 (general subpartition `S ⊆ Fin d`): if every entry of `f : Fin m → F[x]` is
homogeneous set-multilinear with respect to `S`, then `dim 𝒞(f) ≤ n ^ |S|`. -/
theorem finrank_vecCoeffSpace_setMultilinear_le {m d n : ℕ} {F : Type*} [Field F]
    (S : Finset (Fin d)) (f : Fin m → MvPolynomial (Fin d × Fin n) F)
    (hf : ∀ i, IsSetMultilinear S (f i)) :
    Module.finrank F (vecCoeffSpace f) ≤ n ^ S.card := by
  let g : (S → Fin n) → (Fin m → F) := fun φ ↦ vecCoeff f (setMultilinearMonomial S φ)
  have hle : vecCoeffSpace f ≤ Submodule.span F (Set.range g) := by
    rw [vecCoeffSpace_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    by_cases he : IsSetMultilinearMonomial S e
    · obtain ⟨φ, rfl⟩ := exists_setMultilinearMonomial_eq he
      exact Submodule.subset_span ⟨φ, rfl⟩
    · have hzero : vecCoeff f e = 0 := by
        ext i
        rw [vecCoeff_apply, Pi.zero_apply]
        by_contra hne
        exact he (isSetMultilinear_iff.mp (hf i) e (MvPolynomial.mem_support_iff.mpr hne))
      rw [hzero]
      exact Submodule.zero_mem _
  calc Module.finrank F (vecCoeffSpace f)
      ≤ Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (S → Fin n) := finrank_span_range_le_card g
    _ = n ^ S.card := by
        simp

/-- Proposition 13 (`S = Finset.univ`): if every entry of `f : Fin m → F[x]` is homogeneous
set-multilinear across all `d` variable blocks, then `dim 𝒞(f) ≤ n ^ d`. -/
theorem finrank_vecCoeffSpace_setMultilinear_univ_le {m d n : ℕ} {F : Type*} [Field F]
    (f : Fin m → MvPolynomial (Fin d × Fin n) F)
    (hf : ∀ i, IsSetMultilinear Finset.univ (f i)) :
    Module.finrank F (vecCoeffSpace f) ≤ n ^ d := by
  simpa using finrank_vecCoeffSpace_setMultilinear_le Finset.univ f hf

/-- Corollary 14: for homogeneous set-multilinear polynomial vectors `f` (on `S_f`) and `g` (on
`S_g`), `rank 𝒞(f ⊗ g) ≤ min (n ^ |S_f|) (n ^ |S_g|)`. -/
theorem matrixSetRank_coeffSpace_vecMulVec_setMultilinear_le {m d n : ℕ} {F : Type*} [Field F]
    (S_f S_g : Finset (Fin d)) (f g : Fin m → MvPolynomial (Fin d × Fin n) F)
    (hf : ∀ i, IsSetMultilinear S_f (f i)) (hg : ∀ i, IsSetMultilinear S_g (g i)) :
    matrixSetRank (coeffSpace (Matrix.vecMulVec f g) : Set (Matrix (Fin m) (Fin m) F)) ≤
      min (n ^ S_f.card) (n ^ S_g.card) :=
  (matrixSetRank_coeffSpace_vecMulVec_le f g).trans
    (min_le_min (finrank_vecCoeffSpace_setMultilinear_le S_f f hf)
      (finrank_vecCoeffSpace_setMultilinear_le S_g g hg))

end SetMultilinearBounds

/-! ### Homogeneous Polynomial Coefficient Space Bounds (for Waring Rank) -/

section HomogeneousBounds

/-- Dimension bound for the coefficient space of a vector of homogeneous degree-`k` polynomials in
`n + 1` variables: `dim 𝒞(f) ≤ Nat.choose (n + k) k`. -/
theorem finrank_vecCoeffSpace_homogeneous_le {m n k : ℕ} {F : Type*} [Field F]
    (f : Fin m → MvPolynomial (Fin (n + 1)) F) (hf : ∀ i, (f i).IsHomogeneous k) :
    Module.finrank F (vecCoeffSpace f) ≤ Nat.choose (n + k) k := by
  let g : Sym (Fin (n + 1)) k → (Fin m → F) := fun s ↦ vecCoeff f (Multiset.toFinsupp s.1)
  have hle : vecCoeffSpace f ≤ Submodule.span F (Set.range g) := by
    rw [vecCoeffSpace_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    by_cases hcard : e.toMultiset.card = k
    · refine Submodule.subset_span ⟨⟨e.toMultiset, hcard⟩, ?_⟩
      simp [g]
    · have hzero : vecCoeff f e = 0 := by
        ext i
        rw [vecCoeff_apply, Pi.zero_apply]
        by_contra hne
        have hdeg := hf i hne
        have hsum : e.toMultiset.card = k := by
          rw [Finsupp.card_toMultiset]
          simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
        exact hcard hsum
      rw [hzero]
      exact Submodule.zero_mem _
  calc Module.finrank F (vecCoeffSpace f)
      ≤ Module.finrank F (Submodule.span F (Set.range g)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Sym (Fin (n + 1)) k) := finrank_span_range_le_card g
    _ = Nat.choose (n + k) k := by
        rw [Sym.card_sym_eq_choose]
        simp

/-- Rank bound on the coefficient space of an outer product of homogeneous polynomial vectors of
degrees `k₁` and `k₂` in `n + 1` variables. -/
theorem matrixSetRank_coeffSpace_vecMulVec_homogeneous_le {m n k₁ k₂ : ℕ} {F : Type*} [Field F]
    (f g : Fin m → MvPolynomial (Fin (n + 1)) F)
    (hf : ∀ i, (f i).IsHomogeneous k₁) (hg : ∀ i, (g i).IsHomogeneous k₂) :
    matrixSetRank (coeffSpace (Matrix.vecMulVec f g) : Set (Matrix (Fin m) (Fin m) F)) ≤
      min (Nat.choose (n + k₁) k₁) (Nat.choose (n + k₂) k₂) :=
  (matrixSetRank_coeffSpace_vecMulVec_le f g).trans
    (min_le_min (finrank_vecCoeffSpace_homogeneous_le f hf)
      (finrank_vecCoeffSpace_homogeneous_le g hg))

end HomogeneousBounds

end Papers.lipics_itcs_2018_1
