module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Herzet, M. Diallo, P. Héas, "A
   Mathematical Characterization of the Performance of the 'Multi-Slice' Projector",
   arXiv:1805.03910v1 (submitted 2018-05-10), https://arxiv.org/abs/1805.03910v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03910.MultiSlice

import Papers.arxiv_1805_03910.Babuska

/-!
# Multi-Slice Gamma Lower Bound, Euclidean Realizations, and Example 1

This module formalizes the orthogonal-sensitivity lower bound under Riesz orthonormality, shared
Euclidean Hilbert-space realization builders, and the first comparative multi-slice vs.
Petrov–Galerkin example from Section 2 of Herzet, Diallo, and Héas
(`CRM_MSROM.tex`, `arXiv:1805.03910v1`, submitted 2018-05-10, lines 169–232), together with
a concrete Hilbert-space realization on `EuclideanSpace ℝ (Fin (2 * n))` for all `n ≥ 3`.

## Main declarations

* `Papers.arxiv_1805_03910.gammaConst_ge_sqrt_one_sub_sq_gramSingularValue`,
  `Papers.arxiv_1805_03910.gammaConst_eq_sqrt_one_sub_sq_gramSingularValue`: lower bound
  `√(1 - σ_n^2) ≤ γ` for `n ≤ m` when `v` and `rieszRep a z` are orthonormal, and exact equality
  when `m = n`.
* `Papers.arxiv_1805_03910.trueDist_eq_of_euclidean_profile`,
  `Papers.arxiv_1805_03910.orthonormal_z_and_isFullSVD_of_euclidean_profile`,
  `Papers.arxiv_1805_03910.petrovGalerkin_of_euclidean_profile`: Euclidean Hilbert-space
  realization builders matching prescribed subspace-distance and singular-value profiles on
  `EuclideanSpace ℝ (Fin (2 * n))`.
* `Papers.arxiv_1805_03910.ex1Eps`, `Papers.arxiv_1805_03910.ex1Sigma`,
  `Papers.arxiv_1805_03910.ex1_petrovGalerkin_error_le`,
  `Papers.arxiv_1805_03910.ex1_deltaBound_eq`, `Papers.arxiv_1805_03910.ex1_cutoffIndex_ge`,
  `Papers.arxiv_1805_03910.ex1_cutoffIndex_eq`,
  `Papers.arxiv_1805_03910.ex1_multiSlice_error_le`,
  `Papers.arxiv_1805_03910.ex1_hilbert_realization`: Example 1 profiles, repaired cutoff bounds,
  parametric comparison bounds, and concrete `EuclideanSpace ℝ (Fin (2 * n))` realization for all
  `n ≥ 3` and `0 < ε ≤ 1` showing `‖hStar - hPG‖ = 1` and `‖hStar - hMS‖ ≤ 3 * √ε`.

## Source correspondence

This module corresponds to `CRM_MSROM.tex` (`arXiv:1805.03910v1`, submitted 2018-05-10),
lines 169–232:
* Riesz-ONB specialization (`CRM_MSROM.tex:169, 215`):
  `Papers.arxiv_1805_03910.gammaConst_ge_sqrt_one_sub_sq_gramSingularValue`,
  `Papers.arxiv_1805_03910.gammaConst_eq_sqrt_one_sub_sq_gramSingularValue`.
* Example 1 (`CRM_MSROM.tex:179–232`, Eqs. (16)–(21)):
  `Papers.arxiv_1805_03910.ex1Eps`, `Papers.arxiv_1805_03910.ex1Sigma`,
  `Papers.arxiv_1805_03910.ex1_petrovGalerkin_error_le`,
  `Papers.arxiv_1805_03910.ex1_deltaBound_eq`, `Papers.arxiv_1805_03910.ex1_cutoffIndex_ge`,
  `Papers.arxiv_1805_03910.ex1_cutoffIndex_eq`,
  `Papers.arxiv_1805_03910.ex1_multiSlice_error_le`,
  `Papers.arxiv_1805_03910.ex1_hilbert_realization`.

## Formalization notes

* **Cutoff inequality direction in Example 1 (`CRM_MSROM.tex:215`)**: the text states that the
  cutoff index satisfies `ℓ ≤ n - 1` (in 1-based indexing). Because `ℓ` is the largest index whose
  tail weight reaches `4 γ^2 ε^2`, the inequality
  `σ_{n-1}^2 δ_{n-1}^2 + σ_n^2 δ_n^2 > 4 γ^2 ε^2` instead forces `ℓ ≥ n - 1`
  (`⟨n - 2, _⟩ ≤ knapsackCutoffIndex ...` in `0`-based indexing), which is the direction needed for
  the tail window `{ℓ, ..., n} ⊆ {n - 1, n}`.
-/

@[expose] public section

namespace Papers.arxiv_1805_03910

open scoped InnerProductSpace Matrix

/-! ### 1. Gamma Lower Bound and Equality under Riesz Orthonormality -/

section GammaBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma orthonormal_adaptedRiesz {m : ℕ} {a : H →L[ℝ] H →L[ℝ] ℝ} {z : Fin m → H}
    (hriesz : Orthonormal ℝ (rieszRep a z)) {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    Orthonormal ℝ (adaptedRiesz a z U) := by
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  rw [adaptedRiesz_def, adaptedRiesz_def, hriesz.inner_sum]
  have hgram : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  simpa only [conj_trivial, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrFun (congrFun hgram j₁) j₂

/-- Under Riesz and trial orthonormality with `0 < n ≤ m`, the orthogonal sensitivity constant
satisfies `Real.sqrt (1 - gramSingularValue a v z ⟨n - 1, _⟩ ^ 2) ≤ gammaConst a v z`. -/
theorem gammaConst_ge_sqrt_one_sub_sq_gramSingularValue {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z)) :
    Real.sqrt (1 - gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ^ 2) ≤
      gammaConst a v z := by
  let k₀ : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let σn : ℝ := gramSingularValue a v z k₀
  have hσn_nn : 0 ≤ σn := gramSingularValue_nonneg a v z k₀
  have hσn_le : σn ≤ 1 := gramSingularValue_le_one_of_orthonormal hv hriesz k₀
  by_cases hσ1 : σn = 1
  · rw [show gramSingularValue a v z k₀ = σn from rfl, hσ1, one_pow, sub_self, Real.sqrt_zero]
    exact gammaConst_nonneg a v z
  · have hσn_lt : σn < 1 := lt_of_le_of_ne hσn_le hσ1
    obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (gramMatrix a v z)
    let i₀ : Fin m := Fin.castLE hnm k₀
    let u : H := adaptedRiesz a z D.U i₀
    let Vn : Submodule ℝ H := nestedSubspace v (Fin.last n)
    let vStar : Fin n → H := adaptedBasisV v D.V
    have hu_norm : ‖u‖ = 1 := (orthonormal_adaptedRiesz hriesz hD.1).1 i₀
    have hvStar : Orthonormal ℝ vStar := orthonormal_adaptedBasisV hv hD.2.1
    have hp_eq : Vn.starProjection u = σn • vStar k₀ := by
      calc
        Vn.starProjection u = ∑ j : Fin n, ⟪vStar j, u⟫_ℝ • vStar j :=
          starProjection_adaptedBasisV hv hD.2.1 u
        _ = ⟪vStar k₀, u⟫_ℝ • vStar k₀ := by
          refine Finset.sum_eq_single k₀ (fun j _ hne ↦ ?_) (fun hk ↦ absurd (Finset.mem_univ _) hk)
          have hinner := inner_adaptedRiesz_adaptedBasisV hnm hD i₀ j
          rw [ite_eq_right (fun h ↦ hne (Fin.ext h.symm)), real_inner_comm] at hinner
          rw [hinner, zero_smul]
        _ = σn • vStar k₀ := by
          have hinner := inner_adaptedRiesz_adaptedBasisV hnm hD i₀ k₀
          rw [ite_eq_left (show (i₀ : ℕ) = (k₀ : ℕ) from rfl),
            ← gramSingularValue_eq_of_isFullSVD hnm hD k₀] at hinner
          rw [real_inner_comm, hinner]
    let p : H := Vn.starProjection u
    let h : H := u - p
    have hh_orth : h ∈ Vnᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have hph : ⟪p, h⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem Vn u) hh_orth
    have hp_sq : ‖p‖ ^ 2 = σn ^ 2 := by
      rw [show p = Vn.starProjection u from rfl, hp_eq, norm_smul, Real.norm_eq_abs,
        hvStar.1 k₀, mul_one, sq_abs]
    have hh_sq : ‖h‖ ^ 2 = 1 - σn ^ 2 := by
      have hpyth : ‖u‖ ^ 2 = ‖p‖ ^ 2 + ‖h‖ ^ 2 := by
        conv_lhs => rw [show u = p + h from by dsimp [h]; abel, norm_add_sq_real, hph]
        ring
      rw [hu_norm, one_pow, hp_sq] at hpyth; linarith
    have huh : ⟪u, h⟫_ℝ = 1 - σn ^ 2 := by
      conv_lhs => rw [show u = p + h from by dsimp [h]; abel, inner_add_left, hph, zero_add,
        real_inner_self_eq_norm_sq]
      exact hh_sq
    have hlow : (1 - σn ^ 2) ^ 2 ≤ ∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2 := by
      rw [← sum_inner_adaptedRiesz_sq a z hD.1 h, ← huh]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (⟪adaptedRiesz a z D.U i, h⟫_ℝ))
        (Finset.mem_univ i₀)
    have hup := sum_inner_rieszRep_sq_le_gammaConst_sq a v z hh_orth
    rw [hh_sq] at hup
    exact Real.sqrt_le_iff.mpr ⟨gammaConst_nonneg a v z, by nlinarith⟩

/-- When `m = n` with `0 < n` and both `v` and `rieszRep a z` are orthonormal, `gammaConst a v z`
equals `Real.sqrt (1 - gramSingularValue a v z ⟨n - 1, _⟩ ^ 2)`. -/
theorem gammaConst_eq_sqrt_one_sub_sq_gramSingularValue {m n : ℕ} (hn : 0 < n) (hm : m = n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z)) :
    gammaConst a v z =
      Real.sqrt (1 - gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ^ 2) := by
  subst hm
  refine le_antisymm ?_ (gammaConst_ge_sqrt_one_sub_sq_gramSingularValue hn le_rfl hv hriesz)
  let k₀ : Fin m := ⟨m - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let σ : Fin m → ℝ := gramSingularValue a v z
  have hσ_nn : ∀ j, 0 ≤ σ j := gramSingularValue_nonneg a v z
  have hσ_le : ∀ j, σ j ≤ 1 := fun j ↦ gramSingularValue_le_one_of_orthonormal hv hriesz j
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (gramMatrix a v z)
  let u : Fin m → H := adaptedRiesz a z D.U
  let vStar : Fin m → H := adaptedBasisV v D.V
  have hu_ortho : Orthonormal ℝ u := orthonormal_adaptedRiesz hriesz hD.1
  have hvStar_ortho : Orthonormal ℝ vStar := orthonormal_adaptedBasisV hv hD.2.1
  have huv : ∀ i j : Fin m, ⟪u i, vStar j⟫_ℝ = if i = j then σ j else 0 := fun i j ↦ by
    have h1 := inner_adaptedRiesz_adaptedBasisV le_rfl hD i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left (rfl : (i : ℕ) = (i : ℕ)),
        ← gramSingularValue_eq_of_isFullSVD le_rfl hD i] at h1
      simpa [u, vStar, σ] using h1
    · rw [ite_eq_right (fun h ↦ hij (Fin.ext h))] at h1; simp [u, vStar, hij, h1]
  let w : Fin m → H := fun j ↦ u j - σ j • vStar j
  have hww : ∀ i j : Fin m, ⟪w i, w j⟫_ℝ = if i = j then 1 - σ i ^ 2 else 0 := fun i j ↦ by
    have huv_ji : ⟪vStar i, u j⟫_ℝ = if i = j then σ j else 0 := by
      rw [real_inner_comm, huv j i]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      (orthonormal_iff_ite.mp hu_ortho) i j, (orthonormal_iff_ite.mp hvStar_ortho) i j, huv i j,
      huv_ji]
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]
  let I := {j : Fin m // σ j < 1}
  let wHat : I → H := fun j ↦ (Real.sqrt (1 - σ j.1 ^ 2))⁻¹ • w j.1
  have hwHat_ortho : Orthonormal ℝ wHat := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, hww i.1 j.1]
    by_cases hij : i = j
    · subst hij
      have hi_pos : 0 < 1 - σ i.1 ^ 2 := by have h0 := hσ_nn i.1; have h1 := i.2; nlinarith
      rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hi_pos.le, inv_mul_cancel₀ hi_pos.ne']
    · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [hij, hij']
  rw [gammaConst_def]
  refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
  rintro _ ⟨h, hh, rfl⟩
  have hvStar_inner : ∀ j : Fin m, ⟪vStar j, h⟫_ℝ = 0 := fun j ↦
    Submodule.inner_right_of_mem_orthogonal
      ((span_adaptedBasisV_eq v hD.2.1).symm ▸ Submodule.subset_span ⟨j, rfl⟩) hh.1
  have hterm_le : ∀ j : Fin m,
      ⟪u j, h⟫_ℝ ^ 2 ≤ if hj : σ j < 1 then (1 - σ k₀ ^ 2) * ⟪wHat ⟨j, hj⟩, h⟫_ℝ ^ 2 else 0 := by
    intro j
    have huw : ⟪u j, h⟫_ℝ = ⟪w j, h⟫_ℝ := by
      simp [w, inner_sub_left, real_inner_smul_left, hvStar_inner]
    rw [huw]
    split_ifs with hj
    · have h0 := hσ_nn j; have h0k := hσ_nn k₀
      have hpos : 0 < 1 - σ j ^ 2 := by nlinarith
      have hw_eq : w j = Real.sqrt (1 - σ j ^ 2) • wHat ⟨j, hj⟩ := by
        simp [wHat, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
      rw [hw_eq, real_inner_smul_left, mul_pow, Real.sq_sqrt hpos.le]
      have hk0_le : j ≤ k₀ := Nat.le_sub_one_of_lt j.isLt
      have hk0_mono := gramSingularValue_antitone a v z hk0_le
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · have hσj1 : σ j = 1 := le_antisymm (hσ_le j) (not_lt.mp hj)
      have hw0 : ‖w j‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hww j j, ite_eq_left rfl, hσj1, one_pow, sub_self]
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hw0), inner_zero_left, zero_pow two_ne_zero]
  have hsub_sum :
      (∑ j : Fin m, if hj : σ j < 1 then (1 - σ k₀ ^ 2) * ⟪wHat ⟨j, hj⟩, h⟫_ℝ ^ 2 else 0) =
        (1 - σ k₀ ^ 2) * ∑ j : I, ⟪wHat j, h⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]
    have hzero : ∀ j ∈ Finset.univ, j ∉ Finset.univ.filter (fun j : Fin m ↦ σ j < 1) →
        (if hj : σ j < 1 then (1 - σ k₀ ^ 2) * ⟪wHat ⟨j, hj⟩, h⟫_ℝ ^ 2 else 0) = 0 := by
      intro j _ hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact dite_eq_right hj
    rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin m ↦ σ j < 1) Finset.univ) hzero]
    exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ by rw [dite_eq_left (Finset.mem_filter.mp hj).2])
  have hbessel : ∑ j : I, ⟪wHat j, h⟫_ℝ ^ 2 ≤ 1 := by
    simpa only [Real.norm_eq_abs, sq_abs, hh.2, one_pow] using
      hwHat_ortho.sum_inner_products_le (s := Finset.univ) h
  have h0k := hσ_nn k₀; have h1k := hσ_le k₀
  have hk_nn : 0 ≤ 1 - σ k₀ ^ 2 := by nlinarith
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ j : Fin m, ⟪rieszRep a z j, h⟫_ℝ ^ 2
        = ∑ j : Fin m, ⟪u j, h⟫_ℝ ^ 2 := (sum_inner_adaptedRiesz_sq a z hD.1 h).symm
    _ ≤ (1 - σ k₀ ^ 2) * ∑ j : I, ⟪wHat j, h⟫_ℝ ^ 2 :=
          (Finset.sum_le_sum fun j _ ↦ hterm_le j).trans_eq hsub_sum
    _ ≤ 1 - σ k₀ ^ 2 := mul_le_of_le_one_right hk_nn hbessel

end GammaBounds

/-! ### 2. Shared Euclidean-Space and Summation Helpers -/

section EuclideanHelpers

private lemma fin_eq_sub_two {n : ℕ} (hn : 2 ≤ n) {ℓ : Fin n}
    (hge : (⟨n - 2, by omega⟩ : Fin n) ≤ ℓ) (hne : ℓ ≠ ⟨n - 1, by omega⟩) :
    ℓ = ⟨n - 2, by omega⟩ := by
  have hlt : ℓ.1 < n := ℓ.isLt
  have hge_val : n - 2 ≤ ℓ.1 := hge
  have hne_val : ℓ.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
  exact Fin.ext (show ℓ.1 = n - 2 by omega)

private lemma sum_tail_n_sub_two {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) :
    ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j, f j =
      f ⟨n - 2, by omega⟩ + f ⟨n - 1, by omega⟩ := by
  let k₂ : Fin n := ⟨n - 2, by omega⟩
  let k₁ : Fin n := ⟨n - 1, by omega⟩
  have hk_ne : k₂ ≠ k₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [k₂, k₁] at hv; omega
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ k₂ ≤ j) = {k₂, k₁} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.le_def]
    dsimp [k₂, k₁]; omega
  rw [hfilt, Finset.sum_pair hk_ne]

private lemma inner_euclideanSingle_fin {d : ℕ} (p q : Fin d) :
    ⟪(EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin d)),
      EuclideanSpace.single q 1⟫_ℝ = if p = q then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul, PiLp.single_apply]

private lemma inner_euclideanSingle_ne {d : ℕ} {p q : Fin d} (h : p.1 ≠ q.1) :
    ⟪(EuclideanSpace.single p (1 : ℝ) : EuclideanSpace ℝ (Fin d)),
      EuclideanSpace.single q 1⟫_ℝ = 0 := by
  rw [inner_euclideanSingle_fin, ite_eq_right (fun hpq ↦ h (congrArg Fin.val hpq))]

private lemma orthonormal_euclideanSingle {d : ℕ} :
    Orthonormal ℝ (fun i : Fin d ↦ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))) :=
  orthonormal_iff_ite.mpr inner_euclideanSingle_fin

private lemma sum_Ico_sub_add_top (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (g i - g (i + 1))) + g b = g a := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le hab with hlt | rfl
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab']; linarith [ih hab']
    · simp

private lemma sum_filter_le_sub_add_last {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (∑ j : Fin n with k.1 ≤ j.1, (f j.castSucc - f j.succ)) + f (Fin.last n) = f k := by
  let g : ℕ → ℝ := fun i ↦ if hi : i ≤ n then f ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  have hsum_eq :
      ∑ j : Fin n with k.1 ≤ j.1, (f j.castSucc - f j.succ) =
        ∑ i ∈ Finset.Ico k.1 n, (g i - g (i + 1)) := by
    refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_Ico.mp hi).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hi).1⟩, rfl⟩)
      (fun j _ ↦ by
        dsimp only [g]
        rw [dite_eq_left j.isLt.le, dite_eq_left (Nat.succ_le_of_lt j.isLt)]
        rfl)
  have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.isLt
  have htop : f (Fin.last n) = g n := by dsimp only [g]; rw [dite_eq_left le_rfl]; rfl
  have hstart : g k.1 = f k := by dsimp only [g]; rw [dite_eq_left hk_le]
  rw [hsum_eq, htop, sum_Ico_sub_add_top g hk_le, hstart]

/-- Realizes an antitone nonnegative distance profile `ε : Fin (n + 1) → ℝ` as `trueDist v hStar`
on `EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem trueDist_eq_of_euclidean_profile {n : ℕ} (hn : 0 < n) (ε : Fin (n + 1) → ℝ)
    (hε0 : ∀ k, 0 ≤ ε k) (hε_anti : Antitone ε) :
    let e : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) := fun i ↦ EuclideanSpace.single i 1
    let v : Fin n → EuclideanSpace ℝ (Fin (2 * n)) := fun j ↦ e ⟨j.1, by omega⟩
    let hStar : EuclideanSpace ℝ (Fin (2 * n)) :=
      (∑ j : Fin n, Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) • e ⟨j.1, by omega⟩) +
        ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩
    Orthonormal ℝ v ∧ trueDist v hStar = ε := by
  intro e v hStar
  have he_ortho : Orthonormal ℝ e := orthonormal_euclideanSingle
  have hv_ortho : Orthonormal ℝ v := he_ortho.comp (fun j : Fin n ↦ ⟨j.1, by omega⟩)
    fun _ _ heq ↦ Fin.ext (Fin.mk.inj heq)
  refine ⟨hv_ortho, funext fun k ↦ ?_⟩
  have hdiff_nn : ∀ j : Fin n, 0 ≤ ε j.castSucc ^ 2 - ε j.succ ^ 2 := fun j ↦ by
    have hle := hε_anti (Fin.castSucc_le_succ j); have h0 := hε0 j.succ; nlinarith
  have hv_inner : ∀ j : Fin n, ⟪v j, hStar⟫_ℝ = Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) := by
    intro j
    simp only [hStar, inner_add_right, inner_sum, real_inner_smul_right]
    rw [show v j = e ⟨j.1, by omega⟩ from rfl, inner_euclideanSingle_ne (by dsimp; omega),
      mul_zero, add_zero]
    calc
      ∑ p : Fin n, Real.sqrt (ε p.castSucc ^ 2 - ε p.succ ^ 2) *
          ⟪e ⟨j.1, by omega⟩, e ⟨p.1, by omega⟩⟫_ℝ
          = Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) *
              ⟪e ⟨j.1, by omega⟩, e ⟨j.1, by omega⟩⟫_ℝ := by
            refine Finset.sum_eq_single j (fun p _ hp ↦ ?_)
              (fun hm ↦ absurd (Finset.mem_univ j) hm)
            have hne : (⟨j.1, by omega⟩ : Fin (2 * n)).1 ≠ (⟨p.1, by omega⟩ : Fin (2 * n)).1 :=
              fun h ↦ hp (Fin.ext h.symm)
            dsimp only [e]
            rw [inner_euclideanSingle_ne hne, mul_zero]
      _ = Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) := by
            rw [inner_euclideanSingle_fin, ite_eq_left rfl, mul_one]
  let Vn := nestedSubspace v (Fin.last n)
  have hp_mem :
      (∑ j : Fin n, Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) • e ⟨j.1, by omega⟩) ∈ Vn := by
    rw [show Vn = nestedSubspace v (Fin.last n) from rfl, nestedSubspace_last]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrem_orth : ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ ∈ Vnᗮ := by
    rw [show Vn = nestedSubspace v (Fin.last n) from rfl, nestedSubspace_last,
      Submodule.mem_orthogonal]
    refine fun y hy ↦ Submodule.span_induction (fun u hu ↦ ?_) (inner_zero_left _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun _ _ _ hy ↦ by rw [inner_smul_left, hy, mul_zero]) hy
    rcases hu with ⟨j, rfl⟩
    rw [real_inner_smul_right, show v j = e ⟨j.1, by omega⟩ from rfl,
      inner_euclideanSingle_ne (by dsimp; omega), mul_zero]
  have hrem_eq : Vnᗮ.starProjection hStar = ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hrem_orth fun w hw ↦ ?_
    have hdiff : hStar - ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ =
        ∑ j : Fin n, Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) • e ⟨j.1, by omega⟩ := by
      dsimp [hStar]; abel
    rw [hdiff]
    exact Submodule.inner_right_of_mem_orthogonal hp_mem hw
  have hrem_sq : ‖Vnᗮ.starProjection hStar‖ ^ 2 = ε (Fin.last n) ^ 2 := by
    rw [hrem_eq, norm_smul, Real.norm_eq_abs, he_ortho.1 _, mul_one, sq_abs]
  have hsq : trueDist v hStar k ^ 2 = ε k ^ 2 := by
    rw [trueDist_def, infDist_nestedSubspace_sq hv_ortho k hStar, hrem_sq]
    simp_rw [hv_inner, fun j ↦ Real.sq_sqrt (hdiff_nn j)]
    exact sum_filter_le_sub_add_last (fun m ↦ ε m ^ 2) k
  exact (sq_eq_sq₀ (trueDist_nonneg v hStar k) (hε0 k)).mp hsq

/-- Realizes a singular-value profile `σ` and orthogonal matrix `X` as a full SVD of
`gramMatrix (innerSL ℝ) v z` on `EuclideanSpace ℝ (Fin (2 * n))`. -/
theorem orthonormal_z_and_isFullSVD_of_euclidean_profile {n : ℕ} (hn : 0 < n)
    (σ : Fin n → ℝ) (hσ0 : ∀ j, 0 ≤ σ j) (hσ1 : ∀ j, σ j ≤ 1) (hσ_anti : Antitone σ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (z : Fin n → EuclideanSpace ℝ (Fin (2 * n)))
    (hz_def : ∀ j : Fin n, z j =
      σ j • adaptedBasisV (fun p : Fin n ↦ EuclideanSpace.single ⟨p.1, by omega⟩ 1) X j +
        Real.sqrt (1 - σ j ^ 2) • EuclideanSpace.single ⟨n + j.1, by omega⟩ 1) :
    let e : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) := fun i ↦ EuclideanSpace.single i 1
    let a := (innerSL ℝ : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
    let v : Fin n → EuclideanSpace ℝ (Fin (2 * n)) := fun j ↦ e ⟨j.1, by omega⟩
    let D : Matrix.FullSVD n n := ⟨1, σ ∘ Fin.cast (min_self n), X⟩
    Orthonormal ℝ z ∧ Orthonormal ℝ (rieszRep a z) ∧
      D.IsFullSVD (gramMatrix a v z) ∧ ∀ j : Fin n, gramSingularValue a v z j = σ j := by
  intro e a v D
  have he_ortho : Orthonormal ℝ e := orthonormal_euclideanSingle
  have hv_ortho : Orthonormal ℝ v := he_ortho.comp (fun j : Fin n ↦ ⟨j.1, by omega⟩)
    fun _ _ heq ↦ Fin.ext (Fin.mk.inj heq)
  have hvStar_ortho : Orthonormal ℝ (adaptedBasisV v X) := orthonormal_adaptedBasisV hv_ortho hX
  have hvStar_orth_e : ∀ i j : Fin n,
      ⟪adaptedBasisV v X i, e ⟨n + j.1, by omega⟩⟫_ℝ = 0 := fun i j ↦ by
    rw [inner_adaptedBasisV_left]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [show v p = e ⟨p.1, by omega⟩ from rfl, inner_euclideanSingle_ne (by dsimp; omega),
      mul_zero]
  have hz_ortho : Orthonormal ℝ z := by
    rw [orthonormal_iff_ite]
    intro i j
    have he_ij : ⟪e ⟨n + i.1, by omega⟩, e ⟨n + j.1, by omega⟩⟫_ℝ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, inner_euclideanSingle_fin, ite_eq_left rfl]
      · rw [ite_eq_right hij, inner_euclideanSingle_ne (by dsimp; intro h; apply hij; ext; omega)]
    have hv_ij := (orthonormal_iff_ite.mp hvStar_ortho) i j
    have he_orth_vStar : ∀ p q : Fin n, ⟪e ⟨n + p.1, by omega⟩, adaptedBasisV v X q⟫_ℝ = 0 :=
      fun p q ↦ by rw [real_inner_comm]; exact hvStar_orth_e q p
    simp only [hz_def, show (fun p : Fin n ↦ EuclideanSpace.single ⟨p.1, by omega⟩ (1 : ℝ)) = v
        from rfl,
      show ∀ j : Fin n, (EuclideanSpace.single ⟨n + j.1, by omega⟩ (1 : ℝ)) = e ⟨n + j.1, by omega⟩
        from fun _ ↦ rfl,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hvStar_orth_e, he_orth_vStar, hv_ij, he_ij, mul_zero, add_zero, zero_add]
    by_cases hij : i = j
    · subst hij
      have h0 := hσ0 i; have h1 := hσ1 i; have hnn : 0 ≤ 1 - σ i ^ 2 := by nlinarith
      simp only [↓reduceIte, mul_one]; rw [Real.mul_self_sqrt hnn]; ring
    · simp [hij]
  have hriesz_eq : rieszRep a z = z := funext fun i ↦ ext_inner_right ℝ fun y ↦ by
    rw [inner_rieszRep_left]; change ⟪y, z i⟫_ℝ = ⟪z i, y⟫_ℝ; exact real_inner_comm (z i) y
  have hriesz_ortho : Orthonormal ℝ (rieszRep a z) := by rw [hriesz_eq]; exact hz_ortho
  have hgram : gramMatrix a v z = D.eval := by
    ext i j
    rw [gramMatrix_apply, hriesz_eq]
    have he_orth_v : ⟪e ⟨n + i.1, by omega⟩, v j⟫_ℝ = 0 := by
      rw [show v j = e ⟨j.1, by omega⟩ from rfl, inner_euclideanSingle_ne (by dsimp; omega)]
    have hvStar_v : ⟪adaptedBasisV v X i, v j⟫_ℝ = X j i := by
      rw [inner_adaptedBasisV_left]
      calc
        ∑ p : Fin n, X p i * ⟪v p, v j⟫_ℝ = X j i * ⟪v j, v j⟫_ℝ := by
          refine Finset.sum_eq_single j (fun p _ hp ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ j) hm)
          have hne : (⟨p.1, by omega⟩ : Fin (2 * n)).1 ≠ (⟨j.1, by omega⟩ : Fin (2 * n)).1 :=
            fun h ↦ hp (Fin.ext h)
          dsimp only [v, e]
          rw [inner_euclideanSingle_ne hne, mul_zero]
        _ = X j i := by
          dsimp only [v, e]
          rw [inner_euclideanSingle_fin, ite_eq_left rfl, mul_one]
    rw [hz_def i]
    simp only [show (fun p : Fin n ↦ EuclideanSpace.single ⟨p.1, by omega⟩ (1 : ℝ)) = v from rfl,
      show (EuclideanSpace.single ⟨n + i.1, by omega⟩ (1 : ℝ)) = e ⟨n + i.1, by omega⟩ from rfl,
      inner_add_left, real_inner_smul_left, hvStar_v, he_orth_v, mul_zero, add_zero]
    rw [Matrix.FullSVD.eval_def, Matrix.one_mul, Matrix.mul_apply]
    symm
    calc
      ∑ k : Fin n, D.sigmaMatrix i k * D.Vᵀ k j = D.sigmaMatrix i i * D.Vᵀ i j := by
        refine Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ i) hm)
        simp [D, Matrix.FullSVD.sigmaMatrix_apply, show i.1 ≠ k.1 from fun h ↦ hk (Fin.ext h.symm)]
      _ = σ i * X j i := by
        simp only [D, Matrix.FullSVD.sigmaMatrix_apply, Matrix.transpose_apply,
          Function.comp_apply]
        rfl
  have hD : D.IsFullSVD (gramMatrix a v z) :=
    (Matrix.FullSVD.isFullSVD_iff D (gramMatrix a v z)).mpr
      ⟨OneMemClass.one_mem _, hX, fun k ↦ hσ0 _, hσ_anti.comp_monotone fun _ _ h ↦ h, hgram⟩
  have hσ_eq : ∀ j : Fin n, gramSingularValue a v z j = σ j := fun j ↦ by
    rw [gramSingularValue_eq_of_isFullSVD le_rfl hD j]; rfl
  exact ⟨hz_ortho, hriesz_ortho, hD, hσ_eq⟩

/-- Constructs the explicit Petrov–Galerkin solution and computes its exact error
`ε (Fin.last n) / σ kLast` in the Euclidean profile realization. -/
theorem petrovGalerkin_of_euclidean_profile {n : ℕ} (hn : 0 < n) (ε : Fin (n + 1) → ℝ)
    (hε0 : ∀ k, 0 ≤ ε k) (σ : Fin n → ℝ) (hσ_pos : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (z : Fin n → EuclideanSpace ℝ (Fin (2 * n)))
    (hz_def : ∀ j : Fin n, z j =
      σ j • adaptedBasisV (fun p : Fin n ↦ EuclideanSpace.single ⟨p.1, by omega⟩ 1) X j +
        Real.sqrt (1 - σ j ^ 2) • EuclideanSpace.single ⟨n + j.1, by omega⟩ 1)
    (hStar : EuclideanSpace ℝ (Fin (2 * n)))
    (hStar_def : hStar =
      (∑ j : Fin n,
        Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) •
          EuclideanSpace.single ⟨j.1, by omega⟩ 1) +
        ε (Fin.last n) • EuclideanSpace.single ⟨2 * n - 1, by omega⟩ 1) :
    let e : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n)) := fun i ↦ EuclideanSpace.single i 1
    let a := (innerSL ℝ : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ)
    let v : Fin n → EuclideanSpace ℝ (Fin (2 * n)) := fun j ↦ e ⟨j.1, by omega⟩
    let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    let hPG : EuclideanSpace ℝ (Fin (2 * n)) :=
      (nestedSubspace v (Fin.last n)).starProjection hStar +
        (ε (Fin.last n) * Real.sqrt (1 - σ kLast ^ 2) / σ kLast) • adaptedBasisV v X kLast
    IsPetrovGalerkinSol a (a hStar) (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last n)) hPG ∧ ‖hStar - hPG‖ = ε (Fin.last n) / σ kLast := by
  intro e a v kLast hPG
  have he_ortho : Orthonormal ℝ e := orthonormal_euclideanSingle
  have hv_ortho : Orthonormal ℝ v := he_ortho.comp (fun j : Fin n ↦ ⟨j.1, by omega⟩)
    fun _ _ heq ↦ Fin.ext (Fin.mk.inj heq)
  have hvStar_ortho : Orthonormal ℝ (adaptedBasisV v X) := orthonormal_adaptedBasisV hv_ortho hX
  let Vn := nestedSubspace v (Fin.last n)
  let pStar := Vn.starProjection hStar
  have hvStar_mem : adaptedBasisV v X kLast ∈ Vn := by
    rw [show Vn = nestedSubspace v (Fin.last n) from rfl, ← span_adaptedBasisV_eq v hX]
    exact Submodule.subset_span ⟨kLast, rfl⟩
  have hPG_mem : hPG ∈ Vn :=
    Vn.add_mem (Submodule.starProjection_apply_mem Vn hStar) (Vn.smul_mem _ hvStar_mem)
  have hpStar_eq : pStar =
      ∑ j : Fin n, Real.sqrt (ε j.castSucc ^ 2 - ε j.succ ^ 2) • e ⟨j.1, by omega⟩ := by
    change Vn.starProjection hStar = _
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Vn) ?_ fun w hw ↦ ?_
    · rw [show Vn = nestedSubspace v (Fin.last n) from rfl, nestedSubspace_last]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [show hStar - _ = ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ from by rw [hStar_def]; abel,
        show Vn = nestedSubspace v (Fin.last n) from rfl, nestedSubspace_last] at *
      refine Submodule.span_induction (fun u hu ↦ ?_) (inner_zero_right _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
        (fun _ _ _ hy ↦ by rw [inner_smul_right, hy, mul_zero]) hw
      rcases hu with ⟨j, rfl⟩
      rw [real_inner_smul_left, show v j = e ⟨j.1, by omega⟩ from rfl,
        inner_euclideanSingle_ne (by dsimp; omega), mul_zero]
  have hdiff_star : hStar - pStar = ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ := by
    rw [hpStar_eq, hStar_def]; abel
  let c : ℝ := ε (Fin.last n) * Real.sqrt (1 - σ kLast ^ 2) / σ kLast
  have hPG_sub_star : hPG - hStar =
      c • adaptedBasisV v X kLast - ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ := by
    rw [show hPG - hStar = (hPG - pStar) - (hStar - pStar) from by abel, hdiff_star]
    dsimp [hPG, pStar, c]; abel
  have he_orth_v : ∀ i : Fin n, ⟪e ⟨2 * n - 1, by omega⟩, adaptedBasisV v X i⟫_ℝ = 0 := fun i ↦ by
    rw [inner_adaptedBasisV_right]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [show v p = e ⟨p.1, by omega⟩ from rfl, inner_euclideanSingle_ne (by dsimp; omega),
        mul_zero]
  have hPG_test : ∀ i : Fin n, ⟪hPG - hStar, z i⟫_ℝ = 0 := by
    intro i
    rw [hPG_sub_star, inner_sub_left]
    have hv_e : ⟪adaptedBasisV v X kLast, e ⟨n + i.1, by omega⟩⟫_ℝ = 0 := by
      rw [inner_adaptedBasisV_left]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [show v p = e ⟨p.1, by omega⟩ from rfl, inner_euclideanSingle_ne (by dsimp; omega),
          mul_zero]
    have hv_v := (orthonormal_iff_ite.mp hvStar_ortho) kLast i
    have he_e : ⟪e ⟨2 * n - 1, by omega⟩, e ⟨n + i.1, by omega⟩⟫_ℝ =
        if kLast = i then 1 else 0 := by
      by_cases hik : kLast = i
      · subst hik
        have hidx : (⟨2 * n - 1, by omega⟩ : Fin (2 * n)) = ⟨n + kLast.1, by omega⟩ := by
          ext; dsimp [kLast]; omega
        rw [ite_eq_left rfl, inner_euclideanSingle_fin, ite_eq_left hidx]
      · have hi := i.isLt
        have hne_val : n - 1 ≠ i.1 := fun h ↦ hik (Fin.ext h)
        rw [ite_eq_right hik, inner_euclideanSingle_ne (by dsimp [kLast] at hne_val ⊢; omega)]
    rw [hz_def i]
    simp only [show (fun p : Fin n ↦ EuclideanSpace.single ⟨p.1, by omega⟩ (1 : ℝ)) = v from rfl,
      show (EuclideanSpace.single ⟨n + i.1, by omega⟩ (1 : ℝ)) = e ⟨n + i.1, by omega⟩ from rfl,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, hv_e, he_orth_v, hv_v, he_e,
      mul_zero, add_zero, zero_add]
    by_cases hik : kLast = i
    · subst hik; simp only [↓reduceIte, mul_one, c]; field_simp [(hσ_pos kLast).ne']; ring
    · simp only [hik, ↓reduceIte, mul_zero, sub_self]
  have hPG_sol : IsPetrovGalerkinSol a (a hStar) Vn (nestedSubspace z (Fin.last n)) hPG := by
    rw [isPetrovGalerkinSol_iff]
    refine ⟨hPG_mem, fun w hw ↦ ?_⟩
    rw [nestedSubspace_last] at hw
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
      (fun _ _ _ hy ↦ by simp only [map_smul, smul_eq_mul, hy]) hw
    rcases hu with ⟨i, rfl⟩
    have h0 := hPG_test i
    change a (hPG - hStar) (z i) = 0 at h0
    rw [map_sub, sub_apply, sub_eq_zero] at h0; exact h0
  have hnorm_err : ‖hStar - hPG‖ = ε (Fin.last n) / σ kLast := by
    have hsplit : hStar - hPG = ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ -
        c • adaptedBasisV v X kLast := by
      rw [show hStar - hPG = -(hPG - hStar) from by abel, hPG_sub_star]; abel
    have horth : ⟪ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩, c • adaptedBasisV v X kLast⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, he_orth_v kLast, mul_zero, mul_zero]
    have hsq : ‖hStar - hPG‖ ^ 2 = (ε (Fin.last n) / σ kLast) ^ 2 := by
      rw [hsplit, norm_sub_sq_real, horth, mul_zero, sub_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, he_ortho.1 _, hvStar_ortho.1 _, mul_one, mul_one,
        sq_abs, sq_abs]
      have h0 := (hσ_pos kLast).le; have h1 := hσ1 kLast
      have hnn : 0 ≤ 1 - σ kLast ^ 2 := by nlinarith
      dsimp [c]; rw [div_pow, mul_pow, Real.sq_sqrt hnn]; field_simp [(hσ_pos kLast).ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (hε0 (Fin.last n)) (hσ_pos kLast).le)).mp hsq
  exact ⟨hPG_sol, hnorm_err⟩

end EuclideanHelpers

/-! ### 3. First Comparative Profile Family -/

section Example1

/-- Subspace distance profile `ex1Eps n ε` (`1` for `k ≤ n - 3`, `√ε` for `k = n - 2, n - 1`,
and `ε` for `k = n`). -/
noncomputable def ex1Eps (n : ℕ) (ε : ℝ) (k : Fin (n + 1)) : ℝ :=
  if k.1 + 3 ≤ n then 1 else if k.1 < n then Real.sqrt ε else ε

/-- Definitional expansion of `Papers.arxiv_1805_03910.ex1Eps`. -/
theorem ex1Eps_def (n : ℕ) (ε : ℝ) (k : Fin (n + 1)) :
    ex1Eps n ε k = if k.1 + 3 ≤ n then 1 else if k.1 < n then Real.sqrt ε else ε :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.ex1Eps` whenever `0 ≤ ε`. -/
theorem ex1Eps_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (k : Fin (n + 1)) : 0 ≤ ex1Eps n ε k := by
  rw [ex1Eps_def]; split_ifs <;> positivity

/-- Monotone nonincrease of `Papers.arxiv_1805_03910.ex1Eps` whenever `0 ≤ ε ≤ 1`. -/
theorem ex1Eps_antitone (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Antitone (ex1Eps n ε) := by
  intro a b hab
  have hsqrt1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hle_sqrt : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [ex1Eps_def, ex1Eps_def]
  split_ifs <;> first
    | exact le_rfl | exact hsqrt1 | exact hε1 | exact hle_sqrt
    | (exfalso; have : a.1 ≤ b.1 := hab; omega)

/-- Value of `Papers.arxiv_1805_03910.ex1Eps` at `Fin.last n`. -/
@[simp, grind =]
theorem ex1Eps_last (n : ℕ) (ε : ℝ) : ex1Eps n ε (Fin.last n) = ε := by
  rw [ex1Eps_def, Fin.val_last]; simp

/-- Gram singular-value profile `ex1Sigma n ε` (`1` for `j ≤ n - 4`, `√ε` for
`j = n - 3, n - 2`, and `ε` for `j = n - 1`). -/
noncomputable def ex1Sigma (n : ℕ) (ε : ℝ) (j : Fin n) : ℝ :=
  if j.1 + 4 ≤ n then 1 else if j.1 + 1 < n then Real.sqrt ε else ε

/-- Definitional expansion of `Papers.arxiv_1805_03910.ex1Sigma`. -/
theorem ex1Sigma_def (n : ℕ) (ε : ℝ) (j : Fin n) :
    ex1Sigma n ε j = if j.1 + 4 ≤ n then 1 else if j.1 + 1 < n then Real.sqrt ε else ε :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.ex1Sigma` whenever `0 ≤ ε`. -/
theorem ex1Sigma_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin n) : 0 ≤ ex1Sigma n ε j := by
  rw [ex1Sigma_def]; split_ifs <;> positivity

/-- Strict positivity of `Papers.arxiv_1805_03910.ex1Sigma` whenever `0 < ε`. -/
theorem ex1Sigma_pos (n : ℕ) {ε : ℝ} (hε : 0 < ε) (j : Fin n) : 0 < ex1Sigma n ε j := by
  rw [ex1Sigma_def]; split_ifs <;> positivity

/-- Monotone nonincrease of `Papers.arxiv_1805_03910.ex1Sigma` whenever `0 ≤ ε ≤ 1`. -/
theorem ex1Sigma_antitone (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Antitone (ex1Sigma n ε) := by
  intro a b hab
  have hsqrt1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hle_sqrt : ε ≤ Real.sqrt ε := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [ex1Sigma_def, ex1Sigma_def]
  split_ifs <;> first
    | exact le_rfl | exact hsqrt1 | exact hε1 | exact hle_sqrt
    | (exfalso; have : a.1 ≤ b.1 := hab; omega)

/-- Coordinate box bound for `ex1Eps` with identity adapted right matrix `X = 1`:
`deltaBound 1 (ex1Eps n ε) (ex1Eps n ε) j = 2 * ex1Eps n ε j.castSucc`. -/
theorem ex1_deltaBound_eq (n : ℕ) (ε : ℝ) (j : Fin n) :
    deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j =
      2 * ex1Eps n ε j.castSucc := by
  rw [deltaBound_def, Finset.sum_eq_single j]
  · simp only [Matrix.one_apply_eq, abs_one, one_mul]; ring
  · intro k _ hne; simp [Matrix.one_apply_ne hne]
  · intro hm; exact absurd (Finset.mem_univ j) hm

private lemma ex1_tail_n_sub_two {n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
        ex1Sigma n ε j ^ 2 *
          deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2 =
      4 * ε ^ 2 + 4 * ε ^ 3 := by
  rw [sum_tail_n_sub_two (by omega), ex1_deltaBound_eq, ex1_deltaBound_eq]
  have hσ2 : ex1Sigma n ε ⟨n - 2, by omega⟩ = Real.sqrt ε := by
    rw [ex1Sigma_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
  have hσ1 : ex1Sigma n ε ⟨n - 1, by omega⟩ = ε := by
    rw [ex1Sigma_def, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
  have hε2 : ex1Eps n ε (⟨n - 2, by omega⟩ : Fin n).castSucc = Real.sqrt ε := by
    rw [ex1Eps_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
  have hε1 : ex1Eps n ε (⟨n - 1, by omega⟩ : Fin n).castSucc = Real.sqrt ε := by
    rw [ex1Eps_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
  rw [hσ2, hσ1, hε2, hε1]
  simp only [mul_pow, Real.sq_sqrt hε]
  ring

/-- Petrov–Galerkin error bound `‖hStar - hPG‖ ≤ 1` for the `ex1Sigma` / `ex1Eps` profile under
trial, test, and Riesz orthonormality when `n ≥ 3` and `0 < ε`. -/
theorem ex1_petrovGalerkin_error_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    {hStar hPG : H} (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hriesz : Orthonormal ℝ (rieszRep a z)) (hsol : IsVariationalSol a b hStar)
    (hPG_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG)
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex1Sigma n ε j)
    (htrue : trueDist v hStar (Fin.last n) = ε) :
    ‖hStar - hPG‖ ≤ 1 := by
  have hn_pos : 0 < n := by omega
  let k₁ : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  have hσ_last : gramSingularValue a v z k₁ = ε := by
    rw [hσ k₁, ex1Sigma_def, ite_eq_right (by dsimp [k₁]; omega),
      ite_eq_right (by dsimp [k₁]; omega)]
  have hbound := norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep hn_pos hv hz hriesz
    (by rw [hσ_last]; exact hε0) hsol hPG_sol
  rwa [hσ_last, ← trueDist_def, htrue, inv_mul_cancel₀ hε0.ne'] at hbound

/-- Cutoff lower bound `⟨n - 2, _⟩ ≤ knapsackCutoffIndex ...` for the `ex1Sigma` / `ex1Eps`
profile when `3 ≤ n`, `0 < ε`, and `rieszRep a z` is orthonormal. -/
theorem ex1_cutoffIndex_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    {a : H →L[ℝ] H →L[ℝ] ℝ} (v : Fin n → H) {z : Fin m → H}
    (hriesz : Orthonormal ℝ (rieszRep a z))
    (hC : 0 ≤ 4 * gammaConst a v z ^ 2 * ε ^ 2)
    (hgt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n, ex1Sigma n ε j ^ 2 *
        deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2) :
    (⟨n - 2, by omega⟩ : Fin n) ≤
      knapsackCutoffIndex (ex1Sigma n ε)
        (deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε))
        (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt := by
  classical
  have hγ_le := gammaConst_le_one_of_orthonormal v hriesz
  have hγ_nn := gammaConst_nonneg a v z
  have hγ_sq : gammaConst a v z ^ 2 ≤ 1 := by nlinarith
  have hC_lt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
        ex1Sigma n ε j ^ 2 *
          deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2 := by
    rw [ex1_tail_n_sub_two hn hε0.le]; nlinarith [pow_pos hε0 3]
  rw [knapsackCutoffIndex_def]
  exact Finset.le_max' _ (⟨n - 2, by omega⟩ : Fin n)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_lt⟩)

/-- Exact identification of `knapsackCutoffIndex` as `⟨n - 2, _⟩` for the `ex1Sigma` / `ex1Eps`
profile when `3 ≤ n ≤ m`, `0 < ε ≤ 1 / 2`, and `v` and `rieszRep a z` are orthonormal. -/
theorem ex1_cutoffIndex_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex1Sigma n ε j)
    (hC : 0 ≤ 4 * gammaConst a v z ^ 2 * ε ^ 2)
    (hgt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n, ex1Sigma n ε j ^ 2 *
        deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2) :
    knapsackCutoffIndex (ex1Sigma n ε)
        (deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε))
        (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt = ⟨n - 2, by omega⟩ := by
  set ℓ := knapsackCutoffIndex (ex1Sigma n ε)
    (deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε))
    (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt
  have hge : (⟨n - 2, by omega⟩ : Fin n) ≤ ℓ := ex1_cutoffIndex_ge hn hε0 v hriesz hC hgt
  have hne : ℓ ≠ ⟨n - 1, by omega⟩ := fun hEq ↦ by
    have hlt := lt_sum_tail_knapsackCutoffIndex (ex1Sigma n ε)
      (deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε))
      (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt
    change 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n with ℓ ≤ j, ex1Sigma n ε j ^ 2 *
        deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2 at hlt
    rw [hEq] at hlt
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ (⟨n - 1, by omega⟩ : Fin n) ≤ j) =
        {⟨n - 1, by omega⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]
      omega
    have hσ1 : ex1Sigma n ε ⟨n - 1, by omega⟩ = ε := by
      rw [ex1Sigma_def, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
    have hε1' : ex1Eps n ε (⟨n - 1, by omega⟩ : Fin n).castSucc = Real.sqrt ε := by
      rw [ex1Eps_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
    rw [hfilt, Finset.sum_singleton, ex1_deltaBound_eq, hσ1, hε1', mul_pow,
      Real.sq_sqrt hε0.le] at hlt
    have hγ_low := gammaConst_ge_sqrt_one_sub_sq_gramSingularValue (by omega) hnm hv hriesz
    rw [hσ ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩, show (⟨n - 1, _⟩ : Fin n) = _ from rfl,
      hσ1] at hγ_low
    have h1ε : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have hγ_sq : 1 - ε ^ 2 ≤ gammaConst a v z ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ_low 2; rwa [Real.sq_sqrt h1ε] at hsq
    nlinarith [sq_nonneg ε]
  exact fin_eq_sub_two (by omega) hge hne

/-- Multi-slice error bound `‖hStar - hMS‖ ≤ 3 * Real.sqrt ε` for the `ex1Sigma` / `ex1Eps`
profile when `3 ≤ n`, `0 < ε ≤ 1`, and `D.V = 1`. -/
theorem ex1_multiSlice_error_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hsol : IsVariationalSol a b hStar)
    (hMS_sol : IsMultiSliceSol a b v z (ex1Eps n ε) hMS)
    (hD : D.IsFullSVD (gramMatrix a v z)) (hDV : D.V = 1)
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex1Sigma n ε j)
    (htrue : trueDist v hStar = ex1Eps n ε) :
    ‖hStar - hMS‖ ≤ 3 * Real.sqrt ε := by
  have hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (ex1Eps n ε k) := fun k ↦ by
    rw [mem_slice_iff, ← trueDist_def, htrue]
  have hbase := isMultiSliceSol_norm_sub_le_of_isFullSVD hv hsol hhStar hMS_sol hD
  rw [show gramSingularValue a v z = ex1Sigma n ε from funext hσ, hDV, htrue, ex1Eps_last] at hbase
  have hγ_le := gammaConst_le_one_of_orthonormal v hriesz
  have hγ_nn := gammaConst_nonneg a v z
  have hγ_sq : gammaConst a v z ^ 2 ≤ 1 := by nlinarith
  have hC_lt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
        ex1Sigma n ε j ^ 2 *
          deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2 := by
    rw [ex1_tail_n_sub_two hn hε0.le]; nlinarith [pow_pos hε0 3]
  have htail := boxEllipsoidMax_le_sum_tail_of_lt (ex1Sigma n ε)
    (deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε))
    (4 * gammaConst a v z ^ 2 * ε ^ 2) (by positivity) ⟨n - 2, by omega⟩ hC_lt
  have htail_val :
      ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
          deltaBound (1 : Matrix (Fin n) (Fin n) ℝ) (ex1Eps n ε) (ex1Eps n ε) j ^ 2 =
        8 * ε := by
    rw [sum_tail_n_sub_two (by omega), ex1_deltaBound_eq, ex1_deltaBound_eq]
    have hε2 : ex1Eps n ε (⟨n - 2, by omega⟩ : Fin n).castSucc = Real.sqrt ε := by
      rw [ex1Eps_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
    have hε1' : ex1Eps n ε (⟨n - 1, by omega⟩ : Fin n).castSucc = Real.sqrt ε := by
      rw [ex1Eps_def, ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
    rw [hε2, hε1', mul_pow, Real.sq_sqrt hε0.le]; ring
  calc
    ‖hStar - hMS‖ ≤ Real.sqrt _ := hbase
    _ ≤ Real.sqrt (9 * ε) := Real.sqrt_le_sqrt (by nlinarith [htail, htail_val])
    _ = 3 * Real.sqrt ε := by
          rw [show (9 : ℝ) * ε = 3 ^ 2 * ε by ring, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num)]

/-- Concrete Hilbert-space realization of the `ex1Sigma` / `ex1Eps` profile on
`EuclideanSpace ℝ (Fin (2 * n))` for every `n ≥ 3` and `0 < ε ≤ 1`, constructing `a`, `b`, `v`,
`z`, `hStar`, `hPG`, and `hMS` and proving `‖hStar - hPG‖ = 1` alongside
`‖hStar - hMS‖ ≤ 3 * Real.sqrt ε`. -/
theorem ex1_hilbert_realization (n : ℕ) (hn : 3 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let H := EuclideanSpace ℝ (Fin (2 * n))
    let e : Fin (2 * n) → H := fun i ↦ EuclideanSpace.single i 1
    let a : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
    let v : Fin n → H := fun j ↦ e ⟨j.1, by omega⟩
    let z : Fin n → H := fun j ↦
      ex1Sigma n ε j • e ⟨j.1, by omega⟩ +
        Real.sqrt (1 - ex1Sigma n ε j ^ 2) • e ⟨n + j.1, by omega⟩
    let hStar : H :=
      (∑ j : Fin n,
        Real.sqrt (ex1Eps n ε j.castSucc ^ 2 - ex1Eps n ε j.succ ^ 2) • e ⟨j.1, by omega⟩) +
        ε • e ⟨2 * n - 1, by omega⟩
    let b : H →L[ℝ] ℝ := a hStar
    let D : Matrix.FullSVD n n := ⟨1, ex1Sigma n ε ∘ Fin.cast (min_self n), 1⟩
    ∃ hPG hMS : H,
      Orthonormal ℝ v ∧ Orthonormal ℝ z ∧ Orthonormal ℝ (rieszRep a z) ∧
      IsVariationalSol a b hStar ∧ D.IsFullSVD (gramMatrix a v z) ∧
      trueDist v hStar = ex1Eps n ε ∧
      IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
        (nestedSubspace z (Fin.last n)) hPG ∧
      IsMultiSliceSol a b v z (ex1Eps n ε) hMS ∧
      ‖hStar - hPG‖ = 1 ∧ ‖hStar - hMS‖ ≤ 3 * Real.sqrt ε := by
  intro H e a v z hStar b D
  have hn_pos : 0 < n := by omega
  have hε_nn := ex1Eps_nonneg n hε0.le; have hε_anti := ex1Eps_antitone n hε0.le hε1
  have hσ_nn := ex1Sigma_nonneg n hε0.le; have hσ_pos := ex1Sigma_pos n hε0
  have hσ_le : ∀ j, ex1Sigma n ε j ≤ 1 := fun j ↦ by
    rw [ex1Sigma_def]
    split_ifs <;> first | exact le_rfl | exact Real.sqrt_le_one.mpr hε1 | exact hε1
  have hσ_anti := ex1Sigma_antitone n hε0.le hε1
  have h1_mem : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    OneMemClass.one_mem _
  have hz_def : ∀ j : Fin n, z j =
      ex1Sigma n ε j • adaptedBasisV v (1 : Matrix (Fin n) (Fin n) ℝ) j +
        Real.sqrt (1 - ex1Sigma n ε j ^ 2) • e ⟨n + j.1, by omega⟩ := fun j ↦ by
    have hv1 : adaptedBasisV v (1 : Matrix (Fin n) (Fin n) ℝ) j = v j := by
      rw [adaptedBasisV_def, Finset.sum_eq_single j]
      · simp
      · intro i _ hne; simp [Matrix.one_apply_ne hne]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hv1]
  have hStar_def : hStar =
      (∑ j : Fin n,
        Real.sqrt (ex1Eps n ε j.castSucc ^ 2 - ex1Eps n ε j.succ ^ 2) • e ⟨j.1, by omega⟩) +
        ex1Eps n ε (Fin.last n) • e ⟨2 * n - 1, by omega⟩ := by rw [ex1Eps_last]
  obtain ⟨hv_ortho, htrue_raw⟩ := trueDist_eq_of_euclidean_profile hn_pos (ex1Eps n ε) hε_nn hε_anti
  have htrue : trueDist v hStar = ex1Eps n ε := by rwa [← hStar_def] at htrue_raw
  obtain ⟨hz_ortho, hriesz_ortho, hD, hσ_eq⟩ :=
    orthonormal_z_and_isFullSVD_of_euclidean_profile hn_pos (ex1Sigma n ε) hσ_nn hσ_le hσ_anti
      h1_mem z hz_def
  obtain ⟨hPG_sol, hPG_err⟩ := petrovGalerkin_of_euclidean_profile hn_pos (ex1Eps n ε) hε_nn
    (ex1Sigma n ε) hσ_pos hσ_le h1_mem z hz_def hStar hStar_def
  have hkLast_σ : ex1Sigma n ε ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩ = ε := by
    rw [ex1Sigma_def, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
  have hPG_err1 : ‖hStar - _‖ = 1 :=
    hPG_err.trans (by rw [ex1Eps_last, hkLast_σ, div_self hε0.ne'])
  have hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (ex1Eps n ε k) := fun k ↦ by
    rw [mem_slice_iff, ← trueDist_def, htrue]
  obtain ⟨hMS, hMS_sol⟩ := exists_isMultiSliceSol_of_forall_mem_slice a b v z (ex1Eps n ε) hhStar
  have hMS_err := ex1_multiSlice_error_le hn hε0 hε1 hv_ortho hriesz_ortho (fun _ ↦ rfl) hMS_sol
    hD rfl hσ_eq htrue
  exact ⟨_, hMS, hv_ortho, hz_ortho, hriesz_ortho, fun _ ↦ rfl, hD, htrue, hPG_sol, hMS_sol,
    hPG_err1, hMS_err⟩

end Example1

end Papers.arxiv_1805_03910
