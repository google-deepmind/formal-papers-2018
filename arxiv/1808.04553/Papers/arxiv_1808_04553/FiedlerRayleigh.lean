module

/- Source paper attribution (adapted work):
Title: Spectral bounds for non-uniform hypergraphs using weighted clique expansion
Authors: Ashwin Guha, Ambedkar Dukkipati
Source: https://arxiv.org/abs/1808.04553 (arXiv:1808.04553v1, 2018-08-14)
Copyright: Copyright © 2018 Ashwin Guha and Ambedkar Dukkipati
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty: Provided without warranties (see CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or licensors is implied. -/

public import Papers.arxiv_1808_04553.SpectralConnectivity

import Mathlib.Tactic.FinCases

/-!
# Fiedler Variational Rayleigh Characterizations for Weighted Clique Laplacians

This module formalizes the Fiedler Rayleigh quotient characterizations of the second smallest
Laplacian eigenvalue `λ_2 = cliqueLapSecondEigenvalue H` and the largest Laplacian eigenvalue
`λ_n = cliqueLapMaxEigenvalue H` from Section 3 (lines 274–280) of Guha and Dukkipati
(`arXiv:1808.04553v1`).

## Main declarations

- **Fiedler Rayleigh characterizations**: `cliqueLapSecondEigenvalue_mul_le_dotProduct`,
  `two_mul_dotProduct_cliqueLapMatrix_eq_sum_cliqueAdjMatrix`,
  `cliqueLap_rayleigh_fiedler_sandwich`, `cliqueLapSecondEigenvalue_eq_sInf_fiedler`,
  `cliqueLapMaxEigenvalue_eq_sSup_fiedler`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 3 (lines 274–280):
  `cliqueLapSecondEigenvalue_mul_le_dotProduct`,
  `two_mul_dotProduct_cliqueLapMatrix_eq_sum_cliqueAdjMatrix`,
  `cliqueLap_rayleigh_fiedler_sandwich`, `cliqueLapSecondEigenvalue_eq_sInf_fiedler`,
  `cliqueLapMaxEigenvalue_eq_sSup_fiedler`.

## Implementation notes

- **Nonconstant vector domain**: the Fiedler variational infimum and supremum coincide with
  `cliqueLapSecondEigenvalue` and `cliqueLapMaxEigenvalue` when `2 ≤ Fintype.card V`; when
  `Fintype.card V < 2`, the feasible set `{w : ∀ c, w ≠ fun _ ↦ c}` is empty and `sInf ∅ = 0 =
  sSup ∅`, matching `cliqueLapSecondEigenvalue = 0` and (on nonempty singletons)
  `cliqueLapMaxEigenvalue = 0`.
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

section FiedlerRayleigh

variable {V : Type*} [Fintype V]

private lemma dotProduct_self_pos_of_ne_zero {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩

private lemma two_le_card_of_forall_ne_const {w : V → ℝ} (hw : ∀ c : ℝ, w ≠ fun _ ↦ c) :
    2 ≤ Fintype.card V := by
  by_contra hlt
  have hle : Fintype.card V ≤ 1 := by omega
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle
  by_cases hne : Nonempty V
  · exact hw (w hne.some) (funext fun v ↦ congrArg w (Subsingleton.elim v hne.some))
  · have : IsEmpty V := not_nonempty_iff.mp hne
    exact hw 0 (funext fun v ↦ (IsEmpty.false v).elim)

section WithDecidableEq

variable [DecidableEq V]

private lemma cliqueLapMatrix_dotProduct_mulVec_one_left (H : Hypergraph V) (y : V → ℝ) :
    (1 : V → ℝ) ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y) = 0 := by
  calc (1 : V → ℝ) ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y)
      = ((1 : V → ℝ) ᵥ* cliqueLapMatrix H ℝ) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
    _ = ((1 : V → ℝ) ᵥ* (cliqueLapMatrix H ℝ)ᵀ) ⬝ᵥ y := by rw [(isSymm_cliqueLapMatrix H ℝ).eq]
    _ = (cliqueLapMatrix H ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ y := by rw [Matrix.vecMul_transpose]
    _ = 0 := by rw [cliqueLapMatrix_mulVec_one H ℝ, zero_dotProduct]

/-- For any mean-zero vector `y : V → ℝ` (`∑ v, y v = 0`) on a vertex set of size `2 ≤ |V|`,
`cliqueLapSecondEigenvalue H * (y ⬝ᵥ y) ≤ y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y)`. -/
theorem cliqueLapSecondEigenvalue_mul_le_dotProduct (H : Hypergraph V)
    (hcard : 2 ≤ Fintype.card V) {y : V → ℝ} (hy : ∑ v : V, y v = 0) :
    cliqueLapSecondEigenvalue H * (y ⬝ᵥ y) ≤ y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y) := by
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let ones : V → ℝ := 1
    have hones0 : ones ≠ 0 := fun h ↦ by simpa [ones] using congr_fun h hne.some
    have horth : ones ⬝ᵥ y = 0 := by simpa [ones, dotProduct] using hy
    have horth' : y ⬝ᵥ ones = 0 := dotProduct_comm y ones ▸ horth
    have hli : LinearIndependent ℝ ![ones, y] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      rw [Fin.sum_univ_two] at hc
      change c 0 • ones + c 1 • y = 0 at hc
      have h1 : ones ⬝ᵥ (c 0 • ones + c 1 • y) = 0 := by rw [hc, dotProduct_zero]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, horth,
        mul_zero, add_zero] at h1
      have hc0 : c 0 = 0 :=
        (mul_eq_zero.mp h1).resolve_right (dotProduct_self_pos_of_ne_zero hones0).ne'
      rw [hc0, zero_smul, zero_add] at hc
      have hc1 : c 1 = 0 := (smul_eq_zero.mp hc).resolve_right hy0
      fin_cases i <;> assumption
    let F : Submodule ℝ (V → ℝ) := Submodule.span ℝ {ones, y}
    have hFdim : Module.finrank ℝ F = 2 := by
      have hr : Set.range ![ones, y] = {ones, y} := by ext z; simp [or_comm]
      rw [show F = Submodule.span ℝ (Set.range ![ones, y]) by rw [hr],
        finrank_span_eq_card hli, Fintype.card_fin]
    have hL_ones : cliqueLapMatrix H ℝ *ᵥ ones = 0 := cliqueLapMatrix_mulVec_one H ℝ
    have hones_Ly : ones ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y) = 0 :=
      cliqueLapMatrix_dotProduct_mulVec_one_left H y
    have hLy_nn : 0 ≤ y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y) := by
      simpa [star_trivial] using (posSemidef_cliqueLapMatrix H).dotProduct_mulVec_nonneg y
    have hyy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy0
    have hbound : ∀ z ∈ F, z ≠ 0 →
        Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) z ≤
          Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) y := by
      rintro z hzF -
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hzF
      have hLz : cliqueLapMatrix H ℝ *ᵥ (a • ones + b • y) = b • (cliqueLapMatrix H ℝ *ᵥ y) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hL_ones, smul_zero, zero_add]
      have hnum : (a • ones + b • y) ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ (a • ones + b • y)) =
          b ^ 2 * (y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y)) := by
        rw [hLz, add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul, hones_Ly]; ring
      have hden : (a • ones + b • y) ⬝ᵥ (a • ones + b • y) =
          a ^ 2 * (ones ⬝ᵥ ones) + b ^ 2 * (y ⬝ᵥ y) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          horth, horth']
        ring
      by_cases hb : b = 0
      · subst hb; simp only [Matrix.rayleighQuotient_def, hnum, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_mul, zero_div]
        exact div_nonneg hLy_nn hyy_pos.le
      · have hden_ge : b ^ 2 * (y ⬝ᵥ y) ≤ (a • ones + b • y) ⬝ᵥ (a • ones + b • y) := by
          rw [hden]; linarith [mul_nonneg (sq_nonneg a) (dotProduct_self_pos_of_ne_zero hones0).le]
        rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, hnum]
        calc b ^ 2 * (y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y)) /
              ((a • ones + b • y) ⬝ᵥ (a • ones + b • y))
            ≤ b ^ 2 * (y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y)) / (b ^ 2 * (y ⬝ᵥ y)) :=
              div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg b) hLy_nn)
                (mul_pos (sq_pos_of_ne_zero hb) hyy_pos) hden_ge
          _ = y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y) / (y ⬝ᵥ y) :=
              mul_div_mul_left _ _ (pow_ne_zero 2 hb)
    have hsup : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (cliqueLapMatrix H ℝ)) F ≤
        Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) y := by
      rw [Matrix.subspaceSupNonZero_def]
      refine csSup_le ⟨_, y, Submodule.subset_span (by simp), hy0, rfl⟩ ?_
      rintro _ ⟨z, hzF, hz0, rfl⟩
      exact hbound z hzF hz0
    have hbdd : BddBelow {r : ℝ | ∃ G : Submodule ℝ (V → ℝ), Module.finrank ℝ G = 2 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (cliqueLapMatrix H ℝ)) G = r} := by
      refine ⟨0, fun _ ⟨G, hG, hr⟩ ↦ ?_⟩
      obtain ⟨x, hxG, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := G) (fun h0 ↦ by rw [h0, finrank_bot] at hG; omega)
      have hxnn : 0 ≤ Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) x :=
        div_nonneg (by simpa [star_trivial] using
          (posSemidef_cliqueLapMatrix H).dotProduct_mulVec_nonneg x)
          (dotProduct_self_pos_of_ne_zero hx0).le
      rw [← hr, Matrix.subspaceSupNonZero_def]
      exact hxnn.trans (le_csSup ((isHermitian_cliqueLapMatrix H ℝ).bddAbove_rayleighQuotient G)
        ⟨x, hxG, hx0, rfl⟩)
    have hle : cliqueLapSecondEigenvalue H ≤ Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) y := by
      rw [cliqueLapSecondEigenvalue_def, dite_eq_left hcard, cliqueLapEigenvalues_def,
        (isHermitian_cliqueLapMatrix H ℝ).eigenvaluesInc_eq_minMaxFunctional ⟨1, by omega⟩,
        Matrix.minMaxFunctional_def]
      exact (csInf_le hbdd ⟨F, hFdim, rfl⟩).trans hsup
    exact (Matrix.le_rayleighQuotient_iff hy0).mp hle

private lemma sum_sq_sub_eq_two_mul_card_mul_dotProduct_centeringProj (w : V → ℝ) :
    ∑ i : V, ∑ j : V, (w i - w j) ^ 2 =
      2 * (Fintype.card V : ℝ) *
        ((Matrix.centeringProj V *ᵥ w) ⬝ᵥ (Matrix.centeringProj V *ᵥ w)) := by
  by_cases hne : Nonempty V
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hlhs : ∑ i : V, ∑ j : V, (w i - w j) ^ 2 =
        2 * (Fintype.card V : ℝ) * ∑ i : V, w i ^ 2 - 2 * (∑ i : V, w i) ^ 2 := by
      simp_rw [show ∀ i j : V, (w i - w j) ^ 2 = w i ^ 2 - 2 * w i * w j + w j ^ 2 from
        fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hcross : ∑ i : V, ∑ j : V, 2 * w i * w j = 2 * (∑ i : V, w i) ^ 2 := by
        simp_rw [show ∀ i : V, ∑ j : V, 2 * w i * w j = 2 * w i * ∑ j : V, w j from
          fun _ ↦ by rw [← Finset.mul_sum], ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hcross, ← Finset.mul_sum]; ring
    have hrhs : (Matrix.centeringProj V *ᵥ w) ⬝ᵥ (Matrix.centeringProj V *ᵥ w) =
        ∑ i : V, w i ^ 2 - (Fintype.card V : ℝ)⁻¹ * (∑ i : V, w i) ^ 2 := by
      simp only [dotProduct, Matrix.centeringProj_mulVec_apply]
      simp_rw [show ∀ i : V, (w i - (Fintype.card V : ℝ)⁻¹ * ∑ k : V, w k) *
          (w i - (Fintype.card V : ℝ)⁻¹ * ∑ k : V, w k) =
          w i ^ 2 - 2 * ((Fintype.card V : ℝ)⁻¹ * ∑ k : V, w k) * w i +
            ((Fintype.card V : ℝ)⁻¹ * ∑ k : V, w k) ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hn0]; ring
    rw [hlhs, hrhs, mul_sub]; congr 1; field_simp [hn0]
  · have : IsEmpty V := not_nonempty_iff.mp hne
    simp

private lemma dotProduct_cliqueLapMatrix_centeringProj (H : Hypergraph V) (w : V → ℝ) :
    (Matrix.centeringProj V *ᵥ w) ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ (Matrix.centeringProj V *ᵥ w)) =
      w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w) := by
  rw [dotProduct_cliqueLapMatrix_mulVec H, dotProduct_cliqueLapMatrix_mulVec H]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.centeringProj_mulVec_apply]; ring

private lemma centeringProj_mulVec_ne_zero_iff_forall_ne_const (w : V → ℝ) :
    Matrix.centeringProj V *ᵥ w ≠ 0 ↔ ∀ c : ℝ, w ≠ fun _ ↦ c := by
  refine ⟨fun hy c hc ↦ hy ?_, fun hw hy ↦ hw ((Fintype.card V : ℝ)⁻¹ * ∑ v : V, w v) ?_⟩
  · subst hc
    rw [show (fun _ : V ↦ c) = c • (1 : V → ℝ) from by ext; simp, Matrix.mulVec_smul,
      Matrix.centeringProj_mulVec_one, smul_zero]
  · ext i
    have hi := congr_fun hy i
    rwa [Matrix.centeringProj_mulVec_apply, Pi.zero_apply, sub_eq_zero] at hi

/-- Exact identity relating the Dirichlet quadratic form of `cliqueLapMatrix H ℝ` to the
double sum of `cliqueAdjMatrix H ℝ i j * (w i - w j) ^ 2`. -/
theorem two_mul_dotProduct_cliqueLapMatrix_eq_sum_cliqueAdjMatrix (H : Hypergraph V)
    (w : V → ℝ) :
    2 * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) =
      ∑ i : V, ∑ j : V, cliqueAdjMatrix H ℝ i j * (w i - w j) ^ 2 := by
  rw [dotProduct_cliqueLapMatrix_mulVec H]; ring

/-- Fiedler Rayleigh sandwich for nonconstant vectors `w : V → ℝ`:
`λ_2(H) ≤ 2|V| * (w ⬝ᵥ L(H) *ᵥ w) / ∑ i, ∑ j, (w i - w j)^2 ≤ λ_n(H)`. -/
theorem cliqueLap_rayleigh_fiedler_sandwich (H : Hypergraph V) {w : V → ℝ}
    (hw : ∀ c : ℝ, w ≠ fun _ ↦ c) :
    cliqueLapSecondEigenvalue H ≤
      2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2 ∧
    2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2 ≤
      cliqueLapMaxEigenvalue H := by
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_forall_ne_const hw
  let y : V → ℝ := Matrix.centeringProj V *ᵥ w
  have hy_sum : ∑ v : V, y v = 0 := Matrix.sum_centeringProj_mulVec V w
  have hyy_pos : 0 < y ⬝ᵥ y :=
    dotProduct_self_pos_of_ne_zero ((centeringProj_mulVec_ne_zero_iff_forall_ne_const w).mpr hw)
  have h2n : (2 * (Fintype.card V : ℝ)) ≠ 0 :=
    (mul_pos two_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hquot : 2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2 = (y ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ y)) / (y ⬝ᵥ y) := by
    rw [sum_sq_sub_eq_two_mul_card_mul_dotProduct_centeringProj w,
      ← dotProduct_cliqueLapMatrix_centeringProj H w]
    dsimp only [y]
    field_simp [h2n]
  rw [hquot]
  exact ⟨(le_div_iff₀ hyy_pos).mpr (cliqueLapSecondEigenvalue_mul_le_dotProduct H hcard hy_sum),
    (div_le_iff₀ hyy_pos).mpr (dotProduct_cliqueLapMatrix_mulVec_le_maxEigenvalue H y)⟩

private lemma fiedlerQuotient_eq_of_eigenvector (H : Hypergraph V) {w : V → ℝ} {μ : ℝ}
    (hw : ∀ c : ℝ, w ≠ fun _ ↦ c) (heig : cliqueLapMatrix H ℝ *ᵥ w = μ • w) :
    2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2 = μ := by
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_forall_ne_const hw
  let y : V → ℝ := Matrix.centeringProj V *ᵥ w
  have hyy_pos : 0 < y ⬝ᵥ y :=
    dotProduct_self_pos_of_ne_zero ((centeringProj_mulVec_ne_zero_iff_forall_ne_const w).mpr hw)
  have hnum_eq : w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w) = μ * (y ⬝ᵥ y) := by
    by_cases hμ : μ = 0
    · subst hμ; simp [heig]
    · have h1 : (1 : V → ℝ) ⬝ᵥ (μ • w) = 0 :=
        heig ▸ cliqueLapMatrix_dotProduct_mulVec_one_left H w
      rw [dotProduct_smul, smul_eq_mul] at h1
      have hsum : ∑ v : V, w v = 0 := by
        simpa [dotProduct] using (mul_eq_zero.mp h1).resolve_left hμ
      have hyw : y = w := Matrix.centeringProj_mulVec_eq_self_of_sum_eq_zero V hsum
      rw [heig, dotProduct_smul, smul_eq_mul, hyw]
  rw [sum_sq_sub_eq_two_mul_card_mul_dotProduct_centeringProj w, hnum_eq]
  have h2n : (2 * (Fintype.card V : ℝ)) ≠ 0 :=
    (mul_pos two_pos (Nat.cast_pos.mpr (by omega))).ne'
  dsimp only [y] at hyy_pos ⊢
  field_simp [h2n, hyy_pos.ne']

private lemma exists_nonconstant_eigenvector_of_eigenvaluesInc (H : Hypergraph V)
    (hcard : 2 ≤ Fintype.card V) (j : Fin (Fintype.card V)) (hj : 1 ≤ j.1) :
    ∃ w : V → ℝ, (∀ c : ℝ, w ≠ fun _ ↦ c) ∧
      cliqueLapMatrix H ℝ *ᵥ w = cliqueLapEigenvalues H j • w := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let hL := isHermitian_cliqueLapMatrix H ℝ
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hL
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  let k : Fin (Fintype.card V) := j.rev
  let k₀ : Fin (Fintype.card V) := (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev
  have hk_ne : k ≠ k₀ := fun h ↦ by
    have : j.1 = 0 := congrArg Fin.val (Fin.rev_inj.mp h)
    omega
  let w₁ : V → ℝ := ⇑(b k)
  have heig₁ : cliqueLapMatrix H ℝ *ᵥ w₁ = cliqueLapEigenvalues H j • w₁ := by
    have ha := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k)
    change cliqueLapMatrix H ℝ *ᵥ w₁ = hL.eigenvalues₀ k • w₁ at ha
    rwa [cliqueLapEigenvalues_def H, Matrix.IsHermitian.eigenvaluesInc_def]
  by_cases hconst : ∃ c : ℝ, w₁ = fun _ ↦ c
  · obtain ⟨c, hc⟩ := hconst
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
      have hn : ‖b k‖ = 1 := b.orthonormal.1 k
      have hb0 : b k = 0 := WithLp.ofLp_injective 2 (by simpa [w₁] using h0)
      rw [hb0, norm_zero] at hn; norm_num at hn
    have hc_ne : c ≠ 0 := fun h0 ↦ hw₁_ne (by ext v; simp [hc, h0])
    have hLw₁ : cliqueLapMatrix H ℝ *ᵥ w₁ = 0 := by
      rw [show w₁ = c • (1 : V → ℝ) from by ext v; simp [hc], Matrix.mulVec_smul,
        cliqueLapMatrix_mulVec_one H ℝ, smul_zero]
    have hlamj : cliqueLapEigenvalues H j = 0 :=
      (smul_eq_zero.mp (hLw₁ ▸ heig₁).symm).resolve_right hw₁_ne
    let w₂ : V → ℝ := ⇑(b k₀)
    have heig₂ : cliqueLapMatrix H ℝ *ᵥ w₂ = cliqueLapEigenvalues H j • w₂ := by
      have ha := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k₀)
      change cliqueLapMatrix H ℝ *ᵥ w₂ = hL.eigenvalues₀ k₀ • w₂ at ha
      have hk₀_eq : hL.eigenvalues₀ k₀ = cliqueLapEigenvalues H j := by
        calc hL.eigenvalues₀ k₀
            = cliqueLapEigenvalues H ⟨0, Fintype.card_pos⟩ := by
              rw [cliqueLapEigenvalues_def H, Matrix.IsHermitian.eigenvaluesInc_def]
          _ = 0 := cliqueLapEigenvalues_zero H
          _ = cliqueLapEigenvalues H j := hlamj.symm
      rwa [hk₀_eq] at ha
    refine ⟨w₂, fun c' hc' ↦ ?_, heig₂⟩
    have horth : ⟪b k₀, b k⟫_ℝ = 0 := by
      simp [hk_ne.symm, orthonormal_iff_ite.mp b.orthonormal k₀ k]
    have hdot : ∑ v : V, w₂ v * w₁ v = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, w₁, w₂,
        mul_comm] using horth
    have hsum : (Fintype.card V : ℝ) * c' * c = 0 := by
      calc (Fintype.card V : ℝ) * c' * c = ∑ _v : V, c' * c := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ = ∑ v : V, w₂ v * w₁ v := Finset.sum_congr rfl fun v _ ↦ by simp [hc, hc']
        _ = 0 := hdot
    have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc'0 : c' = 0 := by
      rcases mul_eq_zero.mp hsum with h | rfl
      · exact (mul_eq_zero.mp h).resolve_left hn0
      · exact absurd rfl hc_ne
    have hn : ‖b k₀‖ = 1 := b.orthonormal.1 k₀
    rw [show b k₀ = 0 from WithLp.ofLp_injective 2 (by ext v; simp [w₂, hc', hc'0]),
      norm_zero] at hn
    norm_num at hn
  · exact ⟨w₁, fun c hc ↦ hconst ⟨c, hc⟩, heig₁⟩

private lemma fiedlerSet_eq_empty_of_not_two_le (H : Hypergraph V) (hcard : ¬ 2 ≤ Fintype.card V) :
    {r : ℝ | ∃ w : V → ℝ, (∀ c : ℝ, w ≠ fun _ ↦ c) ∧
      r = 2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2} = ∅ := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro w hw _
  exact hcard (two_le_card_of_forall_ne_const hw)

/-- Fiedler variational characterization of the second smallest Laplacian eigenvalue as the
infimum over all nonconstant vectors `w : V → ℝ`. -/
theorem cliqueLapSecondEigenvalue_eq_sInf_fiedler (H : Hypergraph V) :
    cliqueLapSecondEigenvalue H = sInf {r : ℝ | ∃ w : V → ℝ, (∀ c : ℝ, w ≠ fun _ ↦ c) ∧
      r = 2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2} := by
  by_cases hcard : 2 ≤ Fintype.card V
  · obtain ⟨w, hw_nc, hw_eig⟩ :=
      exists_nonconstant_eigenvector_of_eigenvaluesInc H hcard ⟨1, by omega⟩ le_rfl
    have hlam2 : cliqueLapEigenvalues H ⟨1, by omega⟩ = cliqueLapSecondEigenvalue H := by
      rw [cliqueLapSecondEigenvalue_def, dite_eq_left hcard]
    have hquot := fiedlerQuotient_eq_of_eigenvector H hw_nc (hlam2 ▸ hw_eig)
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨_, w, hw_nc, rfl⟩ ?_
      rintro _ ⟨u, hu_nc, rfl⟩
      exact (cliqueLap_rayleigh_fiedler_sandwich H hu_nc).1
    · refine csInf_le ⟨cliqueLapSecondEigenvalue H, ?_⟩ ⟨w, hw_nc, hquot.symm⟩
      rintro _ ⟨u, hu_nc, rfl⟩
      exact (cliqueLap_rayleigh_fiedler_sandwich H hu_nc).1
  · rw [fiedlerSet_eq_empty_of_not_two_le H hcard, Real.sInf_empty,
      cliqueLapSecondEigenvalue_def, dite_eq_right hcard]

/-- Fiedler variational characterization of the largest Laplacian eigenvalue as the supremum over
all nonconstant vectors `w : V → ℝ`. -/
theorem cliqueLapMaxEigenvalue_eq_sSup_fiedler (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H = sSup {r : ℝ | ∃ w : V → ℝ, (∀ c : ℝ, w ≠ fun _ ↦ c) ∧
      r = 2 * (Fintype.card V : ℝ) * (w ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ w)) /
        ∑ i : V, ∑ j : V, (w i - w j) ^ 2} := by
  by_cases hcard : 2 ≤ Fintype.card V
  · have hpos : 0 < Fintype.card V := by omega
    let jlast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩
    obtain ⟨w, hw_nc, hw_eig⟩ :=
      exists_nonconstant_eigenvector_of_eigenvaluesInc H hcard jlast (by simp [jlast]; omega)
    have hlamn : cliqueLapEigenvalues H jlast = cliqueLapMaxEigenvalue H := by
      rw [cliqueLapMaxEigenvalue_def, dite_eq_left hpos]
    have hquot := fiedlerQuotient_eq_of_eigenvector H hw_nc (hlamn ▸ hw_eig)
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨cliqueLapMaxEigenvalue H, ?_⟩ ⟨w, hw_nc, hquot.symm⟩
      rintro _ ⟨u, hu_nc, rfl⟩
      exact (cliqueLap_rayleigh_fiedler_sandwich H hu_nc).2
    · refine csSup_le ⟨_, w, hw_nc, rfl⟩ ?_
      rintro _ ⟨u, hu_nc, rfl⟩
      exact (cliqueLap_rayleigh_fiedler_sandwich H hu_nc).2
  · rw [fiedlerSet_eq_empty_of_not_two_le H hcard, Real.sSup_empty]
    by_cases hpos : 0 < Fintype.card V
    · have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
      rw [cliqueLapMaxEigenvalue_def, dite_eq_left hpos,
        show (⟨Fintype.card V - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (Fintype.card V)) =
          ⟨0, Fintype.card_pos⟩ from Fin.ext (by simp; omega),
        cliqueLapEigenvalues_zero H]
    · rw [cliqueLapMaxEigenvalue_def, dite_eq_right hpos]

end WithDecidableEq

end FiedlerRayleigh

end Papers.arxiv_1808_04553
