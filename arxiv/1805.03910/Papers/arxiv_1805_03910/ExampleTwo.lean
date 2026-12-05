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

public import Papers.arxiv_1805_03910.Examples

import Papers.arxiv_1805_03910.Babuska

/-!
# Multi-Slice Example 2 and Hadamard Hilbert-Space Realization

This module formalizes the second comparative multi-slice vs. Petrov–Galerkin example from
Section 2 of Herzet, Diallo, and Héas (`CRM_MSROM.tex`, `arXiv:1805.03910v1`, submitted
2018-05-10, lines 236–290), together with a counterexample showing that the scaled all-ones matrix
`n^{-1/2} 1_{n×n}` is not orthogonal for `n ≥ 2` and a concrete Hilbert-space realization on
`EuclideanSpace ℝ (Fin 8)` using a normalized `4 × 4` Walsh–Hadamard matrix.

## Main declarations

* `Papers.arxiv_1805_03910.not_mem_orthogonalGroup_const_matrix`: counterexample for all `n ≥ 2`
  showing that `n⁻¹/² 1_{n×n}` is not an orthogonal matrix.
* `Papers.arxiv_1805_03910.ex2Eps`, `Papers.arxiv_1805_03910.ex2SigmaVal`,
  `Papers.arxiv_1805_03910.ex2Sigma`: Example 2 distance and singular-value profiles, with `_def`,
  positivity, antitone, and upper-bound lemmas.
* `Papers.arxiv_1805_03910.ex2_deltaBound_eq`, `Papers.arxiv_1805_03910.ex2_tail_two_sum_eq`,
  `Papers.arxiv_1805_03910.ex2_petrovGalerkin_error_le`,
  `Papers.arxiv_1805_03910.ex2_cutoffIndex_ge`, `Papers.arxiv_1805_03910.ex2_cutoffIndex_eq`,
  `Papers.arxiv_1805_03910.ex2_cutoffIndex_eq_of_finrank_eq`,
  `Papers.arxiv_1805_03910.ex2_geCutoff_eq`, `Papers.arxiv_1805_03910.ex2_multiSlice_error_le`,
  `Papers.arxiv_1805_03910.ex2_multiSlice_error_le_three_div_sqrt`: Example 2 identities,
  repaired cutoff characterizations, and parametric comparison bounds.
* `Papers.arxiv_1805_03910.hadamardFour`,
  `Papers.arxiv_1805_03910.hadamardFour_mem_orthogonalGroup`,
  `Papers.arxiv_1805_03910.abs_hadamardFour_apply`,
  `Papers.arxiv_1805_03910.ex2_hadamard_realization_fin_four`: normalized `4 × 4`
  Walsh–Hadamard matrix and concrete `EuclideanSpace ℝ (Fin 8)` realization of Example 2 with
  `ε = 1 / 12`, verifying unique existence of `hPG` and `hMS`, `‖hStar - hMS‖ ≤ 3 / 2`,
  `‖hStar - hPG‖ ≤ 12`, and strict separation `‖hStar - hMS‖ < ‖hStar - hPG‖`.

## Source correspondence

This module corresponds to `CRM_MSROM.tex` (`arXiv:1805.03910v1`, submitted 2018-05-10),
Example 2 (lines 236–290, Eqs. (22)–(27)).

## Formalization notes

Two statement discrepancies occur in `CRM_MSROM.tex` lines 236–290 (`arXiv:1805.03910v1`):
1. **Non-orthogonal matrix `X = n^{-1/2} 1_{n × n}` in Example 2 (`CRM_MSROM.tex:237`)**:
   the all-ones matrix scaled by `n^{-1/2}` has rank `1` and `(Xᵀ X)_{0,1} = 1 ≠ 0` for all
   `n ≥ 2` (`Papers.arxiv_1805_03910.not_mem_orthogonalGroup_const_matrix`), so it is not
   orthogonal (`X ∉ O(n)`). Replacing `X` by any orthogonal matrix `X ∈ O(n)` with
   `|X_{ij}| = n^{-1/2}` (e.g., `Papers.arxiv_1805_03910.hadamardFour` for `n = 4`) preserves
   Example 2.
2. **Cutoff inequality direction and strict vs. non-strict cutoff in Example 2
   (`CRM_MSROM.tex:281`)**: the text states `ℓ ≤ n - 1` (1-based) from
   `σ_{n-1}^2 δ_{n-1}^2 + σ_n^2 δ_n^2 = 4 ε^2 ≥ 4 γ^2 ε^2`, whereas the definition of `ℓ` yields
   `ℓ ≥ n - 1`. For the strict-`>` cutoff `Papers.arxiv_1805_03910.knapsackCutoffIndex`, `γ < 1` is
   required (`4 γ^2 ε^2 < 4 ε^2`), holding automatically when `m = n` and `rieszRep a z` is
   orthonormal; for `m > n` with `γ = 1`, the strict-`>` cutoff drops below `n - 1` while the
   non-strict `≥`-cutoff still satisfies `ℓ' = n - 1` (`Papers.arxiv_1805_03910.ex2_geCutoff_eq`)
   and `Papers.arxiv_1805_03910.ex2_multiSlice_error_le` remains valid.
-/

@[expose] public section

namespace Papers.arxiv_1805_03910

open scoped InnerProductSpace Matrix

section Helpers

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

private lemma inv_two_mul_pred_le_half {n : ℕ} (hn : 2 ≤ n) :
    1 / (2 * ((n : ℝ) - 1)) ≤ 1 / 2 := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

private lemma inv_sq_two_mul_pred_le_inv {n : ℕ} (hn : 2 ≤ n) :
    1 / (2 * ((n : ℝ) - 1)) ^ 2 ≤ 1 / (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hpos : 0 < (n : ℝ) - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith

end Helpers

section Example2

/-- Counterexample for every `n ≥ 2` showing that the scaled all-ones matrix
`(Real.sqrt n)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))` does not belong to the orthogonal group
`Matrix.orthogonalGroup (Fin n) ℝ`, because its Gram entry at `(0, 1)` equals `1 ≠ 0`. -/
theorem not_mem_orthogonalGroup_const_matrix {n : ℕ} (hn : 2 ≤ n) :
    (Real.sqrt n)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) ∉
      Matrix.orthogonalGroup (Fin n) ℝ := by
  intro hmem
  let X : Matrix (Fin n) (Fin n) ℝ := (Real.sqrt n)⁻¹ • Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ))
  have hgram : Xᵀ * X = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hmem
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hentry := congrFun (congrFun hgram i₀) i₁
  rw [Matrix.one_apply_ne hne, Matrix.mul_apply] at hentry
  have hterm : ∀ k : Fin n, Xᵀ i₀ k * X k i₁ = ((n : ℝ))⁻¹ := fun k ↦ by
    simp only [X, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_one, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)] at hentry
  norm_num at hentry

/-- Subspace distance profile `ex2Eps n ε` (`1 / 2` for `k = 0`,
`1 / (2 * (n - 1))` for `1 ≤ k < n`, and `ε` for `k = n`). -/
noncomputable def ex2Eps (n : ℕ) (ε : ℝ) (k : Fin (n + 1)) : ℝ :=
  if k.1 = 0 then 1 / 2 else if k.1 < n then 1 / (2 * (n - 1 : ℝ)) else ε

/-- Definitional expansion of `ex2Eps`. -/
theorem ex2Eps_def (n : ℕ) (ε : ℝ) (k : Fin (n + 1)) :
    ex2Eps n ε k = if k.1 = 0 then 1 / 2 else if k.1 < n then 1 / (2 * (n - 1 : ℝ)) else ε :=
  rfl

/-- Nonnegativity of `ex2Eps` whenever `2 ≤ n` and `0 ≤ ε`. -/
theorem ex2Eps_nonneg {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) (k : Fin (n + 1)) :
    0 ≤ ex2Eps n ε k := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  rw [ex2Eps_def]; split_ifs
  · norm_num
  · have hpos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  · exact hε

/-- Monotone nonincrease of `ex2Eps` whenever `2 ≤ n` and `ε ≤ 1 / (2 * (n - 1))`. -/
theorem ex2Eps_antitone {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) :
    Antitone (ex2Eps n ε) := by
  intro a b hab
  have hmid_le := inv_two_mul_pred_le_half hn
  have hε_half : ε ≤ 1 / 2 := hε1.trans hmid_le
  rw [ex2Eps_def, ex2Eps_def]
  split_ifs <;> first
    | exact le_rfl | exact hmid_le | exact hε_half | exact hε1
    | (exfalso; have : a.1 ≤ b.1 := hab; omega)

/-- Value of `ex2Eps` at `Fin.last n` when `0 < n`. -/
@[simp, grind =]
theorem ex2Eps_last {n : ℕ} (hn : 0 < n) (ε : ℝ) : ex2Eps n ε (Fin.last n) = ε := by
  rw [ex2Eps_def, Fin.val_last]; simp [hn.ne']

/-- Leading singular-value constant `Real.sqrt (n * ε ^ 2 - ε ^ 4)` for `ex2Sigma`. -/
noncomputable def ex2SigmaVal (n : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (n * ε ^ 2 - ε ^ 4)

/-- Definitional expansion of `ex2SigmaVal`. -/
theorem ex2SigmaVal_def (n : ℕ) (ε : ℝ) :
    ex2SigmaVal n ε = Real.sqrt (n * ε ^ 2 - ε ^ 4) :=
  rfl

/-- Strict lower bound `ε < ex2SigmaVal n ε` whenever `2 ≤ n` and `0 < ε ≤ 1 / (2 * (n - 1))`. -/
theorem ex2SigmaVal_gt {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) : ε < ex2SigmaVal n ε := by
  have hε_half : ε ≤ 1 / 2 := hε1.trans (inv_two_mul_pred_le_half hn)
  have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hlt : ε ^ 2 < (n : ℝ) * ε ^ 2 - ε ^ 4 := by
    have h1 : 0 < ((n : ℝ) - 1 - ε ^ 2) * ε ^ 2 := mul_pos (by nlinarith) (sq_pos_of_pos hε0)
    linarith
  rw [ex2SigmaVal_def]; exact (Real.lt_sqrt hε0.le).mpr hlt

/-- Upper bound `ex2SigmaVal n ε ≤ 1` whenever `2 ≤ n` and `0 ≤ ε ≤ 1 / (2 * (n - 1))`. -/
theorem ex2SigmaVal_le_one {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) : ex2SigmaVal n ε ≤ 1 := by
  have hε_sq_le : ε ^ 2 ≤ 1 / (n : ℝ) :=
    (pow_le_pow_left₀ hε0 hε1 2).trans <|
      (by rw [div_pow, one_pow] : (1 / (2 * ((n : ℝ) - 1))) ^ 2 = 1 / (2 * ((n : ℝ) - 1)) ^ 2) ▸
        inv_sq_two_mul_pred_le_inv hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnε_le : (n : ℝ) * ε ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hε_sq_le hn_pos.le).trans_eq (mul_one_div_cancel hn_pos.ne')
  rw [ex2SigmaVal_def]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (ε ^ 2)])

/-- Gram singular-value profile `ex2Sigma n ε` (`ex2SigmaVal n ε` for `j < n - 1` and `ε ^ 2`
for `j = n - 1`). -/
noncomputable def ex2Sigma (n : ℕ) (ε : ℝ) (j : Fin n) : ℝ :=
  if j.1 + 1 < n then ex2SigmaVal n ε else ε ^ 2

/-- Definitional expansion of `ex2Sigma`. -/
theorem ex2Sigma_def (n : ℕ) (ε : ℝ) (j : Fin n) :
    ex2Sigma n ε j = if j.1 + 1 < n then ex2SigmaVal n ε else ε ^ 2 :=
  rfl

/-- Nonnegativity of `ex2Sigma`. -/
theorem ex2Sigma_nonneg (n : ℕ) (ε : ℝ) (j : Fin n) : 0 ≤ ex2Sigma n ε j := by
  rw [ex2Sigma_def]; split_ifs
  · rw [ex2SigmaVal_def]; exact Real.sqrt_nonneg _
  · exact sq_nonneg _

/-- Strict positivity of `ex2Sigma` whenever `2 ≤ n` and `0 < ε ≤ 1 / (2 * (n - 1))`. -/
theorem ex2Sigma_pos {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) (j : Fin n) : 0 < ex2Sigma n ε j := by
  rw [ex2Sigma_def]; split_ifs
  · exact lt_trans hε0 (ex2SigmaVal_gt hn hε0 hε1)
  · exact sq_pos_of_pos hε0

/-- Monotone nonincrease of `ex2Sigma` whenever `2 ≤ n` and `0 < ε ≤ 1 / (2 * (n - 1))`. -/
theorem ex2Sigma_antitone {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) : Antitone (ex2Sigma n ε) := by
  have hε_half : ε ≤ 1 / 2 := hε1.trans (inv_two_mul_pred_le_half hn)
  have hε2_le : ε ^ 2 ≤ ex2SigmaVal n ε :=
    (by nlinarith : ε ^ 2 ≤ ε).trans (le_of_lt (ex2SigmaVal_gt hn hε0 hε1))
  intro a b hab
  rw [ex2Sigma_def, ex2Sigma_def]
  split_ifs with ha hb
  · exact le_rfl
  · exfalso; have : a.1 ≤ b.1 := hab; omega
  · exact hε2_le
  · exact le_rfl

/-- Coordinate box bound for `ex2Eps` and any matrix `X` with `|X i j| = (Real.sqrt n)⁻¹` and
`2 ≤ n`: `deltaBound X (ex2Eps n ε) (ex2Eps n ε) j = 2 / Real.sqrt n`. -/
theorem ex2_deltaBound_eq {n : ℕ} (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹) (ε : ℝ) (j : Fin n) :
    deltaBound X (ex2Eps n ε) (ex2Eps n ε) j = 2 / Real.sqrt n := by
  rw [deltaBound_def]
  have hterm : ∀ k : Fin n,
      |X k j| * (ex2Eps n ε k.castSucc + ex2Eps n ε k.castSucc) =
        (2 / Real.sqrt n) * ex2Eps n ε k.castSucc := fun k ↦ by rw [hXabs k j]; ring
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), ← Finset.mul_sum]
  let k₀ : Fin n := ⟨0, by omega⟩
  have hsum_eps : ∑ k : Fin n, ex2Eps n ε k.castSucc = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hk₀_val : ex2Eps n ε k₀.castSucc = 1 / 2 := by rw [ex2Eps_def]; simp [k₀]
    have hrest : ∑ k ∈ Finset.univ.erase k₀, ex2Eps n ε k.castSucc = 1 / 2 := by
      have hconst : ∀ k ∈ Finset.univ.erase k₀,
          ex2Eps n ε k.castSucc = 1 / (2 * ((n : ℝ) - 1)) := fun k hk ↦ by
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        rw [ex2Eps_def, Fin.val_castSucc, ite_eq_right (fun h0 ↦ hne (Fin.ext h0)),
          ite_eq_left k.isLt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem
        (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
      field_simp [hn1_ne]
    rw [hk₀_val, hrest]; norm_num
  rw [hsum_eps, mul_one]

/-- Exact two-term tail identity for `ex2Sigma` when `2 ≤ n` and `0 ≤ ε ≤ 1 / (2 * (n - 1))`:
`σ_{n-2}^2 (2/√n)^2 + σ_{n-1}^2 (2/√n)^2 = 4 ε^2`. -/
theorem ex2_tail_two_sum_eq {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) :
    ex2Sigma n ε ⟨n - 2, by omega⟩ ^ 2 * (2 / Real.sqrt n) ^ 2 +
      ex2Sigma n ε ⟨n - 1, by omega⟩ ^ 2 * (2 / Real.sqrt n) ^ 2 = 4 * ε ^ 2 := by
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hε_half : ε ≤ 1 / 2 := hε1.trans (inv_two_mul_pred_le_half hn)
  have hε2_le : ε ^ 2 ≤ 1 := by nlinarith
  have hnn : 0 ≤ (n : ℝ) * ε ^ 2 - ε ^ 4 := by nlinarith [sq_nonneg ε]
  have hσ2 : ex2Sigma n ε ⟨n - 2, by omega⟩ ^ 2 = (n : ℝ) * ε ^ 2 - ε ^ 4 := by
    rw [ex2Sigma_def, ite_eq_left (by dsimp; omega), ex2SigmaVal_def, Real.sq_sqrt hnn]
  have hσ1 : ex2Sigma n ε ⟨n - 1, by omega⟩ ^ 2 = ε ^ 4 := by
    rw [ex2Sigma_def, ite_eq_right (by dsimp; omega)]; ring
  have hsq_sqrt : (2 / Real.sqrt n) ^ 2 = 4 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  rw [hσ2, hσ1, hsq_sqrt]; field_simp [hn_ne]; ring

private lemma ex2_tail_n_sub_two {n : ℕ} (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) :
    ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
        ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2 = 4 * ε ^ 2 := by
  rw [sum_tail_n_sub_two hn, ex2_deltaBound_eq hn hXabs, ex2_deltaBound_eq hn hXabs]
  exact ex2_tail_two_sum_eq hn hε0 hε1

private lemma ex2_last_tail_lt_budget {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j) :
    ∑ j : Fin n with (⟨n - 1, by omega⟩ : Fin n) ≤ j,
        ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2 <
      4 * gammaConst a v z ^ 2 * ε ^ 2 := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ (⟨n - 1, by omega⟩ : Fin n) ≤ j) =
      {⟨n - 1, by omega⟩} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, Fin.le_def]; omega
  have hσ1 : ex2Sigma n ε ⟨n - 1, by omega⟩ = ε ^ 2 := by
    rw [ex2Sigma_def, ite_eq_right (by dsimp; omega)]
  have hsq_sqrt : (2 / Real.sqrt n) ^ 2 = 4 / (n : ℝ) := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
  rw [hfilt, Finset.sum_singleton, ex2_deltaBound_eq hn hXabs, hσ1,
    show (ε ^ 2) ^ 2 = ε ^ 4 by ring, hsq_sqrt]
  have hγ_low := gammaConst_ge_sqrt_one_sub_sq_gramSingularValue (by omega) hnm hv hriesz
  rw [hσ ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩,
    show (⟨n - 1, _⟩ : Fin n) = _ from rfl, hσ1, show (ε ^ 2) ^ 2 = ε ^ 4 by ring] at hγ_low
  have hn' : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hε_half : ε ≤ 1 / 2 := hε1.trans (inv_two_mul_pred_le_half hn)
  have hε2_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h1ε : 0 ≤ 1 - ε ^ 4 := by nlinarith [sq_nonneg ε]
  have hγ_sq : 1 - ε ^ 4 ≤ gammaConst a v z ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hγ_low 2; rwa [Real.sq_sqrt h1ε] at hsq
  have hdiv_le : ε ^ 2 / (n : ℝ) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hlt1 : ε ^ 2 / (n : ℝ) < 1 - ε ^ 4 := by nlinarith [sq_nonneg ε]
  have h4pos : 0 < 4 * ε ^ 2 := by positivity
  calc ε ^ 4 * (4 / (n : ℝ)) = (ε ^ 2 / (n : ℝ)) * (4 * ε ^ 2) := by ring
    _ < (1 - ε ^ 4) * (4 * ε ^ 2) := mul_lt_mul_of_pos_right hlt1 h4pos
    _ ≤ gammaConst a v z ^ 2 * (4 * ε ^ 2) := mul_le_mul_of_nonneg_right hγ_sq h4pos.le
    _ = 4 * gammaConst a v z ^ 2 * ε ^ 2 := by ring

/-- Petrov–Galerkin error bound `‖hStar - hPG‖ ≤ ε⁻¹` for the `ex2Sigma` / `ex2Eps` profile
under trial, test, and Riesz orthonormality when `2 ≤ n` and `0 < ε`. -/
theorem ex2_petrovGalerkin_error_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    {hStar hPG : H} (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hriesz : Orthonormal ℝ (rieszRep a z)) (hsol : IsVariationalSol a b hStar)
    (hPG_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG)
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j)
    (htrue : trueDist v hStar (Fin.last n) = ε) :
    ‖hStar - hPG‖ ≤ ε⁻¹ := by
  have hn_pos : 0 < n := by omega
  let k₁ : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.zero_lt_one⟩
  have hσ_last : gramSingularValue a v z k₁ = ε ^ 2 := by
    rw [hσ k₁, ex2Sigma_def, ite_eq_right (by dsimp [k₁]; omega)]
  have hbound := norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep hn_pos hv hz hriesz
    (by rw [hσ_last]; positivity) hsol hPG_sol
  rw [hσ_last, ← trueDist_def, htrue, show (ε ^ 2)⁻¹ * ε = ε⁻¹ by field_simp [hε0.ne']] at hbound
  exact hbound

/-- Strict cutoff lower bound `⟨n - 2, _⟩ ≤ knapsackCutoffIndex ...` for the `ex2Sigma` /
`ex2Eps` profile when `2 ≤ n`, `0 < ε ≤ 1 / (2 * (n - 1))`, `|X i j| = (Real.sqrt n)⁻¹`, and
`gammaConst a v z < 1`. -/
theorem ex2_cutoffIndex_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) {a : H →L[ℝ] H →L[ℝ] ℝ} (v : Fin n → H) (z : Fin m → H)
    (hγ : gammaConst a v z < 1) (hC : 0 ≤ 4 * gammaConst a v z ^ 2 * ε ^ 2)
    (hgt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n, ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2) :
    (⟨n - 2, by omega⟩ : Fin n) ≤
      knapsackCutoffIndex (ex2Sigma n ε) (deltaBound X (ex2Eps n ε) (ex2Eps n ε))
        (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt := by
  classical
  have hγ_nn := gammaConst_nonneg a v z
  have hγ_sq : gammaConst a v z ^ 2 < 1 := by nlinarith
  have hC_lt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
        ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2 := by
    rw [ex2_tail_n_sub_two hn hXabs hε0.le hε1]; nlinarith [sq_pos_of_pos hε0]
  rw [knapsackCutoffIndex_def]
  exact Finset.le_max' _ (⟨n - 2, by omega⟩ : Fin n)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_lt⟩)

/-- Exact identification of `knapsackCutoffIndex` as `⟨n - 2, _⟩` for the `ex2Sigma` / `ex2Eps`
profile when `2 ≤ n ≤ m`, `0 < ε ≤ 1 / (2 * (n - 1))`, `|X i j| = (Real.sqrt n)⁻¹`,
`v` and `rieszRep a z` are orthonormal, and `gammaConst a v z < 1`. -/
theorem ex2_cutoffIndex_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j)
    (hγ : gammaConst a v z < 1) (hC : 0 ≤ 4 * gammaConst a v z ^ 2 * ε ^ 2)
    (hgt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n, ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2) :
    knapsackCutoffIndex (ex2Sigma n ε) (deltaBound X (ex2Eps n ε) (ex2Eps n ε))
        (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt = ⟨n - 2, by omega⟩ := by
  set ℓ := knapsackCutoffIndex (ex2Sigma n ε) (deltaBound X (ex2Eps n ε) (ex2Eps n ε))
    (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt
  have hge : (⟨n - 2, by omega⟩ : Fin n) ≤ ℓ :=
    ex2_cutoffIndex_ge hn hXabs hε0 hε1 v z hγ hC hgt
  have hne : ℓ ≠ ⟨n - 1, by omega⟩ := fun hEq ↦ by
    have hlt := lt_sum_tail_knapsackCutoffIndex (ex2Sigma n ε)
      (deltaBound X (ex2Eps n ε) (ex2Eps n ε)) (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt
    change 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n with ℓ ≤ j,
        ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2 at hlt
    rw [hEq] at hlt
    linarith [ex2_last_tail_lt_budget hn hnm (X := X) hXabs hε0 hε1 hv hriesz hσ]
  exact fin_eq_sub_two hn hge hne

/-- Exact identification of `knapsackCutoffIndex` as `⟨n - 2, _⟩` for the `ex2Sigma` / `ex2Eps`
profile in the square case `m = n` without needing an external `gammaConst a v z < 1` assumption. -/
theorem ex2_cutoffIndex_eq_of_finrank_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) (hm : m = n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ)))
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j)
    (hC : 0 ≤ 4 * gammaConst a v z ^ 2 * ε ^ 2)
    (hgt : 4 * gammaConst a v z ^ 2 * ε ^ 2 <
      ∑ j : Fin n, ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2) :
    knapsackCutoffIndex (ex2Sigma n ε) (deltaBound X (ex2Eps n ε) (ex2Eps n ε))
        (4 * gammaConst a v z ^ 2 * ε ^ 2) hC hgt = ⟨n - 2, by omega⟩ := by
  have hγ_eq := gammaConst_eq_sqrt_one_sub_sq_gramSingularValue (by omega) hm hv hriesz
  have hσ_eq : gramSingularValue a v z ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = ε ^ 2 := by
    rw [hσ ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩, ex2Sigma_def,
      ite_eq_right (by dsimp; omega)]
  have hε_half : ε ≤ 1 / 2 := hε1.trans (inv_two_mul_pred_le_half hn)
  have hε2_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h1ε : 0 ≤ 1 - (ε ^ 2) ^ 2 := by nlinarith [sq_nonneg ε]
  have hlt1 : 1 - (ε ^ 2) ^ 2 < 1 := by nlinarith [pow_pos hε0 4]
  have hγ_lt : gammaConst a v z < 1 := by
    rw [hγ_eq, hσ_eq]
    calc Real.sqrt (1 - (ε ^ 2) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1ε hlt1
      _ = 1 := Real.sqrt_one
  exact ex2_cutoffIndex_eq hn hm.ge hXabs hε0 hε1 hv hriesz hσ hγ_lt hC hgt

/-- Non-strict `≥`-cutoff identification for the `ex2Sigma` / `ex2Eps` profile, valid for all
`2 ≤ n ≤ m` (including `γ = 1`): the largest `ℓ' : Fin n` with
`4 * γ^2 * ε^2 ≤ ∑ j with ℓ' ≤ j, σ j ^ 2 * δ j ^ 2` equals `⟨n - 2, _⟩`. -/
theorem ex2_geCutoff_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) {X : Matrix (Fin n) (Fin n) ℝ}
    (hXabs : ∀ i j : Fin n, |X i j| = (Real.sqrt n)⁻¹) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j) :
    ∃ hne : (Finset.univ.filter fun ℓ' : Fin n ↦
        4 * gammaConst a v z ^ 2 * ε ^ 2 ≤
          ∑ j : Fin n with ℓ' ≤ j,
            ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2).Nonempty,
      (Finset.univ.filter fun ℓ' : Fin n ↦
        4 * gammaConst a v z ^ 2 * ε ^ 2 ≤
          ∑ j : Fin n with ℓ' ≤ j,
            ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2).max' hne =
        ⟨n - 2, by omega⟩ := by
  classical
  have hγ_le := gammaConst_le_one_of_orthonormal v hriesz
  have hγ_nn := gammaConst_nonneg a v z
  have hγ_sq : gammaConst a v z ^ 2 ≤ 1 := by nlinarith
  have hk2_mem : (⟨n - 2, by omega⟩ : Fin n) ∈ Finset.univ.filter fun ℓ' : Fin n ↦
      4 * gammaConst a v z ^ 2 * ε ^ 2 ≤
        ∑ j : Fin n with ℓ' ≤ j,
          ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ex2_tail_n_sub_two hn hXabs hε0.le hε1]; nlinarith [sq_nonneg ε]
  refine ⟨⟨⟨n - 2, by omega⟩, hk2_mem⟩, ?_⟩
  set ℓ' := (Finset.univ.filter fun ℓ' : Fin n ↦
      4 * gammaConst a v z ^ 2 * ε ^ 2 ≤
        ∑ j : Fin n with ℓ' ≤ j,
          ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2).max'
      ⟨⟨n - 2, by omega⟩, hk2_mem⟩
  have hge : (⟨n - 2, by omega⟩ : Fin n) ≤ ℓ' := Finset.le_max' _ _ hk2_mem
  have hne : ℓ' ≠ ⟨n - 1, by omega⟩ := fun hEq ↦ by
    have hle := (Finset.mem_filter.mp
      (Finset.max'_mem _ ⟨(⟨n - 2, by omega⟩ : Fin n), hk2_mem⟩)).2
    change 4 * gammaConst a v z ^ 2 * ε ^ 2 ≤
      ∑ j : Fin n with ℓ' ≤ j,
        ex2Sigma n ε j ^ 2 * deltaBound X (ex2Eps n ε) (ex2Eps n ε) j ^ 2 at hle
    rw [hEq] at hle
    linarith [ex2_last_tail_lt_budget hn hnm (X := X) hXabs hε0 hε1 hv hriesz hσ]
  exact fin_eq_sub_two hn hge hne

/-- Multi-slice error bound `‖hStar - hMS‖ ≤ Real.sqrt (8 / n + ε ^ 2)` for the `ex2Sigma` /
`ex2Eps` profile when `2 ≤ n`, `0 < ε ≤ 1 / (2 * (n - 1))`, and `|D.V i j| = (Real.sqrt n)⁻¹`
(valid unconditionally even if `γ = 1`). -/
theorem ex2_multiSlice_error_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hsol : IsVariationalSol a b hStar)
    (hMS_sol : IsMultiSliceSol a b v z (ex2Eps n ε) hMS)
    (hD : D.IsFullSVD (gramMatrix a v z))
    (hDV : ∀ i j : Fin n, |D.V i j| = (Real.sqrt n)⁻¹)
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j)
    (htrue : trueDist v hStar = ex2Eps n ε) :
    ‖hStar - hMS‖ ≤ Real.sqrt (8 / (n : ℝ) + ε ^ 2) := by
  have hhStar : ∀ k : Fin (n + 1), hStar ∈ slice (nestedSubspace v k) (ex2Eps n ε k) := fun k ↦ by
    rw [mem_slice_iff, ← trueDist_def, htrue]
  have hbase := isMultiSliceSol_norm_sub_le_of_isFullSVD hv hsol hhStar hMS_sol hD
  rw [show gramSingularValue a v z = ex2Sigma n ε from funext hσ, htrue,
    ex2Eps_last (by omega)] at hbase
  have hγ_le := gammaConst_le_one_of_orthonormal v hriesz
  have hγ_nn := gammaConst_nonneg a v z
  have hγ_sq : gammaConst a v z ^ 2 ≤ 1 := by nlinarith
  have hC_le : 4 * gammaConst a v z ^ 2 * ε ^ 2 ≤
      ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
        ex2Sigma n ε j ^ 2 * deltaBound D.V (ex2Eps n ε) (ex2Eps n ε) j ^ 2 := by
    rw [ex2_tail_n_sub_two hn hDV hε0.le hε1]; nlinarith [sq_nonneg ε]
  have htail := boxEllipsoidMax_le_sum_tail_of_le (ex2Sigma n ε)
    (deltaBound D.V (ex2Eps n ε) (ex2Eps n ε)) (4 * gammaConst a v z ^ 2 * ε ^ 2)
    (by positivity) (ex2Sigma_nonneg n ε) (ex2Sigma_antitone hn hε0 hε1)
    (Or.inr (ex2Sigma_pos hn hε0 hε1)) ⟨n - 2, by omega⟩ hC_le
  have htail_val :
      ∑ j : Fin n with (⟨n - 2, by omega⟩ : Fin n) ≤ j,
          deltaBound D.V (ex2Eps n ε) (ex2Eps n ε) j ^ 2 = 8 / (n : ℝ) := by
    rw [sum_tail_n_sub_two hn, ex2_deltaBound_eq hn hDV, ex2_deltaBound_eq hn hDV,
      div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  exact hbase.trans (Real.sqrt_le_sqrt (by linarith [htail, htail_val]))

/-- Multi-slice error bound `‖hStar - hMS‖ ≤ 3 / Real.sqrt n` for the `ex2Sigma` / `ex2Eps`
profile when `2 ≤ n`, `0 < ε ≤ 1 / (2 * (n - 1))`, and `|D.V i j| = (Real.sqrt n)⁻¹`. -/
theorem ex2_multiSlice_error_le_three_div_sqrt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / (2 * (n - 1 : ℝ))) {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin n → H} {z : Fin m → H} {hStar hMS : H} {D : Matrix.FullSVD m n}
    (hv : Orthonormal ℝ v) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hsol : IsVariationalSol a b hStar)
    (hMS_sol : IsMultiSliceSol a b v z (ex2Eps n ε) hMS)
    (hD : D.IsFullSVD (gramMatrix a v z))
    (hDV : ∀ i j : Fin n, |D.V i j| = (Real.sqrt n)⁻¹)
    (hσ : ∀ j : Fin n, gramSingularValue a v z j = ex2Sigma n ε j)
    (htrue : trueDist v hStar = ex2Eps n ε) :
    ‖hStar - hMS‖ ≤ 3 / Real.sqrt n := by
  have hbase := ex2_multiSlice_error_le hn hε0 hε1 hv hriesz hsol hMS_sol hD hDV hσ htrue
  have hε_sq_le : ε ^ 2 ≤ 1 / (n : ℝ) :=
    (pow_le_pow_left₀ hε0.le hε1 2).trans <|
      (by rw [div_pow, one_pow] : (1 / (2 * ((n : ℝ) - 1))) ^ 2 = 1 / (2 * ((n : ℝ) - 1)) ^ 2) ▸
        inv_sq_two_mul_pred_le_inv hn
  have hsum_le : 8 / (n : ℝ) + ε ^ 2 ≤ 9 / (n : ℝ) := by
    rw [show (9 : ℝ) / n = 8 / n + 1 / n by ring]; exact add_le_add le_rfl hε_sq_le
  calc
    ‖hStar - hMS‖ ≤ Real.sqrt (8 / (n : ℝ) + ε ^ 2) := hbase
    _ ≤ Real.sqrt (9 / (n : ℝ)) := Real.sqrt_le_sqrt hsum_le
    _ = 3 / Real.sqrt n := by
          rw [Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]

/-- Normalized `4 × 4` symmetric Walsh–Hadamard matrix with entries `± 1 / 2`. -/
noncomputable def hadamardFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 % 2 * (j.1 % 2) + i.1 / 2 * (j.1 / 2)) % 2 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ)

/-- Definitional expansion of `hadamardFour`. -/
theorem hadamardFour_def :
    hadamardFour = Matrix.of fun i j : Fin 4 ↦
      if (i.1 % 2 * (j.1 % 2) + i.1 / 2 * (j.1 / 2)) % 2 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ) :=
  rfl

/-- Entry evaluation of `hadamardFour`. -/
@[simp, grind =]
theorem hadamardFour_apply (i j : Fin 4) :
    hadamardFour i j =
      if (i.1 % 2 * (j.1 % 2) + i.1 / 2 * (j.1 / 2)) % 2 = 0 then (1 / 2 : ℝ) else (-1 / 2 : ℝ) :=
  rfl

/-- `hadamardFour` belongs to the orthogonal group `Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem hadamardFour_mem_orthogonalGroup :
    hadamardFour ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> norm_num [hadamardFour_apply]

/-- Every entry of `hadamardFour` has absolute value `(Real.sqrt 4)⁻¹ = 1 / 2`. -/
theorem abs_hadamardFour_apply (i j : Fin 4) :
    |hadamardFour i j| = (Real.sqrt 4)⁻¹ := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  fin_cases i <;> fin_cases j <;> norm_num [hadamardFour_apply]

/-- Concrete `n = 4` Walsh–Hadamard Hilbert-space realization of the `ex2Sigma` / `ex2Eps` profile
on `EuclideanSpace ℝ (Fin 8)` with `ε = 1 / 12` and `X = hadamardFour`: verifies orthonormality,
variational optimality, full-SVD and distance conditions, unique existence of `hPG` and `hMS`,
upper bounds `‖hStar - hMS‖ ≤ 3 / 2` and `‖hStar - hPG‖ ≤ 12`, and strict separation
`11 < ‖hStar - hPG‖` and `‖hStar - hMS‖ < ‖hStar - hPG‖`. -/
theorem ex2_hadamard_realization_fin_four :
    let H := EuclideanSpace ℝ (Fin 8)
    let e : Fin 8 → H := fun i ↦ EuclideanSpace.single i 1
    let ε : ℝ := 1 / 12
    let a : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
    let v : Fin 4 → H := fun j ↦ e ⟨j.1, by omega⟩
    let z : Fin 4 → H := fun j ↦
      ex2Sigma 4 ε j • adaptedBasisV v hadamardFour j +
        Real.sqrt (1 - ex2Sigma 4 ε j ^ 2) • e ⟨4 + j.1, by omega⟩
    let hStar : H :=
      (∑ j : Fin 4,
        Real.sqrt (ex2Eps 4 ε j.castSucc ^ 2 - ex2Eps 4 ε j.succ ^ 2) • e ⟨j.1, by omega⟩) +
        ε • e 7
    let b : H →L[ℝ] ℝ := a hStar
    let D : Matrix.FullSVD 4 4 := ⟨1, ex2Sigma 4 ε ∘ Fin.cast (min_self 4), hadamardFour⟩
    Orthonormal ℝ v ∧ Orthonormal ℝ z ∧ Orthonormal ℝ (rieszRep a z) ∧
    IsVariationalSol a b hStar ∧ trueDist v hStar = ex2Eps 4 ε ∧
    D.IsFullSVD (gramMatrix a v z) ∧
    (∃! hPG : H, IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 4))
      (nestedSubspace z (Fin.last 4)) hPG) ∧
    (∃! hMS : H, IsMultiSliceSol a b v z (ex2Eps 4 ε) hMS) ∧
    ∀ hPG hMS : H,
      IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 4)) (nestedSubspace z (Fin.last 4)) hPG →
      IsMultiSliceSol a b v z (ex2Eps 4 ε) hMS →
      ‖hStar - hMS‖ ≤ 3 / 2 ∧ ‖hStar - hPG‖ ≤ 12 ∧ 11 < ‖hStar - hPG‖ ∧
      ‖hStar - hMS‖ < ‖hStar - hPG‖ := by
  intro H e ε a v z hStar b D
  have hε0 : 0 < ε := by norm_num [ε]
  have hε1 : ε ≤ 1 / (2 * ((4 : ℕ) - 1 : ℝ)) := by norm_num [ε]
  have hε_nn := ex2Eps_nonneg (by decide : 2 ≤ 4) hε0.le (ε := ε)
  have hε_anti := ex2Eps_antitone (by decide) hε1
  have hσ_nn := ex2Sigma_nonneg 4 ε; have hσ_pos := ex2Sigma_pos (by decide) hε0 hε1
  have hσ_le : ∀ j, ex2Sigma 4 ε j ≤ 1 := fun j ↦ by
    rw [ex2Sigma_def]; split_ifs
    · exact ex2SigmaVal_le_one (by decide) hε0.le hε1
    · norm_num [ε]
  have hσ_anti := ex2Sigma_antitone (by decide) hε0 hε1
  have hε_last : ex2Eps 4 ε (Fin.last 4) = ε := ex2Eps_last (by decide) ε
  obtain ⟨hv_ortho, htrue_raw⟩ :=
    trueDist_eq_of_euclidean_profile (by decide : 0 < 4) (ex2Eps 4 ε) hε_nn hε_anti
  have hStar_def : hStar =
      (∑ j : Fin 4,
        Real.sqrt (ex2Eps 4 ε j.castSucc ^ 2 - ex2Eps 4 ε j.succ ^ 2) • e ⟨j.1, by omega⟩) +
        ex2Eps 4 ε (Fin.last 4) • e ⟨2 * 4 - 1, by omega⟩ := by rw [hε_last]; rfl
  have htrue_eq : trueDist v hStar = ex2Eps 4 ε := by rwa [← hStar_def] at htrue_raw
  obtain ⟨hz_ortho, hriesz_ortho, hD, hσ_eq⟩ :=
    orthonormal_z_and_isFullSVD_of_euclidean_profile (by decide : 0 < 4) (ex2Sigma 4 ε) hσ_nn hσ_le
      hσ_anti hadamardFour_mem_orthogonalGroup z (fun _ ↦ rfl)
  have hσ_last_pos : 0 < gramSingularValue a v z ⟨4 - 1, by decide⟩ := by
    rw [hσ_eq]; exact hσ_pos _
  have hPG_uniq := existsUnique_petrovGalerkinSol_of_finrank_eq (by decide : 0 < 4) rfl a b
    hv_ortho hz_ortho hσ_last_pos
  have hhStar : ∀ k : Fin 5, hStar ∈ slice (nestedSubspace v k) (ex2Eps 4 ε k) := fun k ↦ by
    rw [mem_slice_iff, ← trueDist_def, htrue_eq]
  have hMS_uniq := existsUnique_isMultiSliceSol_of_forall_mem_slice a b v z (ex2Eps 4 ε)
    (by decide : 0 < 4) hv_ortho hσ_last_pos hhStar
  obtain ⟨hPG₀_sol, hPG₀_err⟩ := petrovGalerkin_of_euclidean_profile (by decide : 0 < 4)
    (ex2Eps 4 ε) hε_nn (ex2Sigma 4 ε) hσ_pos hσ_le hadamardFour_mem_orthogonalGroup z
    (fun _ ↦ rfl) hStar hStar_def
  have hPG₀_norm : ‖hStar - _‖ = 12 := hPG₀_err.trans <| by
    have hkLast_σ : ex2Sigma 4 ε ⟨4 - 1, by decide⟩ = ε ^ 2 := by
      rw [ex2Sigma_def, ite_eq_right (by decide)]
    rw [hε_last, hkLast_σ]; norm_num [ε]
  refine ⟨hv_ortho, hz_ortho, hriesz_ortho, fun _ ↦ rfl, htrue_eq, hD, hPG_uniq, hMS_uniq,
    fun hPG hMS hPG_sol hMS_sol ↦ ?_⟩
  have hPG_norm : ‖hStar - hPG‖ = 12 := by rw [hPG_uniq.unique hPG_sol hPG₀_sol, hPG₀_norm]
  have hDV : ∀ i j : Fin 4, |D.V i j| = (Real.sqrt (4 : ℕ))⁻¹ := fun i j ↦
    abs_hadamardFour_apply i j
  have hMS_bound := ex2_multiSlice_error_le_three_div_sqrt (by decide) hε0 hε1 hv_ortho
    hriesz_ortho (fun _ ↦ rfl) hMS_sol hD hDV hσ_eq htrue_eq
  rw [Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hMS_bound
  refine ⟨hMS_bound, by linarith, by linarith, by linarith⟩

end Example2

end Papers.arxiv_1805_03910
