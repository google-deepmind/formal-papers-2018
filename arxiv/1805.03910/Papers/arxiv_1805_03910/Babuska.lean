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

public import Papers.arxiv_1805_03910.Defs
public import PaperLib.NumericalAnalysis.FiniteElement.ComplexBabuska
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Gram Inf–Sup Stability and Repaired Babuška–Xu–Zikatanov Petrov–Galerkin Bounds

This module formalizes the Gram singular-value inf–sup stability theory and the repaired
Petrov–Galerkin existence, uniqueness, and sharp error bounds from Section 2 of Herzet, Diallo, and
Héas (`CRM_MSROM.tex`, `arXiv:1805.03910v1`, submitted 2018-05-10).

## Main declarations

* `Papers.arxiv_1805_03910.gramSingularValue_le_one_of_orthonormal`: when `v` and `rieszRep a z`
  are orthonormal, every Gram singular value satisfies `σ_j ≤ 1`.
* `Papers.arxiv_1805_03910.le_card_of_gramSingularValue_pos`: positivity of the `n`-th Gram
  singular value forces `n ≤ m`.
* `Papers.arxiv_1805_03910.gramSingularValue_last_mul_norm_le_bilinearComp`,
  `Papers.arxiv_1805_03910.satisfiesInfSupWith_bilinearComp_of_gramSingularValue_pos`: discrete
  inf–sup stability of `a` restricted to `nestedSubspace v (Fin.last n) ×`
  `nestedSubspace z (Fin.last m)` with constant `σ_n = gramSingularValue a v z ⟨n - 1, ...⟩`.
* `Papers.arxiv_1805_03910.testSpaceNorm`: operator norm `‖a|_{H × Z_m}‖` of the
  test-restricted bilinear form, with `testSpaceNorm_def`, `testSpaceNorm_nonneg`,
  `testSpaceNorm_le_opNorm`, and `testSpaceNorm_le_one_of_orthonormal_rieszRep`.
* `Papers.arxiv_1805_03910.petrovGalerkinSol_unique_zero`,
  `Papers.arxiv_1805_03910.petrovGalerkinSol_unique_of_gramSingularValue_pos`,
  `Papers.arxiv_1805_03910.existsUnique_petrovGalerkinSol_of_finrank_eq`: uniqueness of
  Petrov–Galerkin solutions for `σ_n > 0` (and `n = 0`), and existence + uniqueness when `m = n`.
* `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_testSpaceNorm_div`,
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_opNorm_div`,
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep`,
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_sqrt_gammaConst`: sharp Xu–Zikatanov
  and orthogonal Pythagoras error bounds.
* `Papers.arxiv_1805_03910.exists_not_petrovGalerkin_bound_sigma_ratio`,
  `Papers.arxiv_1805_03910.exists_not_petrovGalerkinSol_of_lt`: `EuclideanSpace ℝ (Fin 2)`
  counterexamples witnessing the two statement discrepancies in Theorem 1 (Eq. (9)) of the source.

## Source correspondence

This module corresponds to `CRM_MSROM.tex` (`arXiv:1805.03910v1`, submitted 2018-05-10),
Sections 1 and 2:
* Theorem 1 (Eq. (9), lines 101–105): repaired via
  `Papers.arxiv_1805_03910.petrovGalerkinSol_unique_of_gramSingularValue_pos`,
  `Papers.arxiv_1805_03910.existsUnique_petrovGalerkinSol_of_finrank_eq`,
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_testSpaceNorm_div`,
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_opNorm_div`,
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep`, and
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_sqrt_gammaConst`.
* Section 2 ONB specialization (line 169) and Examples 1–2 (lines 208, 267; Eqs. (18) and (24)):
  `Papers.arxiv_1805_03910.gramSingularValue_le_one_of_orthonormal`,
  `Papers.arxiv_1805_03910.testSpaceNorm_le_one_of_orthonormal_rieszRep`, and
  `Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep`.

## Formalization notes

Two statement discrepancies occur in Theorem 1 (Eq. (9), lines 101–105 of `CRM_MSROM.tex`,
`arXiv:1805.03910v1`):
1. **Existence when `m > n`**: For `m > n` (the standing regime `m ≥ n` of line 50), `σ_n > 0`
   implies discrete trial inf–sup stability and uniqueness of Petrov–Galerkin solutions, but does
   not imply existence (`Papers.arxiv_1805_03910.exists_not_petrovGalerkinSol_of_lt`, with
   `n = 1, m = 2`, `a = innerSL ℝ`, `v = ![e₀]`, `z = ![e₀, e₁]`, and `hStar = e₁`). Existence and
   uniqueness hold unconditionally when `m = n`
   (`Papers.arxiv_1805_03910.existsUnique_petrovGalerkinSol_of_finrank_eq`), while the sharp
   error bounds hold whenever a Petrov–Galerkin solution exists.
2. **Error-bound factor `σ_1 / σ_n`**: Eq. (9) states
   `‖hStar - hPG‖ ≤ (σ_1 / σ_n) * dist(hStar, V_n)`. Because `σ_1` only bounds `a` on
   `V_n × Z_m`, it can be strictly smaller than `testSpaceNorm a z = ‖a|_{H × Z_m}‖`, even when
   `a` is coercive, `m = n = 1`, and `v`, `z`, and `rieszRep a z` are orthonormal
   (`Papers.arxiv_1805_03910.exists_not_petrovGalerkin_bound_sigma_ratio`, where
   `σ_1 / σ_n = 1` and `dist(hStar, V_1) = 1` while `‖hStar - hPG‖ = 2`). Replacing `σ_1` by
   `testSpaceNorm a z` yields the sharp Xu–Zikatanov bound `testSpaceNorm a z / σ_n`
   (`Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_testSpaceNorm_div`), which specializes
   to `σ_n⁻¹` when `z` and `rieszRep a z` are orthonormal
   (`Papers.arxiv_1805_03910.norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep`),
   matching lines 208 and 267 of `CRM_MSROM.tex` (Eqs. (18) and (24)).
-/

@[expose] public section

namespace Papers.arxiv_1805_03910

open scoped InnerProductSpace Matrix

/-! ### 1. Gram Inf–Sup and Riesz Orthonormality Bounds -/

section TestSpaceNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operator norm `‖a|_{H × Z_m}‖` of the bilinear form `a` restricted in its second argument to
`Z_m = nestedSubspace z (Fin.last m)`. -/
noncomputable def testSpaceNorm (a : H →L[ℝ] H →L[ℝ] ℝ) {m : ℕ} (z : Fin m → H) : ℝ :=
  ‖a.bilinearComp (ContinuousLinearMap.id ℝ H) (nestedSubspace z (Fin.last m)).subtypeL‖

/-- Definitional characterization of `Papers.arxiv_1805_03910.testSpaceNorm`. -/
theorem testSpaceNorm_def (a : H →L[ℝ] H →L[ℝ] ℝ) {m : ℕ} (z : Fin m → H) :
    testSpaceNorm a z =
      ‖a.bilinearComp (ContinuousLinearMap.id ℝ H) (nestedSubspace z (Fin.last m)).subtypeL‖ :=
  rfl

/-- Nonnegativity of `Papers.arxiv_1805_03910.testSpaceNorm`. -/
theorem testSpaceNorm_nonneg (a : H →L[ℝ] H →L[ℝ] ℝ) {m : ℕ} (z : Fin m → H) :
    0 ≤ testSpaceNorm a z :=
  norm_nonneg _

/-- The test-restricted norm `testSpaceNorm a z` is bounded above by the ambient operator norm
`‖a‖`. -/
theorem testSpaceNorm_le_opNorm (a : H →L[ℝ] H →L[ℝ] ℝ) {m : ℕ} (z : Fin m → H) :
    testSpaceNorm a z ≤ ‖a‖ := by
  rw [testSpaceNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg a) (norm_nonneg x))
    fun y ↦ ?_
  simpa [ContinuousLinearMap.bilinearComp_apply, Submodule.norm_coe] using a.le_opNorm₂ x y.1

end TestSpaceNorm

section GramBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When `v` and the Riesz representers `rieszRep a z` are orthonormal, every Gram singular value
satisfies `gramSingularValue a v z j ≤ 1`. -/
theorem gramSingularValue_le_one_of_orthonormal {m n : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ (rieszRep a z)) (j : Fin n) :
    gramSingularValue a v z j ≤ 1 := by
  rw [gramSingularValue_def]
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) j
  rw [one_mul]
  let w : H := ∑ k : Fin n, x k • v k
  have hw_sq : ‖w‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hv.inner_sum, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [conj_trivial, Real.norm_eq_abs, sq_abs, sq]
  have hGx_sq : ‖(gramMatrix a v z).toEuclideanLin x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← hw_sq]
    have hcoord : ∀ i : Fin m,
        ‖(gramMatrix a v z).toEuclideanLin x i‖ ^ 2 = ‖⟪rieszRep a z i, w⟫_ℝ‖ ^ 2 := by
      intro i
      have hi : (gramMatrix a v z).toEuclideanLin x i = ⟪rieszRep a z i, w⟫_ℝ := by
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, gramMatrix_apply, w,
          inner_sum, real_inner_smul_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hi]
    simp_rw [hcoord]
    exact hz.sum_inner_products_le w
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hGx_sq

/-- If the `n`-th Gram singular value `gramSingularValue a v z ⟨n - 1, ...⟩` is positive for
`0 < n`, then `n ≤ m`. -/
theorem le_card_of_gramSingularValue_pos {m n : ℕ} (hn : 0 < n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hpos : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :
    n ≤ m := by
  rw [gramSingularValue_def, Fin.val_mk, LinearMap.singularValues_pos_iff_lt_finrank_range] at hpos
  have hle : Module.finrank ℝ (LinearMap.range (gramMatrix a v z).toEuclideanLin) ≤ m := by
    calc
      Module.finrank ℝ (LinearMap.range (gramMatrix a v z).toEuclideanLin)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
      _ = m := by rw [finrank_euclideanSpace, Fintype.card_fin]
  omega

/-- Discrete inf–sup inequality for `a` restricted to `V_n × Z_m` with constant
`σ_n = gramSingularValue a v z ⟨n - 1, ...⟩`. -/
theorem gramSingularValue_last_mul_norm_le_bilinearComp {m n : ℕ} (hn : 0 < n)
    (a : H →L[ℝ] H →L[ℝ] ℝ) {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (u : nestedSubspace v (Fin.last n)) :
    gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ * ‖(u : H)‖ ≤
      ‖a.bilinearComp (nestedSubspace v (Fin.last n)).subtypeL
        (nestedSubspace z (Fin.last m)).subtypeL u‖ := by
  let V_n := nestedSubspace v (Fin.last n)
  let Z_m := nestedSubspace z (Fin.last m)
  let B_h := a.bilinearComp V_n.subtypeL Z_m.subtypeL
  let G := gramMatrix a v z
  let T := G.toEuclideanLin
  have hu_exp : (u : H) = ∑ j : Fin n, ⟪v j, (u : H)⟫_ℝ • v j := by
    have hself := Submodule.starProjection_eq_self_iff.mpr u.2
    rw [starProjection_nestedSubspace hv (Fin.last n) (u : H)] at hself
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j.1 < (Fin.last n).1) = Finset.univ := by
      ext j
      simp [Fin.val_last]
    rw [hfilt] at hself
    exact hself.symm
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ ⟪v j, (u : H)⟫_ℝ)
  have hc_norm : ‖c‖ = ‖(u : H)‖ := by
    have hsq : ‖c‖ ^ 2 = ‖(u : H)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      conv_rhs => rw [hu_exp, ← real_inner_self_eq_norm_sq, hv.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conj_trivial, Real.norm_eq_abs, sq_abs, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hc_span :
      c ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n - 1} := by
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exfalso
    apply hi
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hilt : (i : ℕ) < n := by simpa [hdim] using i.isLt
    change (i : ℕ) ≤ n - 1
    omega
  have hT_low : gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ * ‖(u : H)‖ ≤
      ‖T c‖ := by
    rw [gramSingularValue_def, ← hc_norm]
    exact T.singularValues_mul_norm_le_norm_apply hc_span
  have hTc_coord : ∀ i : Fin m, T c i = a (u : H) (z i) := by
    intro i
    change (G.mulVec c.ofLp) i = a (u : H) (z i)
    simp only [Matrix.mulVec, dotProduct, G, gramMatrix_apply, inner_rieszRep_left, c]
    conv_rhs => rw [hu_exp, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  let y : H := ∑ i : Fin m, T c i • z i
  have hy_mem : y ∈ Z_m := by
    rw [show Z_m = nestedSubspace z (Fin.last m) from rfl, nestedSubspace_last]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let yZ : Z_m := ⟨y, hy_mem⟩
  have hyZ_norm : ‖yZ‖ = ‖T c‖ := by
    have hsq : ‖yZ‖ ^ 2 = ‖T c‖ ^ 2 := by
      rw [← Submodule.norm_coe yZ, ← real_inner_self_eq_norm_sq, hz.inner_sum,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [conj_trivial, Real.norm_eq_abs, sq_abs, sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hBy : B_h u yZ = ‖T c‖ ^ 2 := by
    change a (u : H) y = ‖T c‖ ^ 2
    simp only [y, map_sum, map_smul, smul_eq_mul, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTc_coord i, Real.norm_eq_abs, sq_abs, sq]
  have hT_up : ‖T c‖ ≤ ‖B_h u‖ := by
    by_cases hTc0 : ‖T c‖ = 0
    · rw [hTc0]
      exact norm_nonneg _
    · have hTc_pos : 0 < ‖T c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTc0)
      have hle : ‖T c‖ ^ 2 ≤ ‖B_h u‖ * ‖T c‖ := by
        calc
          ‖T c‖ ^ 2 = |B_h u yZ| := by rw [hBy, abs_of_nonneg (sq_nonneg _)]
          _ = ‖B_h u yZ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖B_h u‖ * ‖yZ‖ := (B_h u).le_opNorm yZ
          _ = ‖B_h u‖ * ‖T c‖ := by rw [hyZ_norm]
      nlinarith
  exact hT_low.trans hT_up

/-- Discrete trial inf–sup stability of `a` restricted to `V_n × Z_m` whenever
`0 < gramSingularValue a v z ⟨n - 1, ...⟩`. -/
theorem satisfiesInfSupWith_bilinearComp_of_gramSingularValue_pos {m n : ℕ} (hn : 0 < n)
    (a : H →L[ℝ] H →L[ℝ] ℝ) {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hpos : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :
    (a.bilinearComp (nestedSubspace v (Fin.last n)).subtypeL
      (nestedSubspace z (Fin.last m)).subtypeL).SatisfiesInfSupWith
      (gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hpos, fun u ↦ ?_⟩
  rw [← Submodule.norm_coe u]
  exact gramSingularValue_last_mul_norm_le_bilinearComp hn a hv hz u

/-- When both `z` and `rieszRep a z` are orthonormal, `testSpaceNorm a z ≤ 1`. -/
theorem testSpaceNorm_le_one_of_orthonormal_rieszRep {m : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {z : Fin m → H}
    (hz : Orthonormal ℝ z) (hriesz : Orthonormal ℝ (rieszRep a z)) :
    testSpaceNorm a z ≤ 1 := by
  classical
  rw [testSpaceNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ ?_
  have hy_mem : (y : H) ∈ nestedSubspace z (Fin.last m) := y.2
  rw [mem_nestedSubspace_iff] at hy_mem
  obtain ⟨c, hc⟩ := hy_mem
  have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < (Fin.last m).1) = Finset.univ := by
    ext j
    simp [Fin.val_last]
  rw [hfilt] at hc
  let w : H := ∑ j : Fin m, c j • rieszRep a z j
  have hw_norm : ‖w‖ = ‖y‖ := by
    have hsq : ‖w‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← Submodule.norm_coe y, ← real_inner_self_eq_norm_sq, hriesz.inner_sum]
      conv_rhs => rw [hc, ← real_inner_self_eq_norm_sq, hz.inner_sum]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have ha_eq :
      (a.bilinearComp (ContinuousLinearMap.id ℝ H) (nestedSubspace z (Fin.last m)).subtypeL) x y =
        ⟪w, x⟫_ℝ := by
    change a x (y : H) = ⟪w, x⟫_ℝ
    dsimp only [w]
    rw [hc, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, real_inner_smul_left, inner_rieszRep_left]
  calc
    ‖(a.bilinearComp (ContinuousLinearMap.id ℝ H) (nestedSubspace z (Fin.last m)).subtypeL) x y‖
        = |⟪w, x⟫_ℝ| := by rw [ha_eq, Real.norm_eq_abs]
    _ ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
    _ = ‖x‖ * ‖y‖ := by rw [hw_norm, mul_comm]

end GramBounds

/-! ### 2. Repaired Existence, Uniqueness, and Sharp Xu–Zikatanov Bounds -/

section TheoremOneZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness of Petrov–Galerkin solutions in the degenerate `n = 0` case (`V_0 = ⊥`). -/
theorem petrovGalerkinSol_unique_zero {m : ℕ}
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ}
    {v : Fin 0 → H} {z : Fin m → H} {h₁ h₂ : H}
    (h₁_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 0))
      (nestedSubspace z (Fin.last m)) h₁)
    (h₂_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 0))
      (nestedSubspace z (Fin.last m)) h₂) :
    h₁ = h₂ := by
  rw [isPetrovGalerkinSol_iff] at h₁_sol h₂_sol
  have hzero : nestedSubspace v (Fin.last 0) = ⊥ := by
    simpa [Fin.last_zero] using nestedSubspace_zero v
  have h₁_0 : h₁ = 0 := (Submodule.mem_bot ℝ).mp (hzero ▸ h₁_sol.1)
  have h₂_0 : h₂ = 0 := (Submodule.mem_bot ℝ).mp (hzero ▸ h₂_sol.1)
  exact h₁_0.trans h₂_0.symm

end TheoremOneZero

section TheoremOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniqueness of Petrov–Galerkin solutions whenever `0 < n` and
`0 < gramSingularValue a v z ⟨n - 1, ...⟩`. -/
theorem petrovGalerkinSol_unique_of_gramSingularValue_pos {m n : ℕ} (hn : 0 < n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {h₁ h₂ : H}
    (h₁_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) h₁)
    (h₂_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) h₂) :
    h₁ = h₂ := by
  rw [isPetrovGalerkinSol_iff] at h₁_sol h₂_sol
  let V_n := nestedSubspace v (Fin.last n)
  let Z_m := nestedSubspace z (Fin.last m)
  let B_h := a.bilinearComp V_n.subtypeL Z_m.subtypeL
  have hβh := satisfiesInfSupWith_bilinearComp_of_gramSingularValue_pos hn a hv hz hσ
  have hdiff : B_h ⟨h₁ - h₂, V_n.sub_mem h₁_sol.1 h₂_sol.1⟩ = 0 := by
    ext w
    change a (h₁ - h₂) w.1 = 0
    rw [map_sub, sub_apply, h₁_sol.2 w.1 w.2, h₂_sol.2 w.1 w.2, sub_self]
  have hsub := congrArg Subtype.val (hβh.injective (hdiff.trans (map_zero B_h).symm))
  exact sub_eq_zero.mp hsub

/-- Existence and uniqueness of the Petrov–Galerkin solution when `m = n`, `0 < n`, `v` and `z`
are orthonormal, and `0 < gramSingularValue a v z ⟨n - 1, ...⟩`. -/
theorem existsUnique_petrovGalerkinSol_of_finrank_eq {m n : ℕ} (hn : 0 < n) (hm : m = n)
    (a : H →L[ℝ] H →L[ℝ] ℝ) (b : H →L[ℝ] ℝ) {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) :
    ∃! hPG : H, IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG := by
  let V_n := nestedSubspace v (Fin.last n)
  let Z_m := nestedSubspace z (Fin.last m)
  let B_h := a.bilinearComp V_n.subtypeL Z_m.subtypeL
  have hβh := satisfiesInfSupWith_bilinearComp_of_gramSingularValue_pos hn a hv hz hσ
  have hdim : Module.finrank ℝ V_n = Module.finrank ℝ Z_m := by
    rw [finrank_nestedSubspace hv, finrank_nestedSubspace hz, hm]
  have hnd : B_h.IsAdjointNondegenerate := B_h.isAdjointNondegenerate_of_finrank_eq hβh hdim
  let u₀ : V_n := (B_h.necasBabuskaEquiv hβh hnd).symm (b.comp Z_m.subtypeL)
  have hu₀ : ∀ w ∈ Z_m, a u₀.1 w = b w := fun w hw ↦ by
    simpa [B_h, u₀] using B_h.apply_necasBabuskaEquiv_symm hβh hnd (b.comp Z_m.subtypeL) ⟨w, hw⟩
  obtain ⟨hPG, ⟨hPG_mem, hPG_eq⟩, hPG_uniq⟩ :=
    a.existsUnique_petrovGalerkin V_n Z_m hβh hnd u₀.1
  refine ⟨hPG, isPetrovGalerkinSol_iff.mpr ⟨hPG_mem, fun w hw ↦ (hPG_eq w hw).trans (hu₀ w hw)⟩,
    fun y hy ↦ ?_⟩
  have hy' := isPetrovGalerkinSol_iff.mp hy
  exact hPG_uniq y ⟨hy'.1, fun w hw ↦ (hy'.2 w hw).trans (hu₀ w hw).symm⟩

/-- **Sharp Xu–Zikatanov Petrov–Galerkin Error Bound**: whenever `0 < n`, `v` and `z` are
orthonormal, `0 < σ_n`, `hStar` solves the continuous problem, and `hPG` solves the discrete
Petrov–Galerkin problem,
`‖hStar - hPG‖ ≤ (testSpaceNorm a z / σ_n) * Metric.infDist hStar (nestedSubspace v (Fin.last n))`.
-/
theorem norm_sub_petrovGalerkinSol_le_testSpaceNorm_div {m n : ℕ} (hn : 0 < n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {hStar hPG : H} (hStar_sol : IsVariationalSol a b hStar)
    (hPG_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG) :
    ‖hStar - hPG‖ ≤
      (testSpaceNorm a z / gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) *
        Metric.infDist hStar (nestedSubspace v (Fin.last n) : Set H) := by
  let V_n := nestedSubspace v (Fin.last n)
  let Z_m := nestedSubspace z (Fin.last m)
  let σ_n := gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let pStar := V_n.starProjection hStar
  let x := hStar - pStar
  have hx_orth : x ∈ V_nᗮ := Submodule.sub_starProjection_mem_orthogonal hStar
  have hx_dist : ‖x‖ = Metric.infDist hStar (V_n : Set H) := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  rw [isVariationalSol_iff] at hStar_sol
  rw [isPetrovGalerkinSol_iff] at hPG_sol
  by_cases hx0 : x = 0
  · have hStar_mem : hStar ∈ V_n := by
      have h_eq : hStar = pStar := sub_eq_zero.mp hx0
      rw [h_eq]
      exact Submodule.starProjection_apply_mem V_n hStar
    have hStar_PG : IsPetrovGalerkinSol a b V_n Z_m hStar :=
      isPetrovGalerkinSol_iff.mpr ⟨hStar_mem, fun w _ ↦ hStar_sol w⟩
    have hPG_PG : IsPetrovGalerkinSol a b V_n Z_m hPG :=
      isPetrovGalerkinSol_iff.mpr hPG_sol
    have heq := petrovGalerkinSol_unique_of_gramSingularValue_pos hn hv hz hσ hPG_PG hStar_PG
    rw [heq, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (testSpaceNorm_nonneg a z) hσ.le) Metric.infDist_nonneg
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let d := hPG - pStar
    have hd_mem : d ∈ V_n := V_n.sub_mem hPG_sol.1 (Submodule.starProjection_apply_mem V_n hStar)
    let P : H →L[ℝ] H :=
      V_n.starProjection + ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x).smulRight d
    have hP_apply : ∀ y : H, P y = V_n.starProjection y + ((‖x‖ ^ 2)⁻¹ * ⟪x, y⟫_ℝ) • d :=
      fun y ↦ rfl
    have hP_mem : ∀ y : H, P y ∈ V_n := fun y ↦
      V_n.add_mem (Submodule.starProjection_apply_mem V_n y) (V_n.smul_mem _ hd_mem)
    have hP_on_V : ∀ w ∈ V_n, P w = w := by
      intro w hw
      rw [hP_apply, Submodule.starProjection_eq_self_iff.mpr hw,
        Submodule.inner_left_of_mem_orthogonal hw hx_orth, mul_zero, zero_smul, add_zero]
    have hP_idem : ∀ y : H, P (P y) = P y := fun y ↦ hP_on_V (P y) (hP_mem y)
    have hP_ne : P ≠ 0 := by
      intro hP0
      let v₀ := v ⟨0, hn⟩
      have hv₀_mem : v₀ ∈ V_n := by
        rw [show V_n = nestedSubspace v (Fin.last n) from rfl, nestedSubspace_last]
        exact Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
      have hv₀_eq := hP_on_V v₀ hv₀_mem
      rw [hP0, zero_apply] at hv₀_eq
      have hv₀_norm : ‖v₀‖ = 1 := hv.1 ⟨0, hn⟩
      rw [← hv₀_eq, norm_zero] at hv₀_norm
      norm_num at hv₀_norm
    have hPx : P x = d := by
      have hproj_x : V_n.starProjection x = 0 := by
        rw [Submodule.starProjection_apply,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx_orth, Submodule.coe_zero]
      rw [hP_apply, hproj_x, zero_add, real_inner_self_eq_norm_sq,
        inv_mul_cancel₀ (pow_ne_zero 2 hx_pos.ne'), one_smul]
    have hx_sub_Px : x - P x = hStar - hPG := by
      rw [hPx]
      dsimp only [x, d, pStar]
      abel
    have hP_norm : ‖P‖ ≤ testSpaceNorm a z / σ_n := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (div_nonneg (testSpaceNorm_nonneg a z) hσ.le) fun y ↦ ?_
      let c : ℝ := (‖x‖ ^ 2)⁻¹ * ⟪x, y⟫_ℝ
      let yTilde : H := V_n.starProjection y + c • x
      have hy_orth_mem : y - V_n.starProjection y ∈ V_nᗮ :=
        Submodule.sub_starProjection_mem_orthogonal y
      have hy_split : ‖y‖ ^ 2 = ‖V_n.starProjection y‖ ^ 2 + ‖y - V_n.starProjection y‖ ^ 2 := by
        have horth : ⟪V_n.starProjection y, y - V_n.starProjection y⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem V_n y)
            hy_orth_mem
        have heq : y = V_n.starProjection y + (y - V_n.starProjection y) := by abel
        conv_lhs => rw [heq, norm_add_sq_real, horth, mul_zero, add_zero]
      have hyTilde_norm : ‖yTilde‖ ≤ ‖y‖ := by
        have horth_tilde : ⟪V_n.starProjection y, c • x⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem V_n y)
            (V_nᗮ.smul_mem c hx_orth)
        have htilde_sq : ‖yTilde‖ ^ 2 = ‖V_n.starProjection y‖ ^ 2 + c ^ 2 * ‖x‖ ^ 2 := by
          rw [show yTilde = V_n.starProjection y + c • x from rfl, norm_add_sq_real, horth_tilde,
            mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hinner_eq : ⟪x, y⟫_ℝ = ⟪x, y - V_n.starProjection y⟫_ℝ := by
          have horth_p : ⟪x, V_n.starProjection y⟫_ℝ = 0 :=
            Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem V_n y)
              hx_orth
          rw [inner_sub_right, horth_p, sub_zero]
        have hcs : c ^ 2 * ‖x‖ ^ 2 ≤ ‖y - V_n.starProjection y‖ ^ 2 := by
          have h1 : |⟪x, y - V_n.starProjection y⟫_ℝ| ≤ ‖x‖ * ‖y - V_n.starProjection y‖ :=
            abs_real_inner_le_norm x _
          have h2 : ⟪x, y⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖y - V_n.starProjection y‖ ^ 2 := by
            rw [hinner_eq, ← sq_abs (⟪x, y - V_n.starProjection y⟫_ℝ), ← mul_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          have hc_eq : c ^ 2 * ‖x‖ ^ 2 = ⟪x, y⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
            simp only [c]
            have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
            field_simp [hx2]
          rw [hc_eq, div_le_iff₀ (sq_pos_of_pos hx_pos)]
          linarith
        have hsq_le : ‖yTilde‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [htilde_sq, hy_split]
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
      have hPy_eq : ∀ w ∈ Z_m, a (P y) w = a yTilde w := by
        intro w hw
        rw [hP_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
        have hdiff_eq : a d w = a x w := by
          change a (hPG - pStar) w = a (hStar - pStar) w
          simp only [map_sub, sub_apply, hPG_sol.2 w hw, hStar_sol w]
        rw [hdiff_eq]
        simp only [yTilde, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, c]
      have hlow : σ_n * ‖P y‖ ≤
          ‖a.bilinearComp V_n.subtypeL Z_m.subtypeL ⟨P y, hP_mem y⟩‖ :=
        gramSingularValue_last_mul_norm_le_bilinearComp hn a hv hz ⟨P y, hP_mem y⟩
      have hbil_eq :
          a.bilinearComp V_n.subtypeL Z_m.subtypeL ⟨P y, hP_mem y⟩ =
            a.bilinearComp (ContinuousLinearMap.id ℝ H) Z_m.subtypeL yTilde := by
        ext w
        exact hPy_eq w.1 w.2
      have hup : ‖a.bilinearComp V_n.subtypeL Z_m.subtypeL ⟨P y, hP_mem y⟩‖ ≤
          testSpaceNorm a z * ‖y‖ := by
        rw [hbil_eq]
        calc
          ‖a.bilinearComp (ContinuousLinearMap.id ℝ H) Z_m.subtypeL yTilde‖
              ≤ testSpaceNorm a z * ‖yTilde‖ :=
                (a.bilinearComp (ContinuousLinearMap.id ℝ H) Z_m.subtypeL).le_opNorm yTilde
          _ ≤ testSpaceNorm a z * ‖y‖ :=
              mul_le_mul_of_nonneg_left hyTilde_norm (testSpaceNorm_nonneg a z)
      rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]
      exact hlow.trans hup
    calc
      ‖hStar - hPG‖ = ‖x - P x‖ := by rw [hx_sub_Px]
      _ ≤ ‖P‖ * ‖x‖ :=
          ContinuousLinearMap.norm_sub_apply_le_norm_mul_of_isIdempotent hP_idem hP_ne x
      _ ≤ (testSpaceNorm a z / σ_n) * ‖x‖ :=
          mul_le_mul_of_nonneg_right hP_norm (norm_nonneg x)
      _ = (testSpaceNorm a z / σ_n) * Metric.infDist hStar (V_n : Set H) := by rw [hx_dist]

/-- Operator-norm form of the repaired Xu–Zikatanov Petrov–Galerkin bound:
`‖hStar - hPG‖ ≤ (‖a‖ / σ_n) * Metric.infDist hStar (nestedSubspace v (Fin.last n))`. -/
theorem norm_sub_petrovGalerkinSol_le_opNorm_div {m n : ℕ} (hn : 0 < n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {hStar hPG : H} (hStar_sol : IsVariationalSol a b hStar)
    (hPG_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG) :
    ‖hStar - hPG‖ ≤
      (‖a‖ / gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) *
        Metric.infDist hStar (nestedSubspace v (Fin.last n) : Set H) := by
  refine (norm_sub_petrovGalerkinSol_le_testSpaceNorm_div hn hv hz hσ hStar_sol hPG_sol).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ Metric.infDist_nonneg
  exact div_le_div_of_nonneg_right (testSpaceNorm_le_opNorm a z) hσ.le

/-- When `rieszRep a z` is orthonormal (alongside `v` and `z`), the Xu–Zikatanov bound reduces to
`‖hStar - hPG‖ ≤ σ_n⁻¹ * Metric.infDist hStar (nestedSubspace v (Fin.last n))`. -/
theorem norm_sub_petrovGalerkinSol_le_inv_of_orthonormal_rieszRep {m n : ℕ} (hn : 0 < n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z) (hriesz : Orthonormal ℝ (rieszRep a z))
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {hStar hPG : H} (hStar_sol : IsVariationalSol a b hStar)
    (hPG_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG) :
    ‖hStar - hPG‖ ≤
      (gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)⁻¹ *
        Metric.infDist hStar (nestedSubspace v (Fin.last n) : Set H) := by
  refine (norm_sub_petrovGalerkinSol_le_testSpaceNorm_div hn hv hz hσ hStar_sol hPG_sol).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ Metric.infDist_nonneg
  rw [← one_div]
  exact div_le_div_of_nonneg_right (testSpaceNorm_le_one_of_orthonormal_rieszRep hz hriesz) hσ.le

/-- Orthogonal Pythagoras + `gammaConst` Petrov–Galerkin error bound:
`‖hStar - hPG‖ ≤ Real.sqrt (1 + (gammaConst a v z / σ_n) ^ 2) * infDist hStar V_n`. -/
theorem norm_sub_petrovGalerkinSol_le_sqrt_gammaConst {m n : ℕ} (hn : 0 < n)
    {a : H →L[ℝ] H →L[ℝ] ℝ} {b : H →L[ℝ] ℝ} {v : Fin n → H} {z : Fin m → H}
    (hv : Orthonormal ℝ v) (hz : Orthonormal ℝ z)
    (hσ : 0 < gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)
    {hStar hPG : H} (hStar_sol : IsVariationalSol a b hStar)
    (hPG_sol : IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last n))
      (nestedSubspace z (Fin.last m)) hPG) :
    ‖hStar - hPG‖ ≤
      Real.sqrt (1 + (gammaConst a v z /
        gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2) *
        Metric.infDist hStar (nestedSubspace v (Fin.last n) : Set H) := by
  let V_n := nestedSubspace v (Fin.last n)
  let Z_m := nestedSubspace z (Fin.last m)
  let σ_n := gramSingularValue a v z ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let pStar := V_n.starProjection hStar
  let x := hStar - pStar
  have hx_orth : x ∈ V_nᗮ := Submodule.sub_starProjection_mem_orthogonal hStar
  have hx_dist : ‖x‖ = Metric.infDist hStar (V_n : Set H) := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
  rw [isVariationalSol_iff] at hStar_sol
  rw [isPetrovGalerkinSol_iff] at hPG_sol
  let d := pStar - hPG
  have hd_mem : d ∈ V_n := V_n.sub_mem (Submodule.starProjection_apply_mem V_n hStar) hPG_sol.1
  have hpyth : ‖hStar - hPG‖ ^ 2 = ‖d‖ ^ 2 + ‖x‖ ^ 2 := by
    have heq : hStar - hPG = d + x := by
      dsimp only [d, x, pStar]
      abel
    have horth : ⟪d, x⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hd_mem hx_orth
    rw [heq, norm_add_sq_real, horth, mul_zero, add_zero]
  have hbil_bound :
      ‖a.bilinearComp V_n.subtypeL Z_m.subtypeL ⟨d, hd_mem⟩‖ ≤ gammaConst a v z * ‖x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (gammaConst_nonneg a v z) (norm_nonneg x)) fun w ↦ ?_
    have hw_exp : (w : H) = ∑ j : Fin m, ⟪z j, (w : H)⟫_ℝ • z j := by
      have hself := Submodule.starProjection_eq_self_iff.mpr w.2
      rw [starProjection_nestedSubspace hz (Fin.last m) (w : H)] at hself
      have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < (Fin.last m).1) = Finset.univ := by
        ext j
        simp [Fin.val_last]
      rw [hfilt] at hself
      exact hself.symm
    have hw_norm_sq : ∑ j : Fin m, ⟪z j, (w : H)⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
      rw [← Submodule.norm_coe w]
      conv_rhs => rw [hw_exp, ← real_inner_self_eq_norm_sq, hz.inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conj_trivial, sq]
    have hax_eq : a.bilinearComp V_n.subtypeL Z_m.subtypeL ⟨d, hd_mem⟩ w =
        - ∑ j : Fin m, ⟪z j, (w : H)⟫_ℝ * ⟪rieszRep a z j, x⟫_ℝ := by
      change a d w.1 = - ∑ j : Fin m, ⟪z j, (w : H)⟫_ℝ * ⟪rieszRep a z j, x⟫_ℝ
      have h1 : a d w.1 = - a x w.1 := by
        have hx_sub : d = pStar - hPG := rfl
        rw [hx_sub, map_sub, sub_apply, hPG_sol.2 w.1 w.2, ← hStar_sol w.1,
          show x = hStar - pStar from rfl, map_sub, sub_apply]
        ring
      rw [h1]
      congr 1
      conv_lhs => rw [hw_exp, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, inner_rieszRep_left]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j ↦ ⟪z j, (w : H)⟫_ℝ) (fun j ↦ ⟪rieszRep a z j, x⟫_ℝ)
    have hgamma := sum_inner_rieszRep_sq_le_gammaConst_sq a v z hx_orth
    have hsq_le : ‖a.bilinearComp V_n.subtypeL Z_m.subtypeL ⟨d, hd_mem⟩ w‖ ^ 2 ≤
        (gammaConst a v z * ‖x‖ * ‖w‖) ^ 2 := by
      rw [hax_eq, Real.norm_eq_abs, sq_abs, neg_sq]
      calc
        (∑ j : Fin m, ⟪z j, (w : H)⟫_ℝ * ⟪rieszRep a z j, x⟫_ℝ) ^ 2
            ≤ (∑ j : Fin m, ⟪z j, (w : H)⟫_ℝ ^ 2) *
                (∑ j : Fin m, ⟪rieszRep a z j, x⟫_ℝ ^ 2) := hcs
        _ ≤ ‖w‖ ^ 2 * (gammaConst a v z ^ 2 * ‖x‖ ^ 2) := by
            rw [hw_norm_sq]
            exact mul_le_mul_of_nonneg_left hgamma (sq_nonneg _)
        _ = (gammaConst a v z * ‖x‖ * ‖w‖) ^ 2 := by ring
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (gammaConst_nonneg a v z) (norm_nonneg x)) (norm_nonneg w))).mp hsq_le
  have hd_le : ‖d‖ ≤ (gammaConst a v z / σ_n) * ‖x‖ := by
    have hlow := gramSingularValue_last_mul_norm_le_bilinearComp hn a hv hz ⟨d, hd_mem⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_comm]
    exact hlow.trans hbil_bound
  have hd_sq : ‖d‖ ^ 2 ≤ (gammaConst a v z / σ_n) ^ 2 * ‖x‖ ^ 2 := by
    calc
      ‖d‖ ^ 2 ≤ ((gammaConst a v z / σ_n) * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg d) hd_le 2
      _ = (gammaConst a v z / σ_n) ^ 2 * ‖x‖ ^ 2 := by ring
  have hsq_total :
      ‖hStar - hPG‖ ^ 2 ≤ (1 + (gammaConst a v z / σ_n) ^ 2) * ‖x‖ ^ 2 := by
    rw [hpyth]
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hsq_total
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg x), hx_dist] at hsqrt_le
  exact hsqrt_le

end TheoremOne

/-! ### 3. Counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

section Counterexamples

private lemma gramSingularValue_fin_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ}
    (a : H →L[ℝ] H →L[ℝ] ℝ) (v : Fin 1 → H) (z : Fin m → H) :
    gramSingularValue a v z 0 = Real.sqrt (∑ i : Fin m, gramMatrix a v z i 0 ^ 2) := by
  rw [gramSingularValue_def]
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx : ‖x‖ = 1 := by simp [x, EuclideanSpace.single, PiLp.norm_single]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  have hsing :=
    (gramMatrix a v z).toEuclideanLin.singularValues_eq_single_of_finrank_eq_one hdim hx
  rw [hsing, Fin.val_zero, Finsupp.single_eq_same]
  have hnorm_sq : ‖(gramMatrix a v z).toEuclideanLin x‖ ^ 2 =
      ∑ i : Fin m, gramMatrix a v z i 0 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (gramMatrix a v z).toEuclideanLin x i = gramMatrix a v z i 0 := by
      simp [Matrix.toLpLin_apply, x, EuclideanSpace.single]
    rw [hi, Real.norm_eq_abs, sq_abs]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_euclideanSingle_fin_two (i : Fin 2) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma inner_euclideanSingle_fin_two_zero_one :
    ⟪(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- Counterexample for the `σ_1 / σ_n` Petrov–Galerkin error-bound constant: for `n = 1, m = 1`
on `EuclideanSpace ℝ (Fin 2)`, even when `a` is coercive, `v`, `z`, and `rieszRep a z` are all
orthonormal, and `0 < σ_1 = σ_n = 1 / 2`, the ratio bound `(σ_1 / σ_n) * infDist hStar V₁ = 1`
is strictly smaller than `‖hStar - hPG‖ = 2`. -/
theorem exists_not_petrovGalerkin_bound_sigma_ratio :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (v z : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (hStar hPG : EuclideanSpace ℝ (Fin 2)),
      IsCoercive a ∧
      Orthonormal ℝ v ∧
      Orthonormal ℝ z ∧
      Orthonormal ℝ (rieszRep a z) ∧
      IsVariationalSol a b hStar ∧
      IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 1))
        (nestedSubspace z (Fin.last 1)) hPG ∧
      0 < gramSingularValue a v z 0 ∧
      gramSingularValue a v z 0 = 1 / 2 ∧
      (gramSingularValue a v z 0 / gramSingularValue a v z 0) *
        Metric.infDist hStar (nestedSubspace v (Fin.last 1) : Set (EuclideanSpace ℝ (Fin 2))) =
        1 ∧
      ‖hStar - hPG‖ = 2 ∧
      (gramSingularValue a v z 0 / gramSingularValue a v z 0) *
        Metric.infDist hStar (nestedSubspace v (Fin.last 1) : Set (EuclideanSpace ℝ (Fin 2))) <
        ‖hStar - hPG‖ := by
  let H2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : H2 := EuclideanSpace.single 0 1
  let e₁ : H2 := EuclideanSpace.single 1 1
  let p₀ : H2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : H2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let a : H2 →L[ℝ] H2 →L[ℝ] ℝ :=
    ((1 / 2 : ℝ) • p₀ + (Real.sqrt 3 / 2) • p₁).smulRight p₀ + p₁.smulRight p₁
  let v : Fin 1 → H2 := fun _ ↦ e₀
  let z : Fin 1 → H2 := fun _ ↦ e₀
  let hStar : H2 := e₁
  let b : H2 →L[ℝ] ℝ := a hStar
  let hPG : H2 := (Real.sqrt 3) • e₀
  have ha_apply : ∀ x y : H2,
      a x y = ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1) * y 0 + x 1 * y 1 := by
    intro x y
    simp [a, p₀, p₁]
    rfl
  have hcoer : IsCoercive a := by
    refine ⟨1 / 4, by norm_num, fun x ↦ ?_⟩
    rw [ha_apply, mul_assoc, ← sq, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change (1 / 4 : ℝ) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤
      ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1) * x 0 + x 1 * x 1
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ ((1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1) ^ 2 := sq_nonneg _
    nlinarith [hsq3, hnn]
  have he₀_norm : ‖e₀‖ = 1 := norm_euclideanSingle_fin_two 0
  have he₁_norm : ‖e₁‖ = 1 := norm_euclideanSingle_fin_two 1
  have he₀e₁ : ⟪e₀, e₁⟫_ℝ = 0 := inner_euclideanSingle_fin_two_zero_one
  have he₁e₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he₀e₁
  have hv_ortho : Orthonormal ℝ v := orthonormal_subsingleton_iff.mpr fun _ ↦ he₀_norm
  have hz_ortho : Orthonormal ℝ z := orthonormal_subsingleton_iff.mpr fun _ ↦ he₀_norm
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have hriesz_eq : rieszRep a z 0 = (1 / 2 : ℝ) • e₀ + (Real.sqrt 3 / 2) • e₁ := by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_rieszRep_left, ha_apply]
    have he₀_l : ⟪e₀, x⟫_ℝ = x 0 := by
      rw [show e₀ = EuclideanSpace.single 0 1 from rfl, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
    have he₁_l : ⟪e₁, x⟫_ℝ = x 1 := by
      rw [show e₁ = EuclideanSpace.single 1 1 from rfl, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he₀_l, he₁_l]
    change (1 / 2 * x 0 + Real.sqrt 3 / 2 * x 1) * e₀ 0 + x 1 * e₀ 1 =
      1 / 2 * x 0 + Real.sqrt 3 / 2 * x 1
    rw [he₀_0, he₀_1]
    ring
  have hriesz_norm : ‖rieszRep a z 0‖ = 1 := by
    have hsq : ‖rieszRep a z 0‖ ^ 2 = 1 := by
      have horth : ⟪(1 / 2 : ℝ) • e₀, (Real.sqrt 3 / 2) • e₁⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, he₀e₁, mul_zero, mul_zero]
      rw [hriesz_eq, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, he₀_norm, he₁_norm, mul_one, mul_one, sq_abs, sq_abs]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (rieszRep a z 0)])
  have hriesz_ortho : Orthonormal ℝ (rieszRep a z) :=
    orthonormal_subsingleton_iff.mpr fun j ↦ by
      rw [Subsingleton.elim j 0, hriesz_norm]
  have hStar_sol : IsVariationalSol a b hStar := isVariationalSol_iff.mpr fun _ ↦ rfl
  have hPG_sol :
      IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 1))
        (nestedSubspace z (Fin.last 1)) hPG := by
    rw [isPetrovGalerkinSol_iff]
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rw [nestedSubspace_last]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [nestedSubspace_last] at hw
      have hspan : Set.range z = {e₀} := by
        ext y
        simp [z]
      rw [hspan, Submodule.mem_span_singleton] at hw
      rcases hw with ⟨c, rfl⟩
      simp only [map_smul, smul_eq_mul, b]
      congr 1
      rw [ha_apply, ha_apply]
      have hhpg0 : hPG 0 = Real.sqrt 3 := by
        change (Real.sqrt 3 • e₀) 0 = Real.sqrt 3
        rw [PiLp.smul_apply, smul_eq_mul, he₀_0, mul_one]
      have hhpg1 : hPG 1 = 0 := by
        change (Real.sqrt 3 • e₀) 1 = 0
        rw [PiLp.smul_apply, smul_eq_mul, he₀_1, mul_zero]
      rw [hhpg0, hhpg1, show hStar 0 = e₁ 0 from rfl, show hStar 1 = e₁ 1 from rfl,
        he₀_0, he₀_1, he₁_0, he₁_1]
      ring
  have hgram_entry : gramMatrix a v z 0 0 = 1 / 2 := by
    rw [gramMatrix_apply, hriesz_eq]
    simp [v, inner_add_left, real_inner_smul_left, he₀_norm, he₁e₀]
  have hσ_eq : gramSingularValue a v z 0 = 1 / 2 := by
    rw [gramSingularValue_fin_one, Fin.sum_univ_one, hgram_entry, Real.sqrt_sq (by norm_num)]
  have hσ_pos : 0 < gramSingularValue a v z 0 := by linarith
  have hinfDist :
      Metric.infDist hStar (nestedSubspace v (Fin.last 1) : Set H2) = 1 := by
    have he₁_orth : hStar ∈ (nestedSubspace v (Fin.last 1))ᗮ := by
      rw [nestedSubspace_last, Submodule.mem_orthogonal]
      intro y hy
      have hspan : Set.range v = {e₀} := by
        ext u
        simp [v]
      rw [hspan, Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [inner_smul_left, he₀e₁, mul_zero]
    have hproj : (nestedSubspace v (Fin.last 1)).starProjection hStar = 0 := by
      rw [Submodule.starProjection_apply,
        Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal he₁_orth, Submodule.coe_zero]
    rw [← Submodule.dist_starProjection_eq_infDist, hproj, dist_zero_right, he₁_norm]
  have hnorm_err : ‖hStar - hPG‖ = 2 := by
    have hsq : ‖hStar - hPG‖ ^ 2 = 4 := by
      have horth : ⟪hStar, hPG⟫_ℝ = 0 := by
        change ⟪e₁, (Real.sqrt 3) • e₀⟫_ℝ = 0
        rw [real_inner_smul_right, he₁e₀, mul_zero]
      rw [norm_sub_sq_real, horth, mul_zero, sub_zero, he₁_norm,
        show hPG = Real.sqrt 3 • e₀ from rfl, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one,
        sq_abs]
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hpos : 0 ≤ ‖hStar - hPG‖ := norm_nonneg _
    nlinarith
  have hratio :
      (gramSingularValue a v z 0 / gramSingularValue a v z 0) *
        Metric.infDist hStar (nestedSubspace v (Fin.last 1) : Set H2) = 1 := by
    rw [hσ_eq, hinfDist]
    norm_num
  refine ⟨a, b, v, z, hStar, hPG, hcoer, hv_ortho, hz_ortho, hriesz_ortho, hStar_sol, hPG_sol,
    hσ_pos, hσ_eq, hratio, hnorm_err, ?_⟩
  linarith

/-- **Counterexample for Petrov–Galerkin non-existence when `m > n`**: for `n = 1, m = 2` on
`EuclideanSpace ℝ (Fin 2)` with `a = innerSL ℝ`, `v = ![e₀]`, `z = ![e₀, e₁]`, and `hStar = e₁`,
`gramSingularValue a v z 0 = 1 > 0`, yet no Petrov–Galerkin solution exists in
`nestedSubspace v (Fin.last 1)`. -/
theorem exists_not_petrovGalerkinSol_of_lt :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (v : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (z : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (hStar : EuclideanSpace ℝ (Fin 2)),
      (1 : ℕ) < 2 ∧
      IsCoercive a ∧
      Orthonormal ℝ v ∧
      Orthonormal ℝ z ∧
      Orthonormal ℝ (rieszRep a z) ∧
      IsVariationalSol a b hStar ∧
      gramSingularValue a v z 0 = 1 ∧
      0 < gramSingularValue a v z 0 ∧
      ¬ ∃ hPG : EuclideanSpace ℝ (Fin 2),
        IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 1))
          (nestedSubspace z (Fin.last 2)) hPG := by
  let H2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : H2 := EuclideanSpace.single 0 1
  let e₁ : H2 := EuclideanSpace.single 1 1
  let a : H2 →L[ℝ] H2 →L[ℝ] ℝ := innerSL ℝ
  let v : Fin 1 → H2 := ![e₀]
  let z : Fin 2 → H2 := ![e₀, e₁]
  let hStar : H2 := e₁
  let b : H2 →L[ℝ] ℝ := a hStar
  have he₀_norm : ‖e₀‖ = 1 := norm_euclideanSingle_fin_two 0
  have he₁_norm : ‖e₁‖ = 1 := norm_euclideanSingle_fin_two 1
  have he₀e₁ : ⟪e₀, e₁⟫_ℝ = 0 := inner_euclideanSingle_fin_two_zero_one
  have hcoer : IsCoercive a := by
    refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rw [one_mul, ← sq, ← real_inner_self_eq_norm_sq]
    rfl
  have hv_ortho : Orthonormal ℝ v := orthonormal_subsingleton_iff.mpr fun j ↦ by
    rw [Subsingleton.elim j 0]
    exact he₀_norm
  have hz_ortho : Orthonormal ℝ z := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [z, he₀_norm, he₁_norm, he₀e₁, real_inner_comm]
  have hriesz_eq : ∀ i : Fin 2, rieszRep a z i = z i := fun i ↦ by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_rieszRep_left, real_inner_comm]
    rfl
  have hriesz_ortho : Orthonormal ℝ (rieszRep a z) := by
    simpa only [funext hriesz_eq] using hz_ortho
  have hStar_sol : IsVariationalSol a b hStar := isVariationalSol_iff.mpr fun _ ↦ rfl
  have hgram0 : gramMatrix a v z 0 0 = 1 := by
    rw [gramMatrix_apply, hriesz_eq 0]
    simp [z, v, he₀_norm]
  have hgram1 : gramMatrix a v z 1 0 = 0 := by
    rw [gramMatrix_apply, hriesz_eq 1]
    simp [z, v, real_inner_comm, he₀e₁]
  have hσ_eq : gramSingularValue a v z 0 = 1 := by
    rw [gramSingularValue_fin_one, Fin.sum_univ_two, hgram0, hgram1]
    norm_num
  have hσ_pos : 0 < gramSingularValue a v z 0 := by linarith
  have hno_PG :
      ¬ ∃ hPG : H2,
        IsPetrovGalerkinSol a b (nestedSubspace v (Fin.last 1))
          (nestedSubspace z (Fin.last 2)) hPG := by
    rintro ⟨hPG, hPG_sol⟩
    rw [isPetrovGalerkinSol_iff] at hPG_sol
    have hv_span : Set.range v = {e₀} := by
      ext y
      simp [v]
    rw [nestedSubspace_last, hv_span, Submodule.mem_span_singleton] at hPG_sol
    rcases hPG_sol.1 with ⟨c, rfl⟩
    have he₁_mem : e₁ ∈ nestedSubspace z (Fin.last 2) := by
      rw [nestedSubspace_last]
      exact Submodule.subset_span ⟨1, rfl⟩
    have htest := hPG_sol.2 e₁ he₁_mem
    change ⟪c • e₀, e₁⟫_ℝ = ⟪e₁, e₁⟫_ℝ at htest
    rw [inner_smul_left, he₀e₁, mul_zero, real_inner_self_eq_norm_sq, he₁_norm, one_pow] at htest
    norm_num at htest
  refine ⟨a, b, v, z, hStar, one_lt_two, hcoer, hv_ortho, hz_ortho, hriesz_ortho, hStar_sol,
    hσ_eq, hσ_pos, hno_PG⟩

end Counterexamples

end Papers.arxiv_1805_03910
