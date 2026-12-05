module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Zhuoran Yang, Zhaoran Wang,
   Mingyi Hong, "Multi-Agent Reinforcement Learning via Double Averaging Primal-Dual
   Optimization", arXiv:1806.00877 (v4), https://arxiv.org/abs/1806.00877. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00877.LyapunovSystem
public import Papers.arxiv_1806_00877.ProblemFormulation
public import Papers.arxiv_1806_00877.SaddleSpectrum

/-!
# Explicit `N = 2` Antisymmetric Trajectory & Spectral Helpers (`arXiv:1806.00877v4`)

Provides reusable `N = 2`, `M = 1`, `d = 1` eigen-decomposition matrices (`errU₀`, `errUinv₀`),
the parameterized `2 × 2` symmetric doubly stochastic mixing matrix `errW p`, the closed-form
antisymmetric `PD-DistIAG` state recursion `antiStateRec`, and spectral/sample-hypothesis lemmas
used in `Papers/arxiv_1806_00877/AppendixErrata.lean`.
-/

public section

namespace Papers.arxiv_1806_00877

open Matrix
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Explicit `3 × 3` Eigen-Decomposition for `N = 2, d = 1, A = 1, C = c I, ρ = 0` -/

/-- Explicit eigenvector matrix `U₀` diagonalizing `saddleMatrixG (N := 2) 1 (c • 1) 0 (8 / c^2)`.
-/
noncomputable def errU₀ :
    Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl _, Sum.inl _ => Real.sqrt 2
    | Sum.inl _, Sum.inr (0, _) => Real.sqrt 2
    | Sum.inl _, Sum.inr (1, _) => 0
    | Sum.inr (0, _), Sum.inl _ => Real.sqrt 2 + 1
    | Sum.inr (0, _), Sum.inr (0, _) => Real.sqrt 2 - 1
    | Sum.inr (0, _), Sum.inr (1, _) => (Real.sqrt 2)⁻¹
    | Sum.inr (1, _), Sum.inl _ => Real.sqrt 2 + 1
    | Sum.inr (1, _), Sum.inr (0, _) => Real.sqrt 2 - 1
    | Sum.inr (1, _), Sum.inr (1, _) => -(Real.sqrt 2)⁻¹

/-- Explicit inverse eigenvector matrix `errUinv₀` of `errU₀`. -/
noncomputable def errUinv₀ :
    Matrix (Fin 1 ⊕ (Fin 2 × Fin 1)) (Fin 1 ⊕ (Fin 2 × Fin 1)) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl _, Sum.inl _ => (Real.sqrt 2 - 2) / 4
    | Sum.inl _, Sum.inr (_, _) => 1 / 4
    | Sum.inr (0, _), Sum.inl _ => (Real.sqrt 2 + 2) / 4
    | Sum.inr (0, _), Sum.inr (_, _) => -(1 / 4 : ℝ)
    | Sum.inr (1, _), Sum.inl _ => 0
    | Sum.inr (1, _), Sum.inr (0, _) => (Real.sqrt 2)⁻¹
    | Sum.inr (1, _), Sum.inr (1, _) => -(Real.sqrt 2)⁻¹

private lemma err_sqrt2_mul : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

private lemma err_sqrt2_pow : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma err_sqrt2_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, err_sqrt2_pow]

private lemma err_sqrt2_pow4 : Real.sqrt 2 ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, err_sqrt2_pow]
  norm_num

private lemma err_inv_sqrt2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs]
  exact err_sqrt2_pow.symm

theorem errU₀_mul_errUinv₀ : errU₀ * errUinv₀ = 1 := by
  ext i j
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · fin_cases i; fin_cases j
    simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply_eq, Fin.isValue, zero_mul, add_zero]
    linarith [err_sqrt2_mul, err_sqrt2_pow]
  · fin_cases i; fin_cases l; fin_cases j <;>
      simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      ring
  · fin_cases j; fin_cases k; fin_cases i <;>
      simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      ((repeat rw [err_inv_sqrt2]); ring_nf; (repeat rw [err_sqrt2_pow]); ring1)
  · (fin_cases k; fin_cases l; fin_cases i <;> fin_cases j) <;>
      simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Sum.inr.injEq,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, and_true, ↓reduceIte] <;>
      ((repeat rw [err_inv_sqrt2]); ring_nf; (repeat rw [err_sqrt2_pow]); ring1)

theorem errUinv₀_mul_errU₀ : errUinv₀ * errU₀ = 1 := by
  ext i j
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · fin_cases i; fin_cases j
    simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.one_apply_eq, Fin.isValue]
    linarith [err_sqrt2_mul, err_sqrt2_pow]
  · fin_cases i; fin_cases l; fin_cases j <;>
      simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      (first | ring1 | (ring_nf; (repeat rw [err_sqrt2_pow]); ring1))
  · fin_cases j; fin_cases k; fin_cases i <;>
      simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      (first | ring1 | (ring_nf; (repeat rw [err_sqrt2_pow]); ring1))
  · (fin_cases k; fin_cases l; fin_cases i <;> fin_cases j) <;>
      simp only [errU₀, errUinv₀, Matrix.mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Sum.inr.injEq,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, and_true, ↓reduceIte] <;>
      (first | ring1 |
        ((repeat rw [err_inv_sqrt2]);
          (first | (ring_nf; done) | (ring_nf; (repeat rw [err_sqrt2_pow]); ring1))))

theorem errU₀_norm_le : ‖errU₀‖ ≤ 4 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hsq2, one_div]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖errU₀.toEuclideanLin x‖ ^ 2 ≤ (4 * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    have hl : (errU₀.toEuclideanLin x).ofLp (Sum.inl 0) =
        Real.sqrt 2 * x.ofLp (Sum.inl 0) + Real.sqrt 2 * x.ofLp (Sum.inr (0, 0)) := by
      simp [errU₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    have hr0 : (errU₀.toEuclideanLin x).ofLp (Sum.inr (0, 0)) =
        (Real.sqrt 2 + 1) * x.ofLp (Sum.inl 0) +
          (Real.sqrt 2 - 1) * x.ofLp (Sum.inr (0, 0)) +
          (Real.sqrt 2)⁻¹ * x.ofLp (Sum.inr (1, 0)) := by
      simp [errU₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      ring
    have hr1 : (errU₀.toEuclideanLin x).ofLp (Sum.inr (1, 0)) =
        (Real.sqrt 2 + 1) * x.ofLp (Sum.inl 0) +
          (Real.sqrt 2 - 1) * x.ofLp (Sum.inr (0, 0)) -
          (Real.sqrt 2)⁻¹ * x.ofLp (Sum.inr (1, 0)) := by
      simp [errU₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      ring
    rw [hl, hr0, hr1]
    set a := x.ofLp (Sum.inl 0)
    set b := x.ofLp (Sum.inr (0, 0))
    set c := x.ofLp (Sum.inr (1, 0))
    have h1 : (Real.sqrt 2 * a + Real.sqrt 2 * b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
      have hsub : 4 * (a ^ 2 + b ^ 2) - (Real.sqrt 2 * a + Real.sqrt 2 * b) ^ 2 =
          2 * (a - b) ^ 2 := by
        nlinarith [hsq2]
      linarith [sq_nonneg (a - b)]
    have h2 : ((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b) ^ 2 ≤ 6 * (a ^ 2 + b ^ 2) := by
      have hsub : 6 * (a ^ 2 + b ^ 2) -
          ((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b) ^ 2 =
          ((Real.sqrt 2 - 1) * a - (Real.sqrt 2 + 1) * b) ^ 2 := by
        nlinarith [hsq2]
      linarith [sq_nonneg ((Real.sqrt 2 - 1) * a - (Real.sqrt 2 + 1) * b)]
    have h3 :
        ((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b + (Real.sqrt 2)⁻¹ * c) ^ 2 +
        ((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b - (Real.sqrt 2)⁻¹ * c) ^ 2 =
        2 * ((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b) ^ 2 + c ^ 2 := by
      nlinarith [hinv2]
    change (Real.sqrt 2 * a + Real.sqrt 2 * b) ^ 2 +
        (((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b + (Real.sqrt 2)⁻¹ * c) ^ 2 +
          ((Real.sqrt 2 + 1) * a + (Real.sqrt 2 - 1) * b - (Real.sqrt 2)⁻¹ * c) ^ 2) ≤
      4 ^ 2 * (a ^ 2 + (b ^ 2 + c ^ 2))
    nlinarith [h1, h2, h3, sq_nonneg c]
  exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg x))

theorem errUinv₀_norm_le : ‖errUinv₀‖ ≤ 1 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, hsq2, one_div]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have hsq : ‖errUinv₀.toEuclideanLin x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs]
    have hl : (errUinv₀.toEuclideanLin x).ofLp (Sum.inl 0) =
        ((Real.sqrt 2 - 2) / 4) * x.ofLp (Sum.inl 0) +
          (1 / 4 : ℝ) * (x.ofLp (Sum.inr (0, 0)) + x.ofLp (Sum.inr (1, 0))) := by
      simp [errUinv₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have hr0 : (errUinv₀.toEuclideanLin x).ofLp (Sum.inr (0, 0)) =
        ((Real.sqrt 2 + 2) / 4) * x.ofLp (Sum.inl 0) -
          (1 / 4 : ℝ) * (x.ofLp (Sum.inr (0, 0)) + x.ofLp (Sum.inr (1, 0))) := by
      simp [errUinv₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    have hr1 : (errUinv₀.toEuclideanLin x).ofLp (Sum.inr (1, 0)) =
        (Real.sqrt 2)⁻¹ * (x.ofLp (Sum.inr (0, 0)) - x.ofLp (Sum.inr (1, 0))) := by
      simp [errUinv₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two]
      ring
    rw [hl, hr0, hr1]
    set a := x.ofLp (Sum.inl 0)
    set b := x.ofLp (Sum.inr (0, 0))
    set c := x.ofLp (Sum.inr (1, 0))
    set s := b + c
    have hid1 : (((Real.sqrt 2 - 2) / 4) * a + (1 / 4 : ℝ) * s) ^ 2 +
        (((Real.sqrt 2 + 2) / 4) * a - (1 / 4 : ℝ) * s) ^ 2 ≤
        a ^ 2 + s ^ 2 / 2 := by
      have hcs1 : (((Real.sqrt 2 - 2) / 4) * a + (1 / 4 : ℝ) * s) ^ 2 ≤
          (((Real.sqrt 2 - 2) / 4) ^ 2 + (1 / 4 : ℝ) ^ 2 * 2) * (a ^ 2 + s ^ 2 / 2) := by
        have hdiff :
            (((Real.sqrt 2 - 2) / 4) ^ 2 + (1 / 4 : ℝ) ^ 2 * 2) * (a ^ 2 + s ^ 2 / 2) -
            (((Real.sqrt 2 - 2) / 4) * a + (1 / 4 : ℝ) * s) ^ 2 =
            (((Real.sqrt 2 - 2) / 4) * (s / Real.sqrt 2) -
              ((1 / 4 : ℝ) * Real.sqrt 2) * a) ^ 2 := by
          field_simp
          ring_nf
          rw [err_sqrt2_pow4, err_sqrt2_cube, err_sqrt2_pow]
          ring
        linarith [sq_nonneg (((Real.sqrt 2 - 2) / 4) * (s / Real.sqrt 2) -
          ((1 / 4 : ℝ) * Real.sqrt 2) * a)]
      have hcs2 : (((Real.sqrt 2 + 2) / 4) * a - (1 / 4 : ℝ) * s) ^ 2 ≤
          (((Real.sqrt 2 + 2) / 4) ^ 2 + (1 / 4 : ℝ) ^ 2 * 2) * (a ^ 2 + s ^ 2 / 2) := by
        have hdiff :
            (((Real.sqrt 2 + 2) / 4) ^ 2 + (1 / 4 : ℝ) ^ 2 * 2) * (a ^ 2 + s ^ 2 / 2) -
            (((Real.sqrt 2 + 2) / 4) * a - (1 / 4 : ℝ) * s) ^ 2 =
            (((Real.sqrt 2 + 2) / 4) * (s / Real.sqrt 2) +
              ((1 / 4 : ℝ) * Real.sqrt 2) * a) ^ 2 := by
          field_simp
          ring_nf
          rw [err_sqrt2_pow4, err_sqrt2_cube, err_sqrt2_pow]
          ring
        linarith [sq_nonneg (((Real.sqrt 2 + 2) / 4) * (s / Real.sqrt 2) +
          ((1 / 4 : ℝ) * Real.sqrt 2) * a)]
      have hcoeff : (((Real.sqrt 2 - 2) / 4) ^ 2 + (1 / 4 : ℝ) ^ 2 * 2) +
          (((Real.sqrt 2 + 2) / 4) ^ 2 + (1 / 4 : ℝ) ^ 2 * 2) = 1 := by
        nlinarith [hsq2]
      nlinarith
    have hid2 : ((Real.sqrt 2)⁻¹ * (b - c)) ^ 2 = (b - c) ^ 2 / 2 := by
      nlinarith [hinv2]
    have hpara : s ^ 2 / 2 + (b - c) ^ 2 / 2 = b ^ 2 + c ^ 2 := by
      dsimp only [s]; ring
    change (((Real.sqrt 2 - 2) / 4) * a + (1 / 4 : ℝ) * s) ^ 2 +
        ((((Real.sqrt 2 + 2) / 4) * a - (1 / 4 : ℝ) * s) ^ 2 +
          ((Real.sqrt 2)⁻¹ * (b - c)) ^ 2) ≤
      1 ^ 2 * (a ^ 2 + (b ^ 2 + c ^ 2))
    linarith [hid1, hid2, hpara]
  exact le_of_sq_le_sq hsq (mul_nonneg zero_le_one (norm_nonneg x))

theorem errU₀_diag_saddleMatrixG {c : ℝ} (hc : 0 < c) :
    let eig : Fin 1 ⊕ (Fin 2 × Fin 1) → ℝ := fun idx ↦
      match idx with
      | Sum.inl _ => (4 + 2 * Real.sqrt 2) / c
      | Sum.inr (0, _) => (4 - 2 * Real.sqrt 2) / c
      | Sum.inr (1, _) => 8 / c
    errUinv₀ *
        saddleMatrixG (N := 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0 (8 / c ^ 2) *
        errU₀ =
      Matrix.diagonal eig := by
  intro eig
  have hsqrt_beta : Real.sqrt (8 / c ^ 2 / ((2 : ℕ) : ℝ)) = 2 / c := by
    rw [Nat.cast_two, show 8 / c ^ 2 / 2 = (2 / c) ^ 2 by ring,
      Real.sqrt_sq (div_pos two_pos hc).le]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hGU :
      saddleMatrixG (N := 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0 (8 / c ^ 2) *
        errU₀ =
      Matrix.of fun i j ↦ errU₀ i j * eig j := by
    ext i j
    rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_one, Fin.sum_univ_two, saddleMatrixG_inl_inl, saddleMatrixG_inl_inr,
        errU₀, eig, Matrix.of_apply, Matrix.one_apply_eq, Fin.isValue]
      (repeat rw [hsqrt_beta]); field_simp; ring_nf; (repeat rw [err_sqrt2_pow]); ring
    · obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : l = 0 := Subsingleton.elim l 0
      rcases hfin2 j with rfl | rfl <;>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_one, Fin.sum_univ_two, saddleMatrixG_inl_inl, saddleMatrixG_inl_inr,
          errU₀, eig, Matrix.of_apply, Matrix.one_apply_eq, Fin.isValue] <;>
        ((repeat rw [hsqrt_beta]); (repeat rw [err_inv_sqrt2]);
          (first | (field_simp; done) |
            (field_simp;
              (first | (ring_nf; done) | (ring_nf; (repeat rw [err_sqrt2_pow]); ring1)))))
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rcases hfin2 i with rfl | rfl
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_one, Fin.sum_univ_two, saddleMatrixG_inr_inl, saddleMatrixG_inr_inr,
          errU₀, eig, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Fin.isValue, ↓reduceIte, zero_ne_one]
        (repeat rw [hsqrt_beta]); field_simp; ring_nf; (repeat rw [err_sqrt2_pow]); ring
      · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_one, Fin.sum_univ_two, saddleMatrixG_inr_inl, saddleMatrixG_inr_inr,
          errU₀, eig, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
          Fin.isValue, ↓reduceIte, one_ne_zero]
        (repeat rw [hsqrt_beta]); field_simp; ring_nf; (repeat rw [err_sqrt2_pow]); ring
    · obtain rfl : k = 0 := Subsingleton.elim k 0
      obtain rfl : l = 0 := Subsingleton.elim l 0
      rcases hfin2 i with rfl | rfl
      · rcases hfin2 j with rfl | rfl <;>
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
            Fin.sum_univ_one, Fin.sum_univ_two, saddleMatrixG_inr_inl, saddleMatrixG_inr_inr,
            errU₀, eig, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
            Fin.isValue, ↓reduceIte, zero_ne_one] <;>
          ((repeat rw [hsqrt_beta]); (repeat rw [err_inv_sqrt2]);
            (first | (field_simp; done) |
              (field_simp;
                (first | (ring_nf; done) | (ring_nf; (repeat rw [err_sqrt2_pow]); ring1)))))
      · rcases hfin2 j with rfl | rfl <;>
          simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
            Fin.sum_univ_one, Fin.sum_univ_two, saddleMatrixG_inr_inl, saddleMatrixG_inr_inr,
            errU₀, eig, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
            Fin.isValue, ↓reduceIte, one_ne_zero] <;>
          ((repeat rw [hsqrt_beta]); (repeat rw [err_inv_sqrt2]);
            (first | (field_simp; done) |
              (field_simp;
                (first | (ring_nf; done) | (ring_nf; (repeat rw [err_sqrt2_pow]); ring1)))))
  rw [Matrix.mul_assoc, hGU]
  ext i j
  have hmul := congrFun (congrFun errUinv₀_mul_errU₀ i) j
  simp only [Matrix.mul_apply, Matrix.of_apply] at hmul ⊢
  have hfact : ∑ x, errUinv₀ i x * (errU₀ x j * eig j) =
      (∑ x, errUinv₀ i x * errU₀ x j) * eig j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hfact, hmul]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem err_Gnorm_le_twelve {c : ℝ} (hc : 0 < c) :
    ‖saddleMatrixG (N := 2) (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0 (8 / c ^ 2)‖ ≤
      12 / c := by
  have hsqrtβ : Real.sqrt (8 / c ^ 2) = 2 * Real.sqrt 2 / c := by
    rw [show 8 / c ^ 2 = (2 / c) ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos two_pos hc).le]
    ring
  have h8c : (8 / c ^ 2) * c = 8 / c := by field_simp
  have hG0 :
      ‖reducedSaddleMatrixG0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0 (8 / c ^ 2)‖ ≤
        12 / c := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hsq :
        ‖(reducedSaddleMatrixG0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0
            (8 / c ^ 2)).toEuclideanLin x‖ ^ 2 ≤
          (12 / c * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 :
          ((reducedSaddleMatrixG0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0
            (8 / c ^ 2)).toEuclideanLin x).ofLp (Sum.inl 0) =
          (2 * Real.sqrt 2 / c) * x.ofLp (Sum.inr 0) := by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, hsqrtβ]
      have h1 :
          ((reducedSaddleMatrixG0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0
            (8 / c ^ 2)).toEuclideanLin x).ofLp (Sum.inr 0) =
          -(2 * Real.sqrt 2 / c) * x.ofLp (Sum.inl 0) + (8 / c) * x.ofLp (Sum.inr 0) := by
        simp [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, hsqrtβ, h8c]
      rw [h0, h1]
      set a := x.ofLp (Sum.inl 0)
      set b := x.ofLp (Sum.inr 0)
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hc0 : c ^ 2 > 0 := sq_pos_of_pos hc
      have hdiff :
          (12 / c) ^ 2 * (a ^ 2 + b ^ 2) -
            ((2 * Real.sqrt 2 / c * b) ^ 2 + (-(2 * Real.sqrt 2 / c) * a + 8 / c * b) ^ 2) =
          (1 / c ^ 2) * (136 * a ^ 2 + 72 * b ^ 2 + 32 * Real.sqrt 2 * a * b) := by
        field_simp
        ring_nf
        rw [hsq2]
        ring
      have hpos_q : 0 ≤ 136 * a ^ 2 + 72 * b ^ 2 + 32 * Real.sqrt 2 * a * b := by
        have h128 : 136 * a ^ 2 + 72 * b ^ 2 + 32 * Real.sqrt 2 * a * b =
            (8 * b + 2 * Real.sqrt 2 * a) ^ 2 + 128 * a ^ 2 + 8 * b ^ 2 := by
          ring_nf
          rw [hsq2]
          ring
        rw [h128]
        positivity
      have hge0 :
          0 ≤ (12 / c) ^ 2 * (a ^ 2 + b ^ 2) -
            ((2 * Real.sqrt 2 / c * b) ^ 2 +
              (-(2 * Real.sqrt 2 / c) * a + 8 / c * b) ^ 2) := by
        rw [hdiff]
        exact mul_nonneg (one_div_nonneg.mpr hc0.le) hpos_q
      change (2 * Real.sqrt 2 / c * b) ^ 2 + (-(2 * Real.sqrt 2 / c) * a + 8 / c * b) ^ 2 ≤
        (12 / c) ^ 2 * (a ^ 2 + b ^ 2)
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg x))
  have hChat : ‖(8 / c ^ 2) • (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ ≤ 12 / c := by
    rw [smul_smul, show (8 / c ^ 2) * c = 8 / c by field_simp, norm_smul,
      Real.norm_of_nonneg (div_pos (by norm_num) hc).le]
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by simp
    rw [h1, mul_one]
    have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    nlinarith [show (8 / c : ℝ) = 8 * c⁻¹ by ring, show (12 / c : ℝ) = 12 * c⁻¹ by ring]
  refine (saddleMatrixG_orth_norm _ _ _ _).trans (max_le hG0 ?_)
  rw [← Real.norm_eq_abs, ← norm_smul]
  exact hChat

/-! ### 2. `2 × 2` Mixing Matrix, Antisymmetric Vectors & Exact Trajectory -/

/-- Parameterized symmetric `2 × 2` doubly stochastic matrix with diagonal `p` and off-diagonal
`1 - p`. -/
noncomputable def errW (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then p else 1 - p

theorem errW_def (p : ℝ) : errW p = Matrix.of fun i j ↦ if i = j then p else 1 - p := by rfl

theorem errW_half_eq_completeConsensus : errW (1 / 2) = Matrix.completeConsensus (Fin 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [errW_def, Matrix.completeConsensus_apply] <;> norm_num

theorem errW_mem_doublyStochastic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errW p ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic]
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [errW_def] <;> linarith
  · ext i
    fin_cases i <;> simp [errW_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext j
    fin_cases j <;> simp [errW_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma consensusProjMatrix_fin2_norm :
    ‖Matrix.consensusProjMatrix (Fin 2)‖ = 1 := by
  have hup : ‖Matrix.consensusProjMatrix (Fin 2)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hsq : ‖(Matrix.consensusProjMatrix (Fin 2)).toEuclideanLin x‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : ((Matrix.consensusProjMatrix (Fin 2)).toEuclideanLin x).ofLp 0 =
          (1 / 2 : ℝ) * (x.ofLp 0 - x.ofLp 1) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.consensusProjMatrix_apply,
          Fin.sum_univ_two]
        ring
      have h1 : ((Matrix.consensusProjMatrix (Fin 2)).toEuclideanLin x).ofLp 1 =
          -(1 / 2 : ℝ) * (x.ofLp 0 - x.ofLp 1) := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.consensusProjMatrix_apply,
          Fin.sum_univ_two]
        ring
      rw [h0, h1]
      set a := x.ofLp 0
      set b := x.ofLp 1
      change ((1 / 2 : ℝ) * (a - b)) ^ 2 + (-(1 / 2 : ℝ) * (a - b)) ^ 2 ≤ 1 ^ 2 * (a ^ 2 + b ^ 2)
      nlinarith [sq_nonneg (a + b)]
    exact le_of_sq_le_sq hsq (mul_nonneg zero_le_one (norm_nonneg x))
  have hlo : 1 ≤ ‖Matrix.consensusProjMatrix (Fin 2)‖ := by
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
      norm_num [x₀] at hc
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hPx : (Matrix.consensusProjMatrix (Fin 2)).toEuclideanLin x₀ = x₀ := by
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;>
        simp [x₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.consensusProjMatrix_apply,
          Fin.sum_univ_two]
      norm_num
    have hop :=
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        (Matrix.consensusProjMatrix (Fin 2))).le_opNorm x₀
    rw [← Matrix.l2_opNorm_def] at hop
    change ‖(Matrix.consensusProjMatrix (Fin 2)).toEuclideanLin x₀‖ ≤
      ‖Matrix.consensusProjMatrix (Fin 2)‖ * ‖x₀‖ at hop
    rw [hPx] at hop
    have hle : 1 * ‖x₀‖ ≤ ‖Matrix.consensusProjMatrix (Fin 2)‖ * ‖x₀‖ := by
      simpa only [one_mul] using hop
    exact le_of_mul_le_mul_right hle hx₀_pos
  exact le_antisymm hup hlo

theorem consensusRate_errW (p : ℝ) : consensusRate (errW p) = |2 * p - 1| := by
  have hdiff : errW p - Matrix.completeConsensus (Fin 2) =
      (2 * p - 1) • Matrix.consensusProjMatrix (Fin 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [errW_def, Matrix.completeConsensus_apply, Matrix.consensusProjMatrix_apply] <;> ring
  rw [consensusRate_def, hdiff, norm_smul, Real.norm_eq_abs, consensusProjMatrix_fin2_norm, mul_one]

/-- Antisymmetric 2-agent scalar vector `![x, -x]` in `Fin 2 → EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def antiVec (x : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 (fun _ ↦ if i = 0 then x else -x)

theorem antiVec_eq_cons (x : ℝ) :
    antiVec x = ![WithLp.toLp 2 (fun _ ↦ x), WithLp.toLp 2 (fun _ ↦ -x)] := by
  ext i k
  fin_cases i <;> rfl

theorem antiVec_zero : antiVec 0 = 0 := by
  ext i k
  fin_cases i <;> simp [antiVec]

private lemma antiVec_add (x y : ℝ) : antiVec x + antiVec y = antiVec (x + y) := by
  ext i k
  fin_cases i <;> simp [antiVec]; ring

private lemma antiVec_sub (x y : ℝ) : antiVec x - antiVec y = antiVec (x - y) := by
  ext i k
  fin_cases i <;> simp [antiVec, sub_eq_add_neg]; ring

private lemma antiVec_smul (c x : ℝ) : c • antiVec x = antiVec (c * x) := by
  ext i k
  fin_cases i <;> simp [antiVec]

private lemma errW_sum_antiVec (p x : ℝ) (i : Fin 2) :
    ∑ j : Fin 2, errW p i j • antiVec x j = antiVec ((2 * p - 1) * x) i := by
  ext k
  fin_cases i <;> simp [errW_def, antiVec, Fin.sum_univ_two] <;> ring

private lemma localPrimalGrad_one_antiVec (ρ x y : ℝ) (i : Fin 2) :
    localPrimalGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) ρ (antiVec x i) (antiVec y i) =
      antiVec (ρ * x + y) i := by
  ext k
  fin_cases i <;> simp [localPrimalGrad_apply, antiVec]; ring

private lemma localDualGrad_one_smul_antiVec (c x y : ℝ) (i : Fin 2) :
    localDualGrad (1 : Matrix (Fin 1) (Fin 1) ℝ) (c • 1) 0 (antiVec x i) (antiVec y i) =
      antiVec (x - c * y) i := by
  ext k
  fin_cases i <;> simp [localDualGrad_apply, antiVec]; ring

private lemma networkAvg_antiVec (x : ℝ) : networkAvg (antiVec x) = 0 := by
  ext k
  simp [networkAvg_def, antiVec, Fin.sum_univ_two]

private lemma antiVec_zero_ofLp (x : ℝ) : (antiVec x 0).ofLp 0 = x := by
  simp [antiVec]

private lemma antiVec_one_ofLp (x : ℝ) : (antiVec x 1).ofLp 0 = -x := by
  simp [antiVec]

private lemma rmsConsensusDispersion_antiVec (x : ℝ) :
    rmsConsensusDispersion (antiVec x) = |x| / Real.sqrt 2 := by
  rw [rmsConsensusDispersion_def, networkAvg_antiVec]
  simp only [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_two,
    antiVec_zero_ofLp, antiVec_one_ofLp, Real.norm_eq_abs, sq_abs]
  have hsum : x ^ 2 + (-x) ^ 2 = 2 * x ^ 2 := by ring
  rw [hsum, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  calc ((2 : ℕ) : ℝ)⁻¹ * (Real.sqrt 2 * |x|)
      = (Real.sqrt 2 * Real.sqrt 2)⁻¹ * (Real.sqrt 2 * |x|) := by norm_num [hsq2]
    _ = |x| / Real.sqrt 2 := by field_simp [hs]

/-- Closed-form 6-tuple recursion `(xθ, xw, xs, xd, xtθ, xtw)` governing `pdDistIAGRun` on
antisymmetric initial data with `W = errW p`, `Ap = 1`, `Cp = c • 1`, `bpi = 0`, `M = 1`. -/
noncomputable def antiStateRec (p c ρ γ β xθ0 xw0 : ℝ) :
    ℕ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  | 0 => (xθ0, xw0, 0, 0, 0, 0)
  | k + 1 =>
    let st := antiStateRec p c ρ γ β xθ0 xw0 k
    let npg := ρ * st.1 + st.2.1
    let ndg := st.1 - c * st.2.1
    let s' := (2 * p - 1) * st.2.2.1 + (npg - st.2.2.2.2.1)
    let d' := st.2.2.2.1 + (ndg - st.2.2.2.2.2)
    ((2 * p - 1) * st.1 - γ * s', st.2.1 + (β * γ) * d', s', d', npg, ndg)

@[simp]
theorem antiStateRec_zero (p c ρ γ β xθ0 xw0 : ℝ) :
    antiStateRec p c ρ γ β xθ0 xw0 0 = (xθ0, xw0, 0, 0, 0, 0) := by rfl

@[simp]
theorem antiStateRec_succ (p c ρ γ β xθ0 xw0 : ℝ) (k : ℕ) :
    antiStateRec p c ρ γ β xθ0 xw0 (k + 1) =
      let st := antiStateRec p c ρ γ β xθ0 xw0 k
      let npg := ρ * st.1 + st.2.1
      let ndg := st.1 - c * st.2.1
      let s' := (2 * p - 1) * st.2.2.1 + (npg - st.2.2.2.2.1)
      let d' := st.2.2.2.1 + (ndg - st.2.2.2.2.2)
      ((2 * p - 1) * st.1 - γ * s', st.2.1 + (β * γ) * d', s', d', npg, ndg) := by rfl

private lemma visitCounter_constZero (t : ℕ) :
    visitCounter (fun _ : ℕ ↦ (0 : Fin 1)) t 0 = t := by
  cases t with
  | zero => rw [visitCounter_zero]
  | succ k => simp [visitCounter_succ]

private lemma pdTraj_antiVec (p c ρ γ β xθ0 xw0 : ℝ) (k : ℕ) :
    let st := antiStateRec p c ρ γ β xθ0 xw0 k
    let W := errW p
    let Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ c • 1
    let bpi : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
    let pSeq : ℕ → Fin 1 := fun _ ↦ 0
    pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) (k + 1) =
      antiVec st.1 ∧
    pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) (k + 1) =
      antiVec st.2.1 ∧
    pdPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) k =
      antiVec st.2.2.1 ∧
    pdDualTracker W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) k =
      antiVec st.2.2.2.1 ∧
    (∀ i, evalPrimalSampleGrad Ap ρ
      (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
      (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0)) k i 0 =
      antiVec st.2.2.2.2.1 i) ∧
    (∀ i, evalDualSampleGrad Ap Cp bpi
      (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
      (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0)) k i 0 =
      antiVec st.2.2.2.2.2 i) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext i; simp [pdPrimal_one, antiStateRec_zero]
    · ext i; simp [pdDual_one, antiStateRec_zero]
    · ext i; rw [pdPrimalTracker_zero, antiStateRec_zero, antiVec_zero]; rfl
    · ext i; rw [pdDualTracker_zero, antiStateRec_zero, antiVec_zero]; rfl
    · rw [evalPrimalSampleGrad_zero, antiStateRec_zero, antiVec_zero]; rfl
    · rw [evalDualSampleGrad_zero, antiStateRec_zero, antiVec_zero]; rfl
  | succ k ih =>
    obtain ⟨hpr, hdu, hs, hd, htp, htd⟩ := ih
    dsimp only
    set W := errW p
    set Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    set Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ c • 1
    set bpi : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
    set pSeq : ℕ → Fin 1 := fun _ ↦ 0
    set st := antiStateRec p c ρ γ β xθ0 xw0 k
    have hnpg : ∀ i, evalPrimalSampleGrad Ap ρ
        (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
        (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0)) (k + 1) i 0 =
        antiVec (ρ * st.1 + st.2.1) i := by
      intro i
      rw [evalPrimalSampleGrad_succ, hpr, hdu]
      exact localPrimalGrad_one_antiVec ρ st.1 st.2.1 i
    have hndg : ∀ i, evalDualSampleGrad Ap Cp bpi
        (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
        (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0)) (k + 1) i 0 =
        antiVec (st.1 - c * st.2.1) i := by
      intro i
      rw [evalDualSampleGrad_succ, hpr, hdu]
      exact localDualGrad_one_smul_antiVec c st.1 st.2.1 i
    have hsNext :
        pdPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) (k + 1) =
        antiVec ((2 * p - 1) * st.2.2.1 + ((ρ * st.1 + st.2.1) - st.2.2.2.2.1)) := by
      funext i
      rw [pdPrimalTracker_succ]
      change (∑ j : Fin 2, W i j • pdPrimalTracker W Ap Cp bpi ρ γ (β * γ) pSeq
          (antiVec xθ0) (antiVec xw0) k j) + ((1 : ℕ) : ℝ)⁻¹ •
            (evalPrimalSampleGrad Ap ρ
              (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
              (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0)) (k + 1) i 0 -
            evalPrimalSampleGrad Ap ρ
              (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
              (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
              (visitCounter pSeq k 0) i 0) = _
      rw [Nat.cast_one, inv_one, one_smul, visitCounter_constZero k, hs, hnpg i, htp i]
      rw [errW_sum_antiVec, show antiVec (ρ * st.1 + st.2.1) i - antiVec st.2.2.2.2.1 i =
          antiVec ((ρ * st.1 + st.2.1) - st.2.2.2.2.1) i from
        congrFun (antiVec_sub _ _) i]
      exact congrFun (antiVec_add _ _) i
    have hdNext :
        pdDualTracker W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) (k + 1) =
        antiVec (st.2.2.2.1 + ((st.1 - c * st.2.1) - st.2.2.2.2.2)) := by
      funext i
      rw [pdDualTracker_succ]
      change pdDualTracker W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) k i +
          ((1 : ℕ) : ℝ)⁻¹ •
            (evalDualSampleGrad Ap Cp bpi
              (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
              (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0)) (k + 1) i 0 -
            evalDualSampleGrad Ap Cp bpi
              (pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
              (pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0))
              (visitCounter pSeq k 0) i 0) = _
      rw [Nat.cast_one, inv_one, one_smul, visitCounter_constZero k, hd, hndg i, htd i]
      rw [show antiVec (st.1 - c * st.2.1) i - antiVec st.2.2.2.2.2 i =
          antiVec ((st.1 - c * st.2.1) - st.2.2.2.2.2) i from congrFun (antiVec_sub _ _) i]
      exact congrFun (antiVec_add _ _) i
    have hprNext :
        pdPrimal W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) (k + 2) =
        antiVec ((2 * p - 1) * st.1 -
          γ * ((2 * p - 1) * st.2.2.1 + ((ρ * st.1 + st.2.1) - st.2.2.2.2.1))) := by
      funext i
      rw [pdPrimal_succ_succ, hpr, hsNext, errW_sum_antiVec]
      rw [show γ • antiVec ((2 * p - 1) * st.2.2.1 + ((ρ * st.1 + st.2.1) - st.2.2.2.2.1)) i =
          antiVec (γ * ((2 * p - 1) * st.2.2.1 + ((ρ * st.1 + st.2.1) - st.2.2.2.2.1))) i from
        congrFun (antiVec_smul _ _) i]
      exact congrFun (antiVec_sub _ _) i
    have hduNext :
        pdDual W Ap Cp bpi ρ γ (β * γ) pSeq (antiVec xθ0) (antiVec xw0) (k + 2) =
        antiVec (st.2.1 + (β * γ) * (st.2.2.2.1 + ((st.1 - c * st.2.1) - st.2.2.2.2.2))) := by
      funext i
      rw [pdDual_succ_succ, hdu, hdNext]
      rw [show (β * γ) • antiVec (st.2.2.2.1 + ((st.1 - c * st.2.1) - st.2.2.2.2.2)) i =
          antiVec ((β * γ) * (st.2.2.2.1 + ((st.1 - c * st.2.1) - st.2.2.2.2.2))) i from
        congrFun (antiVec_smul _ _) i]
      exact congrFun (antiVec_add _ _) i
    refine ⟨?_, ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [antiStateRec_succ] using hprNext
    · simpa [antiStateRec_succ] using hduNext
    · simpa [antiStateRec_succ] using hsNext
    · simpa [antiStateRec_succ] using hdNext
    · simpa [antiStateRec_succ] using hnpg i
    · simpa [antiStateRec_succ] using hndg i

theorem avgPrimalParam_antiVec (p c ρ γ β xθ0 xw0 : ℝ) (t : ℕ) :
    avgPrimalParam (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ (β * γ)
      (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) t = 0 := by
  cases t with
  | zero =>
    rw [avgPrimalParam_def]
    simp [pdPrimal_zero]
  | succ k =>
    rw [avgPrimalParam_def, ← networkAvg_def, (pdTraj_antiVec p c ρ γ β xθ0 xw0 k).1,
      networkAvg_antiVec]

theorem consensusError_antiVec (p c ρ γ β xθ0 xw0 : ℝ) (k : ℕ) :
    consensusError (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ (β * γ)
      (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) (k + 1) =
    |(antiStateRec p c ρ γ β xθ0 xw0 k).1| / Real.sqrt 2 := by
  rw [consensusError_def, (pdTraj_antiVec p c ρ γ β xθ0 xw0 k).1, rmsConsensusDispersion_antiVec]

theorem gradConsensusError_antiVec (p c ρ γ β xθ0 xw0 : ℝ) (k : ℕ) :
    gradConsensusError (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ (β * γ)
      (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) k =
    |(antiStateRec p c ρ γ β xθ0 xw0 k).2.2.1| / Real.sqrt 2 := by
  rw [gradConsensusError_def, (pdTraj_antiVec p c ρ γ β xθ0 xw0 k).2.2.1,
    rmsConsensusDispersion_antiVec]

theorem norm_pdIterErrVec_antiVec (p c ρ γ : ℝ) {β : ℝ} (hβ : 0 < β)
    (xθ0 xw0 : ℝ) (k : ℕ) :
    ‖pdIterErrVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ β
      (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 (k + 1)‖ =
    |(antiStateRec p c ρ γ β xθ0 xw0 k).2.1| / Real.sqrt β := by
  have hnorm_sq :
      ‖pdIterErrVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ β
        (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 (k + 1)‖ ^ 2 =
      (|(antiStateRec p c ρ γ β xθ0 xw0 k).2.1| / Real.sqrt β) ^ 2 := by
    rw [pdIterErrVec_def, norm_pdErrVec_sq 0 0 hβ, avgPrimalParam_antiVec, sub_zero, norm_zero,
      sq, zero_mul, zero_add, (pdTraj_antiVec p c ρ γ β xθ0 xw0 k).2.1, Fin.sum_univ_two]
    simp only [Pi.zero_apply, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      antiVec_zero_ofLp, antiVec_one_ofLp, Real.norm_eq_abs, sq_abs]
    have hsum : (antiStateRec p c ρ γ β xθ0 xw0 k).2.1 ^ 2 +
        (-(antiStateRec p c ρ γ β xθ0 xw0 k).2.1) ^ 2 =
        2 * (antiStateRec p c ρ γ β xθ0 xw0 k).2.1 ^ 2 := by ring
    rw [hsum, Nat.cast_two, div_pow, sq_abs, Real.sq_sqrt hβ.le]
    field_simp
  have hl : 0 ≤ ‖pdIterErrVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ β
      (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 (k + 1)‖ := norm_nonneg _
  have hr : 0 ≤ |(antiStateRec p c ρ γ β xθ0 xw0 k).2.1| / Real.sqrt β := by positivity
  nlinarith

theorem norm_errUinv₀_pdIterErrVec_antiVec (p c ρ γ : ℝ) (xθ0 xw0 : ℝ) (k : ℕ)
    {sU : ℝ} (hsU : 0 ≤ sU) :
    ‖((sU • errUinv₀).toEuclideanLin
        (pdIterErrVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ 800
          (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 (k + 1)))‖ =
      sU * (Real.sqrt 2 / 40) * |(antiStateRec p c ρ γ 800 xθ0 xw0 k).2.1| := by
  set v := pdIterErrVec (errW p) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ c • 1) 0 ρ γ 800
    (fun _ ↦ 0) (antiVec xθ0) (antiVec xw0) 0 0 (k + 1)
  set xw := (antiStateRec p c ρ γ 800 xθ0 xw0 k).2.1
  have hsqrt : Real.sqrt (800 * (2 : ℕ)) = 40 := by
    rw [Nat.cast_two, show (800 * 2 : ℝ) = 40 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hv_inl : v.ofLp (Sum.inl 0) = 0 := by
    simp [v, pdIterErrVec_ofLp_inl, avgPrimalParam_antiVec]
  have hv_inr0 : v.ofLp (Sum.inr (0, 0)) = xw / 40 := by
    rw [pdIterErrVec_ofLp_inr, hsqrt, (pdTraj_antiVec p c ρ γ 800 xθ0 xw0 k).2.1]
    simp [antiVec, xw]; ring
  have hv_inr1 : v.ofLp (Sum.inr (1, 0)) = -(xw / 40) := by
    rw [pdIterErrVec_ofLp_inr, hsqrt, (pdTraj_antiVec p c ρ γ 800 xθ0 xw0 k).2.1]
    simp [antiVec, xw]; ring
  have hl : (errUinv₀.toEuclideanLin v).ofLp (Sum.inl 0) = 0 := by
    simp [errUinv₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, hv_inl, hv_inr0, hv_inr1]
  have hr0 : (errUinv₀.toEuclideanLin v).ofLp (Sum.inr (0, 0)) = 0 := by
    simp [errUinv₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, hv_inl, hv_inr0, hv_inr1]
  have hr1 : (errUinv₀.toEuclideanLin v).ofLp (Sum.inr (1, 0)) = (Real.sqrt 2 / 40) * xw := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hinv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs]; linarith [hsq2]
    simp [errUinv₀, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_two, hv_inr0, hv_inr1, hinv_eq]
    ring
  have hlin_smul : (sU • errUinv₀).toEuclideanLin v = sU • errUinv₀.toEuclideanLin v := by
    apply WithLp.ofLp_injective 2
    ext x
    simp [toLpLin_apply, Matrix.mulVec, dotProduct]
  have hnorm0 : ‖errUinv₀.toEuclideanLin v‖ = (Real.sqrt 2 / 40) * |xw| := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one, hl, hr0, hr1]
    simp only [Real.norm_eq_abs, abs_zero, zero_pow (by omega : 2 ≠ 0), zero_add,
      Real.sqrt_sq_eq_abs, abs_mul, abs_abs,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 / 40)]
  rw [hlin_smul, norm_smul, Real.norm_of_nonneg hsU, hnorm0]
  ring

/-! ### 3. Shared Spectral, Sample & Closed-Form Trajectory Lemmas -/

theorem err_sample_hyps (c ρ : ℝ) :
    let Ap : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Cp : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ c • 1
    let bpi : Fin 1 → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := c • 1
    let bhat : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let pSeq : ℕ → Fin 1 := fun _ ↦ 0
    let θstar : EuclideanSpace ℝ (Fin 1) := 0
    let wstar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    sampleAvgMat Ap = Ahat ∧ sampleAvgMat Cp = Chat ∧
    (∀ i, sampleAvgLocalVec bpi i = bhat i) ∧
    IsBoundedSampleDelay pSeq ∧
    centralPrimalGrad Ahat ρ θstar wstar = 0 ∧
    (∀ i, centralDualGrad Ahat Chat (bhat i) θstar (wstar i) = 0) := by
  refine ⟨by simp [sampleAvgMat_def], by simp [sampleAvgMat_def],
    fun _ ↦ by simp [sampleAvgLocalVec_apply], ?_,
    by simp [centralPrimalGrad_apply], fun _ ↦ by simp [centralDualGrad_apply]⟩
  rw [isBoundedSampleDelay_iff]
  intro t ht p
  have hp : p = 0 := Subsingleton.elim p 0
  subst hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp [visitCounter_succ]

private lemma posDef_smul_one_minEigenvalue {k : ℝ} (hk : 0 < k)
    (hA : (k • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef) :
    hA.isHermitian.minEigenvalue = k := by
  have hinv : (k • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      k⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp [Matrix.one_apply, hk.ne']
  have hnorm_inv : ‖(k • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹‖ = k⁻¹ := by
    rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    simp
  have hmin_inv := hA.l2_opNorm_inv_eq_inv_minEigenvalue
  rw [hnorm_inv] at hmin_inv
  exact inv_inj.mp hmin_inv.symm

theorem err_c_one_tenth_spectral {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ_le : γ ≤ 1 / 80) :
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let eig : Fin 1 ⊕ (Fin 2 × Fin 1) → ℝ := fun idx ↦
      match idx with
      | Sum.inl _ => (4 + 2 * Real.sqrt 2) / (1 / 10 : ℝ)
      | Sum.inr (0, _) => (4 - 2 * Real.sqrt 2) / (1 / 10 : ℝ)
      | Sum.inr (1, _) => 8 / (1 / 10 : ℝ)
    ∃ hfr : HasFullRankEmpiricalMatrices Ahat Chat,
      let hC := ((hasFullRankEmpiricalMatrices_iff Ahat Chat).mp hfr).2
      let hM := Matrix.posSemidef_quadOverLin Ahat hC.posSemidef
      let β := dualStepRatio Ahat hC 0
      let α := (8 / 9 : ℝ) * hM.isHermitian.minEigenvalue
      β = 800 ∧ α = 80 / 9 ∧
      errUinv₀ * saddleMatrixG Ahat Chat 0 β * errU₀ = Matrix.diagonal eig ∧
      γ * α ≤ 1 ∧
      ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤ 1 - γ * α := by
  intro Ahat Chat eig
  have hCpos : Chat.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hfr : HasFullRankEmpiricalMatrices Ahat Chat :=
    (hasFullRankEmpiricalMatrices_iff Ahat Chat).mpr ⟨isUnit_one, hCpos⟩
  have hC_min : hCpos.isHermitian.minEigenvalue = 1 / 10 :=
    posDef_smul_one_minEigenvalue (by norm_num) hCpos
  have hM_eq : Matrix.quadOverLin Ahat Chat = (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hinv : Chat⁻¹ = (10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      apply Matrix.inv_eq_right_inv
      ext i j
      simp [Chat, Matrix.one_apply]
    simp [Matrix.quadOverLin_def, Ahat, hinv]
  have hM_max :
      (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.maxEigenvalue = 10 := by
    rw [← (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).l2_opNorm_eq_maxEigenvalue,
      hM_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    simp
  have hM_pd : ((10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hM_min :
      (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue = 10 := by
    rw [(Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue_congr
      hM_eq hM_pd.isHermitian]
    exact posDef_smul_one_minEigenvalue (by norm_num) hM_pd
  have hβ_eq : dualStepRatio Ahat hCpos 0 = 800 := by
    rw [dualStepRatio_def, hM_max, hC_min]; norm_num
  have hα_eq : (8 / 9 : ℝ) *
      (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue =
      80 / 9 := by
    rw [hM_min]; norm_num
  have hdiag :
      errUinv₀ * saddleMatrixG (N := 2) Ahat Chat 0 (dualStepRatio Ahat hCpos 0) * errU₀ =
        Matrix.diagonal eig := by
    have h := errU₀_diag_saddleMatrixG (c := 1 / 10) (by norm_num)
    rw [show (8 / (1 / 10 : ℝ) ^ 2) = 800 by norm_num] at h
    rw [hβ_eq]
    exact h
  have heig_bd : ∀ idx, (80 / 9 : ℝ) ≤ eig idx ∧ eig idx ≤ 80 := by
    have hsqrt_lo : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hsqrt_hi : Real.sqrt 2 < 1.44 := by
      rw [show (1.44 : ℝ) = Real.sqrt (1.44 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    intro idx
    rcases idx with i | ⟨i, k⟩
    all_goals fin_cases i <;> (try fin_cases k) <;> dsimp only [eig] <;> constructor <;> linarith
  have hγα : γ * (80 / 9 : ℝ) ≤ 1 := by nlinarith
  have heig_norm : ‖(1 : Matrix _ _ ℝ) - γ • Matrix.diagonal eig‖ ≤
      1 - γ * ((8 / 9 : ℝ) *
        (Matrix.posSemidef_quadOverLin Ahat hCpos.posSemidef).isHermitian.minEigenvalue) := by
    rw [hα_eq]
    exact norm_one_sub_smul_diagonal_le heig_bd (by norm_num) hγ0 (by nlinarith)
  exact ⟨hfr, hβ_eq, hα_eq, hdiag, by rw [hα_eq]; exact hγα, heig_norm⟩

theorem antiStateRec_case2 (γ : ℝ) :
    let st1 := antiStateRec (1 / 20) 1 10 γ 88 1 0 1
    let st2 := antiStateRec (1 / 20) 1 10 γ 88 1 0 2
    let st3 := antiStateRec (1 / 20) 1 10 γ 88 1 0 3
    let st4 := antiStateRec (1 / 20) 1 10 γ 88 1 0 4
    st1 = (-(9 / 10) - 10 * γ, 88 * γ, 10, 1, 10, 1) ∧
    st2 = (81 / 100 + 37 * γ + 12 * γ ^ 2, (44 / 5) * γ - 8624 * γ ^ 2,
      -28 - 12 * γ, -(9 / 10) - 98 * γ, -9 - 12 * γ, -(9 / 10) - 98 * γ) ∧
    st3.1 = -(729 / 1000) - (378 / 5) * γ - (2062 / 5) * γ ^ 2 + 8504 * γ ^ 3 ∧
    st3.2.2.1 = 423 / 10 + (2008 / 5) * γ - 8504 * γ ^ 2 ∧
    st4.2.2.1 = -(2673 / 50) - (35404 / 25) * γ + (29456 / 5) * γ ^ 2 + 845008 * γ ^ 3 := by
  have h1 : antiStateRec (1 / 20) 1 10 γ 88 1 0 1 =
      (-(9 / 10) - 10 * γ, 88 * γ, 10, 1, 10, 1) := by
    rw [antiStateRec_succ, antiStateRec_zero]
    dsimp only; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h2 : antiStateRec (1 / 20) 1 10 γ 88 1 0 2 =
      (81 / 100 + 37 * γ + 12 * γ ^ 2, (44 / 5) * γ - 8624 * γ ^ 2,
        -28 - 12 * γ, -(9 / 10) - 98 * γ, -9 - 12 * γ, -(9 / 10) - 98 * γ) := by
    rw [antiStateRec_succ, h1]; dsimp only
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h3 : antiStateRec (1 / 20) 1 10 γ 88 1 0 3 =
      (-(729 / 1000) - (378 / 5) * γ - (2062 / 5) * γ ^ 2 + 8504 * γ ^ 3,
        (2002 / 25) * γ - (30712 / 5) * γ ^ 2 + 759968 * γ ^ 3,
        423 / 10 + (2008 / 5) * γ - 8504 * γ ^ 2,
        81 / 100 + (141 / 5) * γ + 8636 * γ ^ 2,
        81 / 10 + (1894 / 5) * γ - 8504 * γ ^ 2,
        81 / 100 + (141 / 5) * γ + 8636 * γ ^ 2) := by
    rw [antiStateRec_succ, h2]; dsimp only
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h4 : (antiStateRec (1 / 20) 1 10 γ 88 1 0 4).2.2.1 =
      -(2673 / 50) - (35404 / 25) * γ + (29456 / 5) * γ ^ 2 + 845008 * γ ^ 3 := by
    rw [antiStateRec_succ, h3]; dsimp only; ring
  refine ⟨h1, h2, ?_, ?_, h4⟩
  · rw [h3]
  · rw [h3]

theorem antiStateRec_case3 :
    let γ : ℝ := 1 / 10 ^ 6
    let st1 := antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 1
    let st2 := antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 2
    let st3 := antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 3
    st1.1 = 4 / 5 ∧ st1.2.1 = 8 / 10 ^ 4 ∧
    st2.1 = 16 / 25 - (4 / 5) * 10 ^ (-9 : ℤ) ∧
    st2.2.1 = 1439936 / 10 ^ 9 ∧
    (195 / 10 ^ 5 : ℝ) ≤ st3.2.1 := by
  intro γ
  have h1 : antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 1 =
      (4 / 5, 8 / 10 ^ 4, 0, 1, 0, 1) := by
    rw [antiStateRec_succ, antiStateRec_zero]
    dsimp only; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [γ]
  have h2 : antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 2 =
      (16 / 25 - (4 / 5) * 10 ^ (-9 : ℤ), 1439936 / 10 ^ 9,
        8 / 10 ^ 4, 79992 / 10 ^ 5, 8 / 10 ^ 4, 79992 / 10 ^ 5) := by
    rw [antiStateRec_succ, h1]; dsimp only
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [γ]
  have h3 : (antiStateRec (9 / 10) (1 / 10) 0 γ 800 1 0 3).2.1 =
      (195182080448 : ℝ) / 10 ^ 14 := by
    rw [antiStateRec_succ, h2]; dsimp only; norm_num [γ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]
  · rw [h1]
  · rw [h2]
  · rw [h2]
  · rw [h3]; norm_num

end Papers.arxiv_1806_00877
