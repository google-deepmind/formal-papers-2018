module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran Hung Cuong, Yongdo Lim, Nguyen Dong
   Yen, "Convergence of a Solution Algorithm in Indefinite Quadratic Programming",
   arXiv:1810.02044, https://arxiv.org/abs/1810.02044. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02044.ErrorBound

import Papers.arxiv_1810_02044.KKTComponents

/-!
# R-Linear Convergence of Algorithm B

Formalization of the main R-linear convergence theorem for the Proximal DC Decomposition Algorithm
(Algorithm B) from Cuong, Lim, and Yen,
"Convergence of a Solution Algorithm in Indefinite Quadratic Programming" (`arXiv:1810.02044`):

- Characterization of `algBStep Q q A b ρ xk` as the unique fixed point of the projected affine map
  `x ↦ iqpProj A b (x - μ • ((algBM Q ρ).toEuclideanLin x + algBqk q ρ xk))` for any `μ > 0`
  (`eq_algBStep_iff_eq_iqpProj_fixedPoint`).
- For any symmetric matrix `Q`, vector `q`, matrix `A`, vector `b`, and parameter
  `ρ > max 0 (-λ_min(Q))`, if the global solution set `iqpGlobalSolSet Q q A b` is nonempty, then
  for every initial point `x₀ : EuclideanSpace ℝ (Fin n)`, the sequence `algBSeq Q q A b ρ x₀`
  converges R-linearly (in the sense of both `Optimization.ConvergesRLinearlyTo` and
  `Filter.limsup (fun k ↦ ‖x^k - x^*‖ ^ (k⁻¹)) atTop < 1`) to a KKT point
  `x^* ∈ iqpKKTSet Q q A b`.
- Includes auxiliary lemmas establishing the Mean Value Theorem estimate
  `iqpObj (y^k) - iqpObj (x^k) ≤ ‖Q‖ * ‖y^k - x^k‖^2`, objective-limit equality `f_* = c` along
  the eventual connected component `C_{i₀}`, and the geometric objective decay step.

## Main declarations

- `eq_algBStep_iff_eq_iqpProj_fixedPoint`: fixed-point uniqueness of the Algorithm B subproblem
  for arbitrary step size `μ > 0`.
- `algBSeq_convergesRLinearlyTo_kkt`: R-linear convergence of `algBSeq` in terms of
  `Optimization.ConvergesRLinearlyTo`.
- `algBSeq_limsup_rpow_lt_one_kkt`: root-test `limsup` formulation matching the main result.

## Source correspondence

- Projected fixed-point uniqueness (`G_k`, Section 3): `eq_algBStep_iff_eq_iqpProj_fixedPoint`.
- Main convergence result: `algBSeq_convergesRLinearlyTo_kkt` and
  `algBSeq_limsup_rpow_lt_one_kkt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_1810_02044

section Convergence

variable {m n : ℕ}

private lemma norm_toEuclideanLin_le_norm (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin v‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖v‖ :=
  (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v

private lemma iqpObj_sub_le_norm_mul_sq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ iqpKKTSet Q q A b)
    (hx : x ∈ iqpConstraintSet A b) :
    iqpObj Q q y - iqpObj Q q x ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖ ^ 2 := by
  have hdiff : iqpObj Q q y - iqpObj Q q x =
      ⟪iqpGrad Q q x, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ := by
    rw [iqpObj_sub_eq hQ q x y, ← iqpGrad_def]
  have hy_vi : 0 ≤ ⟪iqpGrad Q q y, x - y⟫_ℝ := hy.2 x hx
  have hy_vi' : ⟪iqpGrad Q q y, y - x⟫_ℝ ≤ 0 := by
    have : y - x = -(x - y) := (neg_sub x y).symm
    rw [this, inner_neg_right, neg_nonpos]
    exact hy_vi
  have hgrad_sub : iqpGrad Q q x - iqpGrad Q q y = -Q.toEuclideanLin (y - x) := by
    ext i
    simp [iqpGrad_apply]
  have hlin_le : ⟪iqpGrad Q q x, y - x⟫_ℝ ≤ -⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ := by
    calc ⟪iqpGrad Q q x, y - x⟫_ℝ
        ≤ ⟪iqpGrad Q q x, y - x⟫_ℝ - ⟪iqpGrad Q q y, y - x⟫_ℝ := by linarith
      _ = ⟪iqpGrad Q q x - iqpGrad Q q y, y - x⟫_ℝ := (inner_sub_left _ _ _).symm
      _ = ⟪-Q.toEuclideanLin (y - x), y - x⟫_ℝ := by rw [hgrad_sub]
      _ = -⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ := by rw [inner_neg_left, real_inner_comm]
  have hquad_bound : -(1 / 2 : ℝ) * ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ ≤
      ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖ ^ 2 := by
    have habs : |⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ| ≤
        ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖ ^ 2 := by
      calc |⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ|
          ≤ ‖y - x‖ * ‖Q.toEuclideanLin (y - x)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖y - x‖ * (‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_norm Q (y - x)) (norm_nonneg _)
        _ = ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖ ^ 2 := by ring
    have hlow : -(‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖ ^ 2) ≤
        ⟪y - x, Q.toEuclideanLin (y - x)⟫_ℝ := (abs_le.mp habs).1
    have hnn : 0 ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y - x‖ ^ 2 :=
      mul_nonneg (norm_nonneg _) (sq_nonneg _)
    linarith
  linarith

private lemma iqpObj_sub_kkt_upper {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (ρ α0 ℓ : ℝ) (hρ : 0 < ρ)
    {xk xkp1 ykp1 : EuclideanSpace ℝ (Fin n)}
    (hstep : ‖xkp1 - ykp1‖ ≤ ℓ * ‖xkp1 - xk‖)
    (hcross : ⟪(algBM Q ρ).toEuclideanLin ykp1 + algBqk q ρ xk, xkp1 - ykp1⟫_ℝ ≤
      α0 * ‖xkp1 - xk‖ ^ 2) :
    iqpObj Q q xkp1 - iqpObj Q q ykp1 ≤
      (α0 + (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 + ρ * ℓ * (1 + ℓ)) *
        ‖xkp1 - xk‖ ^ 2 := by
  have hℓ_nn : 0 ≤ ℓ * ‖xkp1 - xk‖ := (norm_nonneg _).trans hstep
  have hid : iqpObj Q q xkp1 - iqpObj Q q ykp1 =
      ⟪(algBM Q ρ).toEuclideanLin ykp1 + algBqk q ρ xk, xkp1 - ykp1⟫_ℝ +
        (1 / 2 : ℝ) * ⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ +
        ρ * ⟪xk - xkp1, xkp1 - ykp1⟫_ℝ +
        ρ * ⟪xkp1 - ykp1, xkp1 - ykp1⟫_ℝ := by
    have hsub := iqpObj_sub_eq hQ q ykp1 xkp1
    have hgrad_diff : (algBM Q ρ).toEuclideanLin ykp1 + algBqk q ρ xk -
        (Q.toEuclideanLin ykp1 + WithLp.toLp 2 q) = ρ • (ykp1 - xk) := by
      ext i
      rw [algBM_def, algBqk_def]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, toLpLin_apply,
        add_mulVec, smul_mulVec, one_mulVec, smul_eq_mul]
      change (Q *ᵥ ykp1.ofLp) i + ρ * ykp1.ofLp i + (q i - ρ * xk.ofLp i) -
          ((Q *ᵥ ykp1.ofLp) i + q i) = ρ * (ykp1.ofLp i - xk.ofLp i)
      ring
    have hsplit_inner : ⟪(algBM Q ρ).toEuclideanLin ykp1 + algBqk q ρ xk, xkp1 - ykp1⟫_ℝ =
        ⟪Q.toEuclideanLin ykp1 + WithLp.toLp 2 q, xkp1 - ykp1⟫_ℝ +
        ρ * ⟪ykp1 - xk, xkp1 - ykp1⟫_ℝ := by
      calc ⟪(algBM Q ρ).toEuclideanLin ykp1 + algBqk q ρ xk, xkp1 - ykp1⟫_ℝ
          = ⟪(Q.toEuclideanLin ykp1 + WithLp.toLp 2 q) + ρ • (ykp1 - xk), xkp1 - ykp1⟫_ℝ := by
            rw [← hgrad_diff, add_sub_cancel]
        _ = ⟪Q.toEuclideanLin ykp1 + WithLp.toLp 2 q, xkp1 - ykp1⟫_ℝ +
            ρ * ⟪ykp1 - xk, xkp1 - ykp1⟫_ℝ := by
            rw [inner_add_left, real_inner_smul_left]
    have hyx : ykp1 - xk = (xkp1 - xk) - (xkp1 - ykp1) := by abel
    have hxkx : xk - xkp1 = -(xkp1 - xk) := (neg_sub xkp1 xk).symm
    have hq_sym : ⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ =
        ⟪xkp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ -
        ⟪ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ := inner_sub_left _ _ _
    rw [hsub]
    simp only [hsplit_inner, hyx, inner_sub_left, hxkx, inner_neg_left, hq_sym]
    ring
  have hq : (1 / 2 : ℝ) * ⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 * ‖xkp1 - xk‖ ^ 2 := by
    have h1 : |⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ| ≤
        ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - ykp1‖ ^ 2 := by
      calc |⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ|
          ≤ ‖xkp1 - ykp1‖ * ‖Q.toEuclideanLin (xkp1 - ykp1)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖xkp1 - ykp1‖ * (‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - ykp1‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_norm Q _) (norm_nonneg _)
        _ = ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - ykp1‖ ^ 2 := by ring
    have h2 : ⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - ykp1‖ ^ 2 := (abs_le.mp h1).2
    have hsq : ‖xkp1 - ykp1‖ ^ 2 ≤ (ℓ * ‖xkp1 - xk‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (xkp1 - ykp1), hℓ_nn]) hstep
    have h3 : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - ykp1‖ ^ 2 ≤
        ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * (ℓ * ‖xkp1 - xk‖) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    calc (1 / 2 : ℝ) * ⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ
        ≤ (1 / 2 : ℝ) * (‖toEuclideanCLM (𝕜 := ℝ) Q‖ * (ℓ * ‖xkp1 - xk‖) ^ 2) := by linarith
      _ = (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 * ‖xkp1 - xk‖ ^ 2 := by ring
  have hr1 : ρ * ⟪xk - xkp1, xkp1 - ykp1⟫_ℝ ≤ ρ * ℓ * ‖xkp1 - xk‖ ^ 2 := by
    have hcs : ⟪xk - xkp1, xkp1 - ykp1⟫_ℝ ≤ ‖xk - xkp1‖ * ‖xkp1 - ykp1‖ :=
      real_inner_le_norm _ _
    rw [norm_sub_rev xk xkp1] at hcs
    have hmul : ‖xkp1 - xk‖ * ‖xkp1 - ykp1‖ ≤ ‖xkp1 - xk‖ * (ℓ * ‖xkp1 - xk‖) :=
      mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
    calc ρ * ⟪xk - xkp1, xkp1 - ykp1⟫_ℝ
        ≤ ρ * (‖xkp1 - xk‖ * (ℓ * ‖xkp1 - xk‖)) :=
          mul_le_mul_of_nonneg_left (hcs.trans hmul) hρ.le
      _ = ρ * ℓ * ‖xkp1 - xk‖ ^ 2 := by ring
  have hr2 : ρ * ⟪xkp1 - ykp1, xkp1 - ykp1⟫_ℝ ≤ ρ * ℓ ^ 2 * ‖xkp1 - xk‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    have hsq : ‖xkp1 - ykp1‖ ^ 2 ≤ (ℓ * ‖xkp1 - xk‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (xkp1 - ykp1), hℓ_nn]) hstep
    calc ρ * ‖xkp1 - ykp1‖ ^ 2
        ≤ ρ * (ℓ * ‖xkp1 - xk‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hρ.le
      _ = ρ * ℓ ^ 2 * ‖xkp1 - xk‖ ^ 2 := by ring
  calc iqpObj Q q xkp1 - iqpObj Q q ykp1
      = ⟪(algBM Q ρ).toEuclideanLin ykp1 + algBqk q ρ xk, xkp1 - ykp1⟫_ℝ +
          (1 / 2 : ℝ) * ⟪xkp1 - ykp1, Q.toEuclideanLin (xkp1 - ykp1)⟫_ℝ +
          ρ * ⟪xk - xkp1, xkp1 - ykp1⟫_ℝ +
          ρ * ⟪xkp1 - ykp1, xkp1 - ykp1⟫_ℝ := hid
    _ ≤ α0 * ‖xkp1 - xk‖ ^ 2 +
          (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 * ‖xkp1 - xk‖ ^ 2 +
          ρ * ℓ * ‖xkp1 - xk‖ ^ 2 +
          ρ * ℓ ^ 2 * ‖xkp1 - xk‖ ^ 2 := by linarith
    _ = (α0 + (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 + ρ * ℓ * (1 + ℓ)) *
          ‖xkp1 - xk‖ ^ 2 := by ring

/-- Characterization of the Algorithm B step `algBStep Q q A b ρ xk` as the unique fixed point of
the projected map `x ↦ iqpProj A b (x - μ • ((algBM Q ρ).toEuclideanLin x + algBqk q ρ xk))`
for any `μ > 0`. -/
theorem eq_algBStep_iff_eq_iqpProj_fixedPoint [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ μ : ℝ}
    (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ) (hμ : 0 < μ)
    (xk x : EuclideanSpace ℝ (Fin n)) :
    x = algBStep Q q A b ρ xk ↔
      x = iqpProj A b (x - μ • ((algBM Q ρ).toEuclideanLin x + algBqk q ρ xk)) := by
  have hQ1_symm : (algBQ1 Q ρ).IsSymm := algBQ1_isSymm hQ ρ
  have hQ1_pos : (algBQ1 Q ρ).PosDef := posDef_algBQ1 hQ hρ
  have hgrad_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      iqpGrad (algBQ1 Q ρ) (q - algBQ2 n ρ *ᵥ xk.ofLp) z =
        (algBM Q ρ).toEuclideanLin z + algBqk q ρ xk := fun z ↦ by
    ext i
    simp [algBM_def, algBqk_def, algBQ1_def, algBQ2_def, iqpGrad_apply, add_mulVec, smul_mulVec,
      one_mulVec, sub_eq_add_neg]
  constructor
  · rintro rfl
    have hp_min := isMinOn_dcAuxStep hQ1_pos (algBQ2 n ρ) q A b hne xk
    rw [← algBStep_def Q q A b ρ xk] at hp_min
    refine (eq_iqpProj_iff hne).mpr ⟨hp_min.1, fun y hy ↦ ?_⟩
    have hvi := VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
      hp_min.1 (convex_iqpConstraintSet A b) hp_min.2.isLocalMinOn
      (hasGradientAt_iqpObj hQ1_symm (q - algBQ2 n ρ *ᵥ xk.ofLp) (algBStep Q q A b ρ xk))
      (y - algBStep Q q A b ρ xk) (VariationalAnalysis.sub_mem_feasibleDirCone hy)
    rw [hgrad_eq] at hvi
    rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
    exact mul_nonneg hμ.le hvi
  · intro hfp
    obtain ⟨hx_mem, hproj⟩ := (eq_iqpProj_iff hne).mp hfp
    have hvi : ∀ y ∈ iqpConstraintSet A b,
        0 ≤ ⟪(algBM Q ρ).toEuclideanLin x + algBqk q ρ xk, y - x⟫_ℝ := fun y hy ↦ by
      have hin := hproj y hy
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at hin
      exact nonneg_of_mul_nonneg_right hin hμ
    have hmin_dc : IsMinOn (dcAuxObj (algBQ1 Q ρ) (algBQ2 n ρ) q xk)
        (iqpConstraintSet A b) x := fun y hy ↦ by
      change dcAuxObj (algBQ1 Q ρ) (algBQ2 n ρ) q xk x ≤
        dcAuxObj (algBQ1 Q ρ) (algBQ2 n ρ) q xk y
      rw [← sub_nonneg, dcAuxObj_def, dcAuxObj_def, iqpObj_sub_eq hQ1_symm, ← iqpGrad_def,
        hgrad_eq]
      have hquad : 0 ≤ (1 / 2 : ℝ) * ⟪y - x, (algBQ1 Q ρ).toEuclideanLin (y - x)⟫_ℝ := by
        have hpos_eig : 0 < (isHermitian_of_isSymm hQ1_symm).minEigenvalue :=
          (isHermitian_of_isSymm hQ1_symm).posDef_iff_minEigenvalue_pos.mp hQ1_pos
        have heig :=
          (isHermitian_of_isSymm hQ1_symm).minEigenvalue_mul_norm_sq_le_re_inner (y - x)
        simp only [RCLike.re_to_real] at heig
        have hnn : 0 ≤ (isHermitian_of_isSymm hQ1_symm).minEigenvalue * ‖y - x‖ ^ 2 := by
          positivity
        linarith
      exact add_nonneg (hvi y hy) hquad
    rw [algBStep_def]
    exact eq_dcAuxStep_of_isMinOn hQ1_pos hx_mem hmin_dc

/-- **R-linear convergence of Algorithm B**: If the IQP has a global solution,
then for every initial point `x₀ : EuclideanSpace ℝ (Fin n)` and every decomposition parameter
`ρ > max 0 (-λ_min(Q))`, the sequence `algBSeq Q q A b ρ x₀` converges R-linearly to some
KKT point `xStar ∈ iqpKKTSet Q q A b`. -/
theorem algBSeq_convergesRLinearlyTo_kkt [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (hsol : (iqpGlobalSolSet Q q A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ iqpKKTSet Q q A b,
      Optimization.ConvergesRLinearlyTo (algBSeq Q q A b ρ x₀) xStar := by
  classical
  obtain ⟨xSol, hxSol⟩ := hsol
  have hC_ne : (iqpConstraintSet A b).Nonempty := ⟨xSol, hxSol.1⟩
  have hbdd : BddBelow (iqpObj Q q '' iqpConstraintSet A b) := by
    refine ⟨iqpObj Q q xSol, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hxSol.2 hy
  have hkkt_ne : (iqpKKTSet Q q A b).Nonempty := ⟨xSol, hxSol.isStationaryPoint hQ⟩
  obtain ⟨ε, hε_pos, ℓ, hℓ_pos, hEB⟩ := luoTseng_kkt_errorBound Q q A b hρ_pos hkkt_ne
  obtain ⟨rComp, Ccomp, _, hUnion, hProps, _, hSep, hConst⟩ :=
    exists_iqpKKTSet_connected_components Q hQ q A b
  have hkkt_closed : IsClosed (iqpKKTSet Q q A b) := by
    rw [hUnion]
    exact isClosed_iUnion_of_finite fun i ↦ (hProps i).2.2.1
  obtain ⟨δmin, hδmin_pos, hδmin_sep⟩ := hSep
  set x := algBSeq Q q A b ρ x₀
  have hstep_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) :=
    algBSeq_step_diff_tendsto_zero_of_bddBelow hQ q A b hC_ne hbdd hρ_pos hρ x₀
  obtain ⟨fStar, hf_lim, _, hf_ge⟩ :=
    algBSeq_obj_tendsto_of_bddBelow hQ q A b hC_ne hbdd hρ_pos hρ x₀
  have hy_exists : ∀ k : ℕ, ∃ y ∈ iqpKKTSet Q q A b, Metric.infDist (x k) (iqpKKTSet Q q A b) =
      dist (x k) y := fun k ↦
    hkkt_closed.exists_infDist_eq_dist hkkt_ne (x k)
  let y : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ Classical.choose (hy_exists k)
  have hy_mem : ∀ k : ℕ, y k ∈ iqpKKTSet Q q A b := fun k ↦ (Classical.choose_spec (hy_exists k)).1
  have hy_dist : ∀ k : ℕ, Metric.infDist (x k) (iqpKKTSet Q q A b) = dist (x k) (y k) := fun k ↦
    (Classical.choose_spec (hy_exists k)).2
  have hproj_le : ∀ k : ℕ,
      ‖x (k + 1) - iqpProj A b (x (k + 1) - ρ⁻¹ • iqpGrad Q q (x (k + 1)))‖ ≤
        ‖x (k + 1) - x k‖ := fun k ↦ by
    have hfp := algBStep_eq_iqpProj_fixedPoint hQ q A b hC_ne hρ_pos hρ (x k)
    change x (k + 1) = iqpProj A b (x (k + 1) - ρ⁻¹ • ((algBM Q ρ).toEuclideanLin (x (k + 1)) +
      algBqk q ρ (x k))) at hfp
    have hlip := norm_iqpProj_sub_le A b
      (x (k + 1) - ρ⁻¹ • ((algBM Q ρ).toEuclideanLin (x (k + 1)) + algBqk q ρ (x k)))
      (x (k + 1) - ρ⁻¹ • iqpGrad Q q (x (k + 1)))
    rw [← hfp] at hlip
    have hdiff_arg : (x (k + 1) - ρ⁻¹ • ((algBM Q ρ).toEuclideanLin (x (k + 1)) +
        algBqk q ρ (x k))) - (x (k + 1) - ρ⁻¹ • iqpGrad Q q (x (k + 1))) =
        x k - x (k + 1) := by
      ext i
      have hcoord : (Q *ᵥ (x (k + 1)).ofLp + ρ • (x (k + 1)).ofLp) i =
          (Q *ᵥ (x (k + 1)).ofLp) i + ρ * (x (k + 1)).ofLp i := rfl
      rw [algBM_def, algBqk_def]
      simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, toLpLin_apply,
        add_mulVec, smul_mulVec, one_mulVec, iqpGrad_apply]
      rw [hcoord]
      field_simp [hρ_pos.ne']
      ring
    rw [hdiff_arg] at hlip
    simpa [norm_sub_rev] using hlip
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hstep_lim).2 ε hε_pos)
  have hxy_le : ∀ k ≥ k₀, ‖x (k + 1) - y (k + 1)‖ ≤ ℓ * ‖x (k + 1) - x k‖ := fun k hk ↦ by
    have hxk1_mem : x (k + 1) ∈ iqpConstraintSet A b :=
      algBSeq_mem_of_pos hQ q A b hC_ne hρ x₀ (Nat.succ_pos k)
    have hres_le : ‖x (k + 1) - iqpProj A b (x (k + 1) - ρ⁻¹ • iqpGrad Q q (x (k + 1)))‖ ≤ ε :=
      (hproj_le k).trans (hk₀ k hk).le
    have heb := hEB (x (k + 1)) hxk1_mem hres_le
    rw [hy_dist (k + 1), dist_eq_norm] at heb
    exact heb.trans (mul_le_mul_of_nonneg_left (hproj_le k) hℓ_pos.le)
  have hxy_lim : Tendsto (fun k ↦ ‖y (k + 1) - x (k + 1)‖) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k ↦ ℓ * ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
      simpa using hstep_lim.const_mul ℓ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    rw [eventually_atTop]
    refine ⟨k₀, fun k hk ↦ ?_⟩
    rw [norm_sub_rev]
    exact hxy_le k hk
  have hyy_lim : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
    have hxy_shift : Tendsto (fun k ↦ ‖x k - y k‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ ‖x (k + 1) - y (k + 1)‖) atTop (𝓝 0) := by
        simpa [norm_sub_rev] using hxy_lim
      exact (tendsto_add_atTop_iff_nat 1).mp h0
    have hsum_lim : Tendsto
        (fun k ↦ ‖y (k + 1) - x (k + 1)‖ + ‖x (k + 1) - x k‖ + ‖x k - y k‖) atTop (𝓝 0) := by
      simpa using (hxy_lim.add hstep_lim).add hxy_shift
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_lim
    calc ‖y (k + 1) - y k‖
        = ‖(y (k + 1) - x (k + 1)) + ((x (k + 1) - x k) + (x k - y k))‖ := by abel_nf
      _ ≤ ‖y (k + 1) - x (k + 1)‖ + ‖(x (k + 1) - x k) + (x k - y k)‖ := norm_add_le _ _
      _ ≤ ‖y (k + 1) - x (k + 1)‖ + (‖x (k + 1) - x k‖ + ‖x k - y k‖) := by
          gcongr; exact norm_add_le _ _
      _ = ‖y (k + 1) - x (k + 1)‖ + ‖x (k + 1) - x k‖ + ‖x k - y k‖ := by ring
  obtain ⟨k₁', hk₁'⟩ := eventually_atTop.mp ((tendsto_order.mp hyy_lim).2 δmin hδmin_pos)
  set k₁ := max (k₀ + 1) k₁'
  have hk₁_ge1 : 1 ≤ k₁ := le_trans (Nat.le_add_left 1 k₀) (le_max_left _ _)
  have hcomp_idx : ∀ k : ℕ, ∃ i : Fin rComp, y k ∈ Ccomp i := fun k ↦ by
    have hmem := hy_mem k
    rw [hUnion, Set.mem_iUnion] at hmem
    exact hmem
  obtain ⟨i₀, hi₀_mem⟩ := hcomp_idx k₁
  have hy_const_comp : ∀ k ≥ k₁, y k ∈ Ccomp i₀ := by
    have hstep : ∀ d : ℕ, y (k₁ + d) ∈ Ccomp i₀ := by
      intro d
      induction d with
      | zero => simpa using hi₀_mem
      | succ d ih =>
        obtain ⟨j, hj⟩ := hcomp_idx (k₁ + d + 1)
        have hdist_lt : dist (y (k₁ + d + 1)) (y (k₁ + d)) < δmin := by
          rw [dist_eq_norm]
          exact hk₁' (k₁ + d) ((le_max_right (k₀ + 1) k₁').trans (Nat.le_add_right k₁ d))
        have hji : j = i₀ := by
          by_contra hne_ji
          have hge := (hδmin_sep j i₀ hne_ji).1 (y (k₁ + d + 1)) hj (y (k₁ + d)) ih
          linarith
        simpa [Nat.add_assoc, hji] using hj
    intro k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hk
    rw [hd, Nat.add_comm d k₁]
    exact hstep d
  obtain ⟨cVal, hcVal⟩ := hConst i₀
  have hfy_const : ∀ k ≥ k₁, iqpObj Q q (y k) = cVal := fun k hk ↦
    hcVal (y k) (hy_const_comp k hk)
  have hc_le_fStar : cVal ≤ fStar := by
    have hevt : ∀ᶠ k : ℕ in atTop,
        cVal ≤ iqpObj Q q (x (k + 1)) +
          ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y (k + 1) - x (k + 1)‖ ^ 2 := by
      rw [eventually_atTop]
      refine ⟨k₁, fun k hk ↦ ?_⟩
      have hk1 : k₁ ≤ k + 1 := hk.trans (Nat.le_succ k)
      have hsub := iqpObj_sub_le_norm_mul_sq hQ q A b (hy_mem (k + 1))
        (algBSeq_mem_of_pos hQ q A b hC_ne hρ x₀ (Nat.succ_pos k))
      rw [hfy_const (k + 1) hk1] at hsub
      linarith
    have hlim_rhs : Tendsto
        (fun k ↦ iqpObj Q q (x (k + 1)) + ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y (k + 1) - x (k + 1)‖ ^ 2)
        atTop (𝓝 fStar) := by
      have h1 : Tendsto (fun k ↦ iqpObj Q q (x (k + 1))) atTop (𝓝 fStar) :=
        (tendsto_add_atTop_iff_nat 1).2 hf_lim
      have h2 : Tendsto (fun k ↦ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖y (k + 1) - x (k + 1)‖ ^ 2)
          atTop (𝓝 0) := by
        simpa using ((hxy_lim.pow 2).const_mul ‖toEuclideanCLM (𝕜 := ℝ) Q‖)
      simpa using h1.add h2
    exact ge_of_tendsto hlim_rhs hevt
  let α0 : ℝ := ℓ ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) (algBM Q ρ)‖
  let β0 : ℝ := α0 + (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 + ρ * ℓ * (1 + ℓ)
  have hβ0_nn : 0 ≤ β0 := by
    have hα0_nn : 0 ≤ α0 := mul_nonneg (sq_nonneg ℓ) (norm_nonneg _)
    have h1 : 0 ≤ (1 / 2 : ℝ) * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ℓ ^ 2 := by positivity
    have h2 : 0 ≤ ρ * ℓ * (1 + ℓ) := by positivity
    dsimp [β0]; linarith
  have hfx_le_c : ∀ k ≥ k₁, iqpObj Q q (x (k + 1)) ≤ cVal + β0 * ‖x (k + 1) - x k‖ ^ 2 := by
    intro k hk
    have hk0 : k₀ ≤ k := by
      have : k₀ + 1 ≤ k₁ := le_max_left _ _
      omega
    have hfp := algBStep_eq_iqpProj_fixedPoint hQ q A b hC_ne hρ_pos hρ (x k)
    have hfp' : x (k + 1) = iqpProj A b (x (k + 1) - ρ⁻¹ • ((algBM Q ρ).toEuclideanLin (x (k + 1)) +
        algBqk q ρ (x k))) := hfp
    have hproj_mem := (eq_iqpProj_iff hC_ne).mp hfp'
    have hy_in_C : y (k + 1) ∈ iqpConstraintSet A b := (hy_mem (k + 1)).1
    have hvi_step : 0 ≤ ⟪(algBM Q ρ).toEuclideanLin (x (k + 1)) + algBqk q ρ (x k),
        y (k + 1) - x (k + 1)⟫_ℝ := by
      have hin := hproj_mem.2 (y (k + 1)) hy_in_C
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos] at hin
      exact nonneg_of_mul_nonneg_right hin (inv_pos.mpr hρ_pos)
    have hcross : ⟪(algBM Q ρ).toEuclideanLin (y (k + 1)) + algBqk q ρ (x k),
        x (k + 1) - y (k + 1)⟫_ℝ ≤ α0 * ‖x (k + 1) - x k‖ ^ 2 := by
      have hdiff_m : ((algBM Q ρ).toEuclideanLin (y (k + 1)) + algBqk q ρ (x k)) -
          ((algBM Q ρ).toEuclideanLin (x (k + 1)) + algBqk q ρ (x k)) =
          (algBM Q ρ).toEuclideanLin (y (k + 1) - x (k + 1)) := by
        rw [add_sub_add_right_eq_sub, ← map_sub]
      calc ⟪(algBM Q ρ).toEuclideanLin (y (k + 1)) + algBqk q ρ (x k), x (k + 1) - y (k + 1)⟫_ℝ
          ≤ ⟪(algBM Q ρ).toEuclideanLin (y (k + 1)) + algBqk q ρ (x k), x (k + 1) - y (k + 1)⟫_ℝ +
              ⟪(algBM Q ρ).toEuclideanLin (x (k + 1)) + algBqk q ρ (x k),
                y (k + 1) - x (k + 1)⟫_ℝ := by linarith
        _ = ⟪(algBM Q ρ).toEuclideanLin (y (k + 1)) + algBqk q ρ (x k) -
              ((algBM Q ρ).toEuclideanLin (x (k + 1)) + algBqk q ρ (x k)),
              x (k + 1) - y (k + 1)⟫_ℝ := by
            have hneg : y (k + 1) - x (k + 1) = -(x (k + 1) - y (k + 1)) := (neg_sub _ _).symm
            rw [hneg, inner_neg_right, inner_sub_left]
            ring
        _ = ⟪(algBM Q ρ).toEuclideanLin (y (k + 1) - x (k + 1)), x (k + 1) - y (k + 1)⟫_ℝ := by
            rw [hdiff_m]
        _ ≤ ‖(algBM Q ρ).toEuclideanLin (y (k + 1) - x (k + 1))‖ * ‖x (k + 1) - y (k + 1)‖ :=
            real_inner_le_norm _ _
        _ ≤ (‖toEuclideanCLM (𝕜 := ℝ) (algBM Q ρ)‖ * ‖y (k + 1) - x (k + 1)‖) *
              ‖x (k + 1) - y (k + 1)‖ :=
            mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_norm (algBM Q ρ) _) (norm_nonneg _)
        _ = ‖toEuclideanCLM (𝕜 := ℝ) (algBM Q ρ)‖ * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
            rw [norm_sub_rev (y (k + 1))]; ring
        _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (algBM Q ρ)‖ * (ℓ * ‖x (k + 1) - x k‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact sq_le_sq' (by
              have hn := norm_nonneg (x (k + 1) - y (k + 1))
              have hm := mul_nonneg hℓ_pos.le (norm_nonneg (x (k + 1) - x k))
              linarith) (hxy_le k hk0)
        _ = α0 * ‖x (k + 1) - x k‖ ^ 2 := by dsimp [α0]; ring
    have hup := iqpObj_sub_kkt_upper hQ q ρ α0 ℓ hρ_pos (hxy_le k hk0) hcross
    have hfc := hfy_const (k + 1) (hk.trans (Nat.le_succ k))
    rw [hfc] at hup
    exact sub_le_iff_le_add'.mp hup
  have hfStar_le_c : fStar ≤ cVal := by
    have hevt : ∀ᶠ k : ℕ in atTop,
        iqpObj Q q (x (k + 1)) ≤ cVal + β0 * ‖x (k + 1) - x k‖ ^ 2 :=
      eventually_atTop.mpr ⟨k₁, hfx_le_c⟩
    have hlim_rhs : Tendsto (fun k ↦ cVal + β0 * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 cVal) := by
      have h2 : Tendsto (fun k ↦ β0 * ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((hstep_lim.pow 2).const_mul β0)
      simpa using tendsto_const_nhds.add h2
    exact le_of_tendsto_of_tendsto ((tendsto_add_atTop_iff_nat 1).2 hf_lim) hlim_rhs hevt
  have hf_eq_c : fStar = cVal := le_antisymm hfStar_le_c hc_le_fStar
  set γ : ℝ := (isHermitian_of_isSymm hQ).minEigenvalue + 2 * ρ
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let β : ℝ := β0 + 1
  have hβ_pos : 0 < β := by linarith
  let μ₀ : ℝ := 2 * β / (2 * β + γ)
  have hμ₀_pos : 0 < μ₀ := div_pos (mul_pos two_pos hβ_pos) (by linarith)
  have hμ₀_lt : μ₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hf_decay : ∀ k ≥ k₁,
      iqpObj Q q (x (k + 1)) - fStar ≤ μ₀ * (iqpObj Q q (x k) - fStar) := fun k hk ↦ by
    have hk_ge1 : 1 ≤ k := hk₁_ge1.trans hk
    have hdesc : iqpObj Q q (x (k + 1)) ≤
        iqpObj Q q (x k) - (1 / 2 : ℝ) * γ * ‖x (k + 1) - x k‖ ^ 2 :=
      algBSeq_descent_of_pos hQ q A b hC_ne hρ x₀ hk_ge1
    have h1 : iqpObj Q q (x (k + 1)) - fStar ≤ β * ‖x (k + 1) - x k‖ ^ 2 := by
      have hfc := hfx_le_c k hk
      rw [← hf_eq_c] at hfc
      have hle : β0 * ‖x (k + 1) - x k‖ ^ 2 ≤ β * ‖x (k + 1) - x k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [β]; linarith) (sq_nonneg _)
      linarith
    have h2 : γ * ‖x (k + 1) - x k‖ ^ 2 ≤ 2 * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := by
      linarith
    have h3 : ‖x (k + 1) - x k‖ ^ 2 ≤ (2 / γ) * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hγ_pos.le)
      calc ‖x (k + 1) - x k‖ ^ 2
          = γ⁻¹ * (γ * ‖x (k + 1) - x k‖ ^ 2) := by field_simp [hγ_pos.ne']
        _ ≤ γ⁻¹ * (2 * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1)))) := hmul
        _ = (2 / γ) * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := by ring
    have h4 : iqpObj Q q (x (k + 1)) - fStar ≤
        (2 * β / γ) * ((iqpObj Q q (x k) - fStar) - (iqpObj Q q (x (k + 1)) - fStar)) := by
      calc iqpObj Q q (x (k + 1)) - fStar
          ≤ β * ‖x (k + 1) - x k‖ ^ 2 := h1
        _ ≤ β * ((2 / γ) * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1)))) :=
            mul_le_mul_of_nonneg_left h3 hβ_pos.le
        _ = (2 * β / γ) * ((iqpObj Q q (x k) - fStar) - (iqpObj Q q (x (k + 1)) - fStar)) := by
            ring
    have h5 : (1 + 2 * β / γ) * (iqpObj Q q (x (k + 1)) - fStar) ≤
        (2 * β / γ) * (iqpObj Q q (x k) - fStar) := by linarith
    have hden : 0 < 1 + 2 * β / γ := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr hden.le)
    have hratio : (1 + 2 * β / γ)⁻¹ * (2 * β / γ) = μ₀ := by
      dsimp [μ₀]; field_simp [hγ_pos.ne']; ring
    calc iqpObj Q q (x (k + 1)) - fStar
        = (1 + 2 * β / γ)⁻¹ * ((1 + 2 * β / γ) * (iqpObj Q q (x (k + 1)) - fStar)) := by
          field_simp [hden.ne']
      _ ≤ (1 + 2 * β / γ)⁻¹ * ((2 * β / γ) * (iqpObj Q q (x k) - fStar)) := h6
      _ = μ₀ * (iqpObj Q q (x k) - fStar) := by rw [← mul_assoc, hratio]
  have hf_geom : ∀ d : ℕ,
      iqpObj Q q (x (k₁ + d)) - fStar ≤ (iqpObj Q q (x k₁) - fStar) * μ₀ ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk := hf_decay (k₁ + d) (Nat.le_add_right k₁ d)
      calc iqpObj Q q (x (k₁ + (d + 1))) - fStar
          = iqpObj Q q (x (k₁ + d + 1)) - fStar := by rw [Nat.add_assoc]
        _ ≤ μ₀ * (iqpObj Q q (x (k₁ + d)) - fStar) := hk
        _ ≤ μ₀ * ((iqpObj Q q (x k₁) - fStar) * μ₀ ^ d) :=
            mul_le_mul_of_nonneg_left ih hμ₀_pos.le
        _ = (iqpObj Q q (x k₁) - fStar) * μ₀ ^ (d + 1) := by rw [pow_succ]; ring
  set μ : ℝ := Real.sqrt μ₀
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hμ₀_pos
  have hμ_lt : μ < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hμ₀_pos.le hμ₀_lt
  let r₀ : ℝ := (iqpObj Q q (x k₁) - fStar) + 1
  have hr₀_pos : 0 < r₀ := by
    have hge : fStar ≤ iqpObj Q q (x k₁) := hf_ge k₁ hk₁_ge1
    change 0 < (iqpObj Q q (x k₁) - fStar) + 1
    linarith
  have hstep_geom : ∀ k ≥ k₁, ‖x (k + 1) - x k‖ ≤
      Real.sqrt ((2 / γ) * (r₀ * (1 + μ₀) * μ₀⁻¹ ^ k₁)) * μ ^ k := by
    intro k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hk
    have hk_ge1 : 1 ≤ k := hk₁_ge1.trans hk
    have hdesc : iqpObj Q q (x (k + 1)) ≤
        iqpObj Q q (x k) - (1 / 2 : ℝ) * γ * ‖x (k + 1) - x k‖ ^ 2 :=
      algBSeq_descent_of_pos hQ q A b hC_ne hρ x₀ hk_ge1
    have h2 : γ * ‖x (k + 1) - x k‖ ^ 2 ≤ 2 * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := by
      linarith
    have h3 : ‖x (k + 1) - x k‖ ^ 2 ≤ (2 / γ) * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hγ_pos.le)
      calc ‖x (k + 1) - x k‖ ^ 2
          = γ⁻¹ * (γ * ‖x (k + 1) - x k‖ ^ 2) := by field_simp [hγ_pos.ne']
        _ ≤ γ⁻¹ * (2 * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1)))) := hmul
        _ = (2 / γ) * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := by ring
    have hf_k : iqpObj Q q (x k) - fStar ≤ r₀ * μ₀ ^ d := by
      rw [hd, Nat.add_comm d k₁]
      have hg := hf_geom d
      have hle : iqpObj Q q (x k₁) - fStar ≤ r₀ := by dsimp [r₀]; linarith
      exact hg.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hμ₀_pos.le d))
    have hf_k1 : 0 ≤ iqpObj Q q (x (k + 1)) - fStar := by
      have hge1 : fStar ≤ iqpObj Q q (x (k + 1)) := hf_ge (k + 1) (hk_ge1.trans (Nat.le_succ k))
      linarith
    have hdiff_le : iqpObj Q q (x k) - iqpObj Q q (x (k + 1)) ≤ r₀ * μ₀ ^ d := by linarith
    have hpow_split : μ₀ ^ d = μ₀⁻¹ ^ k₁ * μ₀ ^ k := by
      rw [hd, pow_add, inv_pow]
      field_simp [pow_ne_zero k₁ hμ₀_pos.ne']
    have hμ₀_sq : μ₀ = μ ^ 2 := (Real.sq_sqrt hμ₀_pos.le).symm
    have hsq_le : ‖x (k + 1) - x k‖ ^ 2 ≤
        (2 / γ) * (r₀ * (1 + μ₀) * μ₀⁻¹ ^ k₁) * (μ ^ k) ^ 2 := by
      have hle1 : r₀ * μ₀ ^ d ≤ r₀ * (1 + μ₀) * μ₀⁻¹ ^ k₁ * μ₀ ^ k := by
        rw [hpow_split]
        have h1 : 1 ≤ 1 + μ₀ := by linarith
        have hr_le : r₀ * (μ₀⁻¹ ^ k₁ * μ₀ ^ k) ≤ r₀ * ((1 + μ₀) * (μ₀⁻¹ ^ k₁ * μ₀ ^ k)) := by
          refine mul_le_mul_of_nonneg_left ?_ hr₀_pos.le
          exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg (inv_nonneg.mpr hμ₀_pos.le) _)
            (pow_nonneg hμ₀_pos.le _)) h1
        linarith
      have hpow_sq : μ₀ ^ k = (μ ^ k) ^ 2 := by
        rw [hμ₀_sq, ← pow_mul, mul_comm 2 k, pow_mul]
      calc ‖x (k + 1) - x k‖ ^ 2
          ≤ (2 / γ) * (iqpObj Q q (x k) - iqpObj Q q (x (k + 1))) := h3
        _ ≤ (2 / γ) * (r₀ * μ₀ ^ d) := mul_le_mul_of_nonneg_left hdiff_le (by positivity)
        _ ≤ (2 / γ) * (r₀ * (1 + μ₀) * μ₀⁻¹ ^ k₁ * μ₀ ^ k) :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (2 / γ) * (r₀ * (1 + μ₀) * μ₀⁻¹ ^ k₁) * (μ ^ k) ^ 2 := by rw [hpow_sq]; ring
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (pow_nonneg hμ_pos.le k)] at hsqrt
    exact hsqrt
  set rConst : ℝ := Real.sqrt ((2 / γ) * (r₀ * (1 + μ₀) * μ₀⁻¹ ^ k₁))
  have hrConst_nn : 0 ≤ rConst := Real.sqrt_nonneg _
  have htail_bound : ∀ k ≥ k₁, ∀ p : ℕ, ‖x (k + p) - x k‖ ≤ (rConst / (1 - μ)) * μ ^ k := by
    intro k hk p
    have htri : ∀ p : ℕ, ‖x (k + p) - x k‖ ≤ ∑ j ∈ Finset.range p, ‖x (k + j + 1) - x (k + j)‖ := by
      intro p
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.sum_range_succ]
        calc ‖x (k + (p + 1)) - x k‖
            = ‖(x (k + p + 1) - x (k + p)) + (x (k + p) - x k)‖ := by
              rw [Nat.add_assoc]; abel_nf
          _ ≤ ‖x (k + p + 1) - x (k + p)‖ + ‖x (k + p) - x k‖ := norm_add_le _ _
          _ ≤ ‖x (k + p + 1) - x (k + p)‖ + ∑ j ∈ Finset.range p, ‖x (k + j + 1) - x (k + j)‖ := by
              gcongr
          _ = (∑ j ∈ Finset.range p, ‖x (k + j + 1) - x (k + j)‖) +
                ‖x (k + p + 1) - x (k + p)‖ := by ring
    have hsum_le : ∑ j ∈ Finset.range p, ‖x (k + j + 1) - x (k + j)‖ ≤
        ∑ j ∈ Finset.range p, rConst * μ ^ (k + j) :=
      Finset.sum_le_sum fun j _ ↦ hstep_geom (k + j) (hk.trans (Nat.le_add_right k j))
    have hgeom_sum : ∑ j ∈ Finset.range p, rConst * μ ^ (k + j) =
        rConst * μ ^ k * ((1 - μ ^ p) / (1 - μ)) := by
      have hfactor : ∑ j ∈ Finset.range p, rConst * μ ^ (k + j) =
          (rConst * μ ^ k) * ∑ j ∈ Finset.range p, μ ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]; ring
      rw [hfactor, geom_sum_eq hμ_lt.ne, ← neg_sub (1 : ℝ) (μ ^ p), ← neg_sub (1 : ℝ) μ,
        neg_div_neg_eq]
    have h1mp : (1 - μ ^ p) / (1 - μ) ≤ 1 / (1 - μ) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hμ_pos.le p]) (by linarith)
    calc ‖x (k + p) - x k‖
        ≤ ∑ j ∈ Finset.range p, ‖x (k + j + 1) - x (k + j)‖ := htri p
      _ ≤ ∑ j ∈ Finset.range p, rConst * μ ^ (k + j) := hsum_le
      _ = rConst * μ ^ k * ((1 - μ ^ p) / (1 - μ)) := hgeom_sum
      _ ≤ rConst * μ ^ k * (1 / (1 - μ)) :=
          mul_le_mul_of_nonneg_left h1mp (mul_nonneg hrConst_nn (pow_nonneg hμ_pos.le k))
      _ = (rConst / (1 - μ)) * μ ^ k := by ring
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε' hε'
    have hlim_pow : Tendsto (fun k ↦ (rConst / (1 - μ)) * μ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ_pos.le hμ_lt).const_mul
        (rConst / (1 - μ))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim_pow).2 ε' hε')
    refine ⟨max k₁ N, fun i hi j hj ↦ ?_⟩
    rcases le_total i j with hij | hij
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hij
      rw [dist_comm, dist_eq_norm, Nat.add_comm p i]
      have h1 := htail_bound i ((le_max_left k₁ N).trans hi) p
      have h2 := hN i ((le_max_right k₁ N).trans hi)
      exact h1.trans_lt h2
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hij
      rw [dist_eq_norm, Nat.add_comm p j]
      have h1 := htail_bound j ((le_max_left k₁ N).trans hj) p
      have h2 := hN j ((le_max_right k₁ N).trans hj)
      exact h1.trans_lt h2
  obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_kkt : xStar ∈ iqpKKTSet Q q A b :=
    algBSeq_clusterPt_isStationaryPoint hQ q A b hC_ne hρ_pos hρ
      hxStar_lim.mapClusterPt
  refine ⟨xStar, hxStar_kkt, ?_⟩
  refine Optimization.convergesRLinearlyTo_of_eventually_le
    (C := rConst / (1 - μ)) hμ_pos hμ_lt ?_
  rw [eventually_atTop]
  refine ⟨k₁, fun k hk ↦ ?_⟩
  have hlim_p : Tendsto (fun p ↦ ‖x (k + p) - x k‖) atTop (𝓝 ‖xStar - x k‖) := by
    have hx_shift : Tendsto (fun p ↦ x (k + p)) atTop (𝓝 xStar) := by
      simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat k).2 hxStar_lim
    exact (hx_shift.sub tendsto_const_nhds).norm
  have hle_lim : ‖xStar - x k‖ ≤ (rConst / (1 - μ)) * μ ^ k :=
    le_of_tendsto hlim_p (Eventually.of_forall (htail_bound k hk))
  simpa [dist_eq_norm, norm_sub_rev] using hle_lim

/-- Root-test `limsup` formulation of R-linear convergence of Algorithm B:
`Filter.limsup (fun k ↦ ((‖algBSeq Q q A b ρ x₀ k - xStar‖ ^ (k⁻¹ : ℝ) : ℝ) : EReal)) atTop < 1`. -/
theorem algBSeq_limsup_rpow_lt_one_kkt [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (hsol : (iqpGlobalSolSet Q q A b).Nonempty) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ xStar ∈ iqpKKTSet Q q A b,
      Filter.limsup
        (fun k : ℕ ↦ ((‖algBSeq Q q A b ρ x₀ k - xStar‖ ^ ((k : ℝ)⁻¹) : ℝ) : EReal))
        Filter.atTop < 1 := by
  obtain ⟨xStar, hxStar, hconv⟩ := algBSeq_convergesRLinearlyTo_kkt hQ q A b hρ_pos hρ hsol x₀
  exact ⟨xStar, hxStar, limsup_rpow_norm_sub_lt_one_iff_convergesRLinearlyTo.mpr hconv⟩

end Convergence

end Papers.arxiv_1810_02044
