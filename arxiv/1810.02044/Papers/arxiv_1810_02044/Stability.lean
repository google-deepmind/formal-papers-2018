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

public import Papers.arxiv_1810_02044.BasicProperties

/-!
# Asymptotic Stability of Locally Unique Solutions under Algorithm B

Formalization of asymptotic stability under Algorithm B from Cuong, Lim, and Yen,
"Convergence of a Solution Algorithm in Indefinite Quadratic Programming" (`arXiv:1810.02044`),
using `Dynamics.IsDiscreteLyapunovStableIn`, `Dynamics.IsDiscreteLyapunovStable`,
`Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`, and
`Dynamics.IsDiscreteLocallyAsymptoticallyStable` from
`PaperLib.Dynamics.DifferenceEquation.Stability` alongside the forward-invariance bounds of
Theorem 4.4:

- **Theorem 4.4(a)–(b) on `C = iqpConstraintSet A b`
  (`algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution`,
  `algBSeq_feasible_attractive_of_isLocallyUniqueSolution`,
  `algBSeq_feasible_asymptoticallyStable_of_isLocallyUniqueSolution`)**:
  If `‖Q‖ < ρ` and `xStar` is a locally unique solution (`IsLocallyUniqueSolution Q q A b xStar`),
  then for every `ε > 0` there exists `δ > 0` such that starting from `x₀ ∈ C ∩ B(xStar, δ)`
  yields `x^k ∈ C ∩ B(xStar, ε)` for all `k ≥ 0` and `x^k → xStar`.
- **Canonical relative and ambient discrete stability
  (`isDiscreteLyapunovStableIn_algBStep_of_isLocallyUniqueSolution`,
  `isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution`,
  `isDiscreteLyapunovStable_algBStep_of_isLocallyUniqueSolution`,
  `algBSeq_attractive_of_isLocallyUniqueSolution`,
  `isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution`)**:
  Exposes both feasible-domain and full-ambient `Dynamics.IsDiscrete*` stability for `algBStep`,
  matching Definition 4.1(i)–(iii) and Theorem 4.4.

## Main declarations

- `algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution`
- `algBSeq_feasible_attractive_of_isLocallyUniqueSolution`
- `algBSeq_feasible_asymptoticallyStable_of_isLocallyUniqueSolution`
- `isDiscreteLyapunovStableIn_algBStep_of_isLocallyUniqueSolution`
- `isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution`
- `isDiscreteLyapunovStable_algBStep_of_isLocallyUniqueSolution`
- `algBSeq_attractive_of_isLocallyUniqueSolution`
- `isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution`

## Source correspondence

- Asymptotic stability definitions:
  `Dynamics.IsDiscreteLyapunovStable`, `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, and
  metric-ball bridges (`isDiscrete*_algBStep_iff_ball` in `Defs.lean`).
- Stability theorem:
  `algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution`,
  `algBSeq_feasible_attractive_of_isLocallyUniqueSolution`,
  `algBSeq_feasible_asymptoticallyStable_of_isLocallyUniqueSolution`,
  `isDiscreteLyapunovStableIn_algBStep_of_isLocallyUniqueSolution`,
  `isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution`,
  `isDiscreteLyapunovStable_algBStep_of_isLocallyUniqueSolution`,
  `algBSeq_attractive_of_isLocallyUniqueSolution`, and
  `isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_1810_02044

section Stability

variable {m n : ℕ}

private lemma neg_minEigenvalue_lt_of_opNorm_lt [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {ρ : ℝ} (hρ : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ) :
    -(isHermitian_of_isSymm hQ).minEigenvalue < ρ := by
  have hspec := (isHermitian_of_isSymm hQ).isLeast_spectrum_real_minEigenvalue.1
  rw [(isHermitian_of_isSymm hQ).spectrum_real_eq_range_eigenvalues] at hspec
  obtain ⟨i, hi⟩ := hspec
  set u := (isHermitian_of_isSymm hQ).eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 :=
    (isHermitian_of_isSymm hQ).eigenvectorBasis.orthonormal.1 i
  have heig : Q.toEuclideanLin u = ((isHermitian_of_isSymm hQ).eigenvalues i : ℝ) • u := by
    ext k
    exact congrFun ((isHermitian_of_isSymm hQ).mulVec_eigenvectorBasis i) k
  have hle : |(isHermitian_of_isSymm hQ).minEigenvalue| ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    calc |(isHermitian_of_isSymm hQ).minEigenvalue|
        = |(isHermitian_of_isSymm hQ).eigenvalues i| * ‖u‖ := by
          rw [hi, hu_norm, mul_one]
      _ = ‖((isHermitian_of_isSymm hQ).eigenvalues i : ℝ) • u‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ = ‖Q.toEuclideanLin u‖ := by rw [← heig]
      _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖u‖ := (toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm u
      _ = ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by rw [hu_norm, mul_one]
  have hneg_le : -(isHermitian_of_isSymm hQ).minEigenvalue ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ :=
    neg_le.mp (abs_le.mp hle).1
  linarith

private lemma algBStep_sub_kkt_bound [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hne : (iqpConstraintSet A b).Nonempty) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_eig : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ)
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ iqpKKTSet Q q A b)
    (xk : EuclideanSpace ℝ (Fin n)) :
    ‖algBStep Q q A b ρ xk - xStar‖ ≤
      (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)⁻¹ * ‖xk - xStar‖ := by
  have hstar_proj : xStar = iqpProj A b (xStar - ρ⁻¹ • iqpGrad Q q xStar) :=
    ((isStationaryPoint_iff_iqpProj_eq hne hρ_pos).mp hxStar).symm
  have hstep_proj := algBStep_eq_iqpProj_fixedPoint hQ q A b hne hρ_pos hρ_eig xk
  set xkp1 := algBStep Q q A b ρ xk
  have hlip := norm_iqpProj_sub_le A b
    (xkp1 - ρ⁻¹ • ((algBM Q ρ).toEuclideanLin xkp1 + algBqk q ρ xk))
    (xStar - ρ⁻¹ • iqpGrad Q q xStar)
  rw [← hstep_proj, ← hstar_proj] at hlip
  have harg : (xkp1 - ρ⁻¹ • ((algBM Q ρ).toEuclideanLin xkp1 + algBqk q ρ xk)) -
      (xStar - ρ⁻¹ • iqpGrad Q q xStar) =
      (xk - xStar) + ρ⁻¹ • Q.toEuclideanLin (xStar - xkp1) := by
    ext i
    have hcoord : (Q *ᵥ xkp1.ofLp + ρ • xkp1.ofLp) i =
        (Q *ᵥ xkp1.ofLp) i + ρ * xkp1.ofLp i := rfl
    rw [algBM_def, algBqk_def]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toLpLin_apply,
      add_mulVec, smul_mulVec, one_mulVec, iqpGrad_apply]
    have hlin : (Q *ᵥ (xStar - xkp1).ofLp) i = (Q *ᵥ xStar.ofLp) i - (Q *ᵥ xkp1.ofLp) i := by
      change (Q *ᵥ (xStar.ofLp - xkp1.ofLp)) i = _; simp [mulVec_sub]
    rw [hcoord, hlin]
    field_simp [hρ_pos.ne']
    ring
  rw [harg] at hlip
  have htri : ‖(xk - xStar) + ρ⁻¹ • Q.toEuclideanLin (xStar - xkp1)‖ ≤
      ‖xk - xStar‖ + ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - xStar‖ := by
    calc ‖(xk - xStar) + ρ⁻¹ • Q.toEuclideanLin (xStar - xkp1)‖
        ≤ ‖xk - xStar‖ + ‖ρ⁻¹ • Q.toEuclideanLin (xStar - xkp1)‖ := norm_add_le _ _
      _ = ‖xk - xStar‖ + ρ⁻¹ * ‖Q.toEuclideanLin (xStar - xkp1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
      _ ≤ ‖xk - xStar‖ + ρ⁻¹ * (‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xStar - xkp1‖) := by
          gcongr; exact (toEuclideanCLM (𝕜 := ℝ) Q).le_opNorm _
      _ = ‖xk - xStar‖ + ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ * ‖xkp1 - xStar‖ := by
          rw [norm_sub_rev xStar xkp1]; ring
  have hsub : (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) * ‖xkp1 - xStar‖ ≤ ‖xk - xStar‖ := by
    linarith
  have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
      rw [inv_mul_lt_one₀ hρ_pos]
      exact hρ_norm
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hc_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul

private lemma lyapunov_ball_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar)
    {μ η ε₀ : ℝ} (hη_pos : 0 < η)
    (hgrowth : ∀ x ∈ iqpConstraintSet A b ∩ Metric.ball xStar μ,
      η * ‖x - xStar‖ ^ 2 ≤ iqpObj Q q x - iqpObj Q q xStar)
    (hε₀_pos : 0 < ε₀)
    (hε₀_lt_contract : ε₀ < μ * (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)) :
    ∃ δ > 0, δ < ε₀ ∧
      ∀ x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δ,
        ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ iqpConstraintSet A b ∩ Metric.ball xStar ε₀ := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_norm
  have hρ_eig : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ :=
    neg_minEigenvalue_lt_of_opNorm_lt hQ hρ_norm
  have hxStar_mem : xStar ∈ iqpConstraintSet A b := hxStar.mem
  have hxStar_kkt : xStar ∈ iqpKKTSet Q q A b := hxStar.isLocalSolution.isStationaryPoint hQ
  have hcont : ContinuousAt (fun x ↦ iqpObj Q q x - iqpObj Q q xStar) xStar :=
    ((continuous_iqpObj Q q).sub continuous_const).continuousAt
  have hnhds : ∀ᶠ x in 𝓝 xStar, iqpObj Q q x - iqpObj Q q xStar < η * ε₀ ^ 2 := by
    have h0 : iqpObj Q q xStar - iqpObj Q q xStar < η * ε₀ ^ 2 := by
      rw [sub_self]; positivity
    exact hcont.eventually (gt_mem_nhds h0)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  let δ : ℝ := min (δ₀ / 2) (ε₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (half_pos hε₀_pos)
  have hδ_lt_ε₀ : δ < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀_pos)
  have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  refine ⟨δ, hδ_pos, hδ_lt_ε₀, fun x₀ hx₀ k ↦ ?_⟩
  have hC_ne : (iqpConstraintSet A b).Nonempty := ⟨xStar, hxStar_mem⟩
  have hobj_delta : iqpObj Q q x₀ - iqpObj Q q xStar < η * ε₀ ^ 2 :=
    hδ₀ x₀ (Metric.ball_subset_ball hδ_lt_δ₀.le hx₀.2)
  induction k with
  | zero =>
    exact ⟨hx₀.1, Metric.ball_subset_ball hδ_lt_ε₀.le hx₀.2⟩
  | succ k ih =>
    have hstep_mem : algBSeq Q q A b ρ x₀ (k + 1) ∈ iqpConstraintSet A b :=
      algBSeq_mem_of_pos hQ q A b hC_ne hρ_eig x₀ (Nat.succ_pos k)
    have hbd_step := algBStep_sub_kkt_bound hQ q A b hC_ne hρ_pos hρ_eig hρ_norm hxStar_kkt
      (algBSeq Q q A b ρ x₀ k)
    have hk_norm : ‖algBSeq Q q A b ρ x₀ k - xStar‖ < ε₀ := by
      simpa [Metric.mem_ball, dist_eq_norm] using ih.2
    have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
      have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
        rw [inv_mul_lt_one₀ hρ_pos]; exact hρ_norm
      linarith
    have hmu_lt : algBSeq Q q A b ρ x₀ (k + 1) ∈ Metric.ball xStar μ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖algBSeq Q q A b ρ x₀ (k + 1) - xStar‖
          ≤ (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)⁻¹ * ‖algBSeq Q q A b ρ x₀ k - xStar‖ :=
            hbd_step
        _ < (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)⁻¹ * ε₀ :=
            mul_lt_mul_of_pos_left hk_norm (inv_pos.mpr hc_pos)
        _ < μ := by
            rw [inv_mul_lt_iff₀ hc_pos]
            simpa [mul_comm] using hε₀_lt_contract
    have hgrowth_k1 : η * ‖algBSeq Q q A b ρ x₀ (k + 1) - xStar‖ ^ 2 ≤
        iqpObj Q q (algBSeq Q q A b ρ x₀ (k + 1)) - iqpObj Q q xStar :=
      hgrowth _ ⟨hstep_mem, hmu_lt⟩
    have hmono : Antitone (fun j ↦ iqpObj Q q (algBSeq Q q A b ρ x₀ j)) :=
      dcSeq_obj_antitone_of_mem (algBQ1_sub_algBQ2 Q ρ).symm (algBQ1_isSymm hQ ρ)
        (posDef_algBQ1 hQ hρ_eig) (algBQ2_isSymm n ρ) (algBQ2_posSemidef hρ_pos.le) q A b hx₀.1
    have hobj_le : iqpObj Q q (algBSeq Q q A b ρ x₀ (k + 1)) ≤ iqpObj Q q x₀ :=
      hmono (Nat.zero_le (k + 1))
    have hsq_lt : ‖algBSeq Q q A b ρ x₀ (k + 1) - xStar‖ ^ 2 < ε₀ ^ 2 := by
      have hlt : η * ‖algBSeq Q q A b ρ x₀ (k + 1) - xStar‖ ^ 2 < η * ε₀ ^ 2 := by linarith
      exact (mul_lt_mul_iff_of_pos_left hη_pos).mp hlt
    have hnorm_lt : ‖algBSeq Q q A b ρ x₀ (k + 1) - xStar‖ < ε₀ := by
      nlinarith [norm_nonneg (algBSeq Q q A b ρ x₀ (k + 1) - xStar)]
    exact ⟨hstep_mem, by simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt⟩

/-- **Theorem 4.4(a) (Lyapunov stability with `C`-forward invariance under Algorithm B)**: If
`‖Q‖ < ρ` and `xStar` is a locally unique solution of the IQP, then for every `ε > 0` there
exists `δ > 0` such that any Algorithm B sequence starting in `iqpConstraintSet A b ∩ B(xStar, δ)`
remains in `iqpConstraintSet A b ∩ B(xStar, ε)` for all `k ≥ 0`. -/
theorem algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δ,
      ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ iqpConstraintSet A b ∩ Metric.ball xStar ε := by
  obtain ⟨μ, hμ_pos, η, hη_pos, hgrowth⟩ :=
    exists_sq_growth_of_isLocallyUniqueSolution hQ hxStar
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_norm
  have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
      rw [inv_mul_lt_one₀ hρ_pos]; exact hρ_norm
    linarith
  intro ε hε_pos
  let ε₀ : ℝ := min ε (min (μ / 2) ((μ * (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)) / 2))
  have hε₀_pos : 0 < ε₀ :=
    lt_min hε_pos (lt_min (half_pos hμ_pos) (half_pos (mul_pos hμ_pos hc_pos)))
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_lt_contract : ε₀ < μ * (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self (mul_pos hμ_pos hc_pos)))
  obtain ⟨δ, hδ_pos, _, hstab⟩ := lyapunov_ball_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar
    hη_pos hgrowth hε₀_pos hε₀_lt_contract
  refine ⟨δ, hδ_pos, fun x₀ hx₀ k ↦ ?_⟩
  exact ⟨(hstab x₀ hx₀ k).1, Metric.ball_subset_ball hε₀_le_ε (hstab x₀ hx₀ k).2⟩

/-- **Local attractiveness on `C` under Algorithm B**: If `‖Q‖ < ρ` and `xStar` is a locally
unique solution of the IQP, then there exists `δ > 0` such that every Algorithm B sequence
starting in `iqpConstraintSet A b ∩ B(xStar, δ)` converges to `xStar`. -/
theorem algBSeq_feasible_attractive_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    ∃ δ > 0, ∀ x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δ,
      Tendsto (algBSeq Q q A b ρ x₀) atTop (𝓝 xStar) := by
  classical
  obtain ⟨μ, hμ_pos, η, hη_pos, hgrowth⟩ :=
    exists_sq_growth_of_isLocallyUniqueSolution hQ hxStar
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_norm
  have hρ_eig : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ :=
    neg_minEigenvalue_lt_of_opNorm_lt hQ hρ_norm
  have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
      rw [inv_mul_lt_one₀ hρ_pos]; exact hρ_norm
    linarith
  have hC_ne : (iqpConstraintSet A b).Nonempty := ⟨xStar, hxStar.mem⟩
  let ε₀ : ℝ := min (μ / 2) ((μ * (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)) / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hμ_pos) (half_pos (mul_pos hμ_pos hc_pos))
  have hε₀_lt_μ : ε₀ < μ := (min_le_left _ _).trans_lt (half_lt_self hμ_pos)
  have hε₀_lt_contract : ε₀ < μ * (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) :=
    (min_le_right _ _).trans_lt (half_lt_self (mul_pos hμ_pos hc_pos))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt_ε₀, hlyap₀⟩ :=
    lyapunov_ball_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar
      hη_pos hgrowth hε₀_pos hε₀_lt_contract
  have hlim_of_ball : ∀ {x₀ : EuclideanSpace ℝ (Fin n)},
      x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δ₀ →
      ∀ (xTilde : EuclideanSpace ℝ (Fin n)),
      MapClusterPt xTilde atTop (algBSeq Q q A b ρ x₀) →
      xTilde ∈ iqpKKTSet Q q A b ∩ Metric.closedBall xStar ε₀ := by
    intro x₀ hx₀ xTilde hclust
    have hkkt : xTilde ∈ iqpKKTSet Q q A b :=
      algBSeq_clusterPt_isStationaryPoint hQ q A b hC_ne hρ_pos hρ_eig hclust
    have hmem : ∀ᶠ k in atTop, algBSeq Q q A b ρ x₀ k ∈ Metric.closedBall xStar ε₀ :=
      Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hlyap₀ x₀ hx₀ k).2
    have hcl : xTilde ∈ Metric.closedBall xStar ε₀ :=
      Metric.isClosed_closedBall.mem_of_mapClusterPt hclust hmem
    exact ⟨hkkt, hcl⟩
  have heventual_kkt_eq : ∃ ε' > 0, ε' ≤ ε₀ ∧
      ∀ x ∈ iqpKKTSet Q q A b ∩ Metric.closedBall xStar ε', x = xStar := by
    by_contra hnone
    push Not at hnone
    have hseq_exists : ∀ j : ℕ, ∃ z ∈ iqpKKTSet Q q A b ∩ Metric.closedBall xStar
        (min (ε₀ / 2) (1 / ((j : ℝ) + 1))), z ≠ xStar := fun j ↦ by
      have hr_pos : 0 < min (ε₀ / 2) (1 / ((j : ℝ) + 1)) :=
        lt_min (half_pos hε₀_pos) (by positivity)
      have hr_le : min (ε₀ / 2) (1 / ((j : ℝ) + 1)) ≤ ε₀ :=
        (min_le_left _ _).trans (half_le_self hε₀_pos.le)
      exact hnone _ hr_pos hr_le
    let z : ℕ → EuclideanSpace ℝ (Fin n) := fun j ↦ Classical.choose (hseq_exists j)
    have hz_mem : ∀ j : ℕ, z j ∈ iqpKKTSet Q q A b := fun j ↦
      (Classical.choose_spec (hseq_exists j)).1.1
    have hz_ball : ∀ j : ℕ, dist (z j) xStar ≤ min (ε₀ / 2) (1 / ((j : ℝ) + 1)) := fun j ↦
      (Classical.choose_spec (hseq_exists j)).1.2
    have hz_ne : ∀ j : ℕ, z j ≠ xStar := fun j ↦
      (Classical.choose_spec (hseq_exists j)).2
    have hz_lim : Tendsto z atTop (𝓝 xStar) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ ↦ dist_nonneg)
        (fun j ↦ (hz_ball j).trans (min_le_right _ _))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hk_exists : ∀ N : ℕ, ∃ M ≥ N, dist (z M) xStar < dist (z N) xStar := fun N ↦ by
      have hpos : 0 < dist (z N) xStar := dist_pos.mpr (hz_ne N)
      obtain ⟨M', hM'⟩ := eventually_atTop.mp
        ((tendsto_order.mp (tendsto_iff_dist_tendsto_zero.mp hz_lim)).2 _ hpos)
      refine ⟨max M' N, le_max_right M' N, hM' _ (le_max_left M' N)⟩
    let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hk_exists prev)
    have hidx_dist : ∀ p : ℕ, dist (z (idx (p + 1))) xStar < dist (z (idx p)) xStar := fun p ↦
      (Classical.choose_spec (hk_exists (idx p))).2
    have hidx_anti : StrictAnti (fun p ↦ dist (z (idx p)) xStar) :=
      strictAnti_nat_of_succ_lt hidx_dist
    let w : ℕ → EuclideanSpace ℝ (Fin n) := fun p ↦ z (idx p)
    have hw_inj : Function.Injective w := fun p₁ p₂ heq ↦ by
      by_contra hne
      rcases lt_trichotomy p₁ p₂ with hlt | he | hgt
      · have h1 : dist (w p₂) xStar < dist (w p₁) xStar := hidx_anti hlt
        rw [heq] at h1; exact lt_irrefl _ h1
      · exact hne he
      · have h1 : dist (w p₁) xStar < dist (w p₂) xStar := hidx_anti hgt
        rw [heq] at h1; exact lt_irrefl _ h1
    have hw_kkt : ∀ p : ℕ, w p ∈ iqpKKTSet Q q A b := fun p ↦ hz_mem (idx p)
    have hw_in_union : ∀ p : ℕ, ∃ α : Finset (Fin m),
        w p ∈ iqpPseudoFace A b (α : Set (Fin m)) := fun p ↦ by
      refine ⟨Finset.univ.filter (fun i ↦ (A *ᵥ (w p).ofLp) i = b i), ?_⟩
      have hmem := mem_iqpPseudoFace_iqpActiveSet (hw_kkt p).1
      simpa using hmem
    let faceOf : ℕ → Finset (Fin m) := fun p ↦ Classical.choose (hw_in_union p)
    have hfaceOf : ∀ p : ℕ, w p ∈ iqpPseudoFace A b (faceOf p : Set (Fin m)) := fun p ↦
      Classical.choose_spec (hw_in_union p)
    obtain ⟨α₀, hinf⟩ := Finite.exists_infinite_fiber faceOf
    have hinf_sub : Infinite {p : ℕ // faceOf p = α₀} := hinf
    let p₀ : ℕ := (Infinite.natEmbedding {p : ℕ // faceOf p = α₀} 0).1
    have hp₀_face : faceOf p₀ = α₀ := (Infinite.natEmbedding {p : ℕ // faceOf p = α₀} 0).2
    have hw_lim : Tendsto w atTop (𝓝 xStar) := by
      have hp_bound : ∀ N : ℕ, ∃ P : ℕ, ∀ p ≥ P, N ≤ idx p := by
        intro N
        by_contra hnot
        push Not at hnot
        have hinf_lt : {p : ℕ | idx p < N}.Infinite := by
          rw [Set.infinite_iff_exists_gt]
          intro a
          obtain ⟨p, hp_ge, hp_lt⟩ := hnot (a + 1)
          exact ⟨p, hp_lt, by omega⟩
        have hfin : {p : ℕ | idx p < N}.Finite := by
          have hinj_on : Set.InjOn idx {p : ℕ | idx p < N} := fun p₁ _ p₂ _ heq ↦ by
            apply hw_inj; dsimp [w]; rw [heq]
          exact Set.Finite.of_finite_image ((Set.finite_lt_nat N).subset fun _ ⟨p, hp, he⟩ ↦
            he ▸ hp) hinj_on
        exact hinf_lt hfin
      rw [Metric.tendsto_atTop] at hz_lim ⊢
      intro r hr_pos
      obtain ⟨N, hN⟩ := hz_lim r hr_pos
      obtain ⟨P, hP⟩ := hp_bound N
      exact ⟨P, fun p hp ↦ hN (idx p) (hP p hp)⟩
    have hconst_face : ∀ p : ℕ, faceOf p = α₀ → iqpObj Q q (w p) = iqpObj Q q (w p₀) := by
      intro p hp
      have hconv := convex_iqpKKTSet_inter_iqpPseudoFace Q q A b (α₀ : Set (Fin m))
      have hw1 : w p ∈ iqpKKTSet Q q A b ∩ iqpPseudoFace A b (α₀ : Set (Fin m)) :=
        ⟨hw_kkt p, hp ▸ hfaceOf p⟩
      have hw0 : w p₀ ∈ iqpKKTSet Q q A b ∩ iqpPseudoFace A b (α₀ : Set (Fin m)) :=
        ⟨hw_kkt p₀, hp₀_face ▸ hfaceOf p₀⟩
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (1 - t) • w p₀ + t • w p ∈ iqpKKTSet Q q A b := fun t ht ↦
        (hconv hw0 hw1 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)).1
      simpa using iqpObj_eqOn_segment_of_subset_iqpKKTSet hQ hseg 1 ⟨zero_le_one, le_rfl⟩
    have hlim_obj : Tendsto (fun k : {p : ℕ // faceOf p = α₀} ↦
        iqpObj Q q (w k.1)) atTop (𝓝 (iqpObj Q q xStar)) := by
      have hsub_val : Tendsto (fun k : {p : ℕ // faceOf p = α₀} ↦ k.1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        have hfin : {k : {p : ℕ // faceOf p = α₀} | k.1 < b}.Finite :=
          Set.Finite.of_finite_image (f := Subtype.val)
            ((Set.finite_lt_nat b).subset fun _ ⟨k, hk, he⟩ ↦ he ▸ hk)
            (Subtype.val_injective.injOn)
        by_cases hne : {k : {p : ℕ // faceOf p = α₀} | k.1 < b}.Nonempty
        · let S := hfin.toFinset
          obtain ⟨M, _, hM⟩ := S.exists_max_image (fun k ↦ k.1)
            (by simpa [S] using hne)
          have hnex : ∃ k : {p : ℕ // faceOf p = α₀}, M.1 + 1 ≤ k.1 := by
            by_contra hnone'
            push Not at hnone'
            have hle_all : ∀ k : {p : ℕ // faceOf p = α₀}, k.1 ≤ M.1 := fun k ↦
              Nat.lt_succ_iff.mp (hnone' k)
            have hsub_all : Set.univ ⊆ {k : {p : ℕ // faceOf p = α₀} | k.1 < M.1 + 1} :=
              fun k _ ↦ Nat.lt_succ_of_le (hle_all k)
            have hfin_ty : Finite {p : ℕ // faceOf p = α₀} :=
              Set.finite_univ_iff.mp ((Set.Finite.of_finite_image (f := Subtype.val)
                ((Set.finite_lt_nat (M.1 + 1)).subset fun _ ⟨k, hk, he⟩ ↦ he ▸ hk)
                Subtype.val_injective.injOn).subset hsub_all)
            exact absurd hfin_ty hinf_sub.not_finite
          obtain ⟨kMax, hkMax⟩ := hnex
          refine ⟨kMax, fun k hk ↦ ?_⟩
          by_contra hlt
          have hmemS : k ∈ S := hfin.mem_toFinset.mpr (not_le.mp hlt)
          have hleM := hM k hmemS
          have hle1 : M.1 + 1 ≤ k.1 := hkMax.trans hk
          omega
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          refine ⟨⟨p₀, hp₀_face⟩, fun k _ ↦ ?_⟩
          by_contra hlt
          have : k ∈ ({k : {p : ℕ // faceOf p = α₀} | k.1 < b} : Set _) := not_le.mp hlt
          rw [hne] at this
          exact this
      exact ((continuous_iqpObj Q q).tendsto xStar).comp (hw_lim.comp hsub_val)
    have hconst_sub : ∀ k : {p : ℕ // faceOf p = α₀}, iqpObj Q q (w k.1) = iqpObj Q q (w p₀) :=
      fun k ↦ hconst_face k.1 k.2
    have heq_lim : iqpObj Q q (w p₀) = iqpObj Q q xStar := by
      have hlim_const : Tendsto (fun _ : {p : ℕ // faceOf p = α₀} ↦ iqpObj Q q (w p₀))
          atTop (𝓝 (iqpObj Q q (w p₀))) := tendsto_const_nhds
      have heq_f : (fun k : {p : ℕ // faceOf p = α₀} ↦ iqpObj Q q (w k.1)) =
          fun _ ↦ iqpObj Q q (w p₀) := funext hconst_sub
      rw [heq_f] at hlim_obj
      exact tendsto_nhds_unique hlim_const hlim_obj
    have hw_p₀_ball : w p₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar μ := by
      refine ⟨(hw_kkt p₀).1, ?_⟩
      have h1 : dist (w p₀) xStar ≤ ε₀ / 2 := (hz_ball (idx p₀)).trans (min_le_left _ _)
      have h2 : ε₀ / 2 < μ := (half_lt_self hε₀_pos).trans hε₀_lt_μ
      exact h1.trans_lt h2
    have hgrow := hgrowth (w p₀) hw_p₀_ball
    rw [heq_lim, sub_self] at hgrow
    have hne0 : w p₀ ≠ xStar := hz_ne (idx p₀)
    have hnorm_pos : 0 < ‖w p₀ - xStar‖ := norm_sub_pos_iff.mpr hne0
    have hpos : 0 < η * ‖w p₀ - xStar‖ ^ 2 := mul_pos hη_pos (sq_pos_of_pos hnorm_pos)
    linarith
  obtain ⟨ε', hε'_pos, hε'_le_ε₀, hε'_unique⟩ := heventual_kkt_eq
  have hε'_lt_contract : ε' < μ * (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) :=
    hε'_le_ε₀.trans_lt hε₀_lt_contract
  obtain ⟨δ', hδ'_pos, _, hlyap'⟩ :=
    lyapunov_ball_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar
      hη_pos hgrowth hε'_pos hε'_lt_contract
  refine ⟨min δ' δ₀, lt_min hδ'_pos hδ₀_pos, fun x₀ hx₀ ↦ ?_⟩
  have hx₀' : x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δ' :=
    ⟨hx₀.1, Metric.ball_subset_ball (min_le_left _ _) hx₀.2⟩
  have hseq_ball : ∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ Metric.closedBall xStar ε' := fun k ↦
    Metric.ball_subset_closedBall (hlyap' x₀ hx₀' k).2
  have hcpct : IsCompact (Metric.closedBall xStar ε') := isCompact_closedBall xStar ε'
  rw [Metric.tendsto_atTop]
  intro r hr_pos
  by_contra hnot
  push Not at hnot
  have hinf : ∀ N : ℕ, ∃ k ≥ N, r ≤ dist (algBSeq Q q A b ρ x₀ k) xStar := fun N ↦ by
    obtain ⟨k, hkN, hk⟩ := hnot N
    exact ⟨k, hkN, hk⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hinf 0))
    fun _ prev ↦ Classical.choose (hinf (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Classical.choose_spec (hinf (φ k + 1))).1
  have hφ_ge : ∀ k : ℕ, r ≤ dist (algBSeq Q q A b ρ x₀ (φ k)) xStar := fun k ↦ by
    induction k with
    | zero => exact (Classical.choose_spec (hinf 0)).2
    | succ k _ => exact (Classical.choose_spec (hinf (φ k + 1))).2
  have hφ_mem : ∀ k : ℕ, algBSeq Q q A b ρ x₀ (φ k) ∈ Metric.closedBall xStar ε' := fun k ↦
    hseq_ball (φ k)
  obtain ⟨xTilde, hxTilde_mem, ψ, hψ_mono, hψ_lim⟩ :=
    hcpct.tendsto_subseq hφ_mem
  have hclust : MapClusterPt xTilde atTop (algBSeq Q q A b ρ x₀) := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hevt : ∀ᶠ k : ℕ in atTop, algBSeq Q q A b ρ x₀ (φ (ψ k)) ∈ s := hψ_lim hs
    rw [frequently_atTop]
    intro N
    obtain ⟨M, hM⟩ := eventually_atTop.mp hevt
    have hcomp_mono : StrictMono (fun k ↦ φ (ψ k)) := hφ_mono.comp hψ_mono
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hcomp_mono.tendsto_atTop N
    exact ⟨φ (ψ (max M K)), hK _ (le_max_right M K), hM _ (le_max_left M K)⟩
  have hxTilde_kkt : xTilde ∈ iqpKKTSet Q q A b :=
    algBSeq_clusterPt_isStationaryPoint hQ q A b hC_ne hρ_pos hρ_eig hclust
  have hxTilde_eq : xTilde = xStar := hε'_unique xTilde ⟨hxTilde_kkt, hxTilde_mem⟩
  rw [hxTilde_eq] at hψ_lim
  have hdist_lim : Tendsto (fun k ↦ dist (algBSeq Q q A b ρ x₀ (φ (ψ k))) xStar) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hψ_lim
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.mp hdist_lim).2 r hr_pos)
  have hge := hφ_ge (ψ K)
  have hlt := hK K le_rfl
  linarith

/-- **Theorem 4.4(a)–(b) (Asymptotic stability on `C` under Algorithm B)**: If `‖Q‖ < ρ` and
`xStar` is a locally unique solution of the IQP, then for every `ε > 0` there exists `δ > 0`
such that every Algorithm B sequence starting in `iqpConstraintSet A b ∩ B(xStar, δ)` satisfies
both `x^k ∈ iqpConstraintSet A b ∩ B(xStar, ε)` for all `k ≥ 0` and `x^k → xStar`. -/
theorem algBSeq_feasible_asymptoticallyStable_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    ∀ ε > 0, ∃ δ > 0, ∀ x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δ,
      (∀ k : ℕ, algBSeq Q q A b ρ x₀ k ∈ iqpConstraintSet A b ∩ Metric.ball xStar ε) ∧
        Tendsto (algBSeq Q q A b ρ x₀) atTop (𝓝 xStar) := by
  intro ε hε_pos
  obtain ⟨δ₁, hδ₁_pos, hlyap⟩ :=
    algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar ε hε_pos
  obtain ⟨δ₂, hδ₂_pos, hattr⟩ :=
    algBSeq_feasible_attractive_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x₀ hx₀ ↦ ?_⟩
  exact ⟨hlyap x₀ ⟨hx₀.1, Metric.ball_subset_ball (min_le_left _ _) hx₀.2⟩,
    hattr x₀ ⟨hx₀.1, Metric.ball_subset_ball (min_le_right _ _) hx₀.2⟩⟩

private lemma algBSeq_succ_eq_algBSeq_step (Q : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (ρ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    algBSeq Q q A b ρ x₀ (k + 1) = algBSeq Q q A b ρ (algBStep Q q A b ρ x₀) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [algBSeq_succ, ih, algBSeq_succ]

private lemma algBStep_mem_ball_of_ball_contract [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (q : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : IsLocallyUniqueSolution Q q A b xStar) {δC : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.ball xStar ((1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) * δC)) :
    algBStep Q q A b ρ x₀ ∈ iqpConstraintSet A b ∩ Metric.ball xStar δC := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_norm
  have hρ_eig : -(isHermitian_of_isSymm hQ).minEigenvalue < ρ :=
    neg_minEigenvalue_lt_of_opNorm_lt hQ hρ_norm
  have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
      rw [inv_mul_lt_one₀ hρ_pos]; exact hρ_norm
    linarith
  have hC_ne : (iqpConstraintSet A b).Nonempty := ⟨xStar, hxStar.mem⟩
  have hxStar_kkt : xStar ∈ iqpKKTSet Q q A b := hxStar.isLocalSolution.isStationaryPoint hQ
  refine ⟨algBStep_mem hQ q A b hC_ne hρ_eig x₀, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx₀ ⊢
  have hbd := algBStep_sub_kkt_bound hQ q A b hC_ne hρ_pos hρ_eig hρ_norm hxStar_kkt x₀
  calc ‖algBStep Q q A b ρ x₀ - xStar‖
      ≤ (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)⁻¹ * ‖x₀ - xStar‖ := hbd
    _ < (1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖)⁻¹ *
          ((1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) * δC) :=
        mul_lt_mul_of_pos_left hx₀ (inv_pos.mpr hc_pos)
    _ = δC := by field_simp [hc_pos.ne']

/-- **Relative discrete Lyapunov stability (`Dynamics.IsDiscreteLyapunovStableIn`) under
Algorithm B**: if `‖Q‖ < ρ` and `xStar` is a locally unique solution, then `xStar` is
discrete-time Lyapunov stable relative to `iqpConstraintSet A b` under `algBStep Q q A b ρ`. -/
theorem isDiscreteLyapunovStableIn_algBStep_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    Dynamics.IsDiscreteLyapunovStableIn (algBStep Q q A b ρ) (iqpConstraintSet A b) xStar := by
  rw [isDiscreteLyapunovStableIn_algBStep_iff_ball]
  intro ε hε_pos
  obtain ⟨δ, hδ_pos, hstab⟩ :=
    algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar ε hε_pos
  exact ⟨δ, hδ_pos, fun x₀ hx₀ k ↦ (hstab x₀ hx₀ k).2⟩

/-- **Relative discrete local asymptotic stability
(`Dynamics.IsDiscreteLocallyAsymptoticallyStableIn`) under Algorithm B**: if `‖Q‖ < ρ` and
`xStar` is a locally unique solution, then `xStar` is discrete-time locally asymptotically
stable relative to `iqpConstraintSet A b` under `algBStep Q q A b ρ`. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_algBStep_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn
      (algBStep Q q A b ρ) (iqpConstraintSet A b) xStar := by
  rw [isDiscreteLocallyAsymptoticallyStableIn_algBStep_iff_ball]
  refine ⟨?_, algBSeq_feasible_attractive_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar⟩
  exact isDiscreteLyapunovStableIn_algBStep_iff_ball.mp
    (isDiscreteLyapunovStableIn_algBStep_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar)

/-- **Ambient discrete Lyapunov stability (`Dynamics.IsDiscreteLyapunovStable`) under
Algorithm B**: if `‖Q‖ < ρ` and `xStar` is a locally unique solution, then `xStar` is
discrete-time Lyapunov stable on all of `ℝ^n` under `algBStep Q q A b ρ` (Definition 4.1(i)). -/
theorem isDiscreteLyapunovStable_algBStep_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    Dynamics.IsDiscreteLyapunovStable (algBStep Q q A b ρ) xStar := by
  rw [isDiscreteLyapunovStable_algBStep_iff_ball]
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_norm
  have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
      rw [inv_mul_lt_one₀ hρ_pos]; exact hρ_norm
    linarith
  intro ε hε_pos
  obtain ⟨δC, hδC_pos, hstabC⟩ :=
    algBSeq_feasible_lyapunov_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar ε hε_pos
  refine ⟨min ε ((1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) * δC),
    lt_min hε_pos (mul_pos hc_pos hδC_pos), fun x₀ hx₀ k ↦ ?_⟩
  cases k with
  | zero =>
    exact Metric.ball_subset_ball (min_le_left _ _) hx₀
  | succ k =>
    have hx1 := algBStep_mem_ball_of_ball_contract hQ q A b hρ_norm hxStar
      (Metric.ball_subset_ball (min_le_right _ _) hx₀)
    rw [algBSeq_succ_eq_algBSeq_step]
    exact (hstabC (algBStep Q q A b ρ x₀) hx1 k).2

/-- **Ambient local attractiveness under Algorithm B (Definition 4.1(ii))**: if `‖Q‖ < ρ` and
`xStar` is a locally unique solution, then there exists `δ > 0` such that every Algorithm B
sequence starting in `Metric.ball xStar δ` (without requiring `x₀ ∈ C`) converges to `xStar`. -/
theorem algBSeq_attractive_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    ∃ δ > 0, ∀ x₀ ∈ Metric.ball xStar δ, Tendsto (algBSeq Q q A b ρ x₀) atTop (𝓝 xStar) := by
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_norm
  have hc_pos : 0 < 1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
    have h1 : ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < 1 := by
      rw [inv_mul_lt_one₀ hρ_pos]; exact hρ_norm
    linarith
  obtain ⟨δC, hδC_pos, hattrC⟩ :=
    algBSeq_feasible_attractive_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar
  refine ⟨(1 - ρ⁻¹ * ‖toEuclideanCLM (𝕜 := ℝ) Q‖) * δC, mul_pos hc_pos hδC_pos,
    fun x₀ hx₀ ↦ ?_⟩
  have hx1 := algBStep_mem_ball_of_ball_contract hQ q A b hρ_norm hxStar hx₀
  have hlim := hattrC (algBStep Q q A b ρ x₀) hx1
  have heq : (fun k ↦ algBSeq Q q A b ρ x₀ (k + 1)) =
      algBSeq Q q A b ρ (algBStep Q q A b ρ x₀) := by
    funext k; exact algBSeq_succ_eq_algBSeq_step Q q A b ρ x₀ k
  exact (tendsto_add_atTop_iff_nat 1).mp (heq ▸ hlim)

/-- **Ambient discrete local asymptotic stability (`Dynamics.IsDiscreteLocallyAsymptoticallyStable`)
under Algorithm B (Definition 4.1(iii) / Theorem 4.4)**: if `‖Q‖ < ρ` and `xStar` is a locally
unique solution, then `xStar` is discrete-time locally asymptotically stable on all of `ℝ^n`
under `algBStep Q q A b ρ`. -/
theorem isDiscreteLocallyAsymptoticallyStable_algBStep_of_isLocallyUniqueSolution [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (q : Fin n → ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {ρ : ℝ}
    (hρ_norm : ‖toEuclideanCLM (𝕜 := ℝ) Q‖ < ρ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsLocallyUniqueSolution Q q A b xStar) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (algBStep Q q A b ρ) xStar := by
  rw [isDiscreteLocallyAsymptoticallyStable_algBStep_iff_ball]
  exact ⟨isDiscreteLyapunovStable_algBStep_iff_ball.mp
      (isDiscreteLyapunovStable_algBStep_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar),
    algBSeq_attractive_of_isLocallyUniqueSolution hQ q A b hρ_norm hxStar⟩

end Stability

end Papers.arxiv_1810_02044
