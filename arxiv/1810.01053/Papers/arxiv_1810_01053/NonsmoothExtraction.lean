module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Cong Fang, Wotao Yin, Zhouchen
   Lin, "Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters",
   arXiv:1810.01053 (updated 2020-08-18), https://arxiv.org/abs/1810.01053. Original paper
   copyright (c) 2018-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_01053.NonsmoothLyapunov

/-!
# Nonsmooth Proximal Reduction, Prefix Lyapunov Extraction, and Rate Algebra

Formalizes the zero-nonsmooth (`h = 0`) closed-form proximal step reduction, consensus row-average
objective transfer, prefix Lyapunov extraction and telescoping over finite outer horizons `K`, and
the unified factorized convergence-rate algebra used to deduce both fixed-horizon and
horizon-free adaptive nonsmooth convergence rates from `APM.tex` (Huan Li, Cong Fang, Wotao Yin,
and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters*,
arXiv:1810.01053) under standard Lean axioms.

## Main declarations

- **Zero-nonsmooth (`h = 0`) step reduction**:
  `apmProxSubproblemObj_zero_isMinOn`, `apmProxSubproblemObj_zero_isMinOn_linear_penalty`.
- **Consensus row-average transfer & prefix Lyapunov extraction**:
  `aggTotalObj_consensusMat_rowAvg_sub_le`, `apmLyapunov_prefix_extract`.
- **Prefix Lyapunov telescoping & unified rate algebra**:
  `apmLyapunov_prefix_telescope`, `apm_rates_of_lyapunov_factor`.

## Source correspondence

Read against `APM.tex`:
- Section II-C.4 (`h(x) = 0` reduction to D-NG-type update, lines 912–916):
  `apmProxSubproblemObj_zero_isMinOn`, `apmProxSubproblemObj_zero_isMinOn_linear_penalty`.
- Proof of Theorem 3 (Lyapunov extraction, consensus row-average transfer, and unified rate
  constants `31`, `8`, `16`, lines 1451–1486): `aggTotalObj_consensusMat_rowAvg_sub_le`,
  `apmLyapunov_prefix_extract`, `apmLyapunov_prefix_telescope`, `apm_rates_of_lyapunov_factor`.
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped NNReal Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

private lemma frobenius_inner_smul_left {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, inner_smul_left, conj_trivial, matrixPiLpEquiv_inner]

/-! ### 1. Zero-Nonsmooth (`h = 0`) Closed-Form Proximal Step Identity -/

section ZeroNonsmoothStep

/-- When `h = 0`, `IsNetworkWeightMatrix G W`, and `0 < L + β₀ / ϑ`, the composite proximal
subproblem `apmProxSubproblemObj` at `s = apmSmoothPenGrad β₀ ϑ W g y` has unique global minimizer
`(L + β₀ / ϑ)⁻¹ • (L • y + (β₀ / ϑ) • (W * y) - aggSmoothGrad g y)`. -/
theorem apmProxSubproblemObj_zero_isMinOn {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) {L β₀ ϑ : ℝ} (hden : 0 < L + β₀ / ϑ)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (apmProxSubproblemObj (fun _ _ ↦ 0) (apmSmoothPenGrad β₀ ϑ W g y) y L β₀ ϑ)
        Set.univ x ↔
      x = (L + β₀ / ϑ)⁻¹ • (L • y + (β₀ / ϑ) • (W * y) - aggSmoothGrad g y) := by
  let α : ℝ := L + β₀ / ϑ
  have hα_pos : 0 < α := hden
  let s : Matrix (Fin m) (Fin n) ℝ := apmSmoothPenGrad β₀ ϑ W g y
  let xOpt : Matrix (Fin m) (Fin n) ℝ := α⁻¹ • (L • y + (β₀ / ϑ) • (W * y) - aggSmoothGrad g y)
  have hopt_eq : s + α • (xOpt - y) = 0 := by
    have hαx : α • xOpt = L • y + (β₀ / ϑ) • (W * y) - aggSmoothGrad g y :=
      smul_inv_smul₀ hα_pos.ne' _
    have hs_eq : s = aggSmoothGrad g y + (β₀ / ϑ) • (y - W * y) := by
      dsimp [s]; rw [apmSmoothPenGrad_eq_one_sub hnet, Matrix.sub_mul, Matrix.one_mul]
    rw [show s + α • (xOpt - y) = s + α • xOpt - α • y by rw [smul_sub]; abel, hαx, hs_eq]
    ext i j
    simp only [α, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  let Q : Matrix (Fin m) (Fin n) ℝ → ℝ := apmProxSubproblemObj (fun _ _ ↦ 0) s y L β₀ ϑ
  have hquad : ∀ w : Matrix (Fin m) (Fin n) ℝ, Q w - Q xOpt = (α / 2) * ‖w - xOpt‖ ^ 2 := by
    intro w
    dsimp [Q]
    rw [apmProxSubproblemObj_apply, apmProxSubproblemObj_apply, aggNonsmoothObj_apply,
      aggNonsmoothObj_apply]
    simp only [Finset.sum_const_zero, zero_add]
    have hwy : ‖w - y‖ ^ 2 =
        ‖xOpt - y‖ ^ 2 + 2 * ⟪xOpt - y, w - xOpt⟫_ℝ + ‖w - xOpt‖ ^ 2 := by
      rw [show w - y = (xOpt - y) + (w - xOpt) by abel, norm_add_sq_real]
    have hzero : ⟪s + α • (xOpt - y), w - xOpt⟫_ℝ = 0 := by rw [hopt_eq, inner_zero_left]
    rw [inner_add_left, frobenius_inner_smul_left] at hzero
    have hlin : ⟪s, w⟫_ℝ - ⟪s, xOpt⟫_ℝ = ⟪s, w - xOpt⟫_ℝ := (inner_sub_right s w xOpt).symm
    have hc : L / 2 + β₀ / (2 * ϑ) = α / 2 := by dsimp [α]; ring
    rw [hc, hwy]
    nlinarith only [hzero, hlin]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hx_le : Q x ≤ Q xOpt := hmin (mem_univ xOpt)
    have hsq : (α / 2) * ‖x - xOpt‖ ^ 2 ≤ 0 := by linarith only [hx_le, hquad x]
    have hn0 : ‖x - xOpt‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq (half_pos hα_pos)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn0 (sq_nonneg _))))
  · rintro rfl w _
    change Q xOpt ≤ Q w
    linarith only [hquad w, (by positivity : 0 ≤ (α / 2) * ‖w - xOpt‖ ^ 2)]

/-- Linear penalty specialization `β₀ / ϑ = (k + 1) / c` (`0 ≤ L`, `0 < c`) of the `h = 0` outer
proximal step, recovering the weighted gossip-gradient update. -/
theorem apmProxSubproblemObj_zero_isMinOn_linear_penalty {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) {L β₀ ϑ c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    (k : ℕ) (hpen : β₀ / ϑ = ((k : ℝ) + 1) / c)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    IsMinOn (apmProxSubproblemObj (fun _ _ ↦ 0) (apmSmoothPenGrad β₀ ϑ W g y) y L β₀ ϑ)
        Set.univ x ↔
      x = (L + ((k : ℝ) + 1) / c)⁻¹ • (L • y + (((k : ℝ) + 1) / c) • (W * y)) -
        (L + ((k : ℝ) + 1) / c)⁻¹ • aggSmoothGrad g y := by
  have hden : 0 < L + β₀ / ϑ := by rw [hpen]; positivity
  rw [apmProxSubproblemObj_zero_isMinOn hnet g y hden x, hpen, smul_sub]

end ZeroNonsmoothStep

/-! ### 2. Nonsmooth Consensus Row-Average Transfer and Prefix Lyapunov Extraction -/

section ExtractionAndTransfer

/-- Composite objective transfer from an arbitrary aggregate matrix `x` to its consensus row
average `consensusMat m (rowAvg x)`. -/
theorem aggTotalObj_consensusMat_rowAvg_sub_le {m n : ℕ} (hm : 0 < m) {L M : ℝ}
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    (x xStar : Matrix (Fin m) (Fin n) ℝ) :
    let P := Matrix.consensusProjMatrix (Fin m)
    aggTotalObj f h (consensusMat m (rowAvg x)) - aggTotalObj f h xStar ≤
      (‖aggSmoothGrad g xStar‖ + L * ‖x - xStar‖) * ‖P * x‖ +
        (L / 2) * ‖P * x‖ ^ 2 +
        Real.sqrt m * M * ‖P * x‖ +
        (aggTotalObj f h x - aggTotalObj f h xStar) := by
  dsimp only
  let P := Matrix.consensusProjMatrix (Fin m)
  let xBar := consensusMat m (rowAvg x)
  have hnorm_diff : ‖xBar - x‖ = ‖P * x‖ := by
    rw [show xBar - x = -(P * x) by rw [consensusProjMatrix_mul_eq hm x]; abel, norm_neg]
  have hsmooth_up := aggSmoothObj_tangent_upper_bound hf x xBar
  have hgrad_norm : ‖aggSmoothGrad g x‖ ≤ ‖aggSmoothGrad g xStar‖ + L * ‖x - xStar‖ := by
    have htri := norm_add_le (aggSmoothGrad g x - aggSmoothGrad g xStar) (aggSmoothGrad g xStar)
    rw [sub_add_cancel] at htri
    linarith only [htri, aggSmoothGrad_lipschitz hf x xStar]
  have hin_le : ⟪aggSmoothGrad g x, xBar - x⟫_ℝ ≤
      (‖aggSmoothGrad g xStar‖ + L * ‖x - xStar‖) * ‖P * x‖ := by
    calc ⟪aggSmoothGrad g x, xBar - x⟫_ℝ
        ≤ ‖aggSmoothGrad g x‖ * ‖xBar - x‖ := real_inner_le_norm _ _
      _ = ‖aggSmoothGrad g x‖ * ‖P * x‖ := by rw [hnorm_diff]
      _ ≤ (‖aggSmoothGrad g xStar‖ + L * ‖x - xStar‖) * ‖P * x‖ :=
          mul_le_mul_of_nonneg_right hgrad_norm (norm_nonneg _)
  have hnonsmooth_le : aggNonsmoothObj h xBar - aggNonsmoothObj h x ≤
      Real.sqrt m * M * ‖P * x‖ := by
    have hlip := (abs_le.mp (aggNonsmoothObj_lipschitz hh x xBar)).2
    rwa [hnorm_diff] at hlip
  rw [hnorm_diff] at hsmooth_up
  simp only [aggTotalObj_apply]
  linarith only [hsmooth_up, hin_le, hnonsmooth_le]

/-- Extraction of consensus residual, raw objective gap, and iterate distance bounds from any
uniform prefix bound `∀ k ≤ K, apmLyapunov ... k ≤ B` (`1 ≤ K`). -/
theorem apmLyapunov_prefix_extract {m n K : ℕ} (hK : 1 ≤ K)
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Matrix (Fin m) (Fin m) ℝ} {L M β₀ σ₂ B : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hβ₀ : 0 < β₀)
    {θ ϑ : ℕ → ℝ} (hθ : ∀ j, θ j = (j + 1 : ℝ)⁻¹) (hϑ : ∀ j, ϑ j = θ j)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggTotalObj f h) (gossipSqrt W) xStar lamStar)
    (hbound : ∀ k ≤ K, apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar k ≤ B) :
    ‖gossipSqrt W * x K‖ ≤ (Real.sqrt (2 * β₀ * B) + ‖lamStar‖) / (β₀ * (K : ℝ)) ∧
      aggTotalObj f h (x K) - aggTotalObj f h xStar ≤
        B / (K : ℝ) + ‖lamStar‖ * ‖gossipSqrt W * x K‖ ∧
      ‖x K - xStar‖ ≤ Real.sqrt (2 * B / β₀) := by
  have hθ_pos : ∀ j, 0 < θ j := fun j ↦ by rw [hθ j]; positivity
  have hθ_le1 : ∀ j, θ j ≤ 1 := fun j ↦ by
    rw [hθ j]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hlag_nn : ∀ u, 0 ≤ nonsmoothLagGap f h W xStar lamStar u := fun u ↦ by
    rw [nonsmoothLagGap_apply]; exact lagrangian_gap_nonneg_of_isMatrixKKTPair hkkt u
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hK_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  have hθj_eq : θ j = ((j + 1 : ℕ) : ℝ)⁻¹ := by rw [hθ j]; push_cast; rfl
  have hlyapK := hbound (j + 1) le_rfl
  rw [apmLyapunov_succ] at hlyapK
  have ht1_nn : 0 ≤ nonsmoothLagGap f h W xStar lamStar (x (j + 1)) / θ j :=
    div_nonneg (hlag_nn _) (hθ_pos j).le
  have ht2_nn : 0 ≤ (1 / (2 * β₀)) *
      ‖(β₀ / ϑ j) • (gossipSqrt W * x (j + 1)) - lamStar‖ ^ 2 := by positivity
  have ht3_nn : 0 ≤ (L * θ (j + 1) / 2 + β₀ / 2) * ‖apmAnchor θ x (j + 1) - xStar‖ ^ 2 :=
    mul_nonneg (by have := hθ_pos (j + 1); positivity) (sq_nonneg _)
  have ht4_nn : 0 ≤ (M / (2 * Real.sqrt (1 - σ₂))) * ‖apmAuxV θ x z (j + 1) 0 - xStar‖ ^ 2 :=
    by positivity
  have hU_bound : ‖gossipSqrt W * x (j + 1)‖ ≤
      (Real.sqrt (2 * β₀ * B) + ‖lamStar‖) / (β₀ * ((j + 1 : ℕ) : ℝ)) := by
    have h2 : ‖(β₀ / ϑ j) • (gossipSqrt W * x (j + 1)) - lamStar‖ ^ 2 ≤ 2 * β₀ * B := by
      have h1 : (1 / (2 * β₀)) * ‖(β₀ / ϑ j) • (gossipSqrt W * x (j + 1)) - lamStar‖ ^ 2 ≤ B := by
        linarith only [hlyapK, ht1_nn, ht3_nn, ht4_nn]
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * β₀)
      have hid : (2 * β₀) * ((1 / (2 * β₀)) *
          ‖(β₀ / ϑ j) • (gossipSqrt W * x (j + 1)) - lamStar‖ ^ 2) =
          ‖(β₀ / ϑ j) • (gossipSqrt W * x (j + 1)) - lamStar‖ ^ 2 := by field_simp [hβ₀.ne']
      linarith only [hm1, hid]
    have hrt := Real.le_sqrt_of_sq_le h2
    have hns : (β₀ * ((j + 1 : ℕ) : ℝ)) * ‖gossipSqrt W * x (j + 1)‖ =
        ‖(β₀ / ϑ j) • (gossipSqrt W * x (j + 1))‖ := by
      rw [hϑ j, hθj_eq, div_inv_eq_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hadd := norm_add_le ((β₀ / ϑ j) • (gossipSqrt W * x (j + 1)) - lamStar) lamStar
    rw [sub_add_cancel] at hadd
    exact (le_div_iff₀ (mul_pos hβ₀ hK_pos)).mpr (by linarith only [hrt, hns, hadd])
  have hobj_bound : aggTotalObj f h (x (j + 1)) - aggTotalObj f h xStar ≤
      B / ((j + 1 : ℕ) : ℝ) + ‖lamStar‖ * ‖gossipSqrt W * x (j + 1)‖ := by
    have h2 : nonsmoothLagGap f h W xStar lamStar (x (j + 1)) ≤ B * θ j :=
      (div_le_iff₀ (hθ_pos j)).mp (by linarith only [hlyapK, ht2_nn, ht3_nn, ht4_nn])
    rw [hθj_eq, ← div_eq_mul_inv, nonsmoothLagGap_apply] at h2
    linarith only [h2, neg_le_of_abs_le (abs_real_inner_le_norm lamStar (gossipSqrt W * x (j + 1)))]
  have hx_prefix : ∀ k ≤ j + 1, ‖x k - xStar‖ ≤ Real.sqrt (2 * B / β₀) := by
    intro k hk
    induction k with
    | zero =>
      have h0 := hbound 0 (Nat.zero_le _)
      rw [apmLyapunov_zero] at h0
      have z1 : 0 ≤ (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 := by positivity
      have z2 : (β₀ / 2) * ‖x 0 - xStar‖ ^ 2 ≤ ((L + β₀) / 2) * ‖x 0 - xStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _)
      have z3 : 0 ≤ (M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2 := by positivity
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hβ₀).mpr (by linarith only [h0, z1, z2, z3]))
    | succ r ih =>
      have hih := ih (Nat.le_of_succ_le hk)
      have hlr := hbound (r + 1) hk
      rw [apmLyapunov_succ] at hlr
      have r1 : 0 ≤ nonsmoothLagGap f h W xStar lamStar (x (r + 1)) / θ r :=
        div_nonneg (hlag_nn _) (hθ_pos r).le
      have r2 : 0 ≤ (1 / (2 * β₀)) *
          ‖(β₀ / ϑ r) • (gossipSqrt W * x (r + 1)) - lamStar‖ ^ 2 := by positivity
      have r4 : 0 ≤ (M / (2 * Real.sqrt (1 - σ₂))) * ‖apmAuxV θ x z (r + 1) 0 - xStar‖ ^ 2 :=
        by positivity
      have r3 : (β₀ / 2) * ‖apmAnchor θ x (r + 1) - xStar‖ ^ 2 ≤
          (L * θ (r + 1) / 2 + β₀ / 2) * ‖apmAnchor θ x (r + 1) - xStar‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : 0 ≤ L * θ (r + 1) / 2 := by have := hθ_pos (r + 1); positivity
        linarith only [this]
      have hw_le : ‖apmAnchor θ x (r + 1) - xStar‖ ≤ Real.sqrt (2 * B / β₀) :=
        Real.le_sqrt_of_sq_le ((le_div_iff₀ hβ₀).mpr (by linarith only [hlr, r1, r2, r3, r4]))
      have hconv_id : x (r + 1) - xStar =
          θ r • (apmAnchor θ x (r + 1) - xStar) + (1 - θ r) • (x r - xStar) := by
        have hstep := apmAnchor_step_eq (hθ_pos r).ne' x xStar
        ext a b
        have hab := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M a b) hstep
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
        linarith only [hab]
      calc ‖x (r + 1) - xStar‖
          ≤ ‖θ r • (apmAnchor θ x (r + 1) - xStar)‖ + ‖(1 - θ r) • (x r - xStar)‖ := by
            rw [hconv_id]; exact norm_add_le _ _
        _ = θ r * ‖apmAnchor θ x (r + 1) - xStar‖ + (1 - θ r) * ‖x r - xStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hθ_pos r).le,
              Real.norm_of_nonneg (sub_nonneg.mpr (hθ_le1 r))]
        _ ≤ θ r * Real.sqrt (2 * B / β₀) + (1 - θ r) * Real.sqrt (2 * B / β₀) :=
            add_le_add (mul_le_mul_of_nonneg_left hw_le (hθ_pos r).le)
              (mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr (hθ_le1 r)))
        _ = Real.sqrt (2 * B / β₀) := by ring
  exact ⟨hU_bound, hobj_bound, hx_prefix (j + 1) le_rfl⟩

end ExtractionAndTransfer

/-! ### 3. Prefix Telescoping and Unified Rate Algebra -/

section PrefixTelescopeAndAlgebra

private def apmTailState {m n : ℕ}
    (g subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (W : Matrix (Fin m) (Fin m) ℝ) (L β₀ : ℝ) (θ ϑ : ℕ → ℝ) (K : ℕ)
    (xK xPrev zInitK : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ
  | 0 => (xK, xPrev, zInitK)
  | d + 1 =>
      let st := apmTailState g subgrad W L β₀ θ ϑ K xK xPrev zInitK d
      let idx := K + d
      let yCurr := match idx with
        | 0 => st.1
        | k' + 1 => st.1 + (θ (k' + 1) * (1 - θ k') / θ k') • (st.1 - st.2.1)
      let sCurr := apmSmoothPenGrad β₀ (ϑ idx) W g yCurr
      let ghCurr := ofAgentRows fun i ↦ subgrad i (agentRow st.2.2 i)
      let zOne := apmInnerStep L β₀ (ϑ idx) 1 yCurr sCurr st.2.2 ghCurr
      let xNext := (1 : ℝ)⁻¹ • zOne
      let vEnd := (θ idx)⁻¹ • zOne - ((1 - θ idx) / θ idx) • st.1
      ((xNext, st.1, (1 - θ (idx + 1)) • xNext + θ (idx + 1) • vEnd))

/-- Prefix Lyapunov telescoping bound up to horizon `K` whenever the schedule satisfies
`θ_k / (η_k T_k) = M / √(1 - σ₂(W))` for all `k < K`. -/
theorem apmLyapunov_prefix_telescope {m n K : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hgossip : IsGossipWeightMatrix G W hm)
    {L M β₀ : ℝ} (hM : 0 < M) (hβ₀ : 0 < β₀)
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar : Matrix (Fin m) (Fin n) ℝ} (hfeas : gossipSqrt W * xStar = 0)
    (lamStar : Matrix (Fin m) (Fin n) ℝ)
    {θ ϑ η : ℕ → ℝ} {T : ℕ → ℕ}
    (hθ : ∀ j, θ j = (j + 1 : ℝ)⁻¹) (hϑ : ∀ j, ϑ j = θ j)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z gh : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    (htraj : IsAPMTrajectory g h W L β₀ θ ϑ η T x z gh)
    (hsched : ∀ k < K, θ k / (η k * (T k : ℝ)) =
      M / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm)) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    ∀ k ≤ K, apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar k ≤
      apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar 0 +
        ∑ j ∈ Finset.range k, (2 * (m : ℝ) * M ^ 2 * η j / θ j) := by
  dsimp only
  let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
  have hgap_pos : 0 < Real.sqrt (1 - σ₂) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hgossip.secondSingularValue_lt_one)
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · intro k hk; obtain rfl := Nat.le_zero.mp hk; simp
  · obtain ⟨hz00, htraj_k⟩ := isAPMTrajectory_iff.mp htraj
    have hη_lt : ∀ k < K, 0 < η k := fun k hk ↦ by
      have hTk : (0 : ℝ) < T k := Nat.cast_pos.mpr (by have := (htraj_k k).1; omega)
      have hθk : 0 < θ k := by rw [hθ k]; positivity
      have hpos : 0 < θ k / (η k * (T k : ℝ)) := by rw [hsched k hk]; positivity
      have hden_pos : 0 < η k * (T k : ℝ) := by
        by_contra hle; push Not at hle
        linarith [div_nonpos_of_nonneg_of_nonpos hθk.le hle]
      exact pos_of_mul_pos_left hden_pos hTk.le
    let subgrad : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun i u ↦ (nonempty_hilbertSubdiff_of_convex_lipschitz (hh.2.1 i) (hh.2.2 i) u).some
    have hsub : ∀ i u, subgrad i u ∈ hilbertSubdiff (h i) u :=
      fun i u ↦ (nonempty_hilbertSubdiff_of_convex_lipschitz (hh.2.1 i) (hh.2.2 i) u).some_mem
    let st := apmTailState g subgrad W L β₀ θ ϑ K (x K) (x (K - 1)) (z K 0)
    let η' : ℕ → ℝ := fun j ↦ if j < K then η j else 1
    let T' : ℕ → ℕ := fun j ↦ if j < K then T j else 1
    let x' : ℕ → Matrix (Fin m) (Fin n) ℝ := fun j ↦ if j < K then x j else (st (j - K)).1
    let z' : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ := fun j t ↦
      if j < K then z j t
      else match t with
        | 0 => (st (j - K)).2.2
        | _ + 1 =>
            apmInnerStep L β₀ (ϑ j) 1 (apmExtrap θ x' j)
              (apmSmoothPenGrad β₀ (ϑ j) W g (apmExtrap θ x' j)) (st (j - K)).2.2
              (ofAgentRows fun i ↦ subgrad i (agentRow (st (j - K)).2.2 i))
    let gh' : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ := fun j t ↦
      if j < K then gh j t else ofAgentRows fun i ↦ subgrad i (agentRow (z' j t) i)
    have hx'_prefix : ∀ j ≤ K, x' j = x j := fun j hj ↦ by
      dsimp [x']
      split_ifs with hlt
      · rfl
      · obtain rfl : j = K := by omega
        simp [st, apmTailState]
    have hst_fst : ∀ d, (st d).1 = x' (K + d) := fun d ↦ by
      dsimp [x']; split_ifs with hlt <;> [omega; simp]
    have hst_prev : ∀ d, (st d).2.1 = x' (K + d - 1) := by
      intro d
      cases d with
      | zero =>
        change x (K - 1) = x' (K - 1)
        exact (hx'_prefix (K - 1) (by omega)).symm
      | succ d =>
        change (st d).1 = x' (K + (d + 1) - 1)
        rw [hst_fst d]
        exact congrArg x' (by omega)
    have hy_tail : ∀ d, (match K + d with
        | 0 => (st d).1
        | k' + 1 => (st d).1 +
            (θ (k' + 1) * (1 - θ k') / θ k') • ((st d).1 - (st d).2.1)) =
        apmExtrap θ x' (K + d) := by
      intro d
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le (show 1 ≤ K + d by omega)
      have hk'' : K + d = k' + 1 := by omega
      rw [hk'', apmExtrap_succ]
      have h1 : (st d).1 = x' (k' + 1) := by rw [← hk'']; exact hst_fst d
      have h2 : (st d).2.1 = x' k' := by
        rw [hst_prev d]
        exact congrArg x' (by omega)
      rw [h1, h2]
    have htraj' : IsAPMTrajectory g h W L β₀ θ ϑ η' T' x' z' gh' := by
      rw [isAPMTrajectory_iff]
      refine ⟨?_, fun j ↦ ?_⟩
      · dsimp [z', x']
        rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        exact hz00
      · by_cases hj : j < K
        · obtain ⟨hTj, hzj_next, hinner_j, hxj_avg⟩ := htraj_k j
          have hT'j : T' j = T j := ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
          have hη'j : η' j = η j := ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
          have hy'_eq : apmExtrap θ x' j = apmExtrap θ x j := by
            cases j with
            | zero => rw [apmExtrap_zero, apmExtrap_zero, hx'_prefix 0 (by omega)]
            | succ j₀ =>
              rw [apmExtrap_succ, apmExtrap_succ, hx'_prefix (j₀ + 1) (by omega),
                hx'_prefix j₀ (by omega)]
          have hz'_next0 : z' (j + 1) 0 = z (j + 1) 0 := by
            dsimp [z']
            split_ifs with hj1
            · rfl
            · have hjK : j + 1 = K := by omega
              rw [hjK]; simp [st, apmTailState]
          have hv'_eq : apmAuxV θ x' z' j (T' j) = apmAuxV θ x z j (T j) := by
            rw [apmAuxV_apply, apmAuxV_apply, hT'j, hx'_prefix j (by omega)]
            have hz_j : z' j (T j) = z j (T j) := by
              dsimp [z']; exact ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
            rw [hz_j]
          refine ⟨by rw [hT'j]; exact hTj, ?_, ?_, ?_⟩
          · rw [hz'_next0, hv'_eq, hx'_prefix (j + 1) (by omega)]; exact hzj_next
          · intro t ht
            rw [hT'j] at ht
            obtain ⟨hsub_jt, hz_jt⟩ := hinner_j t ht
            have hz'_jt : z' j t = z j t := by
              dsimp [z']; exact ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
            have hz'_jt1 : z' j (t + 1) = z j (t + 1) := by
              dsimp [z']; exact ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
            have hgh'_jt : gh' j t = gh j t := by
              dsimp [gh']; exact ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
            rw [hz'_jt, hz'_jt1, hgh'_jt, hη'j, hy'_eq]
            exact ⟨hsub_jt, hz_jt⟩
          · rw [hx'_prefix (j + 1) (by omega), hT'j]
            have hsum_eq : ∑ t ∈ Finset.range (T j), z' j (t + 1) =
                ∑ t ∈ Finset.range (T j), z j (t + 1) :=
              Finset.sum_congr rfl fun t _ ↦ by
                dsimp [z']; exact ite_eq_left_iff.mpr fun hc ↦ absurd hj hc
            rw [hsum_eq]; exact hxj_avg
        · let d := j - K
          have hjd : K + d = j := Nat.add_sub_of_le (by omega)
          have hT'j : T' j = 1 := ite_eq_right_iff.mpr fun hc ↦ absurd hc hj
          have hη'j : η' j = 1 := ite_eq_right_iff.mpr fun hc ↦ absurd hc hj
          have hj1_not_lt : ¬ (j + 1 < K) := by omega
          have hj1_sub : j + 1 - K = d + 1 := by omega
          have hz'_j1_step : z' j 1 = apmInnerStep L β₀ (ϑ j) 1 (apmExtrap θ x' j)
              (apmSmoothPenGrad β₀ (ϑ j) W g (apmExtrap θ x' j)) (st d).2.2
              (ofAgentRows fun i ↦ subgrad i (agentRow (st d).2.2 i)) := by
            dsimp [z', d]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hj
          have hx'_j1 : x' (j + 1) = (1 : ℝ)⁻¹ • z' j 1 := by
            have h1 : x' (j + 1) = (st (d + 1)).1 := by
              dsimp [x']; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj1_not_lt, hj1_sub]
            rw [h1]
            change (1 : ℝ)⁻¹ • apmInnerStep L β₀ (ϑ (K + d)) 1 _ _ (st d).2.2 _ = _
            rw [hy_tail d, hjd, ← hz'_j1_step]
          refine ⟨by rw [hT'j], ?_, ?_, ?_⟩
          · have hz'_next : z' (j + 1) 0 = (st (d + 1)).2.2 := by
              dsimp [z']; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj1_not_lt, hj1_sub]
            rw [hz'_next, hx'_j1, hT'j, apmAuxV_apply, ← hjd, ← hst_fst d, hjd]
            change (1 - θ (K + d + 1)) • ((1 : ℝ)⁻¹ • apmInnerStep L β₀ (ϑ (K + d)) 1 _ _
                (st d).2.2 _) + θ (K + d + 1) • ((θ (K + d))⁻¹ • apmInnerStep L β₀ (ϑ (K + d)) 1
                  _ _ (st d).2.2 _ - ((1 - θ (K + d)) / θ (K + d)) • (st d).1) = _
            rw [hy_tail d, hjd, ← hz'_j1_step]
          · intro t ht
            rw [hT'j] at ht
            obtain rfl : t = 0 := by omega
            have hz'_j0 : z' j 0 = (st d).2.2 := by
              dsimp [z', d]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hj
            have hgh'_j0 : gh' j 0 = ofAgentRows fun i ↦ subgrad i (agentRow (st d).2.2 i) := by
              dsimp [gh']; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj, hz'_j0]
            refine ⟨?_, ?_⟩
            · rw [isAggSubgrad_iff, hgh'_j0, hz'_j0]
              intro i; rw [agentRow_ofAgentRows]; exact hsub i _
            · rw [hz'_j1_step, hz'_j0, hgh'_j0, hη'j]
          · rw [hT'j, Finset.range_one, Finset.sum_singleton, Nat.cast_one, hx'_j1]
    have hη'_pos : ∀ j, 0 < η' j := fun j ↦ by
      dsimp [η']; split_ifs with hj; exacts [hη_lt j hj, zero_lt_one]
    have hlyap_eq : ∀ k ≤ K,
        apmLyapunov f h W L M β₀ σ₂ θ ϑ x' z' xStar lamStar k =
          apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar k := by
      intro k hk
      cases k with
      | zero => rw [apmLyapunov_zero, apmLyapunov_zero, hx'_prefix 0 (by omega)]
      | succ r =>
        have hxr1 : x' (r + 1) = x (r + 1) := hx'_prefix (r + 1) hk
        have hxr : x' r = x r := hx'_prefix r (by omega)
        have hzr1 : z' (r + 1) 0 = z (r + 1) 0 := by
          dsimp [z']
          split_ifs with hr1
          · rfl
          · have hrK : r + 1 = K := by omega
            rw [hrK]; simp [st, apmTailState]
        rw [apmLyapunov_succ, apmLyapunov_succ, hxr1, apmAnchor_succ, apmAnchor_succ, hxr1, hxr,
          apmAuxV_apply, apmAuxV_apply, hzr1, hxr1]
    intro k hk
    rw [← hlyap_eq k hk, ← hlyap_eq 0 (Nat.zero_le K)]
    induction k with
    | zero => simp
    | succ r ih =>
      have hr_lt : r < K := Nat.lt_of_succ_le hk
      have hT'r : T' r = T r := ite_eq_left_iff.mpr fun hc ↦ absurd hr_lt hc
      have hη'r : η' r = η r := ite_eq_left_iff.mpr fun hc ↦ absurd hr_lt hc
      have hsched' : θ r / (η' r * (T' r : ℝ)) = M / Real.sqrt (1 - σ₂) := by
        rw [hη'r, hT'r]; exact hsched r hr_lt
      have hstep := apmLyapunov_step_le hgossip hβ₀ hf hh hfeas lamStar hθ hϑ hη'_pos htraj' r
        hsched'
      rw [hη'r] at hstep
      rw [Finset.sum_range_succ]
      linarith only [hstep, ih (Nat.le_of_succ_le hk)]

private lemma isMinOn_sum_of_isMinOn_distAvgObj {m n : ℕ} (hm : 0 < m)
    {F : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj F) Set.univ xStar₀) :
    IsMinOn (fun u ↦ ∑ i, F i u) Set.univ xStar₀ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [isMinOn_univ_iff] at hmin ⊢
  intro u
  have hle := hmin u
  rw [distAvgObj_apply, distAvgObj_apply] at hle
  exact le_of_mul_le_mul_left hle (inv_pos.mpr hm_pos)

/-- Unified convergence-rate deduction from any prefix Lyapunov bound scaled by a factor
`Λ ≥ 1`, producing the exact constants `31`, `8`, and `16`. -/
theorem apm_rates_of_lyapunov_factor {m n K : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K)
    {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hgossip : IsGossipWeightMatrix G W hm)
    {L M β₀ R₁ R₂ Λ : ℝ} (hL : 0 < L) (hM : 0 < M)
    (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂) (hΛ : 1 ≤ Λ)
    (hβ₀ : β₀ = max M L / Real.sqrt (1 - secondSingularValue hgossip.isNetworkWeightMatrix.1 hm))
    {f h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : IsSmoothStronglyConvexFamily 0 L f g) (hh : IsConvexLipschitzFamily M h)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (distAvgObj (fun i u ↦ f i u + h i u)) Set.univ xStar₀)
    {θ ϑ : ℕ → ℝ} (hθ : ∀ k, θ k = (k + 1 : ℝ)⁻¹) (hϑ : ∀ k, ϑ k = θ k)
    {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {z : ℕ → ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hx₀ : ∀ i, ‖agentRow (x 0) i - xStar₀‖ ^ 2 ≤ R₁ ^ 2)
    (hg₀ : ∀ i, ‖g i xStar₀‖ ^ 2 ≤ R₂ ^ 2)
    (htel : ∀ lamStar : Matrix (Fin m) (Fin n) ℝ, ∀ k ≤ K,
      let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
      apmLyapunov f h W L M β₀ σ₂ θ ϑ x z (consensusMat m xStar₀) lamStar k ≤
        apmLyapunov f h W L M β₀ σ₂ θ ϑ x z (consensusMat m xStar₀) lamStar 0 +
          2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * Λ) :
    let σ₂ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    let F := fun i u ↦ f i u + h i u
    distAvgObj F (rowAvg (x K)) - distAvgObj F xStar₀ ≤
        (β₀ * Λ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) *
          (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * Λ / ((K : ℝ) ^ 2 * (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 ∧
      (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
        (16 * β₀ ^ 2 * Λ / ((K : ℝ) ^ 2 * M ^ 2)) * (R₁ + R₂ / L) ^ 2 := by
  dsimp only
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let hnet := hgossip.isNetworkWeightMatrix
  let σ₂ := secondSingularValue hnet.1 hm
  have hgap_pos : 0 < 1 - σ₂ := sub_pos.mpr hgossip.secondSingularValue_lt_one
  have hgap_le1 : 1 - σ₂ ≤ 1 := by linarith only [secondSingularValue_nonneg hnet hm]
  have hsqrt_gap_pos : 0 < Real.sqrt (1 - σ₂) := Real.sqrt_pos.mpr hgap_pos
  have hsqrt_gap_le1 : Real.sqrt (1 - σ₂) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hgap_le1]⟩
  have hβ₀_pos : 0 < β₀ := by
    rw [hβ₀]; exact div_pos (lt_of_lt_of_le hM (le_max_left M L)) hsqrt_gap_pos
  have hM_div_le_β₀ : M / Real.sqrt (1 - σ₂) ≤ β₀ := by
    rw [hβ₀]; exact div_le_div_of_nonneg_right (le_max_left M L) hsqrt_gap_pos.le
  have hL_div_le_β₀ : L / Real.sqrt (1 - σ₂) ≤ β₀ := by
    rw [hβ₀]; exact div_le_div_of_nonneg_right (le_max_right M L) hsqrt_gap_pos.le
  let S : ℝ := R₁ + R₂ / L
  have hR₁_le_S : R₁ ≤ S := by dsimp [S]; linarith only [div_nonneg hR₂ hL.le]
  have h1_le_S : 1 ≤ S := hR₁.trans hR₁_le_S
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one h1_le_S
  have h1_le_S_sq : 1 ≤ S ^ 2 := by nlinarith only [h1_le_S]
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have h1_le_sqrtΛ : 1 ≤ Real.sqrt Λ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hΛ
  have hsqrtΛ_le_Λ : Real.sqrt Λ ≤ Λ := by
    refine le_of_sq_le_sq ?_ hΛ_pos.le
    rw [Real.sq_sqrt hΛ_pos.le]; nlinarith only [hΛ]
  let xStar := consensusMat m xStar₀
  obtain ⟨lamStar, hkkt, hlam_raw⟩ := exists_isMatrixKKTPair_gossipSqrt_total hgossip hf hh
    (isMinOn_sum_of_isMinOn_distAvgObj hm0 hmin)
  have hgStar_le : ‖aggSmoothGrad g xStar‖ ≤ Real.sqrt m * R₂ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hR₂)
    rw [frobenius_norm_sq_eq_sum_agentRow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i : Fin m, ‖agentRow (aggSmoothGrad g xStar) i‖ ^ 2
        = ∑ i : Fin m, ‖g i xStar₀‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [aggSmoothGrad_apply, agentRow_consensusMat]
      _ ≤ ∑ _i : Fin m, R₂ ^ 2 := Finset.sum_le_sum fun i _ ↦ hg₀ i
      _ = (m : ℝ) * R₂ ^ 2 := by simp
  have hx0_sq_le : ‖x 0 - xStar‖ ^ 2 ≤ (m : ℝ) * R₁ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_agentRow]
    calc ∑ i : Fin m, ‖agentRow (x 0 - xStar) i‖ ^ 2
        = ∑ i : Fin m, ‖agentRow (x 0) i - xStar₀‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [agentRow_sub, agentRow_consensusMat]
      _ ≤ ∑ _i : Fin m, R₁ ^ 2 := Finset.sum_le_sum fun i _ ↦ hx₀ i
      _ = (m : ℝ) * R₁ ^ 2 := by simp
  have hlam_le : ‖lamStar‖ ≤ Real.sqrt m * β₀ * S := by
    have h1 : (Real.sqrt m * M + ‖aggSmoothGrad g xStar‖) / Real.sqrt (1 - σ₂) ≤
        Real.sqrt m * (M / Real.sqrt (1 - σ₂)) +
          Real.sqrt m * (L / Real.sqrt (1 - σ₂)) * (R₂ / L) := by
      calc (Real.sqrt m * M + ‖aggSmoothGrad g xStar‖) / Real.sqrt (1 - σ₂)
          ≤ (Real.sqrt m * M + Real.sqrt m * R₂) / Real.sqrt (1 - σ₂) :=
            div_le_div_of_nonneg_right (by linarith only [hgStar_le]) hsqrt_gap_pos.le
        _ = Real.sqrt m * (M / Real.sqrt (1 - σ₂)) +
              Real.sqrt m * (L / Real.sqrt (1 - σ₂)) * (R₂ / L) := by
            field_simp [hsqrt_gap_pos.ne', hL.ne']
    have h2 : Real.sqrt m * (M / Real.sqrt (1 - σ₂)) ≤ Real.sqrt m * β₀ * R₁ :=
      (mul_le_mul_of_nonneg_left hM_div_le_β₀ (Real.sqrt_nonneg m)).trans
        (le_mul_of_one_le_right (by positivity) hR₁)
    have h3 : Real.sqrt m * (L / Real.sqrt (1 - σ₂)) * (R₂ / L) ≤
        Real.sqrt m * β₀ * (R₂ / L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL_div_le_β₀ (Real.sqrt_nonneg m)) (by positivity)
    have h4 : Real.sqrt m * β₀ * R₁ + Real.sqrt m * β₀ * (R₂ / L) = Real.sqrt m * β₀ * S := by
      dsimp [S]; ring
    linarith only [hlam_raw, h1, h2, h3, h4]
  let B : ℝ := 4 * β₀ * (m : ℝ) * Λ * S ^ 2
  have hlyap0_le : apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar 0 ≤
      2 * β₀ * (m : ℝ) * Λ * S ^ 2 := by
    rw [apmLyapunov_zero]
    have hlam_sq : ‖lamStar‖ ^ 2 ≤ (m : ℝ) * β₀ ^ 2 * S ^ 2 := by
      calc ‖lamStar‖ ^ 2 ≤ (Real.sqrt m * β₀ * S) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlam_le 2
        _ = (m : ℝ) * β₀ ^ 2 * S ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have ht1 : (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 ≤ (1 / 2) * β₀ * (m : ℝ) * S ^ 2 := by
      calc (1 / (2 * β₀)) * ‖lamStar‖ ^ 2
          ≤ (1 / (2 * β₀)) * ((m : ℝ) * β₀ ^ 2 * S ^ 2) :=
            mul_le_mul_of_nonneg_left hlam_sq (by positivity)
        _ = (1 / 2) * β₀ * (m : ℝ) * S ^ 2 := by field_simp [hβ₀_pos.ne']
    have hx0_S : ‖x 0 - xStar‖ ^ 2 ≤ (m : ℝ) * S ^ 2 :=
      hx0_sq_le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith only [hR₁]) hR₁_le_S 2) (Nat.cast_nonneg m))
    have hL_le_β₀ : L ≤ β₀ :=
      ((le_div_iff₀ hsqrt_gap_pos).mpr (by nlinarith only [hsqrt_gap_le1, hL])).trans hL_div_le_β₀
    have hcoeff_x0 : (L + β₀) / 2 + M / (2 * Real.sqrt (1 - σ₂)) ≤ (3 / 2) * β₀ := by
      have : M / (2 * Real.sqrt (1 - σ₂)) = (M / Real.sqrt (1 - σ₂)) / 2 := by ring
      linarith only [hL_le_β₀, hM_div_le_β₀, this]
    have ht23 : ((L + β₀) / 2) * ‖x 0 - xStar‖ ^ 2 +
        (M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2 ≤
        (3 / 2) * β₀ * (m : ℝ) * S ^ 2 := by
      calc ((L + β₀) / 2) * ‖x 0 - xStar‖ ^ 2 +
            (M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2
          = ((L + β₀) / 2 + M / (2 * Real.sqrt (1 - σ₂))) * ‖x 0 - xStar‖ ^ 2 := by ring
        _ ≤ ((3 / 2) * β₀) * ((m : ℝ) * S ^ 2) :=
            mul_le_mul hcoeff_x0 hx0_S (sq_nonneg _) (by positivity)
        _ = (3 / 2) * β₀ * (m : ℝ) * S ^ 2 := by ring
    have hsum2 : 2 * β₀ * (m : ℝ) * S ^ 2 ≤ 2 * β₀ * (m : ℝ) * Λ * S ^ 2 := by
      calc 2 * β₀ * (m : ℝ) * S ^ 2
          = (2 * β₀ * (m : ℝ) * S ^ 2) * 1 := by ring
        _ ≤ (2 * β₀ * (m : ℝ) * S ^ 2) * Λ :=
            mul_le_mul_of_nonneg_left hΛ (by positivity)
        _ = 2 * β₀ * (m : ℝ) * Λ * S ^ 2 := by ring
    linarith only [ht1, ht23, hsum2]
  have hadd_le : 2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * Λ ≤ 2 * β₀ * (m : ℝ) * Λ * S ^ 2 := by
    have h1 : 2 * (m : ℝ) * (M / Real.sqrt (1 - σ₂)) * Λ ≤ 2 * (m : ℝ) * β₀ * Λ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_div_le_β₀ (by positivity : 0 ≤ 2 * (m : ℝ))) hΛ_pos.le
    have h2 : 2 * (m : ℝ) * β₀ * Λ ≤ 2 * (m : ℝ) * β₀ * Λ * S ^ 2 :=
      le_mul_of_one_le_right (by positivity) h1_le_S_sq
    linarith only [h1, h2]
  have hprefix_B : ∀ k ≤ K, apmLyapunov f h W L M β₀ σ₂ θ ϑ x z xStar lamStar k ≤ B :=
    fun k hk ↦ by
      have ht := htel lamStar k hk
      dsimp only [B] at ht ⊢
      linarith only [ht, hlyap0_le, hadd_le]
  obtain ⟨hU_raw, hobj_raw, hxK_raw⟩ :=
    apmLyapunov_prefix_extract hK hL.le hM.le hβ₀_pos hθ hϑ hkkt hprefix_B
  have hsqrt8_le3 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_2βB : Real.sqrt (2 * β₀ * B) =
      Real.sqrt 8 * β₀ * Real.sqrt m * Real.sqrt Λ * S := by
    have heq : 2 * β₀ * B = (Real.sqrt 8 * β₀ * Real.sqrt m * Real.sqrt Λ * S) ^ 2 := by
      dsimp [B]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hΛ_pos.le]
      ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hsqrt_2Bdivβ : Real.sqrt (2 * B / β₀) =
      Real.sqrt 8 * Real.sqrt m * Real.sqrt Λ * S := by
    have heq : 2 * B / β₀ = (Real.sqrt 8 * Real.sqrt m * Real.sqrt Λ * S) ^ 2 := by
      dsimp [B]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hΛ_pos.le]
      field_simp [hβ₀_pos.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hU_le : ‖gossipSqrt W * x K‖ ≤ (4 * Real.sqrt m * Real.sqrt Λ / (K : ℝ)) * S := by
    have hlam_sqrtΛ : ‖lamStar‖ ≤ β₀ * Real.sqrt m * Real.sqrt Λ * S := by
      have hm1 := le_mul_of_one_le_right (by positivity : 0 ≤ Real.sqrt m * β₀ * S) h1_le_sqrtΛ
      linarith only [hlam_le, hm1]
    have hnum : Real.sqrt (2 * β₀ * B) + ‖lamStar‖ ≤
        4 * β₀ * Real.sqrt m * Real.sqrt Λ * S := by
      rw [hsqrt_2βB]
      have hm1 := mul_le_mul_of_nonneg_right
        (show Real.sqrt 8 + 1 ≤ 4 by linarith only [hsqrt8_le3])
        (by positivity : 0 ≤ β₀ * Real.sqrt m * Real.sqrt Λ * S)
      linarith only [hlam_sqrtΛ, hm1]
    calc ‖gossipSqrt W * x K‖
        ≤ (Real.sqrt (2 * β₀ * B) + ‖lamStar‖) / (β₀ * (K : ℝ)) := hU_raw
      _ ≤ (4 * β₀ * Real.sqrt m * Real.sqrt Λ * S) / (β₀ * (K : ℝ)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (4 * Real.sqrt m * Real.sqrt Λ / (K : ℝ)) * S := by field_simp [hβ₀_pos.ne', hK_pos.ne']
  let P := Matrix.consensusProjMatrix (Fin m)
  have hP_le_gap : ‖P * x K‖ ≤
      (4 * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S := by
    calc ‖P * x K‖
        ≤ ‖gossipSqrt W * x K‖ / Real.sqrt (1 - σ₂) := norm_consensusProj_mul_le_div_sqrt hgossip _
      _ ≤ ((4 * Real.sqrt m * Real.sqrt Λ / (K : ℝ)) * S) / Real.sqrt (1 - σ₂) :=
          div_le_div_of_nonneg_right hU_le hsqrt_gap_pos.le
      _ = (4 * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S := by
          field_simp [hK_pos.ne', hsqrt_gap_pos.ne']
  have hP_le_L : ‖P * x K‖ ≤ (4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * L)) * S := by
    have hinv_L : 1 / Real.sqrt (1 - σ₂) ≤ β₀ / L := by
      rw [div_le_div_iff₀ hsqrt_gap_pos hL]
      linarith only [(div_le_iff₀ hsqrt_gap_pos).mp hL_div_le_β₀]
    calc ‖P * x K‖
        ≤ (4 * Real.sqrt m * Real.sqrt Λ * S / (K : ℝ)) * (1 / Real.sqrt (1 - σ₂)) :=
          hP_le_gap.trans_eq (by ring)
      _ ≤ (4 * Real.sqrt m * Real.sqrt Λ * S / (K : ℝ)) * (β₀ / L) :=
          mul_le_mul_of_nonneg_left hinv_L (by positivity)
      _ = (4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * L)) * S := by ring
  have hP_le_M : ‖P * x K‖ ≤ (4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * M)) * S := by
    have hinv_M : 1 / Real.sqrt (1 - σ₂) ≤ β₀ / M := by
      rw [div_le_div_iff₀ hsqrt_gap_pos hM]
      linarith only [(div_le_iff₀ hsqrt_gap_pos).mp hM_div_le_β₀]
    calc ‖P * x K‖
        ≤ (4 * Real.sqrt m * Real.sqrt Λ * S / (K : ℝ)) * (1 / Real.sqrt (1 - σ₂)) :=
          hP_le_gap.trans_eq (by ring)
      _ ≤ (4 * Real.sqrt m * Real.sqrt Λ * S / (K : ℝ)) * (β₀ / M) :=
          mul_le_mul_of_nonneg_left hinv_M (by positivity)
      _ = (4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * M)) * S := by ring
  have hcons_eq : (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 =
      (m : ℝ)⁻¹ * ‖P * x K‖ ^ 2 := by
    rw [frobenius_norm_sq_consensusProjMatrix_mul hm0 (x K)]
  have hcons_gap : (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
      (16 * Λ / ((K : ℝ) ^ 2 * (1 - σ₂))) * S ^ 2 := by
    rw [hcons_eq]
    calc (m : ℝ)⁻¹ * ‖P * x K‖ ^ 2
        ≤ (m : ℝ)⁻¹ *
            ((4 * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP_le_gap 2) (by positivity)
      _ = (16 * Λ / ((K : ℝ) ^ 2 * (1 - σ₂))) * S ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
            Real.sq_sqrt hΛ_pos.le, Real.sq_sqrt hgap_pos.le]
          field_simp [hm_pos.ne', hK_pos.ne', hgap_pos.ne']; ring
  have hcons_M : (m : ℝ)⁻¹ * ∑ i, ‖agentRow (x K) i - rowAvg (x K)‖ ^ 2 ≤
      (16 * β₀ ^ 2 * Λ / ((K : ℝ) ^ 2 * M ^ 2)) * S ^ 2 := by
    rw [hcons_eq]
    calc (m : ℝ)⁻¹ * ‖P * x K‖ ^ 2
        ≤ (m : ℝ)⁻¹ * ((4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * M)) * S) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP_le_M 2) (by positivity)
      _ = (16 * β₀ ^ 2 * Λ / ((K : ℝ) ^ 2 * M ^ 2)) * S ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
            Real.sq_sqrt hΛ_pos.le]
          field_simp [hm_pos.ne', hK_pos.ne', hM.ne']; ring
  have hraw_gap_le : aggTotalObj f h (x K) - aggTotalObj f h xStar ≤
      8 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by
    have hprod : ‖lamStar‖ * ‖gossipSqrt W * x K‖ ≤
        4 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by
      calc ‖lamStar‖ * ‖gossipSqrt W * x K‖
          ≤ (Real.sqrt m * β₀ * S) * ((4 * Real.sqrt m * Real.sqrt Λ / (K : ℝ)) * S) :=
            mul_le_mul hlam_le hU_le (norm_nonneg _) (by positivity)
        _ = (4 * β₀ * (Real.sqrt m * Real.sqrt m) * S ^ 2 / (K : ℝ)) * Real.sqrt Λ := by ring
        _ = (4 * β₀ * (m : ℝ) * S ^ 2 / (K : ℝ)) * Real.sqrt Λ := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
        _ ≤ (4 * β₀ * (m : ℝ) * S ^ 2 / (K : ℝ)) * Λ :=
            mul_le_mul_of_nonneg_left hsqrtΛ_le_Λ (by positivity)
        _ = 4 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by ring
    have hB_div : B / (K : ℝ) = 4 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by dsimp [B]; ring
    linarith only [hobj_raw, hprod, hB_div]
  have hlin_term_le : (‖aggSmoothGrad g xStar‖ + L * ‖x K - xStar‖) * ‖P * x K‖ ≤
      16 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by
    have hg_S : ‖aggSmoothGrad g xStar‖ ≤ L * Real.sqrt m * Real.sqrt Λ * S := by
      have h1 : Real.sqrt m * R₂ = L * Real.sqrt m * (R₂ / L) := by field_simp [hL.ne']
      have h3 : L * Real.sqrt m * (R₂ / L) ≤ L * Real.sqrt m * S :=
        mul_le_mul_of_nonneg_left (by dsimp [S]; linarith only [hR₁]) (by positivity)
      have h4 : L * Real.sqrt m * S ≤ L * Real.sqrt m * S * Real.sqrt Λ :=
        le_mul_of_one_le_right (by positivity) h1_le_sqrtΛ
      linarith only [hgStar_le, h1, h3, h4]
    have hx_S : L * ‖x K - xStar‖ ≤ Real.sqrt 8 * L * Real.sqrt m * Real.sqrt Λ * S := by
      rw [hsqrt_2Bdivβ] at hxK_raw
      linarith only [mul_le_mul_of_nonneg_left hxK_raw hL.le]
    have hsum_factor : ‖aggSmoothGrad g xStar‖ + L * ‖x K - xStar‖ ≤
        4 * L * Real.sqrt m * Real.sqrt Λ * S := by
      have hm1 := mul_le_mul_of_nonneg_right
        (show 1 + Real.sqrt 8 ≤ 4 by linarith only [hsqrt8_le3])
        (by positivity : 0 ≤ L * Real.sqrt m * Real.sqrt Λ * S)
      linarith only [hg_S, hx_S, hm1]
    calc (‖aggSmoothGrad g xStar‖ + L * ‖x K - xStar‖) * ‖P * x K‖
        ≤ (4 * L * Real.sqrt m * Real.sqrt Λ * S) *
            ((4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * L)) * S) :=
          mul_le_mul hsum_factor hP_le_L (norm_nonneg _) (by positivity)
      _ = 16 * (β₀ * (Real.sqrt m * Real.sqrt m) * (Real.sqrt Λ * Real.sqrt Λ) / (K : ℝ)) *
            S ^ 2 := by field_simp [hK_pos.ne', hL.ne']; ring
      _ = 16 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg m), Real.mul_self_sqrt hΛ_pos.le]
  have hlip_term_le : Real.sqrt m * M * ‖P * x K‖ ≤
      4 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by
    calc Real.sqrt m * M * ‖P * x K‖
        ≤ Real.sqrt m * M * ((4 * β₀ * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * M)) * S) :=
          mul_le_mul_of_nonneg_left hP_le_M (by positivity)
      _ = (4 * β₀ * (Real.sqrt m * Real.sqrt m) * S / (K : ℝ)) * Real.sqrt Λ := by
          field_simp [hK_pos.ne', hM.ne']
      _ = (4 * β₀ * (m : ℝ) * S / (K : ℝ)) * Real.sqrt Λ := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg m)]
      _ ≤ (4 * β₀ * (m : ℝ) * S / (K : ℝ)) * Λ :=
          mul_le_mul_of_nonneg_left hsqrtΛ_le_Λ (by positivity)
      _ = (4 * (β₀ * (m : ℝ) * Λ / (K : ℝ))) * S := by ring
      _ ≤ (4 * (β₀ * (m : ℝ) * Λ / (K : ℝ))) * S ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((le_mul_of_one_le_right hS_pos.le h1_le_S).trans_eq (sq S).symm) (by positivity)
      _ = 4 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by ring
  have hquad_term_le : (L / 2) * ‖P * x K‖ ^ 2 ≤
      (8 * β₀ * (m : ℝ) * Λ / ((K : ℝ) ^ 2 * Real.sqrt (1 - σ₂))) * S ^ 2 := by
    calc (L / 2) * ‖P * x K‖ ^ 2
        ≤ (L / 2) *
            ((4 * Real.sqrt m * Real.sqrt Λ / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP_le_gap 2) (by positivity)
      _ = (8 * (m : ℝ) * Λ * S ^ 2 / ((K : ℝ) ^ 2 * Real.sqrt (1 - σ₂))) *
            (L / Real.sqrt (1 - σ₂)) := by
          rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
            Real.sq_sqrt hΛ_pos.le, Real.sq_sqrt hgap_pos.le, div_mul_div_comm,
            mul_assoc ((K : ℝ) ^ 2), Real.mul_self_sqrt hgap_pos.le]
          field_simp [hK_pos.ne', hgap_pos.ne']; ring
      _ ≤ (8 * (m : ℝ) * Λ * S ^ 2 / ((K : ℝ) ^ 2 * Real.sqrt (1 - σ₂))) * β₀ :=
          mul_le_mul_of_nonneg_left hL_div_le_β₀ (by positivity)
      _ = (8 * β₀ * (m : ℝ) * Λ / ((K : ℝ) ^ 2 * Real.sqrt (1 - σ₂))) * S ^ 2 := by ring
  have htransfer := aggTotalObj_consensusMat_rowAvg_sub_le hm0 hf hh (x K) xStar
  dsimp only at htransfer
  have hagg_total_le : aggTotalObj f h (consensusMat m (rowAvg (x K))) - aggTotalObj f h xStar ≤
      (m : ℝ) * ((β₀ * Λ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S ^ 2) := by
    have h28_le_31 : 28 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 ≤
        31 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by
      have : 0 ≤ (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 := by positivity
      linarith only [this]
    have hrhs_eq : 31 * (β₀ * (m : ℝ) * Λ / (K : ℝ)) * S ^ 2 +
        (8 * β₀ * (m : ℝ) * Λ / ((K : ℝ) ^ 2 * Real.sqrt (1 - σ₂))) * S ^ 2 =
        (m : ℝ) * ((β₀ * Λ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S ^ 2) := by
      field_simp [hK_pos.ne', hsqrt_gap_pos.ne']
    linarith only [htransfer, hraw_gap_le, hlin_term_le, hlip_term_le, hquad_term_le,
      h28_le_31, hrhs_eq]
  have hdist_le : distAvgObj (fun i u ↦ f i u + h i u) (rowAvg (x K)) -
      distAvgObj (fun i u ↦ f i u + h i u) xStar₀ ≤
      (β₀ * Λ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * S ^ 2 := by
    rw [distAvgObj_eq_inv_mul_aggTotalObj_consensusMat,
      distAvgObj_eq_inv_mul_aggTotalObj_consensusMat, ← mul_sub]
    exact (mul_le_mul_of_nonneg_left hagg_total_le (inv_nonneg.mpr hm_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hm_pos.ne' _)
  exact ⟨hdist_le, hcons_gap, hcons_M⟩

end PrefixTelescopeAndAlgebra

end Papers.arxiv_1810_01053
