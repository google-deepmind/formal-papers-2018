module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yunyi Zhang, Jiazheng Liu, Zexin Pan, and Dimitris N. Politis,
"$L_p$ and almost sure convergence of estimation on heavy tail index under random censoring",
arXiv:1808.08320v1, https://arxiv.org/abs/1808.08320.
Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1808_08320.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Censored Tail Index, Second-Order Regular Variation Bounds, and Tail Expectations

Analytic and measure-theoretic lemmas governing the upper-tail behavior of the censored minimum
$Z = \min(X, Y)$ under standing assumptions A1–A3:

1. **Censored tail index and product slow variation (Lemma 1)**: for independent
   heavy-tailed data and censoring variables with indices $\gamma_X, \gamma_Y > 0$, the censored
   observation $Z = \min(X, Y)$ has tail index
   $\gamma_Z = \gamma_X \gamma_Y / (\gamma_X + \gamma_Y)$
   and upper-tail factor $L_Z(x) = L_X(x) L_Y(x)$ satisfying `ConditionA2`.
2. **Polynomial envelope bounds (Lemma 2)**: any function $L$ satisfying
   `ConditionA2` satisfies $x^{-\varepsilon} \le L(x) \le x^\varepsilon$ eventually as
   $x \to \infty$ for every $\varepsilon > 0$.
3. **Logarithmic tail-integral expectation (Lemma 4)**:
   $P_Z(t)^{-1} \int_t^\infty (P_Z(y) / y)\,dy = \gamma_Z + O(1 / \log^\kappa t)$ as $t \to \infty$.
4. **Uncensored upper-tail expectation (Eqs. (21) and (23))**:
   $|\mathbb{E}[\widehat{q}(t)] - (\gamma_Y / (\gamma_X + \gamma_Y)) P_Z(t)| \le
   (C / \log^\kappa t) P_Z(t)$ for sufficiently large $t$.

## Main declarations

- `Papers.arxiv_1808_08320.gammaZ`, `Papers.arxiv_1808_08320.gammaZ_def`,
  `Papers.arxiv_1808_08320.gammaZ_pos`, `Papers.arxiv_1808_08320.one_div_gammaZ`,
  `Papers.arxiv_1808_08320.gamma0_le_gammaZ_of_assumptionA3`,
  `Papers.arxiv_1808_08320.ConditionA2.mul`,
  `Papers.arxiv_1808_08320.AssumptionA1.tailProb_censoredSample_eventually_rpow`.
- `Papers.arxiv_1808_08320.ConditionA2.eventually_abs_log_le_mul_log`,
  `Papers.arxiv_1808_08320.ConditionA2.eventually_rpow_neg_le_le_rpow`, and
  `AssumptionA1.tailProb_censoredSample_eventually_ge_rpow_of_assumptionA3` in
  `Papers.arxiv_1808_08320`.
- `Papers.arxiv_1808_08320.integral_Ioi_tailProb_div_sub_gammaZ_isBigO`.
- `Papers.arxiv_1808_08320.integral_qHat_eq_measureReal`,
  `Papers.arxiv_1808_08320.abs_integral_qHat_sub_isBigO`.

## Source correspondence

Corresponds to Section 2 of `Draft_2_Tail_Index.tex` (`arXiv:1808.08320v1`):
- Lemma 1: `gammaZ`, `gammaZ_pos`, `one_div_gammaZ`,
  `gamma0_le_gammaZ_of_assumptionA3`, `ConditionA2.mul`,
  `AssumptionA1.tailProb_censoredSample_eventually_rpow`.
- Lemma 2: `ConditionA2.eventually_abs_log_le_mul_log`,
  `ConditionA2.eventually_rpow_neg_le_le_rpow`,
  `AssumptionA1.tailProb_censoredSample_eventually_ge_rpow_of_assumptionA3`.
- Lemma 4: `integral_Ioi_tailProb_div_sub_gammaZ_isBigO`.
- Eqs. (21) and (23): `integral_qHat_eq_measureReal`,
  `abs_integral_qHat_sub_isBigO`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_1808_08320

/-! ### 1. Censored tail index and slow variation of `L_X * L_Y` (Lemma 1) -/

section CensoredTailIndex

/-- Harmonic-sum tail index $\gamma_Z = \gamma_X \gamma_Y / (\gamma_X + \gamma_Y)$ of the censored
minimum $Z = \min(X, Y)$. -/
noncomputable def gammaZ (γX γY : ℝ) : ℝ := (γX * γY) / (γX + γY)

/-- Definitional expansion of `gammaZ`. -/
theorem gammaZ_def (γX γY : ℝ) : gammaZ γX γY = (γX * γY) / (γX + γY) := by rfl

/-- Positivity of `gammaZ γX γY` when `0 < γX` and `0 < γY`. -/
theorem gammaZ_pos {γX γY : ℝ} (hγX : 0 < γX) (hγY : 0 < γY) : 0 < gammaZ γX γY := by
  rw [gammaZ_def]
  exact div_pos (mul_pos hγX hγY) (add_pos hγX hγY)

/-- Reciprocal identity `1 / gammaZ γX γY = 1 / γX + 1 / γY` for positive `γX, γY`. -/
theorem one_div_gammaZ {γX γY : ℝ} (hγX : 0 < γX) (hγY : 0 < γY) :
    1 / gammaZ γX γY = 1 / γX + 1 / γY := by
  rw [gammaZ_def]
  field_simp [hγX.ne', hγY.ne', (add_pos hγX hγY).ne']
  ring

/-- Under `AssumptionA3 γX γY γ0`, the censored tail index satisfies `γ0 ≤ gammaZ γX γY`. -/
theorem gamma0_le_gammaZ_of_assumptionA3 {γX γY γ0 : ℝ} (h : AssumptionA3 γX γY γ0) :
    γ0 ≤ gammaZ γX γY := by
  have hγ0 : 0 < γ0 := h.γ0_pos
  have hX : 2 * γ0 ≤ γX := h.two_mul_le_γX
  have hY : 2 * γ0 ≤ γY := h.two_mul_le_γY
  have hγX : 0 < γX := by linarith
  have hγY : 0 < γY := by linarith
  rw [gammaZ_def, le_div_iff₀ (add_pos hγX hγY)]
  nlinarith

/-- Product stability of `ConditionA2`: if `LX` and `LY` both satisfy `ConditionA2 · κ`, then
`fun x ↦ LX x * LY x` also satisfies `ConditionA2 · κ`. -/
theorem ConditionA2.mul {LX LY : ℝ → ℝ} {κ : ℝ} (hX : ConditionA2 LX κ) (hY : ConditionA2 LY κ) :
    ConditionA2 (fun x ↦ LX x * LY x) κ := by
  rw [conditionA2_iff]
  refine ⟨hX.κ_pos, ?_, ?_⟩
  · filter_upwards [hX.eventually_differentiableAt, hX.eventually_pos,
      hY.eventually_differentiableAt, hY.eventually_pos] with x hdX hpX hdY hpY
    exact ⟨hdX.mul hdY, mul_pos hpX hpY⟩
  · have hsum : (fun x ↦ x * deriv LX x / LX x + x * deriv LY x / LY x) =O[atTop]
        (fun x ↦ 1 / Real.log x ^ κ) :=
      hX.isBigO.add hY.isBigO
    refine hsum.congr' ?_ EventuallyEq.rfl
    filter_upwards [hX.eventually_differentiableAt, hX.eventually_pos,
      hY.eventually_differentiableAt, hY.eventually_pos] with x hdX hpX hdY hpY
    have hderiv : deriv (fun u ↦ LX u * LY u) x = deriv LX x * LY x + LX x * deriv LY x :=
      deriv_mul hdX hdY
    rw [hderiv]
    field_simp [hpX.ne', hpY.ne']

/-- Under `AssumptionA2 LX LY κ`, the product slowly varying factor `fun x ↦ LX x * LY x`
satisfies `ConditionA2 · κ`. -/
theorem AssumptionA2.conditionA2_mul {LX LY : ℝ → ℝ} {κ : ℝ} (h : AssumptionA2 LX LY κ) :
    ConditionA2 (fun x ↦ LX x * LY x) κ :=
  h.left.mul h.right

/-- Eventual Pareto-type upper-tail representation
`tailProb μ (censoredSample X Y 1) x = (LX x * LY x) * x ^ (-1 / gammaZ γX γY)` under
`AssumptionA1`. -/
theorem AssumptionA1.tailProb_censoredSample_eventually_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ}
    (h : AssumptionA1 μ X Y LX LY γX γY) :
    ∀ᶠ x in atTop,
      tailProb μ (censoredSample X Y 1) x = (LX x * LY x) * x ^ (-1 / gammaZ γX γY) := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hexp_eq : -1 / gammaZ γX γY = -1 / γX + -1 / γY := by
    have h1 := one_div_gammaZ h.γX_pos h.γY_pos
    have h2 : -1 / gammaZ γX γY = -(1 / gammaZ γX γY) := by ring
    have h3 : -1 / γX = -(1 / γX) := by ring
    have h4 : -1 / γY = -(1 / γY) := by ring
    linarith
  filter_upwards [h.eventually_tailProb_X, h.eventually_tailProb_Y, eventually_gt_atTop (0 : ℝ)]
    with x hxX hxY hx_pos
  rw [h.tailProb_censoredSample_eq_mul x, hxX, hxY, hexp_eq, Real.rpow_add hx_pos]
  ring

end CensoredTailIndex

/-! ### 2. Polynomial envelope bounds for slowly varying factors (Lemma 2) -/

section PolynomialEnvelope

/-- Under `ConditionA2 L κ`, for every `ε > 0`, `|Real.log (L x)| ≤ ε * Real.log x` holds
eventually as `x → +∞`. -/
theorem ConditionA2.eventually_abs_log_le_mul_log {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, |Real.log (L x)| ≤ ε * Real.log x := by
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hev_x : ∀ᶠ x in atTop,
      DifferentiableAt ℝ L x ∧ 0 < L x ∧ ‖x * deriv L x / L x‖ ≤ δ := by
    filter_upwards [h.eventually_differentiableAt, h.eventually_pos,
      h.tendsto_mul_deriv_div_zero.eventually (Metric.closedBall_mem_nhds 0 hδ)]
      with x hd hp hball
    exact ⟨hd, hp, by simpa using hball⟩
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually hev_x)
  have hg_deriv : ∀ u ∈ Set.Ici U₀,
      HasDerivWithinAt g (Real.exp u * deriv L (Real.exp u) / L (Real.exp u))
        (Set.Ici U₀) u := fun u hu ↦ by
    obtain ⟨hd, hp, -⟩ := hU₀ u hu
    have hcomp : HasDerivAt (fun w ↦ L (Real.exp w)) (deriv L (Real.exp u) * Real.exp u) u :=
      hd.hasDerivAt.comp u (Real.hasDerivAt_exp u)
    simpa [g, mul_comm] using (hcomp.log hp.ne').hasDerivWithinAt
  let U₁ : ℝ := max U₀ ((|g U₀| + δ * |U₀|) / δ)
  refine (eventually_ge_atTop (max 1 (Real.exp U₁))).mono fun x hx ↦ ?_
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hu_ge_U₁ : U₁ ≤ Real.log x := by
    rw [← Real.log_exp U₁]
    exact Real.log_le_log (Real.exp_pos U₁) ((le_max_right _ _).trans hx)
  have hu_ge_U₀ : U₀ ≤ Real.log x := (le_max_left _ _).trans hu_ge_U₁
  have hmvt := (convex_Ici U₀).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
    (fun u hu ↦ (hU₀ u hu).2.2) le_rfl hu_ge_U₀
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hg_eq : g (Real.log x) = Real.log (L x) := by simp [g, Real.exp_log hx_pos]
  rw [hg_eq] at hmvt
  have habs_sub : |Real.log (L x)| - |g U₀| ≤ |Real.log (L x) - g U₀| :=
    abs_sub_abs_le_abs_sub _ _
  have habs_u : |Real.log x - U₀| ≤ Real.log x + |U₀| := by
    calc |Real.log x - U₀| ≤ |Real.log x| + |U₀| := abs_sub _ _
      _ = Real.log x + |U₀| := by
          rw [abs_of_nonneg (Real.log_nonneg ((le_max_left _ _).trans hx))]
  have hbound : |Real.log (L x)| ≤ |g U₀| + δ * |U₀| + δ * Real.log x := by
    have hmul : δ * |Real.log x - U₀| ≤ δ * (Real.log x + |U₀|) :=
      mul_le_mul_of_nonneg_left habs_u hδ.le
    linarith
  have hrem : |g U₀| + δ * |U₀| ≤ δ * Real.log x :=
    (div_le_iff₀' hδ).mp ((le_max_right _ _).trans hu_ge_U₁)
  calc |Real.log (L x)| ≤ |g U₀| + δ * |U₀| + δ * Real.log x := hbound
    _ ≤ δ * Real.log x + δ * Real.log x := by linarith
    _ = ε * Real.log x := by dsimp only [δ]; ring

/-- Under `ConditionA2 L κ`, for every `ε > 0`, `x ^ (-ε) ≤ L x` and `L x ≤ x ^ ε` hold
eventually as `x → +∞`. -/
theorem ConditionA2.eventually_rpow_neg_le_le_rpow {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, x ^ (-ε) ≤ L x ∧ L x ≤ x ^ ε := by
  filter_upwards [h.eventually_pos, eventually_gt_atTop (0 : ℝ),
    h.eventually_abs_log_le_mul_log hε] with x hLx hx_pos habs
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log hLx, mul_comm, neg_mul]
    exact Real.exp_le_exp.mpr hlow
  · rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log hLx, mul_comm]
    exact Real.exp_le_exp.mpr hhigh

/-- Under `AssumptionA1`, `AssumptionA2`, and `AssumptionA3`, for every `ε > 0`, the censored tail
probability satisfies `x ^ (-(1 / γ0 + ε)) ≤ tailProb μ (censoredSample X Y 1) x` eventually as
`x → +∞`. -/
theorem AssumptionA1.tailProb_censoredSample_eventually_ge_rpow_of_assumptionA3
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ}
    {γX γY γ0 κ : ℝ} (hA1 : AssumptionA1 μ X Y LX LY γX γY)
    (hA2 : AssumptionA2 LX LY κ) (hA3 : AssumptionA3 γX γY γ0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, x ^ (-(1 / γ0 + ε)) ≤ tailProb μ (censoredSample X Y 1) x := by
  have hLZ : ConditionA2 (fun x ↦ LX x * LY x) κ := hA2.conditionA2_mul
  have hγZ_pos : 0 < gammaZ γX γY := gammaZ_pos hA1.γX_pos hA1.γY_pos
  have hγ0_le : γ0 ≤ gammaZ γX γY := gamma0_le_gammaZ_of_assumptionA3 hA3
  have hαZ_le : 1 / gammaZ γX γY ≤ 1 / γ0 :=
    one_div_le_one_div_of_le hA3.γ0_pos hγ0_le
  filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
    hLZ.eventually_rpow_neg_le_le_rpow hε, eventually_ge_atTop (1 : ℝ)] with x hPZ hL_env hx1
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hL_nn : 0 ≤ LX x * LY x := (Real.rpow_nonneg hx_pos.le (-ε)).trans hL_env.1
  rw [hPZ]
  calc x ^ (-(1 / γ0 + ε))
      = x ^ (-ε) * x ^ (-1 / γ0) := by
          rw [← Real.rpow_add hx_pos]
          congr 1; ring
    _ ≤ (LX x * LY x) * x ^ (-1 / gammaZ γX γY) := by
          refine mul_le_mul hL_env.1 ?_ (Real.rpow_nonneg hx_pos.le _) hL_nn
          refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
          rw [neg_div, neg_div]
          exact neg_le_neg hαZ_le

end PolynomialEnvelope

/-! ### 3. Tail-integral expectation asymptotic (Lemma 4) -/

section TailIntegralExpectation

private lemma conditionA2_log_ratio_bound {L : ℝ → ℝ} {κ C : ℝ} (h : ConditionA2 L κ)
    (hC : 0 < C) {t y : ℝ} (ht1 : Real.exp 1 ≤ t) (hty : t ≤ y)
    (hreg : ∀ z ≥ t, DifferentiableAt ℝ L z ∧ 0 < L z ∧
      |z * deriv L z / L z| ≤ C / Real.log z ^ κ) :
    |Real.log (L y) - Real.log (L t)| ≤ (C / Real.log t ^ κ) * Real.log (y / t) := by
  have ht_pos : 0 < t := (Real.exp_pos 1).trans_le ht1
  have hy_pos : 0 < y := ht_pos.trans_le hty
  have hlogt_ge1 : 1 ≤ Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) ht1
  have hlogt_pos : 0 < Real.log t := zero_lt_one.trans_le hlogt_ge1
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  have hg_deriv : ∀ u ∈ Set.Ici (Real.log t),
      HasDerivWithinAt g (Real.exp u * deriv L (Real.exp u) / L (Real.exp u))
        (Set.Ici (Real.log t)) u := fun u hu ↦ by
    have hz : t ≤ Real.exp u := by
      rw [← Real.log_le_log_iff ht_pos (Real.exp_pos u), Real.log_exp]
      exact hu
    obtain ⟨hd, hp, -⟩ := hreg (Real.exp u) hz
    have hcomp : HasDerivAt (fun w ↦ L (Real.exp w)) (deriv L (Real.exp u) * Real.exp u) u :=
      hd.hasDerivAt.comp u (Real.hasDerivAt_exp u)
    simpa [g, mul_comm] using (hcomp.log hp.ne').hasDerivWithinAt
  have hderiv_bdd : ∀ u ∈ Set.Ici (Real.log t),
      ‖Real.exp u * deriv L (Real.exp u) / L (Real.exp u)‖ ≤ C / Real.log t ^ κ := fun u hu ↦ by
    have hz : t ≤ Real.exp u := by
      rw [← Real.log_le_log_iff ht_pos (Real.exp_pos u), Real.log_exp]
      exact hu
    obtain ⟨-, -, hb⟩ := hreg (Real.exp u) hz
    rw [Real.log_exp] at hb
    rw [Real.norm_eq_abs]
    refine hb.trans (div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hlogt_pos κ) ?_)
    exact Real.rpow_le_rpow hlogt_pos.le hu h.κ_pos.le
  have hmvt := (convex_Ici (Real.log t)).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
    hderiv_bdd le_rfl (Real.log_le_log ht_pos hty)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hgt : g (Real.log t) = Real.log (L t) := by simp [g, Real.exp_log ht_pos]
  have hgy : g (Real.log y) = Real.log (L y) := by simp [g, Real.exp_log hy_pos]
  have hsub : Real.log y - Real.log t = Real.log (y / t) :=
    (Real.log_div hy_pos.ne' ht_pos.ne').symm
  rwa [hgy, hgt, hsub, abs_of_nonneg (Real.log_nonneg ((one_le_div ht_pos).mpr hty))] at hmvt

/-- **Logarithmic tail-integral expectation asymptotic (Lemma 4)**: under
`AssumptionA1` and `AssumptionA2`, as `t → +∞`,
$P_Z(t)^{-1} \int_t^\infty (P_Z(y) / y)\,\mathrm{d}y - \gamma_Z = O(1 / (\log t)^\kappa)$. -/
theorem integral_Ioi_tailProb_div_sub_gammaZ_isBigO {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ) :
    (fun t : ℝ ↦ (1 / tailProb μ (censoredSample X Y 1) t) *
        (∫ y in Set.Ioi t, tailProb μ (censoredSample X Y 1) y / y) - gammaZ γX γY)
      =O[atTop] (fun t : ℝ ↦ 1 / Real.log t ^ κ) := by
  let PZ : ℝ → ℝ := tailProb μ (censoredSample X Y 1)
  let LZ : ℝ → ℝ := fun x ↦ LX x * LY x
  let αZ : ℝ := 1 / gammaZ γX γY
  have hγZ_pos : 0 < gammaZ γX γY := gammaZ_pos hA1.γX_pos hA1.γY_pos
  have hαZ_pos : 0 < αZ := one_div_pos.mpr hγZ_pos
  have hLZ : ConditionA2 LZ κ := hA2.conditionA2_mul
  obtain ⟨C₀, hC₀_ev⟩ := hLZ.isBigO.bound
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right C₀ 1)
  have hev_all : ∀ᶠ z in atTop,
      PZ z = LZ z * z ^ (-αZ) ∧ DifferentiableAt ℝ LZ z ∧ 0 < LZ z ∧
        |z * deriv LZ z / LZ z| ≤ C / Real.log z ^ κ := by
    filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
      hLZ.eventually_differentiableAt, hLZ.eventually_pos, hC₀_ev,
      eventually_gt_atTop (Real.exp 1)] with z hPZ hd hp hb hz_exp
    have hlog1 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
    have hlog_pos : 0 < Real.log z := by
      linarith [Real.log_lt_log (Real.exp_pos 1) hz_exp]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hlog_pos κ))] at hb
    have hPZ' : PZ z = LZ z * z ^ (-αZ) := by
      change tailProb μ (censoredSample X Y 1) z = (LX z * LY z) * z ^ (-αZ)
      rw [hPZ]; congr 2; dsimp only [αZ]; ring
    refine ⟨hPZ', hd, hp, hb.trans ?_⟩
    calc C₀ * (1 / Real.log z ^ κ)
        ≤ C * (1 / Real.log z ^ κ) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (by positivity)
      _ = C / Real.log z ^ κ := mul_one_div C _
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_all
  have hδ_lim : Tendsto (fun t : ℝ ↦ C / Real.log t ^ κ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop hLZ.κ_pos).comp Real.tendsto_log_atTop)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hδ_lim.eventually (Iic_mem_nhds (half_pos hαZ_pos)))
  let T : ℝ := max (max T₀ T₁) (Real.exp 1) + 1
  refine Asymptotics.IsBigO.of_bound (4 * C / αZ ^ 2) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_T₀ : T₀ ≤ t :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (by dsimp only [T] at ht; linarith)
  have ht_T₁ : T₁ ≤ t :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (by dsimp only [T] at ht; linarith)
  have ht_exp_lt : Real.exp 1 < t :=
    lt_of_le_of_lt (le_max_right _ _) (by dsimp only [T] at ht; linarith)
  have ht_exp : Real.exp 1 ≤ t := ht_exp_lt.le
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_exp_lt
  have hlogt1 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlogt_pos : 0 < Real.log t := by
    linarith [Real.log_lt_log (Real.exp_pos 1) ht_exp_lt]
  have hdiv_t : ∀ u : ℝ, u / t ^ (αZ / 2) = u * t ^ (-αZ / 2) := fun u ↦ by
    rw [div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]; congr 2; ring
  have hδ_le : C / Real.log t ^ κ ≤ αZ / 2 := hT₁ t ht_T₁
  have hreg_t : ∀ z ≥ t, DifferentiableAt ℝ LZ z ∧ 0 < LZ z ∧
      |z * deriv LZ z / LZ z| ≤ C / Real.log z ^ κ := fun z hz ↦
    (hT₀ z (ht_T₀.trans hz)).2
  obtain ⟨hPZt_eq, -, hLZt_pos, -⟩ := hT₀ t ht_T₀
  have hPZt_pos : 0 < PZ t := by
    rw [hPZt_eq]
    exact mul_pos hLZt_pos (Real.rpow_pos_of_pos ht_pos _)
  have hLZ_growth : ∀ y ≥ t, LZ y ≤ LZ t * (y / t) ^ (αZ / 2) := fun y hy ↦ by
    have hlog_diff := conditionA2_log_ratio_bound hLZ hC_pos ht_exp hy hreg_t
    have hle_log : Real.log (LZ y) ≤ Real.log (LZ t) + (αZ / 2) * Real.log (y / t) := by
      have h1 := (abs_le.mp hlog_diff).2
      have h2 : (C / Real.log t ^ κ) * Real.log (y / t) ≤ (αZ / 2) * Real.log (y / t) :=
        mul_le_mul_of_nonneg_right hδ_le
          (Real.log_nonneg ((one_le_div ht_pos).mpr hy))
      linarith
    have hy_pos : 0 < y := ht_pos.trans_le hy
    have hLZy_pos : 0 < LZ y := (hreg_t y hy).2.1
    rw [← Real.exp_log hLZy_pos, ← Real.exp_log hLZt_pos,
      Real.rpow_def_of_pos (div_pos hy_pos ht_pos), ← Real.exp_add, mul_comm]
    exact Real.exp_le_exp.mpr hle_log
  have hLZ_diff : ∀ y ≥ t,
      |LZ y - LZ t| ≤ (2 * C / αZ) * (LZ t / Real.log t ^ κ) * (y / t) ^ (αZ / 2) := fun y hy ↦ by
    have hy_pos : 0 < y := ht_pos.trans_le hy
    let K : ℝ := (C / Real.log t ^ κ) * LZ t * t ^ (-αZ / 2)
    have hK_nn : 0 ≤ K := by positivity
    let Φ : ℝ → ℝ := fun z ↦ K * (2 / αZ) * z ^ (αZ / 2)
    have hΦ_deriv : ∀ z ∈ Set.Icc t y,
        HasDerivAt Φ (K * z ^ (αZ / 2 - 1)) z := fun z hz ↦ by
      have hz_pos : 0 < z := ht_pos.trans_le hz.1
      have hd := (Real.hasDerivAt_rpow_const (Or.inl hz_pos.ne') (p := αZ / 2)).const_mul
        (K * (2 / αZ))
      refine hd.congr_deriv ?_
      have hcancel : K * (2 / αZ) * (αZ / 2) = K := by field_simp [hαZ_pos.ne']
      calc K * (2 / αZ) * ((αZ / 2) * z ^ (αZ / 2 - 1))
          = K * (2 / αZ) * (αZ / 2) * z ^ (αZ / 2 - 1) := by ring
        _ = K * z ^ (αZ / 2 - 1) := by rw [hcancel]
    have hLZ_deriv_bdd : ∀ z ∈ Set.Icc t y, ‖deriv LZ z‖ ≤ K * z ^ (αZ / 2 - 1) := fun z hz ↦ by
      have hz_pos : 0 < z := ht_pos.trans_le hz.1
      have hlogz_pos : 0 < Real.log z := hlogt_pos.trans_le (Real.log_le_log ht_pos hz.1)
      obtain ⟨-, hLZz_pos, hrat⟩ := hreg_t z hz.1
      have hrat_t : |z * deriv LZ z / LZ z| ≤ C / Real.log t ^ κ :=
        hrat.trans (div_le_div_of_nonneg_left hC_pos.le (Real.rpow_pos_of_pos hlogt_pos κ)
          (Real.rpow_le_rpow hlogt_pos.le (Real.log_le_log ht_pos hz.1) hLZ.κ_pos.le))
      have habs_deriv : |deriv LZ z| ≤ (C / Real.log t ^ κ) * (LZ z / z) := by
        have heq : |deriv LZ z| = |z * deriv LZ z / LZ z| * (LZ z / z) := by
          rw [abs_div, abs_mul, abs_of_pos hz_pos, abs_of_pos hLZz_pos]
          field_simp [hz_pos.ne', hLZz_pos.ne']
        rw [heq]
        exact mul_le_mul_of_nonneg_right hrat_t (div_nonneg hLZz_pos.le hz_pos.le)
      rw [Real.norm_eq_abs]
      calc |deriv LZ z| ≤ (C / Real.log t ^ κ) * (LZ z / z) := habs_deriv
        _ ≤ (C / Real.log t ^ κ) * ((LZ t * (z / t) ^ (αZ / 2)) / z) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hLZ_growth z hz.1) hz_pos.le) (by positivity)
        _ = K * z ^ (αZ / 2 - 1) := by
            have hzt : (z / t) ^ (αZ / 2) / z =
                t ^ (-αZ / 2) * (z ^ (αZ / 2) * z ^ (-1 : ℝ)) := by
              rw [Real.div_rpow hz_pos.le ht_pos.le, hdiv_t, div_eq_mul_inv,
                ← Real.rpow_neg_one z]
              ring
            rw [mul_div_assoc, hzt, ← Real.rpow_add hz_pos]
            dsimp only [K]; ring_nf
    have hmvt := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun z ↦ LZ z - LZ t) (f' := fun z ↦ deriv LZ z)
      (B := fun z ↦ Φ z - Φ t) (B' := fun z ↦ K * z ^ (αZ / 2 - 1))
      (fun z hz ↦ ((hreg_t z hz.1).1.continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun z hz ↦ ((hreg_t z hz.1).1.hasDerivAt.sub_const (LZ t)).hasDerivWithinAt)
      (by simp)
      (fun z hz ↦ ((hΦ_deriv z hz).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun z hz ↦
        ((hΦ_deriv z (Set.Ico_subset_Icc_self hz)).sub_const (Φ t)).hasDerivWithinAt)
      (fun z hz ↦ hLZ_deriv_bdd z (Set.Ico_subset_Icc_self hz))
      (Set.right_mem_Icc.mpr hy)
    rw [Real.norm_eq_abs] at hmvt
    calc |LZ y - LZ t| ≤ Φ y - Φ t := hmvt
      _ ≤ Φ y := sub_le_self _ (by dsimp only [Φ]; positivity)
      _ = (2 * C / αZ) * (LZ t / Real.log t ^ κ) * (y / t) ^ (αZ / 2) := by
          dsimp only [Φ, K]
          rw [Real.div_rpow hy_pos.le ht_pos.le, hdiv_t]
          ring
  have hint_dom : IntegrableOn (fun y : ℝ ↦
      ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) * y ^ (-(αZ / 2 + 1)))
      (Set.Ioi t) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(αZ / 2 + 1) < -1) ht_pos).const_mul _
  have hint_diff : IntegrableOn (fun y : ℝ ↦ (LZ y - LZ t) * y ^ (-αZ - 1))
      (Set.Ioi t) volume := by
    have hmeas_LZ : Measurable PZ := measurable_tailProb μ (censoredSample X Y 1)
    have hmeas_int : Measurable (fun y : ℝ ↦ (PZ y * y ^ αZ - LZ t) * y ^ (-αZ - 1)) :=
      ((hmeas_LZ.mul (measurable_id.pow_const αZ)).sub measurable_const).mul
        (measurable_id.pow_const (-αZ - 1))
    have hcongr_meas : AEStronglyMeasurable (fun y : ℝ ↦ (LZ y - LZ t) * y ^ (-αZ - 1))
        (volume.restrict (Set.Ioi t)) := by
      refine hmeas_int.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : t < y)
      have hy_pos : 0 < y := ht_pos.trans hy
      have hPZy : PZ y = LZ y * y ^ (-αZ) := (hT₀ y (ht_T₀.trans hy.le)).1
      rw [hPZy, mul_assoc, ← Real.rpow_add hy_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    refine hint_dom.mono' hcongr_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : t < y)
    have hy_pos : 0 < y := ht_pos.trans hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
    calc |LZ y - LZ t| * y ^ (-αZ - 1)
        ≤ ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * (y / t) ^ (αZ / 2)) * y ^ (-αZ - 1) :=
          mul_le_mul_of_nonneg_right (hLZ_diff y hy.le) (Real.rpow_nonneg hy_pos.le _)
      _ = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) * y ^ (-(αZ / 2 + 1)) := by
          rw [Real.div_rpow hy_pos.le ht_pos.le, hdiv_t]
          have hpow : y ^ (αZ / 2) * y ^ (-αZ - 1) = y ^ (-(αZ / 2 + 1)) := by
            rw [← Real.rpow_add hy_pos]; congr 1; ring
          calc (2 * C / αZ) * (LZ t / Real.log t ^ κ) * (y ^ (αZ / 2) * t ^ (-αZ / 2)) *
                y ^ (-αZ - 1)
              = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) *
                  (y ^ (αZ / 2) * y ^ (-αZ - 1)) := by ring
            _ = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) *
                  y ^ (-(αZ / 2 + 1)) := by rw [hpow]
  have hint_const : IntegrableOn (fun y : ℝ ↦ LZ t * y ^ (-αZ - 1)) (Set.Ioi t) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -αZ - 1 < -1) ht_pos).const_mul _
  have hconst_val : (1 / PZ t) * ∫ y in Set.Ioi t, LZ t * y ^ (-αZ - 1) = gammaZ γX γY := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -αZ - 1 < -1) ht_pos,
      hPZt_eq, show -αZ - 1 + 1 = -αZ by ring]
    have hL_ne : LZ t ≠ 0 := hLZt_pos.ne'
    have ht_pow_ne : t ^ (-αZ) ≠ 0 := (Real.rpow_pos_of_pos ht_pos (-αZ)).ne'
    have hα_ne : (-αZ : ℝ) ≠ 0 := neg_ne_zero.mpr hαZ_pos.ne'
    dsimp only [αZ] at hα_ne ⊢
    field_simp [hL_ne, ht_pow_ne, hα_ne]
  have hsum_eq : (∫ y in Set.Ioi t, PZ y / y) =
      (∫ y in Set.Ioi t, (LZ y - LZ t) * y ^ (-αZ - 1)) +
        ∫ y in Set.Ioi t, LZ t * y ^ (-αZ - 1) := by
    rw [← integral_add hint_diff hint_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : t < y) ↦ ?_
    have hy_pos : 0 < y := ht_pos.trans hy
    have hPZy : PZ y = LZ y * y ^ (-αZ) := (hT₀ y (ht_T₀.trans hy.le)).1
    rw [hPZy, div_eq_mul_inv, ← Real.rpow_neg_one y, mul_assoc, ← Real.rpow_add hy_pos]
    ring_nf
  have hdiff_id : (1 / PZ t) * (∫ y in Set.Ioi t, PZ y / y) - gammaZ γX γY =
      (1 / PZ t) * ∫ y in Set.Ioi t, (LZ y - LZ t) * y ^ (-αZ - 1) := by
    rw [hsum_eq, mul_add, hconst_val]
    ring
  have hint_abs_le : |∫ y in Set.Ioi t, (LZ y - LZ t) * y ^ (-αZ - 1)| ≤
      (4 * C / αZ ^ 2) * (PZ t / Real.log t ^ κ) := by
    calc |∫ y in Set.Ioi t, (LZ y - LZ t) * y ^ (-αZ - 1)|
        ≤ ∫ y in Set.Ioi t, |(LZ y - LZ t) * y ^ (-αZ - 1)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Set.Ioi t,
            ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) * y ^ (-(αZ / 2 + 1)) := by
          refine setIntegral_mono_on hint_diff.norm hint_dom measurableSet_Ioi
            fun y (hy : t < y) ↦ ?_
          have hy_pos : 0 < y := ht_pos.trans hy
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hy_pos _)]
          calc |LZ y - LZ t| * y ^ (-αZ - 1)
              ≤ ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * (y / t) ^ (αZ / 2)) * y ^ (-αZ - 1) :=
                mul_le_mul_of_nonneg_right (hLZ_diff y hy.le) (Real.rpow_nonneg hy_pos.le _)
            _ = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) * y ^ (-(αZ / 2 + 1)) := by
                rw [Real.div_rpow hy_pos.le ht_pos.le, hdiv_t]
                have hpow : y ^ (αZ / 2) * y ^ (-αZ - 1) = y ^ (-(αZ / 2 + 1)) := by
                  rw [← Real.rpow_add hy_pos]; congr 1; ring
                calc (2 * C / αZ) * (LZ t / Real.log t ^ κ) * (y ^ (αZ / 2) * t ^ (-αZ / 2)) *
                      y ^ (-αZ - 1)
                    = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) *
                        (y ^ (αZ / 2) * y ^ (-αZ - 1)) := by ring
                  _ = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) *
                        y ^ (-(αZ / 2 + 1)) := by rw [hpow]
      _ = ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) *
            (-t ^ (-(αZ / 2 + 1) + 1) / (-(αZ / 2 + 1) + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(αZ / 2 + 1) < -1) ht_pos]
      _ = (4 * C / αZ ^ 2) * (PZ t / Real.log t ^ κ) := by
          have hexp : -(αZ / 2 + 1) + 1 = -(αZ / 2) := by ring
          rw [hexp, hPZt_eq]
          have hpow_t : t ^ (-αZ / 2) * t ^ (-(αZ / 2)) = t ^ (-αZ) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          have hα_ne : αZ ≠ 0 := hαZ_pos.ne'
          calc ((2 * C / αZ) * (LZ t / Real.log t ^ κ) * t ^ (-αZ / 2)) *
                (-t ^ (-(αZ / 2)) / (-(αZ / 2)))
              = (-((2 * C / αZ) * (LZ t / Real.log t ^ κ)) / (-(αZ / 2))) *
                  (t ^ (-αZ / 2) * t ^ (-(αZ / 2))) := by ring
            _ = (4 * C / αZ ^ 2) * (LZ t * t ^ (-αZ) / Real.log t ^ κ) := by
                rw [hpow_t]; field_simp [hα_ne]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_id, abs_mul,
    abs_of_pos (one_div_pos.mpr hPZt_pos),
    abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hlogt_pos κ))]
  calc (1 / PZ t) * |∫ y in Set.Ioi t, (LZ y - LZ t) * y ^ (-αZ - 1)|
      ≤ (1 / PZ t) * ((4 * C / αZ ^ 2) * (PZ t / Real.log t ^ κ)) :=
        mul_le_mul_of_nonneg_left hint_abs_le (by positivity)
    _ = (4 * C / αZ ^ 2) * (1 / Real.log t ^ κ) := by
        field_simp [hPZt_pos.ne']

end TailIntegralExpectation

/-! ### 4. Uncensored upper-tail expectation (Eqs. (21) and (23)) -/

section UncensoredTailExpectation

/-- For any `n ≥ 1`, under `AssumptionA1`, the expectation of `qHat X Y n t` equals
`μ.real {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω}`. -/
theorem integral_qHat_eq_measureReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (hA1 : AssumptionA1 μ X Y LX LY γX γY)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∫ ω, qHat X Y n t ω ∂μ = μ.real {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | t ≤ p.1 ∧ p.1 ≤ p.2}
  have hA_meas : MeasurableSet A :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (∫ ω, uncensoredIndicator X Y i ω *
          {ω' | t ≤ censoredSample X Y i ω'}.indicator 1 ω ∂μ) =
        μ.real {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} := fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpt : (fun ω ↦ uncensoredIndicator X Y i ω *
        {ω' | t ≤ censoredSample X Y i ω'}.indicator (1 : Ω → ℝ) ω) =
        ((fun ω ↦ (X i ω, Y i ω)) ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp only [uncensoredIndicator_apply, censoredSample_apply, A, le_min_iff]
      by_cases h1 : X i ω ≤ Y i ω <;> by_cases h2 : t ≤ X i ω <;> by_cases h3 : t ≤ Y i ω <;>
        simp [h1, h2, h3]; linarith
    have hmeas_pair : Measurable (fun ω ↦ (X i ω, Y i ω)) :=
      (hA1.measurable_X hi1).prodMk (hA1.measurable_Y hi1)
    rw [hpt, integral_indicator_const 1 (hmeas_pair hA_meas),
      smul_eq_mul, mul_one, measureReal_def, measureReal_def,
      (hA1.identDistrib_pair hi1).measure_mem_eq hA_meas]
    rfl
  simp only [qHat_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i hi ↦ by
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    refine Integrable.of_bound
      ((measurable_uncensoredIndicator (hA1.measurable_X hi1) (hA1.measurable_Y hi1)).mul
        (measurable_const.indicator (measurableSet_le measurable_const
          (measurable_censoredSample (hA1.measurable_X hi1)
            (hA1.measurable_Y hi1))))).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases h1 : t ≤ censoredSample X Y i ω
    · have h1' : ω ∈ {ω' | t ≤ censoredSample X Y i ω'} := h1
      rw [Set.indicator_of_mem h1', Pi.one_apply, mul_one,
        abs_of_nonneg (uncensoredIndicator_nonneg X Y i ω)]
      exact uncensoredIndicator_le_one X Y i ω
    · have h1' : ω ∉ {ω' | t ≤ censoredSample X Y i ω'} := h1
      rw [Set.indicator_of_notMem h1', mul_zero, abs_zero]
      exact zero_le_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
    show n + 1 - 1 = n by omega, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

private lemma restrict_Ioi_eq_withDensity_of_hasDerivAt {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {P D : ℝ → ℝ} {t : ℝ} (hP_eq : ∀ x ≥ t, P x = ν.real (Set.Ioi x))
    (hP_lim : Tendsto P atTop (𝓝 0))
    (hD_nn : ∀ x ≥ t, 0 ≤ D x)
    (_hD_meas : Measurable D)
    (hD_int : IntegrableOn D (Set.Ioi t) volume)
    (hderiv : ∀ x ≥ t, HasDerivAt P (-D x) x) :
    ν.restrict (Set.Ioi t) =
      (volume.restrict (Set.Ioi t)).withDensity (fun x ↦ ENNReal.ofReal (D x)) := by
  have hint_Ioi : ∀ x ≥ t, ∫ y in Set.Ioi x, D y = P x := fun x hx ↦ by
    have hderiv' : ∀ y ∈ Set.Ici x, HasDerivAt (fun u ↦ -P u) (D y) y := fun y hy ↦
      ((hderiv y (hx.trans hy)).neg).congr_deriv (neg_neg (D y))
    have hlim' : Tendsto (fun u ↦ -P u) atTop (𝓝 0) := by
      simpa using hP_lim.neg
    have h_ftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      hderiv' (hD_int.mono_set (Set.Ioi_subset_Ioi hx)) hlim'
    linarith
  have hfin1 : IsFiniteMeasure (ν.restrict (Set.Ioi t)) := inferInstance
  have hfin2 : IsFiniteMeasure
      ((volume.restrict (Set.Ioi t)).withDensity (fun x ↦ ENNReal.ofReal (D x))) := by
    refine ⟨?_⟩
    have hD_ae : ∀ᵐ x ∂volume.restrict (Set.Ioi t), 0 ≤ D x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x (hx : t < x) ↦ hD_nn x hx.le
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hD_int hD_ae]
    exact ENNReal.ofReal_lt_top
  have hIoi : ∀ x : ℝ, (ν.restrict (Set.Ioi t)) (Set.Ioi x) =
      ((volume.restrict (Set.Ioi t)).withDensity (fun y ↦ ENNReal.ofReal (D y))) (Set.Ioi x) := by
    intro x
    have hD_ae_t : ∀ᵐ y ∂volume.restrict (Set.Ioi t), 0 ≤ D y :=
      (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : t < y) ↦ hD_nn y hy.le
    rw [Measure.restrict_apply measurableSet_Ioi,
      withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    by_cases hxt : x ≤ t
    · have hinter : Set.Ioi x ∩ Set.Ioi t = Set.Ioi t :=
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hxt)
      rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hD_int hD_ae_t,
        hint_Ioi t le_rfl, hP_eq t le_rfl, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
    · have htx : t ≤ x := le_of_not_ge hxt
      have hinter : Set.Ioi x ∩ Set.Ioi t = Set.Ioi x :=
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi htx)
      have hD_ae_x : ∀ᵐ y ∂volume.restrict (Set.Ioi x), 0 ≤ D y :=
        (ae_restrict_mem measurableSet_Ioi).mono fun y (hy : x < y) ↦
          hD_nn y (htx.trans hy.le)
      rw [hinter, ← ofReal_integral_eq_lintegral_ofReal (hD_int.mono_set (Set.Ioi_subset_Ioi htx))
        hD_ae_x, hint_Ioi x htx, hP_eq x htx, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top ν _)]
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  have hdiff : Set.Ioc a b = Set.Ioi a \ Set.Ioi b := by ext z; simp
  rw [hdiff,
    measure_sdiff (Set.Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi (measure_ne_top _ _),
    measure_sdiff (Set.Ioi_subset_Ioi hab.le) nullMeasurableSet_Ioi (measure_ne_top _ _),
    hIoi a, hIoi b]

/-- **Uncensored upper-tail expectation bias bound (Eqs. (21) and (23))**: under
`AssumptionA1` and `AssumptionA2`, as `t → +∞`,
$\mu(\{t \le X_1 \le Y_1\}) - \frac{\gamma_Y}{\gamma_X + \gamma_Y} P_Z(t) =
O(P_Z(t) / (\log t)^\kappa)$. -/
theorem abs_integral_qHat_sub_isBigO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ) :
    (fun t : ℝ ↦ μ.real {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} -
        (γY / (γX + γY)) * tailProb μ (censoredSample X Y 1) t)
      =O[atTop] (fun t : ℝ ↦ tailProb μ (censoredSample X Y 1) t / Real.log t ^ κ) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let PX : ℝ → ℝ := tailProb μ (X 1)
  let PY : ℝ → ℝ := tailProb μ (Y 1)
  let PZ : ℝ → ℝ := tailProb μ (censoredSample X Y 1)
  let αX : ℝ := 1 / γX
  let αY : ℝ := 1 / γY
  have hγX_pos : 0 < γX := hA1.γX_pos
  have hγY_pos : 0 < γY := hA1.γY_pos
  have hαX_pos : 0 < αX := one_div_pos.mpr hγX_pos
  have hαY_pos : 0 < αY := one_div_pos.mpr hγY_pos
  have hX1_meas : Measurable (X 1) := hA1.measurable_X le_rfl
  have hY1_meas : Measurable (Y 1) := hA1.measurable_Y le_rfl
  obtain ⟨CX₀, hCX₀_ev⟩ := hA2.left.isBigO.bound
  obtain ⟨CY₀, hCY₀_ev⟩ := hA2.right.isBigO.bound
  let CX : ℝ := max CX₀ 1
  let CY : ℝ := max CY₀ 1
  have hCX_pos : 0 < CX := zero_lt_one.trans_le (le_max_right CX₀ 1)
  have hCY_pos : 0 < CY := zero_lt_one.trans_le (le_max_right CY₀ 1)
  have hev_setup : ∀ᶠ x in atTop,
      PX x = LX x * x ^ (-αX) ∧ PY x = LY x * x ^ (-αY) ∧
      DifferentiableAt ℝ LX x ∧ 0 < LX x ∧
      DifferentiableAt ℝ LY x ∧ 0 < LY x ∧
      |x * deriv LX x / LX x| ≤ CX / Real.log x ^ κ ∧
      |x * deriv LY x / LY x| ≤ CY / Real.log x ^ κ ∧
      CX / Real.log x ^ κ ≤ αX / 2 ∧
      CY / Real.log x ^ κ ≤ αY / 2 ∧
      LX x ≤ x ^ (αX / 2) ∧
      LY x ≤ x ^ (αY / 2) := by
    have hδX_lim : Tendsto (fun x : ℝ ↦ CX / Real.log x ^ κ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hA2.κ_pos).comp Real.tendsto_log_atTop)
    have hδY_lim : Tendsto (fun x : ℝ ↦ CY / Real.log x ^ κ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop hA2.κ_pos).comp Real.tendsto_log_atTop)
    filter_upwards [hA1.eventually_tailProb_X, hA1.eventually_tailProb_Y,
      hA2.left.eventually_differentiableAt, hA2.left.eventually_pos,
      hA2.right.eventually_differentiableAt, hA2.right.eventually_pos,
      hCX₀_ev, hCY₀_ev,
      hδX_lim.eventually (Iic_mem_nhds (half_pos hαX_pos)),
      hδY_lim.eventually (Iic_mem_nhds (half_pos hαY_pos)),
      hA2.left.eventually_rpow_neg_le_le_rpow (half_pos hαX_pos),
      hA2.right.eventually_rpow_neg_le_le_rpow (half_pos hαY_pos),
      eventually_gt_atTop (Real.exp 1)] with
      x hPX hPY hdX hpX hdY hpY hbX hbY hsmX hsmY hLX_env hLY_env hx_exp
    have hlog1 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
    have hlog_pos : 0 < Real.log x := by
      linarith [Real.log_lt_log (Real.exp_pos 1) hx_exp]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hlog_pos κ))] at hbX hbY
    have hPX' : PX x = LX x * x ^ (-αX) := by
      change tailProb μ (X 1) x = LX x * x ^ (-αX)
      rw [hPX]; congr 2; dsimp only [αX]; ring
    have hPY' : PY x = LY x * x ^ (-αY) := by
      change tailProb μ (Y 1) x = LY x * x ^ (-αY)
      rw [hPY]; congr 2; dsimp only [αY]; ring
    exact ⟨hPX', hPY', hdX, hpX, hdY, hpY,
      hbX.trans (by
        calc CX₀ * (1 / Real.log x ^ κ)
            ≤ CX * (1 / Real.log x ^ κ) :=
              mul_le_mul_of_nonneg_right (le_max_left CX₀ 1) (by positivity)
          _ = CX / Real.log x ^ κ := mul_one_div CX _),
      hbY.trans (by
        calc CY₀ * (1 / Real.log x ^ κ)
            ≤ CY * (1 / Real.log x ^ κ) :=
              mul_le_mul_of_nonneg_right (le_max_left CY₀ 1) (by positivity)
          _ = CY / Real.log x ^ κ := mul_one_div CY _),
      hsmX, hsmY, hLX_env.2, hLY_env.2⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_setup
  let T : ℝ := max T₀ (Real.exp 1) + 1
  let M : ℝ := 2 * (αX * CY + αY * CX) / (αX + αY) ^ 2
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have ht_T₀_lt : T₀ < t := lt_of_le_of_lt (le_max_left _ _) (by dsimp only [T] at ht; linarith)
  have ht_T₀ : T₀ ≤ t := ht_T₀_lt.le
  have ht_exp_lt : Real.exp 1 < t :=
    lt_of_le_of_lt (le_max_right _ _) (by dsimp only [T] at ht; linarith)
  have ht_pos : 0 < t := (Real.exp_pos 1).trans ht_exp_lt
  have hlogt1 : Real.log (Real.exp 1) = 1 := Real.log_exp 1
  have hlogt_pos : 0 < Real.log t := by
    linarith [Real.log_lt_log (Real.exp_pos 1) ht_exp_lt]
  let DX : ℝ → ℝ := fun x ↦
    if t ≤ x then (αX - x * deriv LX x / LX x) * LX x * x ^ (-αX - 1) else 0
  let DY : ℝ → ℝ := fun x ↦
    if t ≤ x then (αY - x * deriv LY x / LY x) * LY x * x ^ (-αY - 1) else 0
  have hDX_pos : ∀ x ≥ t, 0 < DX x := fun x hx ↦ by
    obtain ⟨-, -, -, hpX, -, -, hbX, -, hsmX, -, -, -⟩ := hT₀ x (ht_T₀.trans hx)
    have hx_pos : 0 < x := ht_pos.trans_le hx
    have hcoeff : αX / 2 ≤ αX - x * deriv LX x / LX x := by
      have := (abs_le.mp hbX).2
      linarith
    simp only [DX, hx, ↓reduceIte]
    exact mul_pos (mul_pos (by linarith) hpX) (Real.rpow_pos_of_pos hx_pos _)
  have hDY_pos : ∀ x ≥ t, 0 < DY x := fun x hx ↦ by
    obtain ⟨-, -, -, -, -, hpY, -, hbY, -, hsmY, -, -⟩ := hT₀ x (ht_T₀.trans hx)
    have hx_pos : 0 < x := ht_pos.trans_le hx
    have hcoeff : αY / 2 ≤ αY - x * deriv LY x / LY x := by
      have := (abs_le.mp hbY).2
      linarith
    simp only [DY, hx, ↓reduceIte]
    exact mul_pos (mul_pos (by linarith) hpY) (Real.rpow_pos_of_pos hx_pos _)
  have hPX_deriv : ∀ x ≥ t, HasDerivAt PX (-DX x) x := fun x hx ↦ by
    obtain ⟨hPX_x, -, hdX, hpX, -, -, -, -, -, -, -, -⟩ := hT₀ x (ht_T₀.trans hx)
    have hx_pos : 0 < x := ht_pos.trans_le hx
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-αX)) ((-αX) * x ^ (-αX - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hd_prod := hdX.hasDerivAt.mul hd_pow
    have hev_eq : PX =ᶠ[𝓝 x] fun u ↦ LX u * u ^ (-αX) := by
      filter_upwards [Ioi_mem_nhds (ht_T₀_lt.trans_le hx)] with u (hu : T₀ < u)
      exact (hT₀ u hu.le).1
    refine (hd_prod.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    simp only [DX, hx, ↓reduceIte]
    have hx_pow : x ^ (-αX) = x * x ^ (-αX - 1) := by
      conv_rhs => enter [1]; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    have hLX_ne : LX x ≠ 0 := hpX.ne'
    calc deriv LX x * x ^ (-αX) + LX x * (-αX * x ^ (-αX - 1))
        = deriv LX x * (x * x ^ (-αX - 1)) - αX * LX x * x ^ (-αX - 1) := by
          rw [hx_pow]; ring
      _ = -((αX - x * deriv LX x / LX x) * LX x * x ^ (-αX - 1)) := by
          field_simp [hLX_ne]; ring
  have hPY_deriv : ∀ x ≥ t, HasDerivAt PY (-DY x) x := fun x hx ↦ by
    obtain ⟨-, hPY_x, -, -, hdY, hpY, -, -, -, -, -, -⟩ := hT₀ x (ht_T₀.trans hx)
    have hx_pos : 0 < x := ht_pos.trans_le hx
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-αY)) ((-αY) * x ^ (-αY - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have hd_prod := hdY.hasDerivAt.mul hd_pow
    have hev_eq : PY =ᶠ[𝓝 x] fun u ↦ LY u * u ^ (-αY) := by
      filter_upwards [Ioi_mem_nhds (ht_T₀_lt.trans_le hx)] with u (hu : T₀ < u)
      exact (hT₀ u hu.le).2.1
    refine (hd_prod.congr_of_eventuallyEq hev_eq).congr_deriv ?_
    simp only [DY, hx, ↓reduceIte]
    have hx_pow : x ^ (-αY) = x * x ^ (-αY - 1) := by
      conv_rhs => enter [1]; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx_pos]
      congr 1; ring
    have hLY_ne : LY x ≠ 0 := hpY.ne'
    calc deriv LY x * x ^ (-αY) + LY x * (-αY * x ^ (-αY - 1))
        = deriv LY x * (x * x ^ (-αY - 1)) - αY * LY x * x ^ (-αY - 1) := by
          rw [hx_pow]; ring
      _ = -((αY - x * deriv LY x / LY x) * LY x * x ^ (-αY - 1)) := by
          field_simp [hLY_ne]; ring
  have hDX_meas : Measurable DX := by
    have heq : DX = fun x : ℝ ↦ if t ≤ x then
        (αX - x * deriv LX x / (tailProb μ (X 1) x * x ^ αX)) *
          (tailProb μ (X 1) x * x ^ αX) * x ^ (-αX - 1) else 0 := by
      ext x
      by_cases hx : t ≤ x
      · obtain ⟨hPX_x, -, -, -, -, -, -, -, -, -, -, -⟩ := hT₀ x (ht_T₀.trans hx)
        have hx_pos : 0 < x := ht_pos.trans_le hx
        have hLX_eq : tailProb μ (X 1) x * x ^ αX = LX x := by
          change PX x * x ^ αX = LX x
          rw [hPX_x, mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        simp [DX, hx, hLX_eq]
      · simp [DX, hx]
    rw [heq]
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact ((measurable_const.sub ((measurable_id.mul (measurable_deriv LX)).div
      ((measurable_tailProb μ (X 1)).mul (measurable_id.pow_const αX)))).mul
      ((measurable_tailProb μ (X 1)).mul (measurable_id.pow_const αX))).mul
      (measurable_id.pow_const (-αX - 1))
  have hDY_meas : Measurable DY := by
    have heq : DY = fun x : ℝ ↦ if t ≤ x then
        (αY - x * deriv LY x / (tailProb μ (Y 1) x * x ^ αY)) *
          (tailProb μ (Y 1) x * x ^ αY) * x ^ (-αY - 1) else 0 := by
      ext x
      by_cases hx : t ≤ x
      · obtain ⟨-, hPY_x, -, -, -, -, -, -, -, -, -, -⟩ := hT₀ x (ht_T₀.trans hx)
        have hx_pos : 0 < x := ht_pos.trans_le hx
        have hLY_eq : tailProb μ (Y 1) x * x ^ αY = LY x := by
          change PY x * x ^ αY = LY x
          rw [hPY_x, mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        simp [DY, hx, hLY_eq]
      · simp [DY, hx]
    rw [heq]
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact ((measurable_const.sub ((measurable_id.mul (measurable_deriv LY)).div
      ((measurable_tailProb μ (Y 1)).mul (measurable_id.pow_const αY)))).mul
      ((measurable_tailProb μ (Y 1)).mul (measurable_id.pow_const αY))).mul
      (measurable_id.pow_const (-αY - 1))
  have hDX_int : IntegrableOn DX (Set.Ioi t) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(αX / 2 + 1) < -1) ht_pos).const_mul
      ((3 / 2) * αX)).mono' hDX_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : t < x)
    have hx_pos : 0 < x := ht_pos.trans hx
    obtain ⟨-, -, -, hpX, -, -, hbX, -, hsmX, -, hLX_env, -⟩ := hT₀ x (ht_T₀.trans hx.le)
    have hcoeff_le : αX - x * deriv LX x / LX x ≤ (3 / 2) * αX := by
      have := (abs_le.mp hbX).1
      linarith
    rw [Real.norm_of_nonneg (hDX_pos x hx.le).le]
    simp only [DX, hx.le, ↓reduceIte]
    calc (αX - x * deriv LX x / LX x) * LX x * x ^ (-αX - 1)
        ≤ ((3 / 2) * αX) * x ^ (αX / 2) * x ^ (-αX - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcoeff_le hLX_env hpX.le (by positivity))
            (Real.rpow_nonneg hx_pos.le _)
      _ = ((3 / 2) * αX) * x ^ (-(αX / 2 + 1)) := by
          rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
  have hDY_int : IntegrableOn DY (Set.Ioi t) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(αY / 2 + 1) < -1) ht_pos).const_mul
      ((3 / 2) * αY)).mono' hDY_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : t < x)
    have hx_pos : 0 < x := ht_pos.trans hx
    obtain ⟨-, -, -, -, -, hpY, -, hbY, -, hsmY, -, hLY_env⟩ := hT₀ x (ht_T₀.trans hx.le)
    have hcoeff_le : αY - x * deriv LY x / LY x ≤ (3 / 2) * αY := by
      have := (abs_le.mp hbY).1
      linarith
    rw [Real.norm_of_nonneg (hDY_pos x hx.le).le]
    simp only [DY, hx.le, ↓reduceIte]
    calc (αY - x * deriv LY x / LY x) * LY x * x ^ (-αY - 1)
        ≤ ((3 / 2) * αY) * x ^ (αY / 2) * x ^ (-αY - 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hcoeff_le hLY_env hpY.le (by positivity))
            (Real.rpow_nonneg hx_pos.le _)
      _ = ((3 / 2) * αY) * x ^ (-(αY / 2 + 1)) := by
          rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
  let instMapX : IsProbabilityMeasure (μ.map (X 1)) :=
    ⟨by rw [Measure.map_apply hX1_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let instMapY : IsProbabilityMeasure (μ.map (Y 1)) :=
    ⟨by rw [Measure.map_apply hY1_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hPX_map : ∀ x ≥ t, PX x = (μ.map (X 1)).real (Set.Ioi x) := fun x _ ↦ by
    rw [map_measureReal_apply hX1_meas measurableSet_Ioi]
    exact tailProb_def μ (X 1) x
  have hPY_map : ∀ x ≥ t, PY x = (μ.map (Y 1)).real (Set.Ioi x) := fun x _ ↦ by
    rw [map_measureReal_apply hY1_meas measurableSet_Ioi]
    exact tailProb_def μ (Y 1) x
  have hrestX := restrict_Ioi_eq_withDensity_of_hasDerivAt hPX_map
    (tendsto_tailProb_atTop hX1_meas) (fun x hx ↦ (hDX_pos x hx).le) hDX_meas hDX_int hPX_deriv
  have hrestY := restrict_Ioi_eq_withDensity_of_hasDerivAt hPY_map
    (tendsto_tailProb_atTop hY1_meas) (fun x hx ↦ (hDY_pos x hx).le) hDY_meas hDY_int hPY_deriv
  have hPY_cont : ∀ x ≥ t, ContinuousAt PY x := fun x hx ↦ (hPY_deriv x hx).continuousAt
  have hPX_cont : ∀ x ≥ t, ContinuousAt PX x := fun x hx ↦ (hPX_deriv x hx).continuousAt
  have hprod1 : IntegrableOn (fun x ↦ DX x * PY x) (Set.Ioi t) volume := by
    have hb := Integrable.bdd_mul hDX_int (measurable_tailProb μ (Y 1)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (tailProb_nonneg μ (Y 1) x)]
        exact tailProb_le_one μ (Y 1) x)
    exact hb.congr (.of_forall fun x ↦ mul_comm _ _)
  have hprod2 : IntegrableOn (fun x ↦ DY x * PX x) (Set.Ioi t) volume := by
    have hb := Integrable.bdd_mul hDY_int (measurable_tailProb μ (X 1)).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (tailProb_nonneg μ (X 1) x)]
        exact tailProb_le_one μ (X 1) x)
    exact hb.congr (.of_forall fun x ↦ mul_comm _ _)
  have hq_int : μ.real {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} = ∫ x in Set.Ioi t, DX x * PY x := by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | t ≤ p.1 ∧ p.1 ≤ p.2}
    have hS_meas : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst measurable_snd)
    have hmap_prod : μ.map (fun ω ↦ (X 1 ω, Y 1 ω)) = (μ.map (X 1)).prod (μ.map (Y 1)) :=
      (hA1.indepFun_XY le_rfl).map_prod_eq_prod_map_map hX1_meas.aemeasurable hY1_meas.aemeasurable
    have hmeas_eq : μ {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} =
        ((μ.map (X 1)).prod (μ.map (Y 1))) S := by
      rw [← hmap_prod, Measure.map_apply (hX1_meas.prodMk hY1_meas) hS_meas]
      rfl
    rw [measureReal_def, hmeas_eq, Measure.prod_apply hS_meas]
    have hsec : ∀ x : ℝ, (μ.map (Y 1)) (Prod.mk x ⁻¹' S) =
        (Set.Ici t).indicator (fun u ↦ ENNReal.ofReal (PY u)) x := fun x ↦ by
      by_cases hx : t ≤ x
      · have hpre : Prod.mk x ⁻¹' S = Set.Ici x := by ext y; simp [S, hx]
        rw [hpre, Set.indicator_of_mem hx]
        have hle_eq : (μ.map (Y 1)).real (Set.Ici x) = PY x := by
          rw [map_measureReal_apply hY1_meas measurableSet_Ici]
          exact measureReal_le_eq_tailProb_of_continuousAt hY1_meas (hPY_cont x hx)
        rw [← hle_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      · have hpre : Prod.mk x ⁻¹' S = ∅ := by ext y; simp [S, hx]
        rw [hpre, measure_empty, Set.indicator_of_notMem hx]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Ici]
    have hX_atom : (μ.map (X 1)) {t} = 0 := by
      rw [Measure.map_apply hX1_meas (measurableSet_singleton t)]
      exact measure_eq_zero_of_continuousAt_tailProb hX1_meas (hPX_cont t le_rfl)
    have hIci_ae : (Set.Ici t : Set ℝ) =ᵐ[μ.map (X 1)] Set.Ioi t := by
      rw [← insert_Ioi]
      exact ae_eq_set.mpr ⟨by simp [hX_atom], by simp⟩
    rw [Measure.restrict_congr_set hIci_ae, hrestX,
      lintegral_withDensity_eq_lintegral_mul _ hDX_meas.ennreal_ofReal
        (measurable_tailProb μ (Y 1)).ennreal_ofReal]
    simp_rw [Pi.mul_apply]
    change (∫⁻ x in Set.Ioi t, ENNReal.ofReal (DX x) * ENNReal.ofReal (PY x) ∂volume).toReal =
      ∫ x in Set.Ioi t, DX x * PY x
    have hprod_ofReal : ∀ x : ℝ, ENNReal.ofReal (DX x) * ENNReal.ofReal (PY x) =
        ENNReal.ofReal (DX x * PY x) := fun x ↦ by
      by_cases hx : t ≤ x
      · exact (ENNReal.ofReal_mul (hDX_pos x hx).le).symm
      · simp [DX, hx]
    simp_rw [hprod_ofReal]
    rw [← ofReal_integral_eq_lintegral_ofReal hprod1
        (ae_restrict_of_ae (ae_of_all _ fun x ↦ by
          by_cases hx : t ≤ x
          · exact mul_nonneg (hDX_pos x hx).le (tailProb_nonneg μ (Y 1) x)
          · simp [DX, hx]))]
    refine ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_)
    exact mul_nonneg (hDX_pos x hx.le).le (tailProb_nonneg μ (Y 1) x)
  have hPZ_int : PZ t = ∫ x in Set.Ioi t, (DX x * PY x + DY x * PX x) := by
    have hPZ_deriv : ∀ x ≥ t,
        HasDerivAt (fun u ↦ -(PX u * PY u)) (DX x * PY x + DY x * PX x) x := fun x hx ↦ by
      have hd := ((hPX_deriv x hx).mul (hPY_deriv x hx)).neg
      refine hd.congr_deriv ?_
      ring
    have hlim0 : Tendsto (fun u ↦ -(PX u * PY u)) atTop (𝓝 0) := by
      simpa using ((tendsto_tailProb_atTop hX1_meas).mul (tendsto_tailProb_atTop hY1_meas)).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x (hx : x ∈ Set.Ici t) ↦ hPZ_deriv x hx)
      ((hprod1.add hprod2).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi) hlim0
    have hPZt_mul : PZ t = PX t * PY t := hA1.tailProb_censoredSample_eq_mul t
    rw [hPZt_mul]
    linarith
  have hpointwise : ∀ x ∈ Set.Ioi t,
      |DX x * PY x - (γY / (γX + γY)) * (DX x * PY x + DY x * PX x)| ≤
        M * (1 / Real.log t ^ κ) * (DX x * PY x + DY x * PX x) := fun x (hx : t < x) ↦ by
    obtain ⟨hPX_x, hPY_x, -, hpX, -, hpY, hbX, hbY, -, -, -, -⟩ := hT₀ x (ht_T₀.trans hx.le)
    have hx_pos : 0 < x := ht_pos.trans hx
    have hlogx_pos : 0 < Real.log x := hlogt_pos.trans (Real.log_lt_log ht_pos hx)
    have hlog_mono : Real.log t ^ κ ≤ Real.log x ^ κ :=
      Real.rpow_le_rpow hlogt_pos.le (Real.log_le_log ht_pos hx.le) hA2.κ_pos.le
    let uX : ℝ := x * deriv LX x / LX x
    let uY : ℝ := x * deriv LY x / LY x
    let Q : ℝ := LX x * LY x * x ^ (-αX - αY - 1)
    have hQ_pos : 0 < Q := mul_pos (mul_pos hpX hpY) (Real.rpow_pos_of_pos hx_pos _)
    have hDXPY : DX x * PY x = (αX - uX) * Q := by
      simp only [DX, hx.le, ↓reduceIte, hPY_x, Q, uX]
      have hpow : x ^ (-αX - 1) * x ^ (-αY) = x ^ (-αX - αY - 1) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc (αX - x * deriv LX x / LX x) * LX x * x ^ (-αX - 1) * (LY x * x ^ (-αY))
          = (αX - x * deriv LX x / LX x) * (LX x * LY x * (x ^ (-αX - 1) * x ^ (-αY))) := by ring
        _ = (αX - x * deriv LX x / LX x) * (LX x * LY x * x ^ (-αX - αY - 1)) := by rw [hpow]
    have hDYPX : DY x * PX x = (αY - uY) * Q := by
      simp only [DY, hx.le, ↓reduceIte, hPX_x, Q, uY]
      have hpow : x ^ (-αY - 1) * x ^ (-αX) = x ^ (-αX - αY - 1) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      calc (αY - x * deriv LY x / LY x) * LY x * x ^ (-αY - 1) * (LX x * x ^ (-αX))
          = (αY - x * deriv LY x / LY x) * (LX x * LY x * (x ^ (-αY - 1) * x ^ (-αX))) := by ring
        _ = (αY - x * deriv LY x / LY x) * (LX x * LY x * x ^ (-αX - αY - 1)) := by rw [hpow]
    have hPY_pos : 0 < PY x := by
      rw [hPY_x]; exact mul_pos hpY (Real.rpow_pos_of_pos hx_pos _)
    have hPX_pos : 0 < PX x := by
      rw [hPX_x]; exact mul_pos hpX (Real.rpow_pos_of_pos hx_pos _)
    have hsum_pos : 0 < DX x * PY x + DY x * PX x :=
      add_pos (mul_pos (hDX_pos x hx.le) hPY_pos) (mul_pos (hDY_pos x hx.le) hPX_pos)
    have hden_pos : 0 < αX - uX + (αY - uY) := by
      have hsum_eq : DX x * PY x + DY x * PX x = (αX - uX + (αY - uY)) * Q := by
        rw [hDXPY, hDYPX]; ring
      rw [hsum_eq] at hsum_pos
      exact (mul_pos_iff_of_pos_right hQ_pos).mp hsum_pos
    have hden_lower : (αX + αY) / 2 ≤ αX - uX + (αY - uY) := by
      obtain ⟨-, -, -, -, -, -, -, -, hsmX, hsmY, -, -⟩ := hT₀ x (ht_T₀.trans hx.le)
      have := (abs_le.mp hbX).2
      have := (abs_le.mp hbY).2
      linarith
    have hratio_id : γY / (γX + γY) = αX / (αX + αY) := by
      dsimp only [αX, αY]
      field_simp [hγX_pos.ne', hγY_pos.ne', (add_pos hγX_pos hγY_pos).ne']
      ring
    have halg : DX x * PY x - (γY / (γX + γY)) * (DX x * PY x + DY x * PX x) =
        ((αX * uY - αY * uX) / ((αX + αY) * (αX - uX + (αY - uY)))) *
          (DX x * PY x + DY x * PX x) := by
      rw [hDXPY, hDYPX, hratio_id]
      have hne1 : αX + αY ≠ 0 := (add_pos hαX_pos hαY_pos).ne'
      have hne2 : αX - uX + (αY - uY) ≠ 0 := hden_pos.ne'
      field_simp [hne1, hne2]
      ring
    rw [halg, abs_mul, abs_of_pos hsum_pos, abs_div,
      abs_of_pos (mul_pos (add_pos hαX_pos hαY_pos) hden_pos)]
    have hnum_le : |αX * uY - αY * uX| ≤ (αX * CY + αY * CX) * (1 / Real.log t ^ κ) := by
      have huX_le : |uX| ≤ CX * (1 / Real.log t ^ κ) := by
        rw [mul_one_div]
        exact hbX.trans (div_le_div_of_nonneg_left hCX_pos.le
          (Real.rpow_pos_of_pos hlogt_pos κ) hlog_mono)
      have huY_le : |uY| ≤ CY * (1 / Real.log t ^ κ) := by
        rw [mul_one_div]
        exact hbY.trans (div_le_div_of_nonneg_left hCY_pos.le
          (Real.rpow_pos_of_pos hlogt_pos κ) hlog_mono)
      calc |αX * uY - αY * uX|
          ≤ |αX * uY| + |αY * uX| := abs_sub _ _
        _ = αX * |uY| + αY * |uX| := by
            rw [abs_mul, abs_mul, abs_of_pos hαX_pos, abs_of_pos hαY_pos]
        _ ≤ αX * (CY * (1 / Real.log t ^ κ)) + αY * (CX * (1 / Real.log t ^ κ)) :=
            add_le_add (mul_le_mul_of_nonneg_left huY_le hαX_pos.le)
              (mul_le_mul_of_nonneg_left huX_le hαY_pos.le)
        _ = (αX * CY + αY * CX) * (1 / Real.log t ^ κ) := by ring
    have hden_ge : (αX + αY) ^ 2 / 2 ≤ (αX + αY) * (αX - uX + (αY - uY)) := by
      nlinarith [add_pos hαX_pos hαY_pos]
    refine mul_le_mul_of_nonneg_right ?_ hsum_pos.le
    calc |αX * uY - αY * uX| / ((αX + αY) * (αX - uX + (αY - uY)))
        ≤ ((αX * CY + αY * CX) * (1 / Real.log t ^ κ)) / ((αX + αY) ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = M * (1 / Real.log t ^ κ) := by
          dsimp only [M]
          have hne : αX + αY ≠ 0 := (add_pos hαX_pos hαY_pos).ne'
          field_simp [hne]
  have hsum_int : IntegrableOn (fun x ↦ DX x * PY x + DY x * PX x) (Set.Ioi t) volume :=
    hprod1.add hprod2
  have hdiff_int : IntegrableOn
      (fun x ↦ DX x * PY x - (γY / (γX + γY)) * (DX x * PY x + DY x * PX x))
      (Set.Ioi t) volume :=
    hprod1.sub (hsum_int.const_mul _)
  have hdiff_eq : μ.real {ω | t ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} - (γY / (γX + γY)) * PZ t =
      ∫ x in Set.Ioi t,
        (DX x * PY x - (γY / (γX + γY)) * (DX x * PY x + DY x * PX x)) := by
    rw [hq_int, hPZ_int, ← integral_const_mul, ← integral_sub hprod1 (hsum_int.const_mul _)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff_eq,
    abs_of_nonneg (div_nonneg (tailProb_nonneg μ _ t) (Real.rpow_nonneg hlogt_pos.le κ))]
  calc |∫ x in Set.Ioi t,
          (DX x * PY x - (γY / (γX + γY)) * (DX x * PY x + DY x * PX x))|
      ≤ ∫ x in Set.Ioi t,
          |DX x * PY x - (γY / (γX + γY)) * (DX x * PY x + DY x * PX x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioi t, M * (1 / Real.log t ^ κ) * (DX x * PY x + DY x * PX x) :=
        setIntegral_mono_on hdiff_int.norm (hsum_int.const_mul _) measurableSet_Ioi hpointwise
    _ = M * (1 / Real.log t ^ κ) * PZ t := by rw [integral_const_mul, hPZ_int]
    _ = M * (PZ t / Real.log t ^ κ) := by ring

end UncensoredTailExpectation

end Papers.arxiv_1808_08320
