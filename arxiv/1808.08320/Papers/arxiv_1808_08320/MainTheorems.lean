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

public import Papers.arxiv_1808_08320.LogGamma
public import Papers.arxiv_1808_08320.LpConvergence

/-!
# $L_p$ and Almost Sure Convergence of the Heavy-Tail Index Estimator under Random Censoring

Formalization of the main theorems in Sections 1–3 (Theorem 1, Theorem 5, Theorem 6, and Theorem 2)
of `Draft_2_Tail_Index.tex` (`arXiv:1808.08320v1`):

1. **Vasiliev (2014) truncated-ratio $L^q$ bound**: for measurable $U, V$ on a probability space
   $(\Omega, \mu)$ with target $a / b$ ($b > 0$), threshold $0 < H \le b / 2$, and $q \ge 1$,
   $$\|(U / V)\mathbf{1}_{V \ge H} - a / b\|_q \le
     \frac{\|U - a\|_{2q}}{b} + \frac{2|a|\,\|V - b\|_{2q}}{b^2} +
     \frac{\|U - a\|_{2q}\,\|V - b\|_{2q}}{b H} + \frac{|a|\,\|V - b\|_{2q}^2}{b^2 H}.$$
2. **Main Theorem 1 (Theorem 1)**: under `AssumptionA1`, `AssumptionA2`, `AssumptionA3`,
   `ConditionSTA3 t s γ0`, and $m \ge 4$, with $H_n = 1 / \log(\log n)$,
   $$\|\widehat{\gamma}_X - \gamma_X\|_{m/2} = O((\log n)^{-\kappa}).$$
3. **Almost sure convergence of $\widehat{\rho}$ (Theorem 5) and $\widehat{\zeta}$ (Theorem 6)**:
   under `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, and `ConditionSTA3 t s γ0`,
   $\widehat{\rho}_n \to \gamma_Y / (\gamma_X + \gamma_Y)$ almost surely and
   $\widehat{\zeta}_n \to \gamma_Z$ almost surely.
4. **Main Theorem 2 (Theorem 2)**: under `AssumptionA1`, `AssumptionA2`, `AssumptionA3`,
   and `ConditionSTA3 t s γ0`, with $H_n = 1 / \log(\log n)$,
   $$\widehat{\gamma}_X = \frac{\widehat{\zeta}_n}{\widehat{\rho}_n}
     \mathbf{1}_{\widehat{\rho}_n \ge H_n} \xrightarrow{\text{a.s.}} \gamma_X.$$
5. **Concrete log-gamma instantiation**: both main theorems hold unconditionally for the Table 2
   Case 1 right-censored log-gamma product model (`γX = 2`, `γY = 2`, `βX = 6 / 5`, `βY = 7 / 5`).

## Main declarations

- `Papers.arxiv_1808_08320.vasiliev_truncated_ratio_moment_le`.
- `Papers.arxiv_1808_08320.lpNorm_tailIndexEstimator_sub_isBigO` (Theorem 1).
- `Papers.arxiv_1808_08320.ae_tendsto_rhoHat` (Theorem 5).
- `Papers.arxiv_1808_08320.ae_tendsto_zetaHat` (Theorem 6).
- `Papers.arxiv_1808_08320.ae_tendsto_tailIndexEstimator` (Theorem 2).
- `Papers.arxiv_1808_08320.table2_case1_main_theorems`.

## Source correspondence

- Vasiliev (2014) Theorem 1 application (Eqs. (44)–(45) in `Draft_2_Tail_Index.tex`):
  `Papers.arxiv_1808_08320.vasiliev_truncated_ratio_moment_le`.
- Main Theorem 1 (Theorem 1):
  `Papers.arxiv_1808_08320.lpNorm_tailIndexEstimator_sub_isBigO`.
- Almost sure convergence theorems (Theorem 5, Theorem 6):
  `Papers.arxiv_1808_08320.ae_tendsto_rhoHat`, `Papers.arxiv_1808_08320.ae_tendsto_zetaHat`.
- Main Theorem 2 (Theorem 2):
  `Papers.arxiv_1808_08320.ae_tendsto_tailIndexEstimator`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_1808_08320

/-! ### 1. $L^q$ helper inequalities and Vasiliev truncated-ratio moment bound -/

section VasilievBound

private lemma eLpNorm_mul_le_eLpNorm_two_mul' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ ≤
      eLpNorm f (ENNReal.ofReal (2 * q)) μ * eLpNorm g (ENNReal.ofReal (2 * q)) μ := by
  have hq2 : 0 < 2 * q := by linarith
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top (hf.mul hg)
  have h2 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq2)
    ENNReal.ofReal_ne_top hf
  have h3 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq2)
    ENNReal.ofReal_ne_top hg
  change eLpNorm (f * g) (ENNReal.ofReal q) μ ≤
    eLpNorm f (ENNReal.ofReal (2 * q)) μ * eLpNorm g (ENNReal.ofReal (2 * q)) μ
  rw [h1, h2, h3, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hq2.le]
  have hprod : (fun ω ↦ ‖(f * g) ω‖ₑ ^ q) = fun ω ↦ ‖f ω‖ₑ ^ q * ‖g ω‖ₑ ^ q := by
    ext ω
    simp only [Pi.mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [hprod]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.eNorm.pow_const q) (hg.eNorm.pow_const q)
  have hf_exp : (∫⁻ ω, (‖f ω‖ₑ ^ q) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      (∫⁻ ω, ‖f ω‖ₑ ^ (2 * q) ∂μ) ^ (1 / (2 : ℝ)) := by
    congr 1
    exact lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul, mul_comm q 2]
  have hg_exp : (∫⁻ ω, (‖g ω‖ₑ ^ q) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      (∫⁻ ω, ‖g ω‖ₑ ^ (2 * q) ∂μ) ^ (1 / (2 : ℝ)) := by
    congr 1
    exact lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul, mul_comm q 2]
  rw [hf_exp, hg_exp] at hholder
  calc (∫⁻ ω, ‖f ω‖ₑ ^ q * ‖g ω‖ₑ ^ q ∂μ) ^ (1 / q)
      ≤ ((∫⁻ ω, ‖f ω‖ₑ ^ (2 * q) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, ‖g ω‖ₑ ^ (2 * q) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = (∫⁻ ω, ‖f ω‖ₑ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) *
          (∫⁻ ω, ‖g ω‖ₑ ^ (2 * q) ∂μ) ^ (1 / (2 * q)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / (2 : ℝ)) * (1 / q) = 1 / (2 * q) by ring]

private lemma memLp_mul_of_memLp_two_mul' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal (2 * q)) μ) (hg : MemLp g (ENNReal.ofReal (2 * q)) μ) :
    MemLp (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ :=
  memLp_iff.mpr ((eLpNorm_mul_le_eLpNorm_two_mul' hq hf.aestronglyMeasurable
    hg.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top))

private lemma lpNorm_mul_le_lpNorm_two_mul' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal (2 * q)) μ) (hg : MemLp g (ENNReal.ofReal (2 * q)) μ) :
    lpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ ≤
      lpNorm f (ENNReal.ofReal (2 * q)) μ * lpNorm g (ENNReal.ofReal (2 * q)) μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_mul_le_eLpNorm_two_mul' hq hf.aestronglyMeasurable hg.aestronglyMeasurable)

private lemma lpNorm_le_lpNorm_two_mul' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal (2 * q)) μ) :
    lpNorm f (ENNReal.ofReal q) μ ≤ lpNorm f (ENNReal.ofReal (2 * q)) μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith)))

private lemma lpNorm_add_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

private lemma lpNorm_mono_of_abs_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (hfg : ∀ ω, |f ω| ≤ |g ω|) :
    lpNorm f p μ ≤ lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf (.of_forall fun ω ↦ ?_))
  simpa only [Real.norm_eq_abs] using hfg ω

private lemma lpNorm_const_mul_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) :
    lpNorm (fun ω ↦ c * f ω) p μ = c * lpNorm f p μ := by
  change lpNorm (c • f) p μ = c * lpNorm f p μ
  rw [lpNorm_const_smul]
  simp [abs_of_nonneg hc]

private lemma memLp_of_measurable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {p : ℝ≥0∞} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

private lemma vasiliev_pointwise_bound {u v a b H : ℝ}
    (hb : 0 < b) (hH_pos : 0 < H) (hH_le : H ≤ b / 2) :
    |(u / v) * (if H ≤ v then (1 : ℝ) else 0) - a / b| ≤
      (1 / b) * |u - a| + (2 * |a| / b ^ 2) * |v - b| +
        (1 / (b * H)) * (|u - a| * |v - b|) + (|a| / (b ^ 2 * H)) * (|v - b| * |v - b|) := by
  by_cases hHV : H ≤ v
  · have hv_pos : 0 < v := hH_pos.trans_le hHV
    have hv_ne : v ≠ 0 := hv_pos.ne'
    have hb_ne : b ≠ 0 := hb.ne'
    simp only [hHV, ↓reduceIte, mul_one]
    have halg : u / v - a / b =
        (u - a) / b - (u - a) * (v - b) / (b * v) -
          a * (v - b) / b ^ 2 + a * (v - b) ^ 2 / (b ^ 2 * v) := by
      field_simp [hv_ne, hb_ne]
      ring
    have h1 : |(u - a) / b| = |u - a| / b := by rw [abs_div, abs_of_pos hb]
    have h2 : |(u - a) * (v - b) / (b * v)| ≤ |u - a| * |v - b| / (b * H) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hb hv_pos)]
      exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_pos hb hH_pos) (mul_le_mul_of_nonneg_left hHV hb.le)
    have h3 : |a * (v - b) / b ^ 2| = |a| * |v - b| / b ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hb)]
    have h4 : |a * (v - b) ^ 2 / (b ^ 2 * v)| ≤ |a| * |v - b| ^ 2 / (b ^ 2 * H) := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (mul_pos (sq_pos_of_pos hb) hv_pos)]
      exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg a) (sq_nonneg |v - b|))
        (mul_pos (sq_pos_of_pos hb) hH_pos) (mul_le_mul_of_nonneg_left hHV (sq_nonneg b))
    have htri : |u / v - a / b| ≤
        |u - a| / b + |u - a| * |v - b| / (b * H) +
          |a| * |v - b| / b ^ 2 + |a| * |v - b| ^ 2 / (b ^ 2 * H) := by
      rw [halg]
      have ha1 := abs_add_le
        ((u - a) / b - (u - a) * (v - b) / (b * v) - a * (v - b) / b ^ 2)
        (a * (v - b) ^ 2 / (b ^ 2 * v))
      have ha2 := abs_sub ((u - a) / b - (u - a) * (v - b) / (b * v)) (a * (v - b) / b ^ 2)
      have ha3 := abs_sub ((u - a) / b) ((u - a) * (v - b) / (b * v))
      linarith [h1, h2, h3, h4]
    have hterm_b : |a| * |v - b| / b ^ 2 ≤ (2 * |a| / b ^ 2) * |v - b| := by
      have hnn : 0 ≤ |a| * |v - b| / b ^ 2 := by positivity
      calc |a| * |v - b| / b ^ 2 ≤ 2 * (|a| * |v - b| / b ^ 2) := by linarith
        _ = (2 * |a| / b ^ 2) * |v - b| := by ring
    have h1_eq : |u - a| / b = (1 / b) * |u - a| := by ring
    have h2_eq : |u - a| * |v - b| / (b * H) = (1 / (b * H)) * (|u - a| * |v - b|) := by ring
    have h4_eq : |a| * |v - b| ^ 2 / (b ^ 2 * H) =
        (|a| / (b ^ 2 * H)) * (|v - b| * |v - b|) := by ring
    linarith
  · simp only [hHV, ↓reduceIte, mul_zero, zero_sub, abs_neg, abs_div, abs_of_pos hb]
    have hv_lt : v < H := lt_of_not_ge hHV
    have hb_half : b / 2 ≤ |v - b| := by
      have h1 : b / 2 ≤ b - v := by linarith
      exact h1.trans ((le_abs_self (b - v)).trans_eq (abs_sub_comm b v))
    have hbase : |a| / b ≤ (2 * |a| / b ^ 2) * |v - b| := by
      have hb_ne : b ≠ 0 := hb.ne'
      calc |a| / b = (2 * |a| / b ^ 2) * (b / 2) := by field_simp [hb_ne]
        _ ≤ (2 * |a| / b ^ 2) * |v - b| := mul_le_mul_of_nonneg_left hb_half (by positivity)
    have h0_1 : 0 ≤ (1 / b) * |u - a| := by positivity
    have h0_3 : 0 ≤ (1 / (b * H)) * (|u - a| * |v - b|) := by positivity
    have h0_4 : 0 ≤ (|a| / (b ^ 2 * H)) * (|v - b| * |v - b|) := by positivity
    linarith

/-- **Vasiliev (2014) truncated-ratio $L^q$ bound** (Eqs. (44)–(45)): for measurable
real random variables $U, V$ on a probability space $(\Omega, \mu)$ with target ratio $a / b$
($b > 0$), truncation level $0 < H \le b / 2$, and exponent $q \ge 1$,
$$\|(U / V)\mathbf{1}_{V \ge H} - a / b\|_q \le
  \frac{\|U - a\|_{2q}}{b} + \frac{2|a|\,\|V - b\|_{2q}}{b^2} +
  \frac{\|U - a\|_{2q}\,\|V - b\|_{2q}}{b H} + \frac{|a|\,\|V - b\|_{2q}^2}{b^2 H}.$$ -/
theorem vasiliev_truncated_ratio_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} {a b H q : ℝ}
    (hU : Measurable U) (hV : Measurable V)
    (hb : 0 < b) (hH_pos : 0 < H) (hH_le : H ≤ b / 2) (hq : 1 ≤ q)
    (hU_mem : MemLp (fun ω ↦ U ω - a) (ENNReal.ofReal (2 * q)) μ)
    (hV_mem : MemLp (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ) :
    lpNorm (fun ω ↦ (U ω / V ω) * {ω' | H ≤ V ω'}.indicator 1 ω - a / b)
        (ENNReal.ofReal q) μ ≤
      (1 / b) * lpNorm (fun ω ↦ U ω - a) (ENNReal.ofReal (2 * q)) μ +
        (2 * |a| / b ^ 2) * lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ +
        (1 / (b * H)) * lpNorm (fun ω ↦ U ω - a) (ENNReal.ofReal (2 * q)) μ *
          lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ +
        (|a| / (b ^ 2 * H)) * lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hp_ge1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq
  have hdU_mem2q : MemLp (fun ω ↦ |U ω - a|) (ENNReal.ofReal (2 * q)) μ := hU_mem.norm
  have hdV_mem2q : MemLp (fun ω ↦ |V ω - b|) (ENNReal.ofReal (2 * q)) μ := hV_mem.norm
  have hdU_memq : MemLp (fun ω ↦ |U ω - a|) (ENNReal.ofReal q) μ :=
    hdU_mem2q.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hdV_memq : MemLp (fun ω ↦ |V ω - b|) (ENNReal.ofReal q) μ :=
    hdV_mem2q.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hdUdV_memq : MemLp (fun ω ↦ |U ω - a| * |V ω - b|) (ENNReal.ofReal q) μ :=
    memLp_mul_of_memLp_two_mul' hq_pos hdU_mem2q hdV_mem2q
  have hdVdV_memq : MemLp (fun ω ↦ |V ω - b| * |V ω - b|) (ENNReal.ofReal q) μ :=
    memLp_mul_of_memLp_two_mul' hq_pos hdV_mem2q hdV_mem2q
  have hm1 := hdU_memq.const_mul (1 / b)
  have hm2 := hdV_memq.const_mul (2 * |a| / b ^ 2)
  have hm3 := hdUdV_memq.const_mul (1 / (b * H))
  have hm4 := hdVdV_memq.const_mul (|a| / (b ^ 2 * H))
  have hG_memq : MemLp (fun ω ↦
      (1 / b) * |U ω - a| + (2 * |a| / b ^ 2) * |V ω - b| +
        (1 / (b * H)) * (|U ω - a| * |V ω - b|) +
        (|a| / (b ^ 2 * H)) * (|V ω - b| * |V ω - b|)) (ENNReal.ofReal q) μ :=
    ((hm1.add hm2).add hm3).add hm4
  have hT_meas : Measurable (fun ω ↦ (U ω / V ω) * {ω' | H ≤ V ω'}.indicator 1 ω - a / b) :=
    ((hU.div hV).mul (measurable_const.indicator (measurableSet_le measurable_const hV))).sub
      measurable_const
  have hpt : ∀ ω : Ω,
      |(U ω / V ω) * {ω' | H ≤ V ω'}.indicator 1 ω - a / b| ≤
        |(1 / b) * |U ω - a| + (2 * |a| / b ^ 2) * |V ω - b| +
          (1 / (b * H)) * (|U ω - a| * |V ω - b|) +
          (|a| / (b ^ 2 * H)) * (|V ω - b| * |V ω - b|)| := fun ω ↦ by
    have hbnd : |(U ω / V ω) * {ω' | H ≤ V ω'}.indicator 1 ω - a / b| ≤
        (1 / b) * |U ω - a| + (2 * |a| / b ^ 2) * |V ω - b| +
          (1 / (b * H)) * (|U ω - a| * |V ω - b|) +
          (|a| / (b ^ 2 * H)) * (|V ω - b| * |V ω - b|) := by
      have h0 := vasiliev_pointwise_bound (u := U ω) (v := V ω) (a := a) hb hH_pos hH_le
      simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using h0
    exact hbnd.trans (le_abs_self _)
  have hdU_norm : lpNorm (fun ω ↦ |U ω - a|) (ENNReal.ofReal (2 * q)) μ =
      lpNorm (fun ω ↦ U ω - a) (ENNReal.ofReal (2 * q)) μ := by
    have h_eq : (fun ω ↦ |U ω - a|) = fun ω ↦ ‖U ω - a‖ :=
      funext fun ω ↦ (Real.norm_eq_abs _).symm
    rw [h_eq, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_norm (hf := hU_mem.aestronglyMeasurable)]
  have hdV_norm : lpNorm (fun ω ↦ |V ω - b|) (ENNReal.ofReal (2 * q)) μ =
      lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ := by
    have h_eq : (fun ω ↦ |V ω - b|) = fun ω ↦ ‖V ω - b‖ :=
      funext fun ω ↦ (Real.norm_eq_abs _).symm
    rw [h_eq, ← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_norm (hf := hV_mem.aestronglyMeasurable)]
  have hstep1 : lpNorm (fun ω ↦ (U ω / V ω) * {ω' | H ≤ V ω'}.indicator 1 ω - a / b)
      (ENNReal.ofReal q) μ ≤
    lpNorm ((((fun x ↦ (1 / b) * |U x - a|) + fun x ↦ (2 * |a| / b ^ 2) * |V x - b|) +
      fun x ↦ (1 / (b * H)) * (|U x - a| * |V x - b|)) +
      fun x ↦ (|a| / (b ^ 2 * H)) * (|V x - b| * |V x - b|)) (ENNReal.ofReal q) μ :=
    lpNorm_mono_of_abs_le' hT_meas.aestronglyMeasurable hG_memq hpt
  have hstep2 := lpNorm_add_le' ((hm1.add hm2).add hm3) hm4 hp_ge1
  have hstep3 := lpNorm_add_le' (hm1.add hm2) hm3 hp_ge1
  have hstep4 := lpNorm_add_le' hm1 hm2 hp_ge1
  have hc1 : lpNorm (fun ω ↦ (1 / b) * |U ω - a|) (ENNReal.ofReal q) μ ≤
      (1 / b) * lpNorm (fun ω ↦ U ω - a) (ENNReal.ofReal (2 * q)) μ := by
    rw [lpNorm_const_mul_eq (by positivity), ← hdU_norm]
    exact mul_le_mul_of_nonneg_left (lpNorm_le_lpNorm_two_mul' hq_pos hdU_mem2q) (by positivity)
  have hc2 : lpNorm (fun ω ↦ (2 * |a| / b ^ 2) * |V ω - b|) (ENNReal.ofReal q) μ ≤
      (2 * |a| / b ^ 2) * lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ := by
    rw [lpNorm_const_mul_eq (by positivity), ← hdV_norm]
    exact mul_le_mul_of_nonneg_left (lpNorm_le_lpNorm_two_mul' hq_pos hdV_mem2q) (by positivity)
  have hc3 : lpNorm (fun ω ↦ (1 / (b * H)) * (|U ω - a| * |V ω - b|)) (ENNReal.ofReal q) μ ≤
      (1 / (b * H)) * lpNorm (fun ω ↦ U ω - a) (ENNReal.ofReal (2 * q)) μ *
        lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ := by
    rw [lpNorm_const_mul_eq (by positivity), mul_assoc, ← hdU_norm, ← hdV_norm]
    exact mul_le_mul_of_nonneg_left
      (lpNorm_mul_le_lpNorm_two_mul' hq_pos hdU_mem2q hdV_mem2q) (by positivity)
  have hc4 : lpNorm (fun ω ↦ (|a| / (b ^ 2 * H)) * (|V ω - b| * |V ω - b|)) (ENNReal.ofReal q) μ ≤
      (|a| / (b ^ 2 * H)) * lpNorm (fun ω ↦ V ω - b) (ENNReal.ofReal (2 * q)) μ ^ 2 := by
    rw [lpNorm_const_mul_eq (by positivity), ← hdV_norm,
      sq (lpNorm (fun ω ↦ |V ω - b|) (ENNReal.ofReal (2 * q)) μ)]
    exact mul_le_mul_of_nonneg_left
      (lpNorm_mul_le_lpNorm_two_mul' hq_pos hdV_mem2q hdV_mem2q) (by positivity)
  linarith

end VasilievBound

/-! ### 2. Main Theorem 1: $L^{m/2}$ convergence rate (Theorem 1) -/

section MainTheoremLp

private lemma log_log_isBigO_log_rpow {κ : ℝ} (hκ : 0 < κ) :
    (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ) ^ κ) := by
  have hlittle := (isLittleO_log_rpow_rpow_atTop 1 hκ).comp_tendsto
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨C₀, hC₀⟩ := hlittle.isBigO.bound
  let M : ℝ := max C₀ 0
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [hC₀, eventually_ge_atTop (16 : ℕ)] with n hCn hn16
  have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hexp1_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  simp only [Function.comp_apply, Real.rpow_one, Real.norm_of_nonneg hloglog_pos.le,
    Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le κ)] at hCn ⊢
  exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))

private lemma memLp_rhoHat_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (t s : ℕ → ℝ) (n : ℕ) (ρ : ℝ) (p : ℝ≥0∞)
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) :
    MemLp (fun ω ↦ rhoHat X Y t s n ω - ρ) p μ := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  have hmeas := (measurable_rhoHat (n := n) t s
    (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
    (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1)).sub (measurable_const (a := ρ))
  refine MemLp.of_bound hmeas.aestronglyMeasurable (1 + |ρ|) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |rhoHat X Y t s n ω - ρ|
      ≤ |rhoHat X Y t s n ω| + |ρ| := abs_sub _ _
    _ = rhoHat X Y t s n ω + |ρ| := by rw [abs_of_nonneg (rhoHat_nonneg X Y t s n ω)]
    _ ≤ 1 + |ρ| := by gcongr; exact rhoHat_le_one X Y t s n ω

private lemma memLp_log_max_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} {t₀ m : ℝ} {i : ℕ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY)
    (hi1 : 1 ≤ i) (hm : 2 ≤ m) (ht₀_gt1 : 1 < t₀)
    (hT₀ : ∀ y ≥ t₀, tailProb μ (censoredSample X Y 1) y ≤
      y ^ (-(1 / (2 * gammaZ γX γY)))) :
    MemLp (fun ω ↦ Real.log (max (censoredSample X Y i ω) t₀ / t₀)) (ENNReal.ofReal m) μ := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  have hm_pos : 0 < m := by linarith
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans ht₀_gt1
  have hγZ_pos : 0 < gammaZ γX γY := gammaZ_pos hA1.γX_pos hA1.γY_pos
  let αHalf : ℝ := 1 / (2 * gammaZ γX γY)
  have hαHalf_pos : 0 < αHalf := by positivity
  have hZ_meas : ∀ k ≥ 1, Measurable (censoredSample X Y k) := fun _ hk ↦
    measurable_censoredSample (hA1.measurable_X hk) (hA1.measurable_Y hk)
  have hlog_meas : Measurable (fun ω ↦ Real.log (max (censoredSample X Y i ω) t₀ / t₀)) :=
    Real.measurable_log.comp (((hZ_meas i hi1).max measurable_const).div measurable_const)
  refine (integrable_norm_rpow_iff hlog_meas.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hm_pos) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hm_pos.le]
  have hident_log : IdentDistrib
      (fun ω ↦ ‖Real.log (max (censoredSample X Y i ω) t₀ / t₀)‖ ^ m)
      (fun ω ↦ ‖Real.log (max (censoredSample X Y 1 ω) t₀ / t₀)‖ ^ m) μ μ :=
    (hA1.identDistrib_censoredSample hi1).comp
      (((measurable_id.max measurable_const).div measurable_const).log.norm.pow_const m)
  rw [hident_log.integrable_iff]
  let kNat : ℕ := Nat.ceil m
  have hkNat_ge : m ≤ (kNat : ℝ) := Nat.le_ceil m
  let q : ℝ := αHalf / 2
  have hq_pos : 0 < q := by positivity
  have hq_lt_αHalf : q < αHalf := half_lt_self hαHalf_pos
  have hdom_rpow : ∀ ω, ‖Real.log (max (censoredSample X Y 1 ω) t₀ / t₀)‖ ^ m ≤
      1 + (kNat.factorial : ℝ) / q ^ kNat *
        (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q := fun ω ↦ by
    let u : ℝ := Real.log (max (censoredSample X Y 1 ω) t₀ / t₀)
    have hu_nn : 0 ≤ u := Real.log_nonneg ((one_le_div ht₀_pos).mpr (le_max_right _ _))
    rw [Real.norm_of_nonneg hu_nn]
    have hu_le : u ^ m ≤ 1 + u ^ kNat := by
      by_cases hu1 : u ≤ 1
      · exact (Real.rpow_le_one hu_nn hu1 hm_pos.le).trans
          (le_add_of_nonneg_right (pow_nonneg hu_nn _))
      · push Not at hu1; rw [← Real.rpow_natCast u kNat]
        exact (Real.rpow_le_rpow_of_exponent_le hu1.le hkNat_ge).trans
          (le_add_of_nonneg_left zero_le_one)
    have hexp_bound : (q * u) ^ kNat / (kNat.factorial : ℝ) ≤ Real.exp (q * u) :=
      (Finset.single_le_sum (fun j _ ↦ div_nonneg
        (pow_nonneg (mul_nonneg hq_pos.le hu_nn) j) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self kNat))).trans
        (Real.sum_le_exp_of_nonneg (mul_nonneg hq_pos.le hu_nn) (kNat + 1))
    have hu_k : u ^ kNat ≤ (kNat.factorial : ℝ) / q ^ kNat *
        (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q := by
      have hexp_eq : Real.exp (q * u) = (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q := by
        dsimp only [u]
        rw [mul_comm, Real.exp_mul,
          Real.exp_log (div_pos (lt_of_lt_of_le ht₀_pos (le_max_right _ _)) ht₀_pos)]
      rw [← hexp_eq]
      have hfact_pos : (0 : ℝ) < kNat.factorial := Nat.cast_pos.mpr (Nat.factorial_pos kNat)
      have ha_pos : (0 : ℝ) < q ^ kNat := pow_pos hq_pos kNat
      rw [mul_pow] at hexp_bound
      rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos, mul_comm]
      exact ((div_le_iff₀ hfact_pos).mp hexp_bound).trans_eq (mul_comm _ _)
    linarith
  have hmax_int :
      Integrable (fun ω ↦ (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q) μ := by
    have hnonneg : ∀ ω, 0 ≤ (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q := fun ω ↦
      Real.rpow_nonneg (div_nonneg (le_trans ht₀_pos.le (le_max_right _ _)) ht₀_pos.le) q
    have hmeas_q : Measurable (fun ω ↦ (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q) :=
      (((hZ_meas 1 le_rfl).max measurable_const).div measurable_const).pow_const q
    refine ⟨hmeas_q.aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖(max (censoredSample X Y 1 ω) t₀ / t₀) ^ q‖ₑ ∂μ < ⊤
    simp_rw [Real.eNorm_of_nonneg (hnonneg _)]
    rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hnonneg) hmeas_q.aemeasurable,
      ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · calc ∫⁻ r in Set.Ioc (0 : ℝ) 1, μ {ω | r < (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q}
          ≤ ∫⁻ _r in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
            setLIntegral_mono' measurableSet_Ioc fun r _ ↦
              (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        _ < ⊤ := by simp [Real.volume_Ioc]
    · have htail_r : ∀ r ∈ Set.Ioi (1 : ℝ),
          μ {ω | r < (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q} ≤
            ENNReal.ofReal (r ^ (-(αHalf / q))) := fun r (hr : 1 < r) ↦ by
        have hr_pos : 0 < r := zero_lt_one.trans hr
        let y : ℝ := t₀ * r ^ (1 / q)
        have hy_gt : t₀ < y := lt_mul_of_one_lt_right ht₀_pos (Real.one_lt_rpow hr (by positivity))
        have hset_sub : {ω | r < (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q} ⊆
            {ω | y < censoredSample X Y 1 ω} := fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have h1 : r ^ (1 / q) < max (censoredSample X Y 1 ω) t₀ / t₀ := by
            calc r ^ (1 / q) < ((max (censoredSample X Y 1 ω) t₀ / t₀) ^ q) ^ (1 / q) :=
                  Real.rpow_lt_rpow hr_pos.le hω (by positivity)
              _ = max (censoredSample X Y 1 ω) t₀ / t₀ := by
                  rw [← Real.rpow_mul
                    (div_nonneg (le_trans ht₀_pos.le (le_max_right _ _)) ht₀_pos.le),
                    mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          have h2 : y < max (censoredSample X Y 1 ω) t₀ := by
            dsimp only [y]; rw [mul_comm]; exact (lt_div_iff₀ ht₀_pos).mp h1
          rcases le_or_gt (censoredSample X Y 1 ω) t₀ with hle | hlt
          · rw [max_eq_right hle] at h2; linarith
          · rwa [max_eq_left hlt.le] at h2
        have hPZy_le : tailProb μ (censoredSample X Y 1) y ≤ r ^ (-(αHalf / q)) := by
          calc tailProb μ (censoredSample X Y 1) y
              ≤ y ^ (-αHalf) := hT₀ y hy_gt.le
            _ ≤ (r ^ (1 / q)) ^ (-αHalf) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr_pos _)
                  (le_mul_of_one_le_left (Real.rpow_nonneg hr_pos.le _) ht₀_gt1.le)
                  (neg_nonpos.mpr hαHalf_pos.le)
            _ = r ^ (-(αHalf / q)) := by rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
        calc μ {ω | r < (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q}
            ≤ μ {ω | y < censoredSample X Y 1 ω} := measure_mono hset_sub
          _ = ENNReal.ofReal (tailProb μ (censoredSample X Y 1) y) := by
              rw [tailProb_def, measureReal_def]
              exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
          _ ≤ ENNReal.ofReal (r ^ (-(αHalf / q))) := ENNReal.ofReal_le_ofReal hPZy_le
      calc ∫⁻ r in Set.Ioi (1 : ℝ), μ {ω | r < (max (censoredSample X Y 1 ω) t₀ / t₀) ^ q}
          ≤ ∫⁻ r in Set.Ioi (1 : ℝ), ENNReal.ofReal (r ^ (-(αHalf / q))) :=
            setLIntegral_mono' measurableSet_Ioi htail_r
        _ < ⊤ := by
            have hint_r := integrableOn_Ioi_rpow_of_lt
              (show -(αHalf / q) < -1 by
                rw [neg_lt_neg_iff, lt_div_iff₀ hq_pos, one_mul]; exact hq_lt_αHalf) zero_lt_one
            rw [← ofReal_integral_eq_lintegral_ofReal hint_r
              ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 1 < r) ↦
                Real.rpow_nonneg (zero_le_one.trans hr.le) _)]
            exact ENNReal.ofReal_lt_top
  exact ((integrable_const (1 : ℝ)).add (hmax_int.const_mul _)).mono'
    (((hZ_meas 1 le_rfl).max measurable_const).div measurable_const
      |>.log.norm.pow_const m).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hdom_rpow ω)

private lemma memLp_zetaHat_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionST γX γY t s) (hm : 2 ≤ m) :
    ∀ᶠ n in atTop, MemLp (fun ω ↦ zetaHat X Y t s n ω - gammaZ γX γY) (ENNReal.ofReal m) μ := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  obtain ⟨ht_lim, hPZ_ge, -, -, -⟩ := conditionST_tail_bounds hA1 hA2 hst
  have hγZ_pos : 0 < gammaZ γX γY := gammaZ_pos hA1.γX_pos hA1.γY_pos
  let αZ : ℝ := 1 / gammaZ γX γY
  have hαZ_pos : 0 < αZ := one_div_pos.mpr hγZ_pos
  have hev_y : ∀ᶠ y in atTop,
      tailProb μ (censoredSample X Y 1) y ≤ y ^ (-(1 / (2 * gammaZ γX γY))) := by
    filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
      hA2.conditionA2_mul.eventually_rpow_neg_le_le_rpow (half_pos hαZ_pos),
      eventually_gt_atTop (0 : ℝ)] with y hPZ hL_env hy_pos
    calc tailProb μ (censoredSample X Y 1) y
        = LX y * LY y * y ^ (-1 / gammaZ γX γY) := hPZ
      _ ≤ y ^ (αZ / 2) * y ^ (-αZ) := by
          rw [neg_div]
          exact mul_le_mul_of_nonneg_right hL_env.2 (Real.rpow_nonneg hy_pos.le _)
      _ = y ^ (-(1 / (2 * gammaZ γX γY))) := by
          rw [← Real.rpow_add hy_pos]; dsimp only [αZ]; congr 1; ring
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_y
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPZ_ge,
    ht_lim.eventually (eventually_gt_atTop (max T₀ 1))] with n hn1 ⟨hsn, _⟩ htn_gt
  have htn_T₀ : T₀ ≤ t n := (le_max_left _ _).trans htn_gt.le
  have htn_gt1 : 1 < t n := (le_max_right _ _).trans_lt htn_gt
  have htn_pos : 0 < t n := zero_lt_one.trans htn_gt1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzeta_meas : Measurable (zetaHat X Y t s n) :=
    measurable_zetaHat t s (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1)
  have hzeta_bdd : ∀ ω, |zetaHat X Y t s n ω| ≤ (1 / ((n : ℝ) * s n)) *
      ∑ i ∈ Finset.Icc 1 n, Real.log (max (censoredSample X Y i ω) (t n) / t n) := fun ω ↦ by
    rw [zetaHat_eq_sum_log X Y t s htn_pos ω]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n,
        Real.log (censoredSample X Y i ω / t n) *
          {ω' | t n ≤ censoredSample X Y i ω'}.indicator 1 ω := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases hzi : t n ≤ censoredSample X Y i ω
      · rw [Set.indicator_of_mem hzi, Pi.one_apply, mul_one]
        exact Real.log_nonneg ((one_le_div htn_pos).mpr hzi)
      · rw [Set.indicator_of_notMem hzi, mul_zero]
    have hpre_nn : 0 ≤ {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω /
        ((n : ℝ) * pHat X Y n (t n) ω) :=
      div_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
        (mul_nonneg hn_pos.le (pHat_nonneg X Y n (t n) ω))
    have hpre_le : {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω /
        ((n : ℝ) * pHat X Y n (t n) ω) ≤ 1 / ((n : ℝ) * s n) := by
      by_cases hge : s n ≤ pHat X Y n (t n) ω
      · rw [Set.indicator_of_mem hge, Pi.one_apply]
        exact one_div_le_one_div_of_le (mul_pos hn_pos hsn)
          (mul_le_mul_of_nonneg_left hge hn_pos.le)
      · rw [Set.indicator_of_notMem hge, zero_div]; positivity
    have hsum_le : ∑ i ∈ Finset.Icc 1 n,
        Real.log (censoredSample X Y i ω / t n) *
          {ω' | t n ≤ censoredSample X Y i ω'}.indicator 1 ω ≤
        ∑ i ∈ Finset.Icc 1 n, Real.log (max (censoredSample X Y i ω) (t n) / t n) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hzi : t n ≤ censoredSample X Y i ω
      · rw [Set.indicator_of_mem hzi, Pi.one_apply, mul_one, max_eq_left hzi]
      · rw [Set.indicator_of_notMem hzi, mul_zero, max_eq_right (le_of_not_ge hzi),
          div_self htn_pos.ne', Real.log_one]
    rw [abs_of_nonneg (mul_nonneg hpre_nn hsum_nn)]
    exact mul_le_mul hpre_le hsum_le hsum_nn (by positivity)
  have hterm_mem : ∀ i ∈ Finset.Icc 1 n,
      MemLp (fun ω ↦ Real.log (max (censoredSample X Y i ω) (t n) / t n))
        (ENNReal.ofReal m) μ := fun i hi ↦
    memLp_log_max_div hA1 (Finset.mem_Icc.mp hi).1 hm htn_gt1 fun y hy ↦
      hT₀ y (htn_T₀.trans hy)
  have hmem_z : MemLp (zetaHat X Y t s n) (ENNReal.ofReal m) μ :=
    ((memLp_finsetSum (Finset.Icc 1 n) hterm_mem).const_mul (1 / ((n : ℝ) * s n))).mono'
      hzeta_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact hzeta_bdd ω)
  exact hmem_z.sub (memLp_const (gammaZ γX γY))

/-- **Main Theorem 1 (Theorem 1 in `Draft_2_Tail_Index.tex`)**: under `AssumptionA1`,
`AssumptionA2`, `AssumptionA3`, `ConditionSTA3 t s γ0`, and `m ≥ 4`, with truncation threshold
$H_n = 1 / \log(\log n)$, the heavy-tail index estimator
$\widehat{\gamma}_X = (\widehat{\zeta}_n / \widehat{\rho}_n)\mathbf{1}_{\widehat{\rho}_n \ge H_n}$
satisfies
$$\|\widehat{\gamma}_X - \gamma_X\|_{m/2} = O((\log n)^{-\kappa}).$$ -/
theorem lpNorm_tailIndexEstimator_sub_isBigO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) (hm : 4 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ tailIndexEstimator X Y t s n ω - γX)
        (ENNReal.ofReal (m / 2)) μ)
      =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let a : ℝ := gammaZ γX γY
  let b : ℝ := γY / (γX + γY)
  have ha_pos : 0 < a := gammaZ_pos hA1.γX_pos hA1.γY_pos
  have hb_pos : 0 < b := div_pos hA1.γY_pos (add_pos hA1.γX_pos hA1.γY_pos)
  have hab : a / b = γX := by
    dsimp only [a, b]; rw [gammaZ_def]
    have hγX_ne : γX ≠ 0 := hA1.γX_pos.ne'
    have hγY_ne : γY ≠ 0 := hA1.γY_pos.ne'
    have hsum_ne : γX + γY ≠ 0 := (add_pos hA1.γX_pos hA1.γY_pos).ne'
    field_simp [hγX_ne, hγY_ne, hsum_ne]
  have hm2 : 2 ≤ m := by linarith
  have hq : 1 ≤ m / 2 := by linarith
  have h2q : 2 * (m / 2) = m := by ring
  obtain ⟨CA, hCA_ev⟩ := (lpNorm_zetaHat_sub_isBigO_of_conditionSTA3 hA1 hA2 hA3 hst hm2).bound
  obtain ⟨CB, hCB_ev⟩ := (lpNorm_rhoHat_sub_isBigO_of_conditionSTA3 hA1 hA2 hA3 hst hm2).bound
  obtain ⟨CL, hCL_ev⟩ := (log_log_isBigO_log_rpow hA2.κ_pos).bound
  let KA : ℝ := max CA 0
  let KB : ℝ := max CB 0
  let KL : ℝ := max CL 0
  let C : ℝ := (1 / b) * KA + (2 * a / b ^ 2) * KB +
    (1 / b) * KL * KA * KB + (a / b ^ 2) * KL * KB ^ 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ), hCA_ev, hCB_ev, hCL_ev,
    memLp_zetaHat_sub hA1 hA2 (conditionST_iff.mpr (Or.inl ⟨γ0, hA3, hst⟩)) hm2,
    tendsto_truncationThreshold_zero.eventually (eventually_le_nhds (half_pos hb_pos))] with
    n hn16 hAn hBn hLn hmemU hHn_le
  have hH_pos : 0 < truncationThreshold n := truncationThreshold_pos_of_three_le (by omega)
  have hn16_r : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hexp1_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp (1 : ℝ)]; exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  have hrpow_pos : 0 < Real.log (n : ℝ) ^ κ := Real.rpow_pos_of_pos hlog_pos κ
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)] at hAn hBn
  rw [Real.norm_of_nonneg hloglog_pos.le, Real.norm_of_nonneg hrpow_pos.le] at hLn
  have hA_le : lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ ≤
      KA * (1 / Real.log (n : ℝ) ^ κ) :=
    hAn.trans (mul_le_mul_of_nonneg_right (le_max_left CA 0) (by positivity))
  have hB_le : lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ ≤
      KB * (1 / Real.log (n : ℝ) ^ κ) :=
    hBn.trans (mul_le_mul_of_nonneg_right (le_max_left CB 0) (by positivity))
  have hL_le : Real.log (Real.log (n : ℝ)) ≤ KL * Real.log (n : ℝ) ^ κ :=
    hLn.trans (mul_le_mul_of_nonneg_right (le_max_left CL 0) hrpow_pos.le)
  have hmemU' : MemLp (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal (2 * (m / 2))) μ := by
    rwa [h2q]
  have hmemV' : MemLp (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal (2 * (m / 2))) μ := by
    rw [h2q]; exact memLp_rhoHat_sub t s n b (ENNReal.ofReal m) hA1
  have hvas := vasiliev_truncated_ratio_moment_le
    (measurable_zetaHat t s (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1))
    (measurable_rhoHat t s (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1))
    hb_pos hH_pos hHn_le hq hmemU' hmemV'
  simp only [h2q, abs_of_pos ha_pos] at hvas
  have hH_inv : 1 / truncationThreshold n = Real.log (Real.log (n : ℝ)) := by
    rw [truncationThreshold_def, one_div_one_div]
  have hvas' : lpNorm (fun ω ↦ tailIndexEstimator X Y t s n ω - γX)
      (ENNReal.ofReal (m / 2)) μ ≤
      (1 / b) * lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ +
        (2 * a / b ^ 2) * lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ +
        (1 / b) * Real.log (Real.log (n : ℝ)) *
          lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ *
          lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ +
        (a / b ^ 2) * Real.log (Real.log (n : ℝ)) *
          lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ ^ 2 := by
    have hfun : (fun ω ↦ tailIndexEstimator X Y t s n ω - γX) =
        fun ω ↦ (zetaHat X Y t s n ω / rhoHat X Y t s n ω) *
          {ω' | truncationThreshold n ≤ rhoHat X Y t s n ω'}.indicator 1 ω - a / b := by
      ext ω; rw [tailIndexEstimator_apply, hab]
    rw [hfun]
    refine hvas.trans_eq ?_
    rw [show 1 / (b * truncationThreshold n) = (1 / b) * (1 / truncationThreshold n) by ring,
      show a / (b ^ 2 * truncationThreshold n) = (a / b ^ 2) * (1 / truncationThreshold n) by ring,
      hH_inv]
  have hKA_nn : 0 ≤ KA := le_max_right CA 0
  have hKB_nn : 0 ≤ KB := le_max_right CB 0
  have hKL_nn : 0 ≤ KL := le_max_right CL 0
  have hterm3 : (1 / b) * Real.log (Real.log (n : ℝ)) *
      lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ *
      lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ ≤
      ((1 / b) * KL * KA * KB) * (1 / Real.log (n : ℝ) ^ κ) := by
    calc (1 / b) * Real.log (Real.log (n : ℝ)) *
          lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ *
          lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ
        ≤ (1 / b) * (KL * Real.log (n : ℝ) ^ κ) *
            (KA * (1 / Real.log (n : ℝ) ^ κ)) * (KB * (1 / Real.log (n : ℝ) ^ κ)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by positivity))
            hA_le lpNorm_nonneg (by positivity)) hB_le lpNorm_nonneg (by positivity)
      _ = ((1 / b) * KL * KA * KB) *
            ((Real.log (n : ℝ) ^ κ * (1 / Real.log (n : ℝ) ^ κ)) * (1 / Real.log (n : ℝ) ^ κ)) := by
          ring
      _ = ((1 / b) * KL * KA * KB) * (1 / Real.log (n : ℝ) ^ κ) := by
          rw [mul_one_div_cancel hrpow_pos.ne', one_mul]
  have hterm4 : (a / b ^ 2) * Real.log (Real.log (n : ℝ)) *
      lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ ^ 2 ≤
      ((a / b ^ 2) * KL * KB ^ 2) * (1 / Real.log (n : ℝ) ^ κ) := by
    calc (a / b ^ 2) * Real.log (Real.log (n : ℝ)) *
          lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ ^ 2
        ≤ (a / b ^ 2) * (KL * Real.log (n : ℝ) ^ κ) *
            (KB * (1 / Real.log (n : ℝ) ^ κ)) ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by positivity))
            (pow_le_pow_left₀ lpNorm_nonneg hB_le 2) (sq_nonneg _) (by positivity)
      _ = ((a / b ^ 2) * KL * KB ^ 2) *
            ((Real.log (n : ℝ) ^ κ * (1 / Real.log (n : ℝ) ^ κ)) * (1 / Real.log (n : ℝ) ^ κ)) := by
          ring
      _ = ((a / b ^ 2) * KL * KB ^ 2) * (1 / Real.log (n : ℝ) ^ κ) := by
          rw [mul_one_div_cancel hrpow_pos.ne', one_mul]
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)]
  calc lpNorm (fun ω ↦ tailIndexEstimator X Y t s n ω - γX) (ENNReal.ofReal (m / 2)) μ
      ≤ (1 / b) * lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ +
          (2 * a / b ^ 2) * lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ +
          (1 / b) * Real.log (Real.log (n : ℝ)) *
            lpNorm (fun ω ↦ zetaHat X Y t s n ω - a) (ENNReal.ofReal m) μ *
            lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ +
          (a / b ^ 2) * Real.log (Real.log (n : ℝ)) *
            lpNorm (fun ω ↦ rhoHat X Y t s n ω - b) (ENNReal.ofReal m) μ ^ 2 := hvas'
    _ ≤ (1 / b) * (KA * (1 / Real.log (n : ℝ) ^ κ)) +
          (2 * a / b ^ 2) * (KB * (1 / Real.log (n : ℝ) ^ κ)) +
          ((1 / b) * KL * KA * KB) * (1 / Real.log (n : ℝ) ^ κ) +
          ((a / b ^ 2) * KL * KB ^ 2) * (1 / Real.log (n : ℝ) ^ κ) :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hA_le (by positivity))
          (mul_le_mul_of_nonneg_left hB_le (by positivity))) hterm3) hterm4
    _ = C * (1 / Real.log (n : ℝ) ^ κ) := by dsimp only [C]; ring

end MainTheoremLp

/-! ### 3. Almost sure convergence of $\widehat{\rho}$ (Theorem 5), $\widehat{\zeta}$
(Theorem 6), and $\widehat{\gamma}_X$ (Theorem 2) -/

section MainTheoremAS

private lemma tendsto_one_div_log_rpow_zero {t : ℕ → ℝ} {κ : ℝ}
    (ht_lim : Tendsto t atTop atTop) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦ 1 / Real.log (t n) ^ κ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hκ).comp (Real.tendsto_log_atTop.comp ht_lim))

/-- **Almost sure consistency of $\widehat{\rho}_n$ (Theorem 5)**: under `AssumptionA1`,
`AssumptionA2`, `AssumptionA3`, and `ConditionSTA3 t s γ0`,
$\widehat{\rho}_n \to \gamma_Y / (\gamma_X + \gamma_Y)$ $\mu$-almost surely. -/
theorem ae_tendsto_rhoHat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ rhoHat X Y t s n ω) atTop (𝓝 (γY / (γX + γY))) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let ρ : ℝ := γY / (γX + γY)
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; have := hA1.γX_pos; have := hA1.γY_pos; positivity
  let PZ : ℝ → ℝ := tailProb μ (censoredSample X Y 1)
  have hst' : ConditionST γX γY t s := conditionST_iff.mpr (Or.inl ⟨γ0, hA3, hst⟩)
  obtain ⟨η, hη_pos, ht_lim, hPZ_ge, hs_b, hPZ_b, -, hη_b⟩ :=
    conditionSTA3_tail_bounds hA1 hA2 hA3 hst
  let d : ℕ → ℝ := fun n ↦ μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} / PZ (t n)
  have hd_tendsto : Tendsto d atTop (𝓝 ρ) := by
    obtain ⟨Cd, hCd_ev⟩ := ((abs_integral_qHat_sub_isBigO hA1 hA2).comp_tendsto ht_lim).bound
    let Kd : ℝ := max Cd 0
    have hKd_nn : 0 ≤ Kd := le_max_right Cd 0
    have hdiff_zero : Tendsto (fun n : ℕ ↦ d n - ρ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ -(Kd * (1 / Real.log (t n) ^ κ)))
        (h := fun n : ℕ ↦ Kd * (1 / Real.log (t n) ^ κ))
        (by simpa using (tendsto_one_div_log_rpow_zero ht_lim hA2.κ_pos).const_mul (-Kd))
        (by simpa using (tendsto_one_div_log_rpow_zero ht_lim hA2.κ_pos).const_mul Kd) ?_ ?_
      · filter_upwards [hCd_ev,
          ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2),
          ht_lim.eventually (eventually_gt_atTop (1 : ℝ))] with n hn ⟨_, hpn_pos, _⟩ htn1
        have hlog_pos : 0 < Real.log (t n) := Real.log_pos htn1
        simp only [Function.comp_apply,
          Real.norm_of_nonneg
            (div_nonneg (tailProb_nonneg μ _ _) (Real.rpow_nonneg hlog_pos.le κ))] at hn
        have hnum : |μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} - ρ * PZ (t n)| ≤
            Kd * (1 / Real.log (t n) ^ κ) * PZ (t n) := by
          calc |μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} - ρ * PZ (t n)|
              ≤ Cd * (PZ (t n) / Real.log (t n) ^ κ) := hn
            _ ≤ Kd * (PZ (t n) / Real.log (t n) ^ κ) :=
                mul_le_mul_of_nonneg_right (le_max_left Cd 0) (by positivity)
            _ = Kd * (1 / Real.log (t n) ^ κ) * PZ (t n) := by ring
        have habs_le : |d n - ρ| ≤ Kd * (1 / Real.log (t n) ^ κ) := by
          dsimp only [d]
          rw [div_sub' hpn_pos.ne', mul_comm (PZ (t n)) ρ, abs_div, abs_of_pos hpn_pos,
            div_le_iff₀ hpn_pos]
          exact hnum
        exact (abs_le.mp habs_le).1
      · filter_upwards [hCd_ev,
          ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2),
          ht_lim.eventually (eventually_gt_atTop (1 : ℝ))] with n hn ⟨_, hpn_pos, _⟩ htn1
        have hlog_pos : 0 < Real.log (t n) := Real.log_pos htn1
        simp only [Function.comp_apply,
          Real.norm_of_nonneg
            (div_nonneg (tailProb_nonneg μ _ _) (Real.rpow_nonneg hlog_pos.le κ))] at hn
        have hnum : |μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} - ρ * PZ (t n)| ≤
            Kd * (1 / Real.log (t n) ^ κ) * PZ (t n) := by
          calc |μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω} - ρ * PZ (t n)|
              ≤ Cd * (PZ (t n) / Real.log (t n) ^ κ) := hn
            _ ≤ Kd * (PZ (t n) / Real.log (t n) ^ κ) :=
                mul_le_mul_of_nonneg_right (le_max_left Cd 0) (by positivity)
            _ = Kd * (1 / Real.log (t n) ^ κ) * PZ (t n) := by ring
        have habs_le : |d n - ρ| ≤ Kd * (1 / Real.log (t n) ^ κ) := by
          dsimp only [d]
          rw [div_sub' hpn_pos.ne', mul_comm (PZ (t n)) ρ, abs_div, abs_of_pos hpn_pos,
            div_le_iff₀ hpn_pos]
          exact hnum
        exact (abs_le.mp habs_le).2
    simpa using hdiff_zero.add (tendsto_const_nhds (x := ρ))
  let W : ℕ → Ω → ℝ := fun n ω ↦ rhoHat X Y t s n ω - d n
  have hW_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_forall_lpNorm_isBigO_rpow_neg hη_pos fun k hk2 ↦ ?_
    refine ⟨Eventually.of_forall fun n ↦ memLp_rhoHat_sub t s n (d n) (ENNReal.ofReal k) hA1, ?_⟩
    have hk2' : 2 ≤ 2 * k := by linarith
    obtain ⟨C₁, hC₁_ev⟩ := (inv_pHat_indicator_lpNorm_isBigO_one hA1 hA2 hst' hk2').bound
    obtain ⟨C₂, hC₂_ev⟩ := (inv_pHat_indicator_sub_one_isBigO hA1 hA2 hst' hk2).bound
    let K₁ : ℝ := max C₁ 0
    let K₂ : ℝ := max C₂ 0
    let M : ℝ := K₁ * burkholderIndicatorConst (2 * k) + (ρ + 1) * K₂
    have hrate : (fun n : ℕ ↦ lpNorm (W n) (ENNReal.ofReal k) μ) =O[atTop]
        (fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ)) + 1 / (PZ (t n) * Real.sqrt (n : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound M ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ), hPZ_ge, hC₁_ev, hC₂_ev,
        ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2),
        hd_tendsto.eventually (Metric.ball_mem_nhds ρ zero_lt_one)] with
        n hn1 ⟨hsn, _⟩ h1 h2 ⟨_, hpn_pos, _⟩ hd_ball
      have hd_abs : |d n| ≤ ρ + 1 := by
        rw [Real.dist_eq] at hd_ball
        linarith [abs_sub_abs_le_abs_sub (d n) ρ, abs_of_nonneg hρ_nn]
      let pn : ℝ := PZ (t n)
      let rq : ℝ := μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω}
      let Φ : Ω → ℝ := fun ω ↦ (pn / pHat X Y n (t n) ω) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω
      let Ψ₀ : Ω → ℝ := fun ω ↦ (qHat X Y n (t n) ω - rq) / pn
      have hΦ_meas : Measurable Φ := by
        have hp := measurable_pHat (n := n)
          (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
          (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)
        exact (measurable_const.div hp).mul
          (measurable_const.indicator (measurableSet_le measurable_const hp))
      have hΦ_bdd : ∀ ω, |Φ ω| ≤ pn / s n := fun ω ↦ by
        dsimp only [Φ]
        by_cases hge : s n ≤ pHat X Y n (t n) ω
        · rw [Set.indicator_of_mem hge, Pi.one_apply, mul_one, abs_div,
            abs_of_pos hpn_pos, abs_of_pos (hsn.trans_le hge)]
          exact div_le_div_of_nonneg_left hpn_pos.le hsn hge
        · rw [Set.indicator_of_notMem hge, mul_zero, abs_zero]; positivity
      have hmem_Φ : MemLp Φ (ENNReal.ofReal (2 * k)) μ :=
        memLp_of_measurable_of_bound hΦ_meas hΦ_bdd
      have hΨ₀_meas : Measurable Ψ₀ :=
        ((measurable_qHat (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
          (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)).sub measurable_const).div
          measurable_const
      have hΨ₀_bdd : ∀ ω, |Ψ₀ ω| ≤ 2 / pn := fun ω ↦ by
        dsimp only [Ψ₀]; rw [abs_div, abs_of_pos hpn_pos]
        refine div_le_div_of_nonneg_right ?_ hpn_pos.le
        have hq0 := qHat_nonneg X Y n (t n) ω; have hq1 := qHat_le_one X Y n (t n) ω
        have hrq0 : 0 ≤ rq := measureReal_nonneg; have hrq1 : rq ≤ 1 := measureReal_le_one
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hmem_Ψ₀ : MemLp Ψ₀ (ENNReal.ofReal (2 * k)) μ :=
        memLp_of_measurable_of_bound hΨ₀_meas hΨ₀_bdd
      let pair : ℕ → Ω → ℝ × ℝ := fun i ω ↦ (X i ω, Y i ω)
      let A_q : Set (ℝ × ℝ) := {p : ℝ × ℝ | t n ≤ p.1 ∧ p.1 ≤ p.2}
      have hAq_meas : MeasurableSet A_q :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst measurable_snd)
      have hq_emp : qHat X Y n (t n) = empiricalIndicator pair A_q n := by
        ext ω
        simp only [qHat_apply, empiricalIndicator_apply, uncensoredIndicator_apply,
          censoredSample_apply, pair, A_q, le_min_iff]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : X i ω ≤ Y i ω <;> by_cases h2 : t n ≤ X i ω <;> by_cases h3 : t n ≤ Y i ω <;>
          simp [h1, h2, h3]; linarith
      let emb : Finset.Icc 1 n → {j : ℕ // 1 ≤ j} := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
      have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
      have hbdg_q := lpNorm_empiricalIndicator_sub_le (K := pair) (A := A_q) hAq_meas hn1 hk2'
        (fun i hi ↦ (hA1.measurable_X (Finset.mem_Icc.mp hi).1).prodMk
          (hA1.measurable_Y (Finset.mem_Icc.mp hi).1))
        (hA1.iIndepFun_pair.precomp hemb_inj)
        (fun i hi ↦ hA1.identDistrib_pair (Finset.mem_Icc.mp hi).1)
      rw [← hq_emp] at hbdg_q
      have hrq_rpow : (rq * (1 - rq)) ^ (1 / (2 * k)) ≤ 1 :=
        Real.rpow_le_one (mul_nonneg measureReal_nonneg (sub_nonneg.mpr measureReal_le_one))
          (by nlinarith [show (0 : ℝ) ≤ rq from measureReal_nonneg,
            show rq ≤ 1 from measureReal_le_one]) (by positivity)
      have hΨ₀_norm : lpNorm Ψ₀ (ENNReal.ofReal (2 * k)) μ ≤
          burkholderIndicatorConst (2 * k) / (pn * Real.sqrt (n : ℝ)) := by
        have hΨ₀_eq : Ψ₀ = fun ω ↦ (1 / pn) * (qHat X Y n (t n) ω - rq) := by
          ext ω; dsimp only [Ψ₀]; ring
        rw [hΨ₀_eq, lpNorm_const_mul_eq (by positivity)]
        calc (1 / pn) * lpNorm (fun ω ↦ qHat X Y n (t n) ω - rq) (ENNReal.ofReal (2 * k)) μ
            ≤ (1 / pn) * (burkholderIndicatorConst (2 * k) *
                (rq * (1 - rq)) ^ (1 / (2 * k)) / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hbdg_q (by positivity)
          _ ≤ (1 / pn) * (burkholderIndicatorConst (2 * k) / Real.sqrt (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_of_le_one_right (burkholderIndicatorConst_pos (by linarith)).le hrq_rpow)
                (Real.sqrt_nonneg _)) (by positivity)
          _ = burkholderIndicatorConst (2 * k) / (pn * Real.sqrt (n : ℝ)) := by ring
      have hW_split : W n = (fun ω ↦ Ψ₀ ω * Φ ω) + fun ω ↦ d n * (Φ ω - 1) := by
        ext ω; dsimp only [W, Ψ₀, Φ, d, rq, Pi.add_apply]; rw [rhoHat_apply]
        calc qHat X Y n (t n) ω / pHat X Y n (t n) ω *
              {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - rq / pn
            = (qHat X Y n (t n) ω / pn) *
                (pn / pHat X Y n (t n) ω * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) -
              rq / pn := by
                rw [← mul_assoc (qHat X Y n (t n) ω / pn),
                  div_mul_div_cancel₀ (show pn ≠ 0 from hpn_pos.ne')]
          _ = ((qHat X Y n (t n) ω - rq) / pn) *
                (pn / pHat X Y n (t n) ω * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) +
              (rq / pn) *
                (pn / pHat X Y n (t n) ω * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) := by
                ring
      have hmem1 : MemLp (fun ω ↦ Ψ₀ ω * Φ ω) (ENNReal.ofReal k) μ :=
        memLp_mul_of_memLp_two_mul' (by linarith) hmem_Ψ₀ hmem_Φ
      have hmem2 : MemLp (fun ω ↦ d n * (Φ ω - 1)) (ENNReal.ofReal k) μ :=
        memLp_of_measurable_of_bound ((hΦ_meas.sub measurable_const).const_mul (d n))
          (C := |d n| * (pn / s n + 1)) fun ω ↦ by
          rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith [abs_sub (Φ ω) (1 : ℝ), abs_one (α := ℝ), hΦ_bdd ω]
      rw [Real.norm_of_nonneg lpNorm_nonneg, norm_one, mul_one] at h1
      rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)] at h2
      rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity), hW_split]
      have hΦ_le : lpNorm Φ (ENNReal.ofReal (2 * k)) μ ≤ K₁ := h1.trans (le_max_left C₁ 0)
      have hΦ1_le : lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ ≤
          K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ))) :=
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
      calc lpNorm ((fun ω ↦ Ψ₀ ω * Φ ω) + fun ω ↦ d n * (Φ ω - 1)) (ENNReal.ofReal k) μ
          ≤ lpNorm (fun ω ↦ Ψ₀ ω * Φ ω) (ENNReal.ofReal k) μ +
              lpNorm (fun ω ↦ d n * (Φ ω - 1)) (ENNReal.ofReal k) μ :=
            lpNorm_add_le' hmem1 hmem2 (ENNReal.one_le_ofReal.mpr (by linarith))
        _ ≤ lpNorm Ψ₀ (ENNReal.ofReal (2 * k)) μ * lpNorm Φ (ENNReal.ofReal (2 * k)) μ +
              |d n| * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ := by
            refine add_le_add (lpNorm_mul_le_lpNorm_two_mul' (by linarith) hmem_Ψ₀ hmem_Φ) ?_
            have hpull : lpNorm (fun ω ↦ d n * (Φ ω - 1)) (ENNReal.ofReal k) μ =
                |d n| * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ := by
              change lpNorm ((d n) • fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ =
                |d n| * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ
              rw [lpNorm_const_smul]; simp
            rw [hpull]
        _ ≤ (burkholderIndicatorConst (2 * k) / (pn * Real.sqrt (n : ℝ))) * K₁ +
              (ρ + 1) * (K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ)))) :=
            add_le_add
              (mul_le_mul hΨ₀_norm hΦ_le lpNorm_nonneg
                (div_nonneg (burkholderIndicatorConst_pos (by linarith)).le
                  (mul_nonneg hpn_pos.le (Real.sqrt_nonneg _))))
              (mul_le_mul hd_abs hΦ1_le lpNorm_nonneg (by positivity))
        _ ≤ M * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ))) := by
            dsimp only [M]
            have ha : 0 ≤ 1 / (s n * Real.sqrt (n : ℝ)) := by positivity
            have hb : 0 ≤ 1 / (pn * Real.sqrt (n : ℝ)) := by positivity
            have hK1 : 0 ≤ K₁ := le_max_right C₁ 0; have hK2 : 0 ≤ K₂ := le_max_right C₂ 0
            have hB : 0 ≤ burkholderIndicatorConst (2 * k) :=
              (burkholderIndicatorConst_pos (by linarith)).le
            nlinarith [mul_nonneg hK1 hB, mul_nonneg (by positivity : 0 ≤ ρ + 1) hK2,
              show burkholderIndicatorConst (2 * k) / (pn * Real.sqrt (n : ℝ)) =
                burkholderIndicatorConst (2 * k) * (1 / (pn * Real.sqrt (n : ℝ))) by ring]
    exact hrate.trans (by dsimp only [PZ]; exact hs_b.add hPZ_b)
  filter_upwards [hW_ae] with ω hWω
  have hsum := hWω.add hd_tendsto
  simp only [zero_add, W, sub_add_cancel] at hsum
  exact hsum

/-- **Almost sure consistency of $\widehat{\zeta}_n$ (Theorem 6)**: under `AssumptionA1`,
`AssumptionA2`, `AssumptionA3`, and `ConditionSTA3 t s γ0`,
$\widehat{\zeta}_n \to \gamma_Z$ $\mu$-almost surely. -/
theorem ae_tendsto_zetaHat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ zetaHat X Y t s n ω) atTop (𝓝 (gammaZ γX γY)) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let γZ : ℝ := gammaZ γX γY
  have hγZ_pos : 0 < γZ := gammaZ_pos hA1.γX_pos hA1.γY_pos
  let PZ : ℝ → ℝ := tailProb μ (censoredSample X Y 1)
  have hst' : ConditionST γX γY t s := conditionST_iff.mpr (Or.inl ⟨γ0, hA3, hst⟩)
  obtain ⟨η, hη_pos, ht_lim, hPZ_ge, hs_b, hPZ_b, -, hη_b⟩ :=
    conditionSTA3_tail_bounds hA1 hA2 hA3 hst
  let e : ℕ → ℝ := fun n ↦ (∫ y in Set.Ioi (t n), PZ y / y) / PZ (t n)
  have he_tendsto : Tendsto e atTop (𝓝 γZ) := by
    obtain ⟨Ce, hCe_ev⟩ :=
      ((integral_Ioi_tailProb_div_sub_gammaZ_isBigO hA1 hA2).comp_tendsto ht_lim).bound
    let Ke : ℝ := max Ce 0
    have hKe_nn : 0 ≤ Ke := le_max_right Ce 0
    have hdiff_zero : Tendsto (fun n : ℕ ↦ e n - γZ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ -(Ke * (1 / Real.log (t n) ^ κ)))
        (h := fun n : ℕ ↦ Ke * (1 / Real.log (t n) ^ κ))
        (by simpa using (tendsto_one_div_log_rpow_zero ht_lim hA2.κ_pos).const_mul (-Ke))
        (by simpa using (tendsto_one_div_log_rpow_zero ht_lim hA2.κ_pos).const_mul Ke) ?_ ?_
      · filter_upwards [hCe_ev, ht_lim.eventually (eventually_gt_atTop (1 : ℝ))] with n hn htn1
        have hlog_pos : 0 < Real.log (t n) := Real.log_pos htn1
        simp only [Function.comp_apply, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hlog_pos κ))] at hn
        have habs_le : |e n - γZ| ≤ Ke * (1 / Real.log (t n) ^ κ) := by
          have he_eq : e n - γZ =
              (1 / PZ (t n)) * (∫ y in Set.Ioi (t n), PZ y / y) - γZ := by
            dsimp only [e]; ring
          rw [he_eq]
          exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left Ce 0) (by positivity))
        exact (abs_le.mp habs_le).1
      · filter_upwards [hCe_ev, ht_lim.eventually (eventually_gt_atTop (1 : ℝ))] with n hn htn1
        have hlog_pos : 0 < Real.log (t n) := Real.log_pos htn1
        simp only [Function.comp_apply, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hlog_pos κ))] at hn
        have habs_le : |e n - γZ| ≤ Ke * (1 / Real.log (t n) ^ κ) := by
          have he_eq : e n - γZ =
              (1 / PZ (t n)) * (∫ y in Set.Ioi (t n), PZ y / y) - γZ := by
            dsimp only [e]; ring
          rw [he_eq]
          exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left Ce 0) (by positivity))
        exact (abs_le.mp habs_le).2
    simpa using hdiff_zero.add (tendsto_const_nhds (x := γZ))
  let W : ℕ → Ω → ℝ := fun n ω ↦ zetaHat X Y t s n ω - e n
  have hW_ae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ W n ω) atTop (𝓝 0) := by
    refine ae_tendsto_zero_of_forall_lpNorm_isBigO_rpow_neg hη_pos fun k hk2 ↦ ?_
    have hk2' : 2 ≤ 2 * k := by linarith
    refine ⟨?_, ?_⟩
    · filter_upwards [memLp_zetaHat_sub hA1 hA2 hst' hk2] with n hn
      have heq : W n = (fun ω ↦ zetaHat X Y t s n ω - γZ) + fun _ : Ω ↦ (γZ - e n) := by
        ext ω; dsimp only [W, γZ, Pi.add_apply]; ring
      rw [heq]; exact hn.add (memLp_const _)
    · obtain ⟨C₁, hC₁_ev⟩ := (inv_pHat_indicator_lpNorm_isBigO_one hA1 hA2 hst' hk2').bound
      obtain ⟨C₂, hC₂_ev⟩ := (inv_pHat_indicator_sub_one_isBigO hA1 hA2 hst' hk2).bound
      obtain ⟨C₃, hC₃_ev⟩ := (lpNorm_integral_Ioi_pHat_sub_isBigO hA1 hA2 ht_lim hk2).bound
      let K₁ : ℝ := max C₁ 0; let K₂ : ℝ := max C₂ 0; let K₃ : ℝ := max C₃ 0
      let M : ℝ := K₁ * K₃ + (γZ + 1) * K₂
      have hrate : (fun n : ℕ ↦ lpNorm (W n) (ENNReal.ofReal k) μ) =O[atTop]
          (fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ)) + 1 / (PZ (t n) * Real.sqrt (n : ℝ))) := by
        refine Asymptotics.IsBigO.of_bound M ?_
        filter_upwards [eventually_ge_atTop (1 : ℕ), hPZ_ge, hC₁_ev, hC₂_ev, hC₃_ev,
          ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2),
          ht_lim.eventually (eventually_gt_atTop (1 : ℝ)),
          memLp_zetaHat_sub hA1 hA2 hst' hk2',
          he_tendsto.eventually (Metric.ball_mem_nhds γZ zero_lt_one)] with
          n hn1 ⟨hsn, _⟩ h1 h2 h3 ⟨_, hpn_pos, _⟩ htn1 hmem_z2k he_ball
        have he_abs : |e n| ≤ γZ + 1 := by
          rw [Real.dist_eq] at he_ball
          linarith [abs_sub_abs_le_abs_sub (e n) γZ, abs_of_pos hγZ_pos]
        have htn_pos : 0 < t n := zero_lt_one.trans htn1
        let pn : ℝ := PZ (t n)
        let E : ℝ := ∫ y in Set.Ioi (t n), PZ y / y
        let Φ : Ω → ℝ := fun ω ↦ (pn / pHat X Y n (t n) ω) *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω
        let Ψ₁ : Ω → ℝ := fun ω ↦ ((∫ y in Set.Ioi (t n), pHat X Y n y ω / y) - E) / pn
        have hΦ_meas : Measurable Φ := by
          have hp := measurable_pHat (n := n)
            (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
            (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)
          exact (measurable_const.div hp).mul
            (measurable_const.indicator (measurableSet_le measurable_const hp))
        have hΦ_bdd : ∀ ω, |Φ ω| ≤ pn / s n := fun ω ↦ by
          dsimp only [Φ]
          by_cases hge : s n ≤ pHat X Y n (t n) ω
          · rw [Set.indicator_of_mem hge, Pi.one_apply, mul_one, abs_div,
              abs_of_pos hpn_pos, abs_of_pos (hsn.trans_le hge)]
            exact div_le_div_of_nonneg_left hpn_pos.le hsn hge
          · rw [Set.indicator_of_notMem hge, mul_zero, abs_zero]; positivity
        have hmem_Φ : MemLp Φ (ENNReal.ofReal (2 * k)) μ :=
          memLp_of_measurable_of_bound hΦ_meas hΦ_bdd
        have hJ_meas : Measurable (fun ω ↦ ∫ y in Set.Ioi (t n), pHat X Y n y ω / y) := by
          have hjoint : Measurable (Function.uncurry fun y (ω : Ω) ↦ pHat X Y n y ω / y) :=
            (measurable_uncurry_pHat
              (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
              (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1)).div measurable_fst
          exact (hjoint.stronglyMeasurable.integral_prod_left
            (μ := volume.restrict (Set.Ioi (t n)))).measurable
        have hΨ₁_meas : Measurable Ψ₁ := (hJ_meas.sub measurable_const).div measurable_const
        have hmem_Ψ₁ : MemLp Ψ₁ (ENNReal.ofReal (2 * k)) μ := by
          have hJ_mem : MemLp (fun ω ↦ ∫ y in Set.Ioi (t n), pHat X Y n y ω / y)
              (ENNReal.ofReal (2 * k)) μ := by
            have hz_raw : MemLp (zetaHat X Y t s n) (ENNReal.ofReal (2 * k)) μ := by
              convert hmem_z2k.add (memLp_const γZ) using 1
              ext ω; dsimp only [Pi.add_apply, γZ]; ring
            have hJ_bdd : ∀ ω, |∫ y in Set.Ioi (t n), pHat X Y n y ω / y| ≤
                (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
                  Real.log (max (censoredSample X Y i ω) (t n) / t n) := fun ω ↦ by
              rw [integral_Ioi_pHat_div X Y n htn_pos ω]
              have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 n,
                  Real.log (censoredSample X Y i ω / t n) *
                    {ω' | t n ≤ censoredSample X Y i ω'}.indicator 1 ω := by
                refine Finset.sum_nonneg fun i _ ↦ ?_
                by_cases hzi : t n ≤ censoredSample X Y i ω
                · rw [Set.indicator_of_mem hzi, Pi.one_apply, mul_one]
                  exact Real.log_nonneg ((one_le_div htn_pos).mpr hzi)
                · rw [Set.indicator_of_notMem hzi, mul_zero]
              rw [abs_of_nonneg (mul_nonneg (by positivity) hnn)]
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              by_cases hzi : t n ≤ censoredSample X Y i ω
              · rw [Set.indicator_of_mem hzi, Pi.one_apply, mul_one, max_eq_left hzi]
              · rw [Set.indicator_of_notMem hzi, mul_zero, max_eq_right (le_of_not_ge hzi),
                  div_self htn_pos.ne', Real.log_one]
            have hαZ_pos : 0 < 1 / γZ := one_div_pos.mpr hγZ_pos
            obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (show ∀ᶠ y in atTop,
                PZ y ≤ y ^ (-(1 / (2 * gammaZ γX γY))) by
              filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
                hA2.conditionA2_mul.eventually_rpow_neg_le_le_rpow (half_pos hαZ_pos),
                eventually_gt_atTop (0 : ℝ)] with y hPZ hL_env hy_pos
              calc PZ y = LX y * LY y * y ^ (-1 / gammaZ γX γY) := hPZ
                _ ≤ y ^ ((1 / γZ) / 2) * y ^ (-(1 / γZ)) := by
                    rw [neg_div]; exact mul_le_mul_of_nonneg_right hL_env.2
                      (Real.rpow_nonneg hy_pos.le _)
                _ = y ^ (-(1 / (2 * gammaZ γX γY))) := by
                    rw [← Real.rpow_add hy_pos]; dsimp only [γZ]; congr 1; ring)
            -- Directly compare `J` against `zetaHat` on `{pHat ≥ s n}` or use `memLp_log_max_div`
            -- Notice `t n` may be `< T₀`, so bound `PZ y ≤ 1` on `(t n, max T₀ (t n)]` and
            -- `PZ y ≤ y ^ (-(1 / (2 * γZ)))` for `y ≥ max T₀ (t n)`:
            have hT₁ : ∀ y ≥ max T₀ (t n), PZ y ≤ y ^ (-(1 / (2 * gammaZ γX γY))) := fun y hy ↦
              hT₀ y ((le_max_left _ _).trans hy)
            have hterm_mem : ∀ i ∈ Finset.Icc 1 n,
                MemLp (fun ω ↦ Real.log (max (censoredSample X Y i ω) (max T₀ (t n)) /
                  max T₀ (t n))) (ENNReal.ofReal (2 * k)) μ := fun i hi ↦
              memLp_log_max_div hA1 (Finset.mem_Icc.mp hi).1 hk2'
                (lt_of_lt_of_le htn1 (le_max_right _ _)) hT₁
            have hM_pos : 0 < max T₀ (t n) := lt_of_lt_of_le htn_pos (le_max_right _ _)
            have hlog_shift : ∀ i ∈ Finset.Icc 1 n,
                MemLp (fun ω ↦ Real.log (max (censoredSample X Y i ω) (t n) / t n))
                  (ENNReal.ofReal (2 * k)) μ := fun i hi ↦ by
              have hmeas_i :
                  Measurable (fun ω ↦ Real.log (max (censoredSample X Y i ω) (t n) / t n)) :=
                Real.measurable_log.comp
                  (((measurable_censoredSample (hA1.measurable_X (Finset.mem_Icc.mp hi).1)
                    (hA1.measurable_Y (Finset.mem_Icc.mp hi).1)).max measurable_const).div
                    measurable_const)
              refine ((hterm_mem i hi).add (memLp_const
                (Real.log (max T₀ (t n) / t n)))).mono' hmeas_i.aestronglyMeasurable
                (.of_forall fun ω ↦ ?_)
              have h1_nn : 0 ≤ Real.log (max (censoredSample X Y i ω) (t n) / t n) :=
                Real.log_nonneg ((one_le_div htn_pos).mpr (le_max_right _ _))
              have h2_nn : 0 ≤ Real.log (max (censoredSample X Y i ω) (max T₀ (t n)) /
                  max T₀ (t n)) :=
                Real.log_nonneg ((one_le_div hM_pos).mpr (le_max_right _ _))
              have h3_nn : 0 ≤ Real.log (max T₀ (t n) / t n) :=
                Real.log_nonneg ((one_le_div htn_pos).mpr (le_max_right _ _))
              simp only [Pi.add_apply]
              rw [Real.norm_of_nonneg h1_nn,
                ← Real.log_mul (div_pos (lt_of_lt_of_le hM_pos (le_max_right _ _)) hM_pos).ne'
                  (div_pos hM_pos htn_pos).ne']
              refine Real.log_le_log
                (div_pos (lt_of_lt_of_le htn_pos (le_max_right _ _)) htn_pos) ?_
              rw [div_mul_div_cancel₀ hM_pos.ne']
              exact div_le_div_of_nonneg_right
                (max_le_max_left _ (le_max_right _ _)) htn_pos.le
            exact ((memLp_finsetSum (Finset.Icc 1 n) hlog_shift).const_mul (1 / (n : ℝ))).mono'
              hJ_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs]; exact hJ_bdd ω)
          exact (hJ_mem.sub (memLp_const E)).const_mul (1 / pn) |>.mono
            hΨ₁_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
              dsimp only [Ψ₁, Pi.sub_apply]
              rw [Real.norm_eq_abs, Real.norm_eq_abs, one_div_mul_eq_div])
        have hPZ_int : IntegrableOn (fun y : ℝ ↦ PZ y / y) (Set.Ioi (t n)) volume := by
          let αZ : ℝ := 1 / γZ
          have hαZ_pos : 0 < αZ := one_div_pos.mpr hγZ_pos
          obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (show ∀ᶠ y in atTop,
              PZ y ≤ y ^ (-(αZ / 2)) by
            filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
              hA2.conditionA2_mul.eventually_rpow_neg_le_le_rpow (half_pos hαZ_pos),
              eventually_gt_atTop (0 : ℝ)] with y hPZ hL_env hy_pos
            calc PZ y = LX y * LY y * y ^ (-1 / gammaZ γX γY) := hPZ
              _ ≤ y ^ (αZ / 2) * y ^ (-αZ) := by
                  rw [neg_div]; exact mul_le_mul_of_nonneg_right hL_env.2
                    (Real.rpow_nonneg hy_pos.le _)
              _ = y ^ (-(αZ / 2)) := by rw [← Real.rpow_add hy_pos]; congr 1; ring)
          have hdom : IntegrableOn (fun y : ℝ ↦ max 1 (T₀ ^ (αZ / 2)) * y ^ (-(αZ / 2 + 1)))
              (Set.Ioi (t n)) volume :=
            (integrableOn_Ioi_rpow_of_lt (by linarith : -(αZ / 2 + 1) < -1) htn_pos).const_mul _
          refine hdom.mono' ((measurable_tailProb μ (censoredSample X Y 1)).div
            measurable_id).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : t n < y)
          have hy_pos : 0 < y := htn_pos.trans hy
          rw [Real.norm_of_nonneg (div_nonneg (tailProb_nonneg μ _ y) hy_pos.le)]
          have hPZy_bound : PZ y ≤ max 1 (T₀ ^ (αZ / 2)) * y ^ (-(αZ / 2)) := by
            by_cases hle : T₀ ≤ y
            · calc PZ y ≤ y ^ (-(αZ / 2)) := hT₀ y hle
                _ = 1 * y ^ (-(αZ / 2)) := (one_mul _).symm
                _ ≤ max 1 (T₀ ^ (αZ / 2)) * y ^ (-(αZ / 2)) :=
                    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy_pos.le _)
            · push Not at hle
              have hT₀_pos : 0 < T₀ := hy_pos.trans hle
              calc PZ y ≤ 1 := tailProb_le_one μ _ y
                _ = T₀ ^ (αZ / 2) * T₀ ^ (-(αZ / 2)) := by
                    rw [← Real.rpow_add hT₀_pos, add_neg_cancel, Real.rpow_zero]
                _ ≤ max 1 (T₀ ^ (αZ / 2)) * y ^ (-(αZ / 2)) :=
                    mul_le_mul (le_max_right _ _)
                      (Real.rpow_le_rpow_of_nonpos hy_pos hle.le
                        (neg_nonpos.mpr (half_pos hαZ_pos).le))
                      (Real.rpow_nonneg hT₀_pos.le _) (le_trans zero_le_one (le_max_left _ _))
          calc PZ y / y ≤ (max 1 (T₀ ^ (αZ / 2)) * y ^ (-(αZ / 2))) / y :=
                div_le_div_of_nonneg_right hPZy_bound hy_pos.le
            _ = max 1 (T₀ ^ (αZ / 2)) * y ^ (-(αZ / 2 + 1)) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one y, mul_assoc, ← Real.rpow_add hy_pos]
                congr 2; ring
        have hΨ₁_eq : Ψ₁ = fun ω ↦ (1 / pn) *
            ∫ y in Set.Ioi (t n), (pHat X Y n y ω - PZ y) / y := by
          ext ω; dsimp only [Ψ₁, E]
          rw [← integral_sub (integrableOn_Ioi_pHat_div X Y n htn_pos ω) hPZ_int,
            one_div_mul_eq_div]
          congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
        rw [Real.norm_of_nonneg lpNorm_nonneg, norm_one, mul_one] at h1
        rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)] at h2
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) lpNorm_nonneg),
          Real.norm_of_nonneg (by positivity)] at h3
        have hΨ₁_norm : lpNorm Ψ₁ (ENNReal.ofReal (2 * k)) μ ≤
            K₃ * (1 / (pn * Real.sqrt (n : ℝ))) := by
          rw [hΨ₁_eq, lpNorm_const_mul_eq (by positivity)]
          exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left C₃ 0) (by positivity))
        have hW_split : W n = (fun ω ↦ Ψ₁ ω * Φ ω) + fun ω ↦ e n * (Φ ω - 1) := by
          ext ω; dsimp only [W, Ψ₁, Φ, e, E, Pi.add_apply]
          rw [zetaHat_apply, one_div_mul_eq_div]; dsimp only [pn]
          calc (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / pHat X Y n (t n) ω *
                {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω -
              (∫ y in Set.Ioi (t n), PZ y / y) / PZ (t n)
              = ((∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / PZ (t n)) *
                  (PZ (t n) / pHat X Y n (t n) ω *
                    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) -
                (∫ y in Set.Ioi (t n), PZ y / y) / PZ (t n) := by
                rw [← mul_assoc ((∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / PZ (t n)),
                  div_mul_div_cancel₀ (show PZ (t n) ≠ 0 from hpn_pos.ne')]
            _ = (((∫ y in Set.Ioi (t n), pHat X Y n y ω / y) -
                  ∫ y in Set.Ioi (t n), PZ y / y) / PZ (t n)) *
                  (PZ (t n) / pHat X Y n (t n) ω *
                    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) +
                ((∫ y in Set.Ioi (t n), PZ y / y) / PZ (t n)) *
                  (PZ (t n) / pHat X Y n (t n) ω *
                    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) := by
                ring
        have hmem1 : MemLp (fun ω ↦ Ψ₁ ω * Φ ω) (ENNReal.ofReal k) μ :=
          memLp_mul_of_memLp_two_mul' (by linarith) hmem_Ψ₁ hmem_Φ
        have hmem2 : MemLp (fun ω ↦ e n * (Φ ω - 1)) (ENNReal.ofReal k) μ :=
          memLp_of_measurable_of_bound ((hΦ_meas.sub measurable_const).const_mul (e n))
            (C := |e n| * (pn / s n + 1)) fun ω ↦ by
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            linarith [abs_sub (Φ ω) (1 : ℝ), abs_one (α := ℝ), hΦ_bdd ω]
        have hΦ_le : lpNorm Φ (ENNReal.ofReal (2 * k)) μ ≤ K₁ := h1.trans (le_max_left C₁ 0)
        have hΦ1_le : lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ ≤
            K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ))) :=
          h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
        rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity), hW_split]
        calc lpNorm ((fun ω ↦ Ψ₁ ω * Φ ω) + fun ω ↦ e n * (Φ ω - 1)) (ENNReal.ofReal k) μ
            ≤ lpNorm (fun ω ↦ Ψ₁ ω * Φ ω) (ENNReal.ofReal k) μ +
                lpNorm (fun ω ↦ e n * (Φ ω - 1)) (ENNReal.ofReal k) μ :=
              lpNorm_add_le' hmem1 hmem2 (ENNReal.one_le_ofReal.mpr (by linarith))
          _ ≤ lpNorm Ψ₁ (ENNReal.ofReal (2 * k)) μ * lpNorm Φ (ENNReal.ofReal (2 * k)) μ +
                |e n| * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ := by
              refine add_le_add (lpNorm_mul_le_lpNorm_two_mul' (by linarith) hmem_Ψ₁ hmem_Φ) ?_
              have hpull : lpNorm (fun ω ↦ e n * (Φ ω - 1)) (ENNReal.ofReal k) μ =
                  |e n| * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ := by
                change lpNorm ((e n) • fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ =
                  |e n| * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal k) μ
                rw [lpNorm_const_smul]; simp
              rw [hpull]
          _ ≤ (K₃ * (1 / (pn * Real.sqrt (n : ℝ)))) * K₁ +
                (γZ + 1) * (K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ)))) :=
              add_le_add
                (mul_le_mul hΨ₁_norm hΦ_le lpNorm_nonneg (by positivity))
                (mul_le_mul he_abs hΦ1_le lpNorm_nonneg (by positivity))
          _ ≤ M * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ))) := by
              dsimp only [M]
              have ha : 0 ≤ 1 / (s n * Real.sqrt (n : ℝ)) := by positivity
              have hb : 0 ≤ 1 / (pn * Real.sqrt (n : ℝ)) := by positivity
              have hK1 : 0 ≤ K₁ := le_max_right C₁ 0; have hK2 : 0 ≤ K₂ := le_max_right C₂ 0
              have hK3 : 0 ≤ K₃ := le_max_right C₃ 0
              nlinarith [mul_nonneg hK1 hK3, mul_nonneg (by positivity : 0 ≤ γZ + 1) hK2]
      exact hrate.trans (by dsimp only [PZ]; exact hs_b.add hPZ_b)
  filter_upwards [hW_ae] with ω hWω
  have hsum := hWω.add he_tendsto
  simp only [zero_add, W, sub_add_cancel] at hsum
  exact hsum

/-- **Main Theorem 2 (Theorem 2 in `Draft_2_Tail_Index.tex`)**: under `AssumptionA1`,
`AssumptionA2`, `AssumptionA3`, and `ConditionSTA3 t s γ0`, with truncation threshold
$H_n = 1 / \log(\log n)$, the heavy-tail index estimator converges almost surely to $\gamma_X$:
$$\widehat{\gamma}_X = \frac{\widehat{\zeta}_n}{\widehat{\rho}_n}
  \mathbf{1}_{\widehat{\rho}_n \ge H_n} \xrightarrow{\text{a.s.}} \gamma_X.$$ -/
theorem ae_tendsto_tailIndexEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ tailIndexEstimator X Y t s n ω) atTop (𝓝 γX) := by
  let a : ℝ := gammaZ γX γY
  let b : ℝ := γY / (γX + γY)
  have hb_pos : 0 < b := div_pos hA1.γY_pos (add_pos hA1.γX_pos hA1.γY_pos)
  have hab : a / b = γX := by
    dsimp only [a, b]; rw [gammaZ_def]
    have hγX_ne : γX ≠ 0 := hA1.γX_pos.ne'
    have hγY_ne : γY ≠ 0 := hA1.γY_pos.ne'
    have hsum_ne : γX + γY ≠ 0 := (add_pos hA1.γX_pos hA1.γY_pos).ne'
    field_simp [hγX_ne, hγY_ne, hsum_ne]
  filter_upwards [ae_tendsto_rhoHat hA1 hA2 hA3 hst,
    ae_tendsto_zetaHat hA1 hA2 hA3 hst] with ω hρω hζω
  have hdiv : Tendsto (fun n : ℕ ↦ zetaHat X Y t s n ω / rhoHat X Y t s n ω)
      atTop (𝓝 γX) := hab ▸ hζω.div hρω hb_pos.ne'
  have hev_ge : ∀ᶠ n : ℕ in atTop, truncationThreshold n ≤ rhoHat X Y t s n ω := by
    have hρ_gt : ∀ᶠ n : ℕ in atTop, b / 2 < rhoHat X Y t s n ω :=
      hρω.eventually (eventually_gt_nhds (half_lt_self hb_pos))
    have hH_lt : ∀ᶠ n : ℕ in atTop, truncationThreshold n < b / 2 :=
      tendsto_truncationThreshold_zero.eventually (eventually_lt_nhds (half_pos hb_pos))
    filter_upwards [hρ_gt, hH_lt] with n h1 h2
    linarith
  refine hdiv.congr' ?_
  filter_upwards [hev_ge] with n hle
  rw [tailIndexEstimator_apply, Set.indicator_of_mem hle, Pi.one_apply, mul_one]

end MainTheoremAS

/-! ### 4. Concrete log-gamma instantiation (Table 2, Case 1) -/

section ConcreteInstantiation

/-- Both main convergence theorems (Theorem 1 in $L^{m/2}$ for every $m \ge 4$ and
Theorem 2 $\mu$-almost surely) hold unconditionally for the Table 2 Case 1
right-censored log-gamma product model (`γX = 2`, `γY = 2`, `βX = 6 / 5`, `βY = 7 / 5`). -/
theorem table2_case1_main_theorems :
    (∀ m : ℝ, 4 ≤ m →
      (fun n : ℕ ↦ lpNorm (fun ω ↦ tailIndexEstimator logGammaDataSeq logGammaCensorSeq
          (fun k : ℕ ↦ (k : ℝ) ^ (1 / 20 : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ (-3 / 10 : ℝ)) n ω - 2)
        (ENNReal.ofReal (m / 2)) (logGammaCensoredMeasure 2 2 (6 / 5) (7 / 5)))
        =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ (1 : ℝ))) ∧
    (∀ᵐ ω ∂(logGammaCensoredMeasure 2 2 (6 / 5) (7 / 5)),
      Tendsto (fun n : ℕ ↦ tailIndexEstimator logGammaDataSeq logGammaCensorSeq
        (fun k : ℕ ↦ (k : ℝ) ^ (1 / 20 : ℝ)) (fun k : ℕ ↦ (k : ℝ) ^ (-3 / 10 : ℝ)) n ω)
        atTop (𝓝 2)) := by
  obtain ⟨hA1, hA2, hA3, hst⟩ := table2_case1_assumptions
  exact ⟨fun m hm ↦ lpNorm_tailIndexEstimator_sub_isBigO hA1 hA2 hA3 hst hm,
    ae_tendsto_tailIndexEstimator hA1 hA2 hA3 hst⟩

end ConcreteInstantiation

end Papers.arxiv_1808_08320
