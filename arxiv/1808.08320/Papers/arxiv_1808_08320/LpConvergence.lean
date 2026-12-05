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

public import Papers.arxiv_1808_08320.MartingaleBound
public import Papers.arxiv_1808_08320.RegularVariationTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!
# $L^m$ Convergence of Truncated Ratio and Tail-Integral Statistics

Formalization of the $L^m$ ($m \ge 2$) convergence rates in Section 2 of
`Draft_2_Tail_Index.tex` (`arXiv:1808.08320v1`):

1. **Threshold-sequence lower bounds (Eq. (25))**: under `ConditionSTA3` (with `AssumptionA3`)
   and under `ConditionSTLog`, $P_Z(t(n)) \ge 2 s(n)$ eventually, with polynomial decay of
   $(s(n) \sqrt{n})^{-1}$ and $(P_Z(t(n)) \sqrt{n})^{-1}$ under `ConditionSTA3` and iterated-log
   decay under `ConditionSTLog`.
2. **Truncated reciprocal concentration (Eq. (26))**:
   $\|(P_Z(t(n)) / \widehat{p}(t(n))) \mathbf{1}_{\widehat{p}(t(n)) \ge s(n)} - 1\|_m =
   O((s(n) \sqrt{n})^{-1} + (P_Z(t(n)) \sqrt{n})^{-1})$ and uniform $L^m$-boundedness $O(1)$.
3. **$L^m$ convergence of $\widehat{\rho}$ (Theorem 3)**:
   $\|\widehat{\rho}_n - \gamma_Y / (\gamma_X + \gamma_Y)\|_m =
   O((s(n) \sqrt{n})^{-1} + (P_Z(t(n)) \sqrt{n})^{-1} + (\log t(n))^{-\kappa})$, specialized to
   $O((\log n)^{-\kappa})$ under `AssumptionA3` + `ConditionSTA3` and $O((\log \log n)^{-\kappa})$
   under `ConditionSTLog`.
4. **Tail-integral stochastic fluctuation (Eq. (42)) and $L^m$ convergence of
   $\widehat{\zeta}$ (Theorem 4)**:
   $P_Z(t(n))^{-1} \|\int_{t(n)}^\infty (\widehat{p}(y) - P_Z(y)) / y\,\mathrm{d}y\|_{2m} =
   O((P_Z(t(n)) \sqrt{n})^{-1})$ and
   $\|\widehat{\zeta}_n - \gamma_Z\|_m =
   O((s(n) \sqrt{n})^{-1} + (P_Z(t(n)) \sqrt{n})^{-1} + (\log t(n))^{-\kappa})$, together with the
   corresponding `ConditionSTA3` and `ConditionSTLog` rates.

## Main declarations

- `Papers.arxiv_1808_08320.inv_pHat_indicator_sub_one_lpNorm_le`,
  `Papers.arxiv_1808_08320.inv_pHat_indicator_sub_one_isBigO`,
  `Papers.arxiv_1808_08320.inv_pHat_indicator_lpNorm_isBigO_one`.
- `Papers.arxiv_1808_08320.lpNorm_rhoHat_sub_isBigO`,
  `Papers.arxiv_1808_08320.lpNorm_rhoHat_sub_isBigO_of_conditionSTA3`,
  `Papers.arxiv_1808_08320.lpNorm_rhoHat_sub_isBigO_of_conditionSTLog`.
- `Papers.arxiv_1808_08320.lpNorm_integral_Ioi_pHat_sub_isBigO`,
  `Papers.arxiv_1808_08320.lpNorm_zetaHat_sub_isBigO`,
  `Papers.arxiv_1808_08320.lpNorm_zetaHat_sub_isBigO_of_conditionSTA3`,
  `Papers.arxiv_1808_08320.lpNorm_zetaHat_sub_isBigO_of_conditionSTLog`.

## Source correspondence

Corresponds to Section 2 of `Draft_2_Tail_Index.tex` (`arXiv:1808.08320v1`):
- Eq. (25): `conditionSTA3_tail_bounds`, `conditionSTLog_tail_bounds`,
  `conditionST_tail_bounds`.
- Eq. (26): `inv_pHat_indicator_sub_one_lpNorm_le`,
  `inv_pHat_indicator_sub_one_isBigO`, `inv_pHat_indicator_lpNorm_isBigO_one`.
- Theorem 3: `lpNorm_rhoHat_sub_isBigO`, `lpNorm_rhoHat_sub_isBigO_of_conditionSTA3`,
  `lpNorm_rhoHat_sub_isBigO_of_conditionSTLog`.
- Eq. (42) and Theorem 4: `lpNorm_integral_Ioi_pHat_sub_isBigO`,
  `lpNorm_zetaHat_sub_isBigO`, `lpNorm_zetaHat_sub_isBigO_of_conditionSTA3`,
  `lpNorm_zetaHat_sub_isBigO_of_conditionSTLog`.
-/

public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_1808_08320

/-! ### 1. $L^p$ Cauchy–Schwarz, pointwise monotonicity, and threshold regime rates -/
section Helpers

private lemma eLpNorm_mul_le_eLpNorm_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal m) μ ≤
      eLpNorm f (ENNReal.ofReal (2 * m)) μ * eLpNorm g (ENNReal.ofReal (2 * m)) μ := by
  have hm2 : 0 < 2 * m := by linarith
  have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hm)
    ENNReal.ofReal_ne_top (hf.mul hg)
  have h2 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hm2)
    ENNReal.ofReal_ne_top hf
  have h3 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hm2)
    ENNReal.ofReal_ne_top hg
  change eLpNorm (f * g) (ENNReal.ofReal m) μ ≤
    eLpNorm f (ENNReal.ofReal (2 * m)) μ * eLpNorm g (ENNReal.ofReal (2 * m)) μ
  rw [h1, h2, h3, ENNReal.toReal_ofReal hm.le, ENNReal.toReal_ofReal hm2.le]
  have hprod : (fun ω ↦ ‖(f * g) ω‖ₑ ^ m) = fun ω ↦ ‖f ω‖ₑ ^ m * ‖g ω‖ₑ ^ m := by
    ext ω; simp only [Pi.mul_apply, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hm.le]
  rw [hprod]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (hf.eNorm.pow_const m) (hg.eNorm.pow_const m)
  have hexp : ∀ h : Ω → ℝ, (∫⁻ ω, (‖h ω‖ₑ ^ m) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      (∫⁻ ω, ‖h ω‖ₑ ^ (2 * m) ∂μ) ^ (1 / (2 : ℝ)) := fun h ↦ by
    congr 1; exact lintegral_congr fun ω ↦ by rw [← ENNReal.rpow_mul, mul_comm m 2]
  rw [hexp f, hexp g] at hholder
  calc (∫⁻ ω, ‖f ω‖ₑ ^ m * ‖g ω‖ₑ ^ m ∂μ) ^ (1 / m)
      ≤ ((∫⁻ ω, ‖f ω‖ₑ ^ (2 * m) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, ‖g ω‖ₑ ^ (2 * m) ∂μ) ^ (1 / (2 : ℝ))) ^ (1 / m) :=
        ENNReal.rpow_le_rpow hholder (by positivity)
    _ = (∫⁻ ω, ‖f ω‖ₑ ^ (2 * m) ∂μ) ^ (1 / (2 * m)) *
          (∫⁻ ω, ‖g ω‖ₑ ^ (2 * m) ∂μ) ^ (1 / (2 * m)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          show (1 / (2 : ℝ)) * (1 / m) = 1 / (2 * m) by ring]

private lemma memLp_mul_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : MemLp f (ENNReal.ofReal (2 * m)) μ) (hg : MemLp g (ENNReal.ofReal (2 * m)) μ) :
    MemLp (fun ω ↦ f ω * g ω) (ENNReal.ofReal m) μ :=
  memLp_iff.mpr (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_mul_le_eLpNorm_two_mul hm hf.aestronglyMeasurable hg.aestronglyMeasurable)))

private lemma lpNorm_mul_le_lpNorm_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hf : MemLp f (ENNReal.ofReal (2 * m)) μ) (hg : MemLp g (ENNReal.ofReal (2 * m)) μ) :
    lpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal m) μ ≤
      lpNorm f (ENNReal.ofReal (2 * m)) μ * lpNorm g (ENNReal.ofReal (2 * m)) μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_mul_le_eLpNorm_two_mul hm hf.aestronglyMeasurable hg.aestronglyMeasurable)

private lemma lpNorm_const_mul_eq' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) :
    lpNorm (fun ω ↦ c * f ω) p μ = c * lpNorm f p μ := by
  change lpNorm (c • f) p μ = c * lpNorm f p μ
  rw [lpNorm_const_smul]
  simp [abs_of_nonneg hc]

private lemma lpNorm_mono_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ)
    (hfg : ∀ᵐ ω ∂μ, |f ω| ≤ |g ω|) :
    lpNorm f p μ ≤ lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_mono_ae hf (hfg.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω))

private lemma lpNorm_add_le' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm (f + g) p μ ≤ lpNorm f p μ + lpNorm g p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp)

private lemma memLp_of_measurable_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {p : ℝ≥0∞} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) : MemLp f p μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)
/-- Eventually $P_Z(x) = L_X(x) L_Y(x) x^{-1/\gamma_Z} > 0$ and $P_Z$ is continuous at $x$. -/
lemma AssumptionA1.eventually_continuousAt_tailProb_censoredSample
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ}
    {γX γY κ : ℝ} (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ) :
    ∀ᶠ x in atTop,
      tailProb μ (censoredSample X Y 1) x = (LX x * LY x) * x ^ (-1 / gammaZ γX γY) ∧
        0 < tailProb μ (censoredSample X Y 1) x ∧
        ContinuousAt (tailProb μ (censoredSample X Y 1)) x := by
  have hLZ : ConditionA2 (fun x ↦ LX x * LY x) κ := hA2.conditionA2_mul
  have hev : ∀ᶠ x in atTop,
      tailProb μ (censoredSample X Y 1) x = (LX x * LY x) * x ^ (-1 / gammaZ γX γY) ∧
        DifferentiableAt ℝ (fun u ↦ LX u * LY u) x ∧ 0 < LX x * LY x ∧ 0 < x := by
    filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
      hLZ.eventually_differentiableAt, hLZ.eventually_pos, eventually_gt_atTop (0 : ℝ)]
      with x hPZ hd hp hx
    exact ⟨hPZ, hd, hp, hx⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  refine (eventually_gt_atTop T₀).mono fun x (hx : T₀ < x) ↦ ?_
  obtain ⟨hPZ, hd, hp, hx_pos⟩ := hT₀ x hx.le
  refine ⟨hPZ, ?_, ?_⟩
  · rw [hPZ]
    exact mul_pos hp (Real.rpow_pos_of_pos hx_pos _)
  · have hcont_rhs : ContinuousAt (fun u ↦ (LX u * LY u) * u ^ (-1 / gammaZ γX γY)) x :=
      hd.continuousAt.mul (continuousAt_id.rpow_const (Or.inl hx_pos.ne'))
    refine hcont_rhs.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with u (hu : T₀ < u)
    exact (hT₀ u hu.le).1

private lemma exp_exp_one_lt_thirty : Real.exp (Real.exp 1) < (30 : ℝ) := by
  have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he3 : Real.exp 3 < (2.72 : ℝ) ^ 3 := by
    calc Real.exp 3 = Real.exp (1 + 1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [Real.exp_add, Real.exp_add]
      _ < 2.72 * 2.72 * 2.72 := by gcongr
      _ = (2.72 : ℝ) ^ 3 := by ring
  have hmono : Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma rpow_neg_isBigO_inv_log_rpow {η κ : ℝ} (hη : 0 < η) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-η)) =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) := by
  have hlittle := (isLittleO_log_rpow_rpow_atTop κ hη).comp_tendsto tendsto_natCast_atTop_atTop
  obtain ⟨C₀, hC₀⟩ := hlittle.isBigO.bound
  let M : ℝ := max C₀ 0
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [hC₀, eventually_gt_atTop (1 : ℕ)] with n hCn hn1
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _)] at hCn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.norm_of_nonneg (by positivity)]
  have hCn' : Real.log (n : ℝ) ^ κ ≤ M * (n : ℝ) ^ η :=
    hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg hn_pos.le _))
  rw [Real.rpow_neg hn_pos.le, ← one_div]
  calc 1 / (n : ℝ) ^ η
      ≤ (M * (n : ℝ) ^ η / Real.log (n : ℝ) ^ κ) / (n : ℝ) ^ η :=
        div_le_div_of_nonneg_right
          ((le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)).mpr
            (by simpa only [one_mul] using hCn'))
          (Real.rpow_nonneg hn_pos.le _)
    _ = M * (1 / Real.log (n : ℝ) ^ κ) := by
        have hnη_ne : (n : ℝ) ^ η ≠ 0 := (Real.rpow_pos_of_pos hn_pos η).ne'
        field_simp [hnη_ne]

private lemma rpow_neg_isBigO_inv_log_log_rpow {η κ : ℝ} (hη : 0 < η) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-η)) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) := by
  obtain ⟨M, hM_ev⟩ := (rpow_neg_isBigO_inv_log_rpow (η := η) (κ := max κ 0) hη).bound
  refine Asymptotics.IsBigO.of_bound (max M 0) ?_
  filter_upwards [hM_ev, eventually_ge_atTop (30 : ℕ)] with n hMn hn30
  have hn30_r : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn30
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hexp_exp1_lt : Real.exp (Real.exp 1) < (n : ℝ) := by linarith [exp_exp_one_lt_thirty]
  have hlog_gt_e : Real.exp 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_exp1_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := (Real.exp_pos 1).trans hlog_gt_e
  have hloglog_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 1) hlog_gt_e
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hloglog_gt1
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.norm_of_nonneg (by positivity)] at hMn ⊢
  have hpow_le : Real.log (Real.log (n : ℝ)) ^ κ ≤ Real.log (n : ℝ) ^ max κ 0 := by
    calc Real.log (Real.log (n : ℝ)) ^ κ
        ≤ Real.log (Real.log (n : ℝ)) ^ max κ 0 :=
          Real.rpow_le_rpow_of_exponent_le hloglog_gt1.le (le_max_left κ 0)
      _ ≤ Real.log (n : ℝ) ^ max κ 0 :=
          Real.rpow_le_rpow hloglog_pos.le hloglog_le (le_max_right κ 0)
  have hinv_le : 1 / Real.log (n : ℝ) ^ max κ 0 ≤ 1 / Real.log (Real.log (n : ℝ)) ^ κ :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hloglog_pos κ) hpow_le
  calc (n : ℝ) ^ (-η)
      ≤ M * (1 / Real.log (n : ℝ) ^ max κ 0) := hMn
    _ ≤ max M 0 * (1 / Real.log (Real.log (n : ℝ)) ^ κ) :=
        mul_le_mul (le_max_left M 0) hinv_le (by positivity) (le_max_right M 0)
/-- Tail lower bounds and big-$O$ rate estimates for `(t, s)` under `ConditionSTA3 t s γ0`. -/
lemma conditionSTA3_tail_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) :
    ∃ η : ℝ, 0 < η ∧
      Tendsto t atTop atTop ∧
      (∀ᶠ n in atTop, 0 < s n ∧ 2 * s n ≤ tailProb μ (censoredSample X Y 1) (t n)) ∧
      ((fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ))) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-η)) ∧
      ((fun n : ℕ ↦ 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)))
        =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-η)) ∧
      ((fun n : ℕ ↦ 1 / Real.log (t n) ^ κ) =O[atTop] fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) ∧
      ((fun n : ℕ ↦ (n : ℝ) ^ (-η)) =O[atTop] fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) := by
  obtain ⟨β, c, hβ, _, hc_low, hc_high, ht_eq, hs_eq⟩ := conditionSTA3_iff.mp hst
  have hγ0 : 0 < γ0 := hA3.γ0_pos
  let ε : ℝ := (c - β / γ0) / (2 * β)
  have hε : 0 < ε := div_pos (sub_pos.mpr hc_low) (mul_pos two_pos hβ)
  let δ : ℝ := β * (1 / γ0 + ε)
  have hδ_lt_c : δ < c := by
    dsimp only [δ, ε]
    have h1 : β * (1 / γ0 + (c - β / γ0) / (2 * β)) = (β / γ0 + c) / 2 := by
      field_simp [hβ.ne', hγ0.ne']
      ring
    linarith
  let η : ℝ := (1 / 2 - c) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hc_high)
  have ht_lim : Tendsto t atTop atTop := hst.tendsto_t_atTop
  have hPZ_ge : ∀ᶠ n in atTop,
      2 * s n ≤ (n : ℝ) ^ (-δ) ∧ (n : ℝ) ^ (-δ) ≤ tailProb μ (censoredSample X Y 1) (t n) := by
    have hlow_ev := ht_lim.eventually
      (hA1.tailProb_censoredSample_eventually_ge_rpow_of_assumptionA3 hA2 hA3 hε)
    have h2_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (c - δ)) atTop atTop :=
      tendsto_natCast_rpow_atTop_iff.mpr (sub_pos.mpr hδ_lt_c)
    filter_upwards [ht_eq, hs_eq, hlow_ev, h2_lim.eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_gt_atTop (0 : ℕ)] with n htn hsn hPZ h2 hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
    refine ⟨?_, ?_⟩
    · rw [hsn]
      have hmul : 2 * (n : ℝ) ^ (-c) ≤ (n : ℝ) ^ (c - δ) * (n : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos, show c - δ + -c = -δ by ring] at hmul
      exact hmul
    · conv_lhs at hPZ => rw [htn]
      rw [← Real.rpow_mul hn_pos.le,
        show β * -(1 / γ0 + ε) = -δ by dsimp only [δ]; ring] at hPZ
      exact hPZ
  refine ⟨η, hη, ht_lim, ?_, ?_, ?_, ?_, rpow_neg_isBigO_inv_log_rpow hη⟩
  · filter_upwards [hst.eventually_s_pos, hPZ_ge] with n hsn hPZ
    exact ⟨hsn, hPZ.1.trans hPZ.2⟩
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hs_eq, eventually_ge_atTop (1 : ℕ)] with n hsn hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
    rw [hsn, Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, one_div, ← Real.rpow_neg hn_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [η]; linarith)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hPZ_ge, eventually_ge_atTop (1 : ℕ)] with n hPZ hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
    have hPZn_pos : 0 < tailProb μ (censoredSample X Y 1) (t n) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hPZ.2
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul]
    calc 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ))
        ≤ 1 / ((n : ℝ) ^ (-δ) * Real.sqrt (n : ℝ)) :=
          one_div_le_one_div_of_le
            (mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.sqrt_pos.mpr hn_pos))
            (mul_le_mul_of_nonneg_right hPZ.2 (Real.sqrt_nonneg _))
      _ = (n : ℝ) ^ (δ - 1 / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, one_div, ← Real.rpow_neg hn_pos.le]
          congr 1; ring
      _ ≤ (n : ℝ) ^ (-η) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [η]; linarith)
  · refine Asymptotics.IsBigO.of_bound (β ^ (-κ)) ?_
    filter_upwards [ht_eq, eventually_gt_atTop (1 : ℕ)] with n htn hn1
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    rw [htn, Real.log_rpow hn_pos, Real.mul_rpow hβ.le hlog_pos.le,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hβ.le, one_div, mul_inv]
    rw [one_div]

private lemma conditionSTLog_tail_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionSTLog t s) :
    Tendsto t atTop atTop ∧
      (∀ᶠ n in atTop, 0 < s n ∧ 2 * s n ≤ tailProb μ (censoredSample X Y 1) (t n)) ∧
      ((fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ)))
        =O[atTop] fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) ∧
      ((fun n : ℕ ↦ 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)))
        =O[atTop] fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) ∧
      ((fun n : ℕ ↦ 1 / Real.log (t n) ^ κ)
        =O[atTop] fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) := by
  obtain ⟨β, c, hβ, hc_pos, hc_high, ht_eq, hs_eq⟩ := conditionSTLog_iff.mp hst
  have ht_lim : Tendsto t atTop atTop := hst.tendsto_t_atTop
  let αZ : ℝ := 1 / gammaZ γX γY
  let p : ℝ := β * (αZ + 1)
  have hαZ_pos : 0 < αZ := one_div_pos.mpr (gammaZ_pos hA1.γX_pos hA1.γY_pos)
  have hp_pos : 0 < p := mul_pos hβ (by positivity)
  have hPZ_ge : ∀ᶠ n in atTop,
      2 * s n ≤ Real.log (n : ℝ) ^ (-p) ∧
        Real.log (n : ℝ) ^ (-p) ≤ tailProb μ (censoredSample X Y 1) (t n) := by
    have hlow_ev := ht_lim.eventually
      (hA1.tailProb_censoredSample_eventually_rpow.and
        (hA2.conditionA2_mul.eventually_rpow_neg_le_le_rpow zero_lt_one))
    have hlittle := (isLittleO_log_rpow_rpow_atTop p hc_pos).comp_tendsto
      tendsto_natCast_atTop_atTop
    filter_upwards [ht_eq, hs_eq, hlow_ev, hlittle.def (half_pos zero_lt_one),
      eventually_gt_atTop (3 : ℕ)] with n htn hsn ⟨hPZ, hL_env⟩ hlog_le hn3
    have hn3_r : (3 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hexp1_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp (1 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
    simp only [Function.comp_apply, Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hlog_le
    refine ⟨?_, ?_⟩
    · rw [hsn, Real.rpow_neg hn_pos.le, Real.rpow_neg hlog_pos.le, ← one_div, ← one_div,
        mul_one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos c) (Real.rpow_pos_of_pos hlog_pos p)]
      linarith [mul_one (Real.log (n : ℝ) ^ p)]
    · rw [hPZ, htn] at *
      have htb_pos : 0 < Real.log (n : ℝ) ^ β := Real.rpow_pos_of_pos hlog_pos β
      calc Real.log (n : ℝ) ^ (-p)
          = (Real.log (n : ℝ) ^ β) ^ (-(1 : ℝ)) * (Real.log (n : ℝ) ^ β) ^ (-αZ) := by
            rw [← Real.rpow_add htb_pos, ← Real.rpow_mul hlog_pos.le]
            congr 1; dsimp only [p]; ring
        _ ≤ (LX (Real.log (n : ℝ) ^ β) * LY (Real.log (n : ℝ) ^ β)) *
              (Real.log (n : ℝ) ^ β) ^ (-αZ) :=
            mul_le_mul_of_nonneg_right hL_env.1 (Real.rpow_nonneg htb_pos.le _)
        _ = LX (Real.log (n : ℝ) ^ β) * LY (Real.log (n : ℝ) ^ β) *
              (Real.log (n : ℝ) ^ β) ^ (-1 / gammaZ γX γY) := by
            dsimp only [αZ]; rw [neg_div]
  let η : ℝ := (1 / 2 - c) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hc_high)
  have hs_isBigO : (fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-η) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hs_eq, eventually_ge_atTop (1 : ℕ)] with n hsn hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
    rw [hsn, Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, one_div, ← Real.rpow_neg hn_pos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [η]; linarith)
  have hPZ_isBigO : (fun n : ℕ ↦ 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)))
      =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-η) := by
    refine Asymptotics.IsBigO.of_bound (1 / 2) ?_
    filter_upwards [hst.eventually_s_pos, hPZ_ge, hs_eq, eventually_ge_atTop (1 : ℕ)] with
      n hsn hPZ hsn_eq hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge1
    have hPZn_pos : 0 < tailProb μ (censoredSample X Y 1) (t n) :=
      lt_of_lt_of_le (mul_pos two_pos hsn) (hPZ.1.trans hPZ.2)
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    calc 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ))
        ≤ 1 / ((2 * s n) * Real.sqrt (n : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos two_pos hsn) (Real.sqrt_pos.mpr hn_pos))
            (mul_le_mul_of_nonneg_right (hPZ.1.trans hPZ.2) (Real.sqrt_nonneg _))
      _ = (1 / 2) * (1 / (s n * Real.sqrt (n : ℝ))) := by ring
      _ ≤ (1 / 2) * (n : ℝ) ^ (-η) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hsn_eq, Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos, one_div, ← Real.rpow_neg hn_pos.le]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [η]; linarith)
  refine ⟨ht_lim, ?_, hs_isBigO.trans (rpow_neg_isBigO_inv_log_log_rpow hη), ?_, ?_⟩
  · filter_upwards [hst.eventually_s_pos, hPZ_ge] with n hsn hPZ
    exact ⟨hsn, hPZ.1.trans hPZ.2⟩
  · exact hPZ_isBigO.trans (rpow_neg_isBigO_inv_log_log_rpow hη)
  · refine Asymptotics.IsBigO.of_bound (β ^ (-κ)) ?_
    filter_upwards [ht_eq, eventually_gt_atTop (3 : ℕ)] with n htn hn3
    have hn3_r : (3 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn3
    have hexp1_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlog_gt1 : 1 < Real.log (n : ℝ) := by
      rw [← Real.log_exp (1 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
    rw [htn, Real.log_rpow hlog_pos, Real.mul_rpow hβ.le hloglog_pos.le,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      Real.rpow_neg hβ.le, one_div, mul_inv]
    rw [one_div]

private lemma inv_log_rpow_isBigO_one {κ : ℝ} (hκ : 0 < κ) :
    (fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (3 : ℕ)] with n hn3
  have hn3_r : (3 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn3
  have hexp1_lt : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, one_mul]
  exact div_le_one_of_le₀ (Real.one_le_rpow hlog_gt1.le hκ.le) (by positivity)

private lemma inv_log_log_rpow_isBigO_one {κ : ℝ} (hκ : 0 < κ) :
    (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (30 : ℕ)] with n hn30
  have hn30_r : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn30
  have hexp_exp1_lt : Real.exp (Real.exp 1) < (n : ℝ) := by linarith [exp_exp_one_lt_thirty]
  have hlog_gt_e : Real.exp 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_exp1_lt
  have hloglog_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos 1) hlog_gt_e
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg zero_le_one, one_mul]
  exact div_le_one_of_le₀ (Real.one_le_rpow hloglog_gt1.le hκ.le) (by positivity)

/-- Tail lower bounds and uniform boundedness for `(t, s)` under `ConditionST γX γY t s`. -/
lemma conditionST_tail_bounds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionST γX γY t s) :
    Tendsto t atTop atTop ∧
      (∀ᶠ n in atTop, 0 < s n ∧ 2 * s n ≤ tailProb μ (censoredSample X Y 1) (t n)) ∧
      ((fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ))) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ((fun n : ℕ ↦ 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)))
        =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) ∧
      ((fun n : ℕ ↦ 1 / Real.log (t n) ^ κ) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)) := by
  rcases conditionST_iff.mp hst with ⟨γ0, hA3, hsta3⟩ | hstlog
  · obtain ⟨η, hη, ht_lim, hPZ, hs_b, hPZ_b, ht_b, hη_b⟩ :=
      conditionSTA3_tail_bounds hA1 hA2 hA3 hsta3
    have h1 := inv_log_rpow_isBigO_one hA2.κ_pos
    exact ⟨ht_lim, hPZ, hs_b.trans (hη_b.trans h1), hPZ_b.trans (hη_b.trans h1), ht_b.trans h1⟩
  · obtain ⟨ht_lim, hPZ, hs_b, hPZ_b, ht_b⟩ := conditionSTLog_tail_bounds hA1 hA2 hstlog
    have h1 := inv_log_log_rpow_isBigO_one hA2.κ_pos
    exact ⟨ht_lim, hPZ, hs_b.trans h1, hPZ_b.trans h1, ht_b.trans h1⟩

end Helpers

/-! ### 2. Truncated reciprocal concentration (Eq. (26)) -/

section InverseConcentration

/-- **Truncated reciprocal concentration bound (Eq. (26))**: for $n \ge 1$, $m \ge 2$,
$0 < s(n)$, $2 s(n) \le P_Z(t(n))$, and $P_Z$ continuous at $t(n)$,
$\|(P_Z(t(n)) / \widehat{p}(t(n))) \mathbf{1}_{\widehat{p}(t(n)) \ge s(n)} - 1\|_m \le
C_m / (s(n) \sqrt{n}) + 2 C_m / (P_Z(t(n)) \sqrt{n})$. -/
theorem inv_pHat_indicator_sub_one_lpNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (hA1 : AssumptionA1 μ X Y LX LY γX γY)
    (t s : ℕ → ℝ) {n : ℕ} {m : ℝ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hsn : 0 < s n) (h2s : 2 * s n ≤ tailProb μ (censoredSample X Y 1) (t n))
    (hcont : ContinuousAt (tailProb μ (censoredSample X Y 1)) (t n)) :
    lpNorm (fun ω ↦ (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1)
      (ENNReal.ofReal m) μ ≤
      burkholderIndicatorConst m / (s n * Real.sqrt (n : ℝ)) +
        2 * burkholderIndicatorConst m /
          (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let pn : ℝ := tailProb μ (censoredSample X Y 1) (t n)
  have hpn_pos : 0 < pn := lt_of_lt_of_le (mul_pos two_pos hsn) h2s
  let emb : Finset.Icc 1 n → {k : ℕ // 1 ≤ k} := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hZ_meas : ∀ i ≥ 1, Measurable (censoredSample X Y i) := fun _ hi ↦
    measurable_censoredSample (hA1.measurable_X hi) (hA1.measurable_Y hi)
  have hpHat_eq : pHat X Y n (t n) = empiricalIndicator (censoredSample X Y) (Set.Ici (t n)) n := by
    ext ω
    simp only [pHat_apply, empiricalIndicator_apply, censoredSample_apply, le_min_iff]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext ω'
    simp
  have hr_eq : μ.real ((censoredSample X Y 1) ⁻¹' Set.Ici (t n)) = pn :=
    measureReal_le_eq_tailProb_of_continuousAt (hZ_meas 1 le_rfl) hcont
  have hbdg := lpNorm_empiricalIndicator_sub_le (K := censoredSample X Y) (A := Set.Ici (t n))
    measurableSet_Ici hn hm (fun i hi ↦ hZ_meas i (Finset.mem_Icc.mp hi).1)
    (hA1.iIndepFun_censoredSample.precomp hemb_inj)
    (fun i hi ↦ hA1.identDistrib_censoredSample (Finset.mem_Icc.mp hi).1)
  rw [← hpHat_eq, hr_eq] at hbdg
  have hrr_le : (pn * (1 - pn)) ^ (1 / m) ≤ 1 := by
    have hpn_le1 : pn ≤ 1 := tailProb_le_one μ (censoredSample X Y 1) (t n)
    exact Real.rpow_le_one (mul_nonneg hpn_pos.le (sub_nonneg.mpr hpn_le1))
      (by nlinarith) (by positivity)
  have hp_diff_le : lpNorm (fun ω ↦ pHat X Y n (t n) ω - pn) (ENNReal.ofReal m) μ ≤
      burkholderIndicatorConst m / Real.sqrt (n : ℝ) := by
    refine hbdg.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (burkholderIndicatorConst_pos (by linarith)).le hrr_le)
      (Real.sqrt_nonneg _)
  let K : ℝ := 1 / s n + 2 / pn
  have hK_nn : 0 ≤ K := by positivity
  have hpt : ∀ ω, |(pn / pHat X Y n (t n) ω) *
      {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1| ≤
      |K * (pHat X Y n (t n) ω - pn)| := fun ω ↦ by
    rw [abs_mul, abs_of_nonneg hK_nn]
    by_cases hge : s n ≤ pHat X Y n (t n) ω
    · rw [Set.indicator_of_mem hge, Pi.one_apply, mul_one]
      have hp_pos : 0 < pHat X Y n (t n) ω := hsn.trans_le hge
      have hsub : pn / pHat X Y n (t n) ω - 1 = (pn - pHat X Y n (t n) ω) / pHat X Y n (t n) ω := by
        field_simp [hp_pos.ne']
      rw [hsub, abs_div, abs_of_pos hp_pos, abs_sub_comm]
      calc |pHat X Y n (t n) ω - pn| / pHat X Y n (t n) ω
          ≤ |pHat X Y n (t n) ω - pn| / s n :=
            div_le_div_of_nonneg_left (abs_nonneg _) hsn hge
        _ = (1 / s n) * |pHat X Y n (t n) ω - pn| := by ring
        _ ≤ K * |pHat X Y n (t n) ω - pn| :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hge, mul_zero, zero_sub, abs_neg, abs_one]
      have hlt : pHat X Y n (t n) ω < s n := lt_of_not_ge hge
      have hgap : pn / 2 ≤ |pHat X Y n (t n) ω - pn| := by
        have := neg_le_abs (pHat X Y n (t n) ω - pn)
        linarith
      calc (1 : ℝ) = (2 / pn) * (pn / 2) := by field_simp [hpn_pos.ne']
        _ ≤ (2 / pn) * |pHat X Y n (t n) ω - pn| :=
            mul_le_mul_of_nonneg_left hgap (by positivity)
        _ ≤ K * |pHat X Y n (t n) ω - pn| :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)
  have hmeas_lhs : Measurable (fun ω ↦ (pn / pHat X Y n (t n) ω) *
      {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) := by
    have hp := measurable_pHat (n := n)
      (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)
    exact ((measurable_const.div hp).mul
      (measurable_const.indicator (measurableSet_le measurable_const hp))).sub measurable_const
  have hmem_rhs : MemLp (fun ω ↦ K * (pHat X Y n (t n) ω - pn)) (ENNReal.ofReal m) μ :=
    memLp_of_measurable_of_bound
      ((measurable_pHat (n := n)
        (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
        (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)).sub measurable_const
        |>.const_mul K) (C := K * 2) fun ω ↦ by
      rw [abs_mul, abs_of_nonneg hK_nn]
      refine mul_le_mul_of_nonneg_left ?_ hK_nn
      have hp0 := pHat_nonneg X Y n (t n) ω
      have hp1 := pHat_le_one X Y n (t n) ω
      have hpn1 := tailProb_le_one μ (censoredSample X Y 1) (t n)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmono := lpNorm_mono_of_abs_le hmeas_lhs.aestronglyMeasurable hmem_rhs (.of_forall hpt)
  rw [lpNorm_const_mul_eq' hK_nn] at hmono
  calc lpNorm (fun ω ↦ (pn / pHat X Y n (t n) ω) *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) (ENNReal.ofReal m) μ
      ≤ K * lpNorm (fun ω ↦ pHat X Y n (t n) ω - pn) (ENNReal.ofReal m) μ := hmono
    _ ≤ K * (burkholderIndicatorConst m / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hp_diff_le hK_nn
    _ = burkholderIndicatorConst m / (s n * Real.sqrt (n : ℝ)) +
          2 * burkholderIndicatorConst m / (pn * Real.sqrt (n : ℝ)) := by
        dsimp only [K]; ring

/-- **Asymptotic truncated reciprocal concentration (Eq. (26))**: under `AssumptionA1`,
`AssumptionA2`, `ConditionST γX γY t s`, and `2 ≤ m`,
$\|(P_Z(t(n)) / \widehat{p}(t(n))) \mathbf{1}_{\widehat{p}(t(n)) \ge s(n)} - 1\|_m =
O((s(n) \sqrt{n})^{-1} + (P_Z(t(n)) \sqrt{n})^{-1})$. -/
theorem inv_pHat_indicator_sub_one_isBigO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionST γX γY t s) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦
        (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) (ENNReal.ofReal m) μ)
      =O[atTop]
      (fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ)) +
        1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ))) := by
  obtain ⟨ht_lim, hPZ_ge, -, -, -⟩ := conditionST_tail_bounds hA1 hA2 hst
  let C : ℝ := 2 * burkholderIndicatorConst m
  have hB : 0 ≤ burkholderIndicatorConst m := (burkholderIndicatorConst_pos (by linarith)).le
  have hC_pos : 0 < C := mul_pos two_pos (burkholderIndicatorConst_pos (by linarith))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPZ_ge,
    ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2)] with
    n hn1 ⟨hsn, h2s⟩ ⟨_, hPZn_pos, hcont⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound := inv_pHat_indicator_sub_one_lpNorm_le hA1 t s hn1 hm hsn h2s hcont
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)]
  calc lpNorm (fun ω ↦ (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) (ENNReal.ofReal m) μ
      ≤ burkholderIndicatorConst m / (s n * Real.sqrt (n : ℝ)) +
          2 * burkholderIndicatorConst m /
            (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)) := hbound
    _ ≤ C * (1 / (s n * Real.sqrt (n : ℝ)) +
          1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ))) := by
        dsimp only [C]
        have ha : 0 ≤ 1 / (s n * Real.sqrt (n : ℝ)) := by positivity
        have hb : 0 ≤ 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)) := by
          positivity
        rw [show burkholderIndicatorConst m / (s n * Real.sqrt (n : ℝ)) +
            2 * burkholderIndicatorConst m /
              (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)) =
            burkholderIndicatorConst m * (1 / (s n * Real.sqrt (n : ℝ))) +
              (2 * burkholderIndicatorConst m) *
                (1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ))) by ring]
        nlinarith [mul_nonneg hB ha, mul_nonneg hB hb]

/-- Uniform $L^m$-boundedness
$\|(P_Z(t(n)) / \widehat{p}(t(n))) \mathbf{1}_{\widehat{p}(t(n)) \ge s(n)}\|_m = O(1)$
under `AssumptionA1`, `AssumptionA2`, `ConditionST γX γY t s`, and `2 ≤ m`. -/
theorem inv_pHat_indicator_lpNorm_isBigO_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionST γX γY t s) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦
        (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) (ENNReal.ofReal m) μ)
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  obtain ⟨-, hPZ_ge, hs_b, hPZ_b, -⟩ := conditionST_tail_bounds hA1 hA2 hst
  have hdiff_one : (fun n : ℕ ↦ lpNorm (fun ω ↦
      (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) (ENNReal.ofReal m) μ)
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (inv_pHat_indicator_sub_one_isBigO hA1 hA2 hst hm).trans (hs_b.add hPZ_b)
  obtain ⟨C, hC_ev⟩ := hdiff_one.bound
  refine Asymptotics.IsBigO.of_bound (max C 0 + 1) ?_
  filter_upwards [hC_ev, hPZ_ge] with n hCn ⟨hsn, _⟩
  let g : Ω → ℝ := fun ω ↦ (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1
  have hg_meas : Measurable g := by
    have hp := measurable_pHat (n := n)
      (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)
    exact ((measurable_const.div hp).mul
      (measurable_const.indicator (measurableSet_le measurable_const hp))).sub measurable_const
  have hg_bdd : ∀ ω, |g ω| ≤ |tailProb μ (censoredSample X Y 1) (t n)| / s n + 1 := fun ω ↦ by
    dsimp only [g]
    calc |(tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
            {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1|
        ≤ |(tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
            {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω| + |1| := abs_sub _ (1 : ℝ)
      _ ≤ |tailProb μ (censoredSample X Y 1) (t n)| / s n + 1 := by
          rw [abs_one]
          gcongr
          by_cases hge : s n ≤ pHat X Y n (t n) ω
          · rw [Set.indicator_of_mem hge, Pi.one_apply, mul_one, abs_div,
              abs_of_pos (hsn.trans_le hge)]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hsn hge
          · rw [Set.indicator_of_notMem hge, mul_zero, abs_zero]
            positivity
  have hmem_g : MemLp g (ENNReal.ofReal m) μ := memLp_of_measurable_of_bound hg_meas hg_bdd
  have hmem_1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal m) μ := memLp_const (1 : ℝ)
  have h1_norm : lpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal m) μ ≤ 1 := by
    rw [lpNorm_const (ENNReal.ofReal_ne_zero_iff.mpr (by linarith))
      (IsProbabilityMeasure.ne_zero μ)]
    simp [measureReal_def]
  have hsplit : (fun ω ↦ (tailProb μ (censoredSample X Y 1) (t n) / pHat X Y n (t n) ω) *
      {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) = g + fun _ : Ω ↦ (1 : ℝ) := by
    ext ω; simp [g]
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg zero_le_one, mul_one, hsplit]
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg zero_le_one, mul_one] at hCn
  calc lpNorm (g + fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal m) μ
      ≤ lpNorm g (ENNReal.ofReal m) μ + lpNorm (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal m) μ :=
        lpNorm_add_le' hmem_g hmem_1 (ENNReal.one_le_ofReal.mpr (by linarith))
    _ ≤ max C 0 + 1 := add_le_add (hCn.trans (le_max_left C 0)) h1_norm

end InverseConcentration

/-! ### 3. $L^m$ convergence of $\widehat{\rho}$ (Theorem 3) -/

section RhoConvergence

/-- **$L^m$ convergence rate of $\widehat{\rho}$ (Theorem 3)**: under `AssumptionA1`,
`AssumptionA2`, `ConditionST γX γY t s`, and `2 ≤ m`,
$\|\widehat{\rho}_n - \gamma_Y / (\gamma_X + \gamma_Y)\|_m =
O((s(n) \sqrt{n})^{-1} + (P_Z(t(n)) \sqrt{n})^{-1} + (\log t(n))^{-\kappa})$. -/
theorem lpNorm_rhoHat_sub_isBigO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionST γX γY t s) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ rhoHat X Y t s n ω - γY / (γX + γY)) (ENNReal.ofReal m) μ)
      =O[atTop]
      (fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ)) +
        1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)) +
        1 / Real.log (t n) ^ κ) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let ρ : ℝ := γY / (γX + γY)
  have hρ_nn : 0 ≤ ρ := div_nonneg hA1.γY_pos.le (add_pos hA1.γX_pos hA1.γY_pos).le
  obtain ⟨ht_lim, hPZ_ge, -, -, -⟩ := conditionST_tail_bounds hA1 hA2 hst
  have hm2 : 2 ≤ 2 * m := by linarith
  obtain ⟨C₁, hC₁_ev⟩ := (inv_pHat_indicator_lpNorm_isBigO_one hA1 hA2 hst hm2).bound
  obtain ⟨C₂, hC₂_ev⟩ := (inv_pHat_indicator_sub_one_isBigO hA1 hA2 hst hm).bound
  obtain ⟨C₃, hC₃_ev⟩ :=
    ((abs_integral_qHat_sub_isBigO hA1 hA2).comp_tendsto ht_lim).bound
  let K₁ : ℝ := max C₁ 0
  let K₂ : ℝ := max C₂ 0
  let K₃ : ℝ := max C₃ 0
  let C : ℝ := K₁ * (burkholderIndicatorConst (2 * m) + K₃) + ρ * K₂
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPZ_ge, hC₁_ev, hC₂_ev, hC₃_ev,
    ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2),
    ht_lim.eventually (eventually_gt_atTop (1 : ℝ))] with
    n hn1 ⟨hsn, h2s⟩ h1 h2 h3 ⟨_, hpn_pos, _⟩ htn1
  let pn : ℝ := tailProb μ (censoredSample X Y 1) (t n)
  let Φ : Ω → ℝ := fun ω ↦ (pn / pHat X Y n (t n) ω) *
    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω
  let rq : ℝ := μ.real {ω | t n ≤ X 1 ω ∧ X 1 ω ≤ Y 1 ω}
  let Ψ : Ω → ℝ := fun ω ↦ qHat X Y n (t n) ω / pn - ρ
  have hlogt_pos : 0 < Real.log (t n) := Real.log_pos htn1
  have hΦ_meas : Measurable Φ := by
    have hp := measurable_pHat (n := n) (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)
    exact (measurable_const.div hp).mul
      (measurable_const.indicator (measurableSet_le measurable_const hp))
  have hΦ_bdd : ∀ ω, |Φ ω| ≤ pn / s n := fun ω ↦ by
    dsimp only [Φ]
    by_cases hge : s n ≤ pHat X Y n (t n) ω
    · rw [Set.indicator_of_mem hge, Pi.one_apply, mul_one, abs_div,
        abs_of_pos hpn_pos, abs_of_pos (hsn.trans_le hge)]
      exact div_le_div_of_nonneg_left hpn_pos.le hsn hge
    · rw [Set.indicator_of_notMem hge, mul_zero, abs_zero]
      positivity
  have hmem_Φ : MemLp Φ (ENNReal.ofReal (2 * m)) μ := memLp_of_measurable_of_bound hΦ_meas hΦ_bdd
  have hΨ_meas : Measurable Ψ :=
    ((measurable_qHat (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)).div measurable_const).sub
      measurable_const
  have hΨ_bdd : ∀ ω, |Ψ ω| ≤ 1 / pn + ρ := fun ω ↦ by
    dsimp only [Ψ]
    calc |qHat X Y n (t n) ω / pn - ρ| ≤ |qHat X Y n (t n) ω / pn| + |ρ| := abs_sub _ _
      _ ≤ 1 / pn + ρ := by
          rw [abs_div, abs_of_nonneg (qHat_nonneg X Y n (t n) ω), abs_of_pos hpn_pos,
            abs_of_nonneg hρ_nn]
          gcongr
          exact qHat_le_one X Y n (t n) ω
  have hmem_Ψ : MemLp Ψ (ENNReal.ofReal (2 * m)) μ := memLp_of_measurable_of_bound hΨ_meas hΨ_bdd
  let pair : ℕ → Ω → ℝ × ℝ := fun i ω ↦ (X i ω, Y i ω)
  let A_q : Set (ℝ × ℝ) := {p : ℝ × ℝ | t n ≤ p.1 ∧ p.1 ≤ p.2}
  have hAq_meas : MeasurableSet A_q :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have hq_emp : qHat X Y n (t n) = empiricalIndicator pair A_q n := by
    ext ω
    simp only [qHat_apply, empiricalIndicator_apply, uncensoredIndicator_apply,
      censoredSample_apply, pair, A_q, le_min_iff]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : X i ω ≤ Y i ω <;> by_cases h2 : t n ≤ X i ω <;> by_cases h3 : t n ≤ Y i ω <;>
      simp [h1, h2, h3]; linarith
  let emb : Finset.Icc 1 n → {k : ℕ // 1 ≤ k} := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hbdg_q := lpNorm_empiricalIndicator_sub_le (K := pair) (A := A_q) hAq_meas hn1 hm2
    (fun i hi ↦ (hA1.measurable_X (Finset.mem_Icc.mp hi).1).prodMk
      (hA1.measurable_Y (Finset.mem_Icc.mp hi).1))
    (hA1.iIndepFun_pair.precomp hemb_inj)
    (fun i hi ↦ hA1.identDistrib_pair (Finset.mem_Icc.mp hi).1)
  rw [← hq_emp] at hbdg_q
  have hrq_le1 : rq ≤ 1 := measureReal_le_one
  have hrq_nn : 0 ≤ rq := measureReal_nonneg
  have hrq_rpow : (rq * (1 - rq)) ^ (1 / (2 * m)) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg hrq_nn (sub_nonneg.mpr hrq_le1)) (by nlinarith) (by positivity)
  have hq_stoch : lpNorm (fun ω ↦ qHat X Y n (t n) ω - rq) (ENNReal.ofReal (2 * m)) μ ≤
      burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ) := by
    refine hbdg_q.trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (burkholderIndicatorConst_pos (by linarith)).le hrq_rpow)
      (Real.sqrt_nonneg _)
  have hΨ_split : Ψ = (fun ω ↦ (1 / pn) * (qHat X Y n (t n) ω - rq)) +
      fun _ : Ω ↦ (rq - ρ * pn) / pn := by
    ext ω; dsimp only [Ψ, Pi.add_apply]
    rw [div_sub' hpn_pos.ne', one_div_mul_eq_div, ← add_div]
    congr 1; ring
  have hmem_q1 : MemLp (fun ω ↦ (1 / pn) * (qHat X Y n (t n) ω - rq))
      (ENNReal.ofReal (2 * m)) μ :=
    memLp_of_measurable_of_bound
      ((measurable_qHat (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
        (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) (t n)).sub measurable_const
        |>.const_mul (1 / pn)) (C := (1 / pn) * 2) fun ω ↦ by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hpn_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hq0 := qHat_nonneg X Y n (t n) ω; have hq1 := qHat_le_one X Y n (t n) ω
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmem_q2 : MemLp (fun _ : Ω ↦ (rq - ρ * pn) / pn) (ENNReal.ofReal (2 * m)) μ :=
    memLp_const _
  simp only [Function.comp_apply,
    Real.norm_of_nonneg
      (div_nonneg (tailProb_nonneg μ _ _) (Real.rpow_nonneg hlogt_pos.le κ))] at h3
  have hbias_le : |(rq - ρ * pn) / pn| ≤ K₃ * (1 / Real.log (t n) ^ κ) := by
    rw [abs_div, abs_of_pos hpn_pos, div_le_iff₀ hpn_pos]
    have h3' : |rq - ρ * pn| ≤ K₃ * (pn / Real.log (t n) ^ κ) :=
      h3.trans (mul_le_mul_of_nonneg_right (le_max_left C₃ 0) (by positivity))
    calc |rq - ρ * pn| ≤ K₃ * (pn / Real.log (t n) ^ κ) := h3'
      _ = K₃ * (1 / Real.log (t n) ^ κ) * pn := by ring
  have hΨ_norm : lpNorm Ψ (ENNReal.ofReal (2 * m)) μ ≤
      burkholderIndicatorConst (2 * m) / (pn * Real.sqrt (n : ℝ)) +
        K₃ * (1 / Real.log (t n) ^ κ) := by
    rw [hΨ_split]
    calc lpNorm ((fun ω ↦ (1 / pn) * (qHat X Y n (t n) ω - rq)) +
            fun _ : Ω ↦ (rq - ρ * pn) / pn) (ENNReal.ofReal (2 * m)) μ
        ≤ lpNorm (fun ω ↦ (1 / pn) * (qHat X Y n (t n) ω - rq)) (ENNReal.ofReal (2 * m)) μ +
            lpNorm (fun _ : Ω ↦ (rq - ρ * pn) / pn) (ENNReal.ofReal (2 * m)) μ :=
          lpNorm_add_le' hmem_q1 hmem_q2 (ENNReal.one_le_ofReal.mpr (by linarith))
      _ ≤ (1 / pn) * (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) +
            K₃ * (1 / Real.log (t n) ^ κ) := by
          refine add_le_add ?_ ?_
          · rw [lpNorm_const_mul_eq' (by positivity)]
            exact mul_le_mul_of_nonneg_left hq_stoch (by positivity)
          · have hc_norm : lpNorm (fun _ : Ω ↦ (rq - ρ * pn) / pn) (ENNReal.ofReal (2 * m)) μ ≤
                |(rq - ρ * pn) / pn| := by
              rw [lpNorm_const (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith)))
                (IsProbabilityMeasure.ne_zero μ), Real.norm_eq_abs, measureReal_def,
                measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]
            exact hc_norm.trans hbias_le
      _ = burkholderIndicatorConst (2 * m) / (pn * Real.sqrt (n : ℝ)) +
            K₃ * (1 / Real.log (t n) ^ κ) := by ring
  have hrho_split : (fun ω ↦ rhoHat X Y t s n ω - ρ) =
      (fun ω ↦ Ψ ω * Φ ω) + fun ω ↦ ρ * (Φ ω - 1) := by
    ext ω; dsimp only [Ψ, Φ, Pi.add_apply]; rw [rhoHat_apply]
    have hcancel : qHat X Y n (t n) ω / pn * (pn / pHat X Y n (t n) ω) =
        qHat X Y n (t n) ω / pHat X Y n (t n) ω := div_mul_div_cancel₀ hpn_pos.ne'
    calc qHat X Y n (t n) ω / pHat X Y n (t n) ω *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - ρ
        = (qHat X Y n (t n) ω / pn) *
            (pn / pHat X Y n (t n) ω * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) - ρ := by
          rw [← mul_assoc, hcancel]
      _ = (qHat X Y n (t n) ω / pn - ρ) *
            (pn / pHat X Y n (t n) ω * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) +
          ρ * (pn / pHat X Y n (t n) ω * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) := by
          ring
  have hmem_term1 : MemLp (fun ω ↦ Ψ ω * Φ ω) (ENNReal.ofReal m) μ :=
    memLp_mul_of_memLp_two_mul (by linarith) hmem_Ψ hmem_Φ
  have hmem_term2 : MemLp (fun ω ↦ ρ * (Φ ω - 1)) (ENNReal.ofReal m) μ :=
    memLp_of_measurable_of_bound ((hΦ_meas.sub measurable_const).const_mul ρ)
      (C := ρ * (pn / s n + 1)) fun ω ↦ by
      rw [abs_mul, abs_of_nonneg hρ_nn]
      refine mul_le_mul_of_nonneg_left ?_ hρ_nn
      calc |Φ ω - 1| ≤ |Φ ω| + |1| := abs_sub _ (1 : ℝ)
        _ ≤ pn / s n + 1 := by rw [abs_one]; gcongr; exact hΦ_bdd ω
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg zero_le_one, mul_one] at h1
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)] at h2
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity), hrho_split]
  have hK1 : 0 ≤ K₁ := le_max_right C₁ 0
  have hK2 : 0 ≤ K₂ := le_max_right C₂ 0
  have hK3 : 0 ≤ K₃ := le_max_right C₃ 0
  have hΦ_le_K₁ : lpNorm Φ (ENNReal.ofReal (2 * m)) μ ≤ K₁ := h1.trans (le_max_left C₁ 0)
  have hΦ1_le_K₂ : lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal m) μ ≤
      K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ))) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
  have hΨ_rhs_nn : 0 ≤ burkholderIndicatorConst (2 * m) / (pn * Real.sqrt (n : ℝ)) +
      K₃ * (1 / Real.log (t n) ^ κ) :=
    add_nonneg (div_nonneg (burkholderIndicatorConst_pos (by linarith)).le (by positivity))
      (mul_nonneg hK3 (by positivity))
  calc lpNorm ((fun ω ↦ Ψ ω * Φ ω) + fun ω ↦ ρ * (Φ ω - 1)) (ENNReal.ofReal m) μ
      ≤ lpNorm (fun ω ↦ Ψ ω * Φ ω) (ENNReal.ofReal m) μ +
          lpNorm (fun ω ↦ ρ * (Φ ω - 1)) (ENNReal.ofReal m) μ :=
        lpNorm_add_le' hmem_term1 hmem_term2 (ENNReal.one_le_ofReal.mpr (by linarith))
    _ ≤ lpNorm Ψ (ENNReal.ofReal (2 * m)) μ * lpNorm Φ (ENNReal.ofReal (2 * m)) μ +
          ρ * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal m) μ := by
        rw [lpNorm_const_mul_eq' hρ_nn]
        exact add_le_add (lpNorm_mul_le_lpNorm_two_mul (by linarith) hmem_Ψ hmem_Φ) le_rfl
    _ ≤ (burkholderIndicatorConst (2 * m) / (pn * Real.sqrt (n : ℝ)) +
          K₃ * (1 / Real.log (t n) ^ κ)) * K₁ +
          ρ * (K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ)))) :=
        add_le_add
          (mul_le_mul hΨ_norm hΦ_le_K₁ lpNorm_nonneg hΨ_rhs_nn)
          (mul_le_mul_of_nonneg_left hΦ1_le_K₂ hρ_nn)
    _ ≤ C * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ)) +
          1 / Real.log (t n) ^ κ) := by
        dsimp only [C]
        have ha : 0 ≤ 1 / (s n * Real.sqrt (n : ℝ)) := by positivity
        have hb : 0 ≤ 1 / (pn * Real.sqrt (n : ℝ)) := by positivity
        have hc : 0 ≤ 1 / Real.log (t n) ^ κ := by positivity
        have hB : 0 ≤ burkholderIndicatorConst (2 * m) :=
          (burkholderIndicatorConst_pos (by linarith)).le
        rw [show burkholderIndicatorConst (2 * m) / (pn * Real.sqrt (n : ℝ)) =
            burkholderIndicatorConst (2 * m) * (1 / (pn * Real.sqrt (n : ℝ))) by ring]
        nlinarith [mul_nonneg hK1 hB, mul_nonneg hK1 hK3, mul_nonneg hρ_nn hK2]

/-- Under `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, `ConditionSTA3 t s γ0`, and `2 ≤ m`,
$\|\widehat{\rho}_n - \gamma_Y / (\gamma_X + \gamma_Y)\|_m = O((\log n)^{-\kappa})$. -/
theorem lpNorm_rhoHat_sub_isBigO_of_conditionSTA3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ rhoHat X Y t s n ω - γY / (γX + γY)) (ENNReal.ofReal m) μ)
      =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) := by
  obtain ⟨η, -, -, -, hs_b, hPZ_b, ht_b, hη_b⟩ := conditionSTA3_tail_bounds hA1 hA2 hA3 hst
  have hmain := lpNorm_rhoHat_sub_isBigO hA1 hA2
    (conditionST_iff.mpr (Or.inl ⟨γ0, hA3, hst⟩)) hm
  exact hmain.trans (((hs_b.trans hη_b).add (hPZ_b.trans hη_b)).add ht_b)

/-- Under `AssumptionA1`, `AssumptionA2`, `ConditionSTLog t s`, and `2 ≤ m`,
$\|\widehat{\rho}_n - \gamma_Y / (\gamma_X + \gamma_Y)\|_m = O((\log \log n)^{-\kappa})$. -/
theorem lpNorm_rhoHat_sub_isBigO_of_conditionSTLog {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionSTLog t s) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ rhoHat X Y t s n ω - γY / (γX + γY)) (ENNReal.ofReal m) μ)
      =O[atTop] (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) := by
  obtain ⟨-, -, hs_b, hPZ_b, ht_b⟩ := conditionSTLog_tail_bounds hA1 hA2 hst
  have hmain := lpNorm_rhoHat_sub_isBigO hA1 hA2 (conditionST_iff.mpr (Or.inr hst)) hm
  exact hmain.trans ((hs_b.add hPZ_b).add ht_b)

end RhoConvergence

/-! ### 4. Tail-integral fluctuation (Eq. (42)) and $\widehat{\zeta}$ convergence (Theorem 4) -/

section ZetaConvergence

/-- **Tail-integral stochastic fluctuation bound (Eq. (42))**: under `AssumptionA1`,
`AssumptionA2`, `Tendsto t atTop atTop`, and `2 ≤ m`,
$(1 / P_Z(t(n))) \|\int_{t(n)}^\infty (\widehat{p}(y) - P_Z(y)) / y\,\mathrm{d}y\|_{2m} =
O((P_Z(t(n)) \sqrt{n})^{-1})$. -/
theorem lpNorm_integral_Ioi_pHat_sub_isBigO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (ht_lim : Tendsto t atTop atTop) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ (1 / tailProb μ (censoredSample X Y 1) (t n)) *
        lpNorm (fun ω ↦ ∫ y in Set.Ioi (t n),
            (pHat X Y n y ω - tailProb μ (censoredSample X Y 1) y) / y)
          (ENNReal.ofReal (2 * m)) μ)
      =O[atTop]
      (fun n : ℕ ↦ 1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ))) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let PZ : ℝ → ℝ := tailProb μ (censoredSample X Y 1)
  let LZ : ℝ → ℝ := fun x ↦ LX x * LY x
  let αZ : ℝ := 1 / gammaZ γX γY
  have hγZ_pos : 0 < gammaZ γX γY := gammaZ_pos hA1.γX_pos hA1.γY_pos
  have hαZ_pos : 0 < αZ := one_div_pos.mpr hγZ_pos
  have hLZ : ConditionA2 LZ κ := hA2.conditionA2_mul
  have hm2 : 2 ≤ 2 * m := by linarith
  have hm2_pos : 0 < 2 * m := by linarith
  have hev_y : ∀ᶠ y in atTop,
      PZ y = LZ y * y ^ (-αZ) ∧ 0 < PZ y ∧ ContinuousAt PZ y ∧ LZ y ≤ y ^ (αZ / 2) := by
    filter_upwards [hA1.eventually_continuousAt_tailProb_censoredSample hA2,
      hLZ.eventually_rpow_neg_le_le_rpow (half_pos hαZ_pos)] with y ⟨hPZ, hpos, hcont⟩ hL_env
    have hPZ' : PZ y = LZ y * y ^ (-αZ) := by
      dsimp only [PZ, LZ, αZ]
      rw [neg_div] at hPZ
      exact hPZ
    exact ⟨hPZ', hpos, hcont, hL_env.2⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_y
  let T : ℝ := max T₀ 1
  let C : ℝ := 4 * m * burkholderIndicatorConst (2 * m) / αZ
  have hC_pos : 0 < C := by
    have := burkholderIndicatorConst_pos hm2_pos
    positivity
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht_lim.eventually (eventually_ge_atTop T)] with
    n hn1 htn
  have htn_T₀ : T₀ ≤ t n := (le_max_left _ _).trans htn
  have htn_ge1 : 1 ≤ t n := (le_max_right _ _).trans htn
  have htn_pos : 0 < t n := zero_lt_one.trans_le htn_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpn_pos : 0 < PZ (t n) := (hT₀ (t n) htn_T₀).2.1
  let F : ℝ → Ω → ℝ := fun y ω ↦ (pHat X Y n y ω - PZ y) / y
  have hF_meas : Measurable (Function.uncurry F) := by
    have hp := measurable_uncurry_pHat (n := n)
      (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1)
    have hPZ_meas : Measurable (fun q : ℝ × Ω ↦ PZ q.1) :=
      (measurable_tailProb μ (censoredSample X Y 1)).comp measurable_fst
    exact (hp.sub hPZ_meas).div measurable_fst
  have hZ_meas : ∀ i ≥ 1, Measurable (censoredSample X Y i) := fun _ hi ↦
    measurable_censoredSample (hA1.measurable_X hi) (hA1.measurable_Y hi)
  let emb : Finset.Icc 1 n → {k : ℕ // 1 ≤ k} := fun i ↦ ⟨i.1, (Finset.mem_Icc.mp i.2).1⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (·.1) h)
  have hslice_bound : ∀ y > t n,
      lpNorm (F y) (ENNReal.ofReal (2 * m)) μ ≤
        (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) * y ^ (-(αZ / (4 * m) + 1)) :=
    fun y (hy : t n < y) ↦ by
      have hy_pos : 0 < y := htn_pos.trans hy
      obtain ⟨hPZy_eq, hPZy_pos, hcont_y, hLZy_le⟩ := hT₀ y (htn_T₀.trans hy.le)
      have hpHat_eq : pHat X Y n y = empiricalIndicator (censoredSample X Y) (Set.Ici y) n := by
        ext ω
        simp only [pHat_apply, empiricalIndicator_apply, censoredSample_apply, le_min_iff]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        ext ω'
        simp
      have hr_eq : μ.real ((censoredSample X Y 1) ⁻¹' Set.Ici y) = PZ y :=
        measureReal_le_eq_tailProb_of_continuousAt (hZ_meas 1 le_rfl) hcont_y
      have hbdg := lpNorm_empiricalIndicator_sub_le (K := censoredSample X Y) (A := Set.Ici y)
        measurableSet_Ici hn1 hm2 (fun i hi ↦ hZ_meas i (Finset.mem_Icc.mp hi).1)
        (hA1.iIndepFun_censoredSample.precomp hemb_inj)
        (fun i hi ↦ hA1.identDistrib_censoredSample (Finset.mem_Icc.mp hi).1)
      rw [← hpHat_eq, hr_eq] at hbdg
      have h1m_le : (PZ y * (1 - PZ y)) ^ (1 / (2 * m)) ≤ PZ y ^ (1 / (2 * m)) := by
        refine Real.rpow_le_rpow (mul_nonneg hPZy_pos.le (sub_nonneg.mpr
          (tailProb_le_one μ (censoredSample X Y 1) y))) ?_ (by positivity)
        nlinarith [tailProb_nonneg μ (censoredSample X Y 1) y]
      have hPZy_rpow : PZ y ^ (1 / (2 * m)) ≤ y ^ (-(αZ / (4 * m))) := by
        rw [hPZy_eq, Real.mul_rpow (by
          have : 0 < LZ y * y ^ (-αZ) := hPZy_eq ▸ hPZy_pos
          exact (mul_pos_iff.mp this).elim (fun h ↦ h.1.le)
            (fun h ↦ absurd h.2 (not_lt.mpr (Real.rpow_nonneg hy_pos.le _))))
          (Real.rpow_nonneg hy_pos.le _),
          ← Real.rpow_mul hy_pos.le]
        calc LZ y ^ (1 / (2 * m)) * y ^ (-αZ * (1 / (2 * m)))
            ≤ (y ^ (αZ / 2)) ^ (1 / (2 * m)) * y ^ (-αZ * (1 / (2 * m))) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by
                  have : 0 < LZ y * y ^ (-αZ) := hPZy_eq ▸ hPZy_pos
                  exact (mul_pos_iff.mp this).elim (fun h ↦ h.1.le)
                    (fun h ↦ absurd h.2 (not_lt.mpr (Real.rpow_nonneg hy_pos.le _))))
                  hLZy_le (by positivity))
                (Real.rpow_nonneg hy_pos.le _)
          _ = y ^ (-(αZ / (4 * m))) := by
              rw [← Real.rpow_mul hy_pos.le, ← Real.rpow_add hy_pos]
              congr 1; ring
      have hFy_eq : F y = fun ω ↦ (1 / y) * (pHat X Y n y ω - PZ y) := by
        ext ω; dsimp only [F]; ring
      rw [hFy_eq, lpNorm_const_mul_eq' (by positivity)]
      calc (1 / y) * lpNorm (fun ω ↦ pHat X Y n y ω - PZ y) (ENNReal.ofReal (2 * m)) μ
          ≤ (1 / y) * (burkholderIndicatorConst (2 * m) *
              (PZ y * (1 - PZ y)) ^ (1 / (2 * m)) / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hbdg (by positivity)
        _ ≤ (1 / y) * (burkholderIndicatorConst (2 * m) *
              y ^ (-(αZ / (4 * m))) / Real.sqrt (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (h1m_le.trans hPZy_rpow)
                (burkholderIndicatorConst_pos hm2_pos).le) (Real.sqrt_nonneg _)) (by positivity)
        _ = (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) * y ^ (-(αZ / (4 * m) + 1)) := by
            rw [one_div, ← Real.rpow_neg_one y]
            calc y ^ (-1 : ℝ) * (burkholderIndicatorConst (2 * m) *
                  y ^ (-(αZ / (4 * m))) / Real.sqrt (n : ℝ))
                = (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) *
                    (y ^ (-1 : ℝ) * y ^ (-(αZ / (4 * m)))) := by ring
              _ = (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) *
                    y ^ (-(αZ / (4 * m) + 1)) := by
                  rw [← Real.rpow_add hy_pos]; congr 2; ring
  have hmem_slice : ∀ y > t n, MemLp (F y) (ENNReal.ofReal (2 * m)) μ := fun y hy ↦ by
    have hy_pos : 0 < y := htn_pos.trans hy
    refine memLp_of_measurable_of_bound
      (((measurable_pHat (n := n)
        (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
        (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1) y).sub measurable_const).div
        measurable_const) (C := 2 / y) fun ω ↦ ?_
    dsimp only [F]; rw [abs_div, abs_of_pos hy_pos]
    refine div_le_div_of_nonneg_right ?_ hy_pos.le
    have hp0 := pHat_nonneg X Y n y ω; have hp1 := pHat_le_one X Y n y ω
    have hPZ0 := tailProb_nonneg μ (censoredSample X Y 1) y
    have hPZ1 := tailProb_le_one μ (censoredSample X Y 1) y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt_neg1 : -(αZ / (4 * m) + 1) < -1 := by
    have : 0 < αZ / (4 * m) := by positivity
    linarith
  have hdom_int : IntegrableOn (fun y : ℝ ↦
      (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) * y ^ (-(αZ / (4 * m) + 1)))
      (Set.Ioi (t n)) volume :=
    (integrableOn_Ioi_rpow_of_lt hlt_neg1 htn_pos).const_mul _
  have hnorm_meas : Measurable (fun y : ℝ ↦ lpNorm (F y) (ENNReal.ofReal (2 * m)) μ) := by
    have h1 : (fun y : ℝ ↦ lpNorm (F y) (ENNReal.ofReal (2 * m)) μ) =
        fun y : ℝ ↦ (∫ ω, |F y ω| ^ (2 * m) ∂μ) ^ (1 / (2 * m)) := by
      ext y
      have hFy_meas : Measurable (F y) :=
        hF_meas.comp ((measurable_const (a := y)).prodMk measurable_id)
      rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hm2_pos)
          ENNReal.ofReal_ne_top hFy_meas.aestronglyMeasurable,
        ENNReal.toReal_ofReal hm2_pos.le, one_div]
      simp only [Real.norm_eq_abs]
    rw [h1]
    exact ((hF_meas.norm.pow_const (2 * m)).stronglyMeasurable.integral_prod_right
      ).measurable.pow_const _
  have hint_norm : IntegrableOn (fun y : ℝ ↦ lpNorm (F y) (ENNReal.ofReal (2 * m)) μ)
      (Set.Ioi (t n)) volume := by
    refine hdom_int.mono' hnorm_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : t n < y)
    rw [Real.norm_of_nonneg lpNorm_nonneg]; exact hslice_bound y hy
  have hmink := lpNorm_setIntegral_Ioi_le (by linarith : 1 ≤ 2 * m) hF_meas hmem_slice hint_norm
  have hint_bound : ∫ y in Set.Ioi (t n), lpNorm (F y) (ENNReal.ofReal (2 * m)) μ ≤
      C / Real.sqrt (n : ℝ) := by
    calc ∫ y in Set.Ioi (t n), lpNorm (F y) (ENNReal.ofReal (2 * m)) μ
        ≤ ∫ y in Set.Ioi (t n),
            (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) * y ^ (-(αZ / (4 * m) + 1)) :=
          setIntegral_mono_on hint_norm hdom_int measurableSet_Ioi fun y hy ↦ hslice_bound y hy
      _ = (burkholderIndicatorConst (2 * m) / Real.sqrt (n : ℝ)) *
            (-(t n) ^ (-(αZ / (4 * m) + 1) + 1) / (-(αZ / (4 * m) + 1) + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt_neg1 htn_pos]
      _ = (C / Real.sqrt (n : ℝ)) * (t n) ^ (-(αZ / (4 * m))) := by
          rw [show -(αZ / (4 * m) + 1) + 1 = -(αZ / (4 * m)) by ring]
          dsimp only [C]; have hα_ne : αZ ≠ 0 := hαZ_pos.ne'; have hm_ne : m ≠ 0 := by linarith
          field_simp [hα_ne, hm_ne]
      _ ≤ (C / Real.sqrt (n : ℝ)) * 1 := by
          have hnonpos : -(αZ / (4 * m)) ≤ 0 := by
            have : 0 < αZ / (4 * m) := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos htn_ge1 hnonpos) (by positivity)
      _ = C / Real.sqrt (n : ℝ) := mul_one _
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) lpNorm_nonneg),
    Real.norm_of_nonneg (by positivity)]
  calc (1 / PZ (t n)) * lpNorm (fun ω ↦ ∫ y in Set.Ioi (t n), F y ω) (ENNReal.ofReal (2 * m)) μ
      ≤ (1 / PZ (t n)) * (C / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hmink.trans hint_bound) (by positivity)
    _ = C * (1 / (PZ (t n) * Real.sqrt (n : ℝ))) := by ring

/-- **$L^m$ convergence rate of $\widehat{\zeta}$ (Theorem 4)**: under `AssumptionA1`,
`AssumptionA2`, `ConditionST γX γY t s`, and `2 ≤ m`,
$\|\widehat{\zeta}_n - \gamma_Z\|_m =
O((s(n) \sqrt{n})^{-1} + (P_Z(t(n)) \sqrt{n})^{-1} + (\log t(n))^{-\kappa})$. -/
theorem lpNorm_zetaHat_sub_isBigO {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionST γX γY t s) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ zetaHat X Y t s n ω - gammaZ γX γY) (ENNReal.ofReal m) μ)
      =O[atTop]
      (fun n : ℕ ↦ 1 / (s n * Real.sqrt (n : ℝ)) +
        1 / (tailProb μ (censoredSample X Y 1) (t n) * Real.sqrt (n : ℝ)) +
        1 / Real.log (t n) ^ κ) := by
  let _ : IsProbabilityMeasure μ := hA1.isProbabilityMeasure
  let PZ : ℝ → ℝ := tailProb μ (censoredSample X Y 1)
  let LZ : ℝ → ℝ := fun x ↦ LX x * LY x
  let αZ : ℝ := 1 / gammaZ γX γY
  let γZ : ℝ := gammaZ γX γY
  have hγZ_pos : 0 < γZ := gammaZ_pos hA1.γX_pos hA1.γY_pos
  have hαZ_pos : 0 < αZ := one_div_pos.mpr hγZ_pos
  have hLZ : ConditionA2 LZ κ := hA2.conditionA2_mul
  obtain ⟨ht_lim, hPZ_ge, -, -, -⟩ := conditionST_tail_bounds hA1 hA2 hst
  have hm2 : 2 ≤ 2 * m := by linarith
  obtain ⟨C₁, hC₁_ev⟩ := (inv_pHat_indicator_lpNorm_isBigO_one hA1 hA2 hst hm2).bound
  obtain ⟨C₂, hC₂_ev⟩ := (inv_pHat_indicator_sub_one_isBigO hA1 hA2 hst hm).bound
  obtain ⟨C₃, hC₃_ev⟩ := (lpNorm_integral_Ioi_pHat_sub_isBigO hA1 hA2 ht_lim hm).bound
  obtain ⟨C₄, hC₄_ev⟩ :=
    ((integral_Ioi_tailProb_div_sub_gammaZ_isBigO hA1 hA2).comp_tendsto ht_lim).bound
  have hev_y : ∀ᶠ y in atTop, PZ y = LZ y * y ^ (-αZ) ∧ LZ y ≤ y ^ (αZ / 2) := by
    filter_upwards [hA1.tailProb_censoredSample_eventually_rpow,
      hLZ.eventually_rpow_neg_le_le_rpow (half_pos hαZ_pos)] with y hPZ hL_env
    have hPZ' : PZ y = LZ y * y ^ (-αZ) := by
      dsimp only [PZ, LZ, αZ]; rw [neg_div] at hPZ; exact hPZ
    exact ⟨hPZ', hL_env.2⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev_y
  let K₁ : ℝ := max C₁ 0; let K₂ : ℝ := max C₂ 0; let K₃ : ℝ := max C₃ 0; let K₄ : ℝ := max C₄ 0
  let C : ℝ := K₁ * (K₃ + K₄) + γZ * K₂
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hPZ_ge, hC₁_ev, hC₂_ev, hC₃_ev, hC₄_ev,
    ht_lim.eventually (hA1.eventually_continuousAt_tailProb_censoredSample hA2),
    ht_lim.eventually (eventually_gt_atTop (max T₀ (Real.exp 1)))] with
    n hn1 ⟨hsn, _⟩ h1 h2 h3 h4 ⟨_, hpn_pos, _⟩ htn_gt
  have htn_T₀ : T₀ ≤ t n := (le_max_left _ _).trans htn_gt.le
  have htn_exp : Real.exp 1 < t n := (le_max_right _ _).trans_lt htn_gt
  have htn_ge1 : 1 ≤ t n := le_trans (by linarith [Real.exp_one_gt_d9]) htn_exp.le
  have htn_pos : 0 < t n := zero_lt_one.trans_le htn_ge1
  have hlogt_pos : 0 < Real.log (t n) := Real.log_pos
    (lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) < Real.exp 1) htn_exp.le)
  let pn : ℝ := PZ (t n)
  let Φ : Ω → ℝ := fun ω ↦ (pn / pHat X Y n (t n) ω) *
    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω
  let J : Ω → ℝ := fun ω ↦ ∫ y in Set.Ioi (t n), pHat X Y n y ω / y
  let E : ℝ := ∫ y in Set.Ioi (t n), PZ y / y
  let Ψ : Ω → ℝ := fun ω ↦ J ω / pn - γZ
  have hPZ_int : IntegrableOn (fun y : ℝ ↦ PZ y / y) (Set.Ioi (t n)) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : -(αZ / 2 + 1) < -1) htn_pos)).mono'
      ((measurable_tailProb μ (censoredSample X Y 1)).div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : t n < y)
    have hy_pos : 0 < y := htn_pos.trans hy
    obtain ⟨hPZy_eq, hLZy_le⟩ := hT₀ y (htn_T₀.trans hy.le)
    have hPZy_eq' : tailProb μ (censoredSample X Y 1) y = LZ y * y ^ (-αZ) := hPZy_eq
    rw [Real.norm_of_nonneg (div_nonneg (tailProb_nonneg μ _ y) hy_pos.le), hPZy_eq']
    calc LZ y * y ^ (-αZ) / y ≤ y ^ (αZ / 2) * y ^ (-αZ) / y :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hLZy_le (Real.rpow_nonneg hy_pos.le _)) hy_pos.le
      _ = y ^ (-(αZ / 2 + 1)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one y, mul_assoc, ← Real.rpow_add hy_pos,
            ← Real.rpow_add hy_pos]; congr 1; ring
  have hJ_meas : Measurable J := by
    have hjoint : Measurable (Function.uncurry fun y (ω : Ω) ↦ pHat X Y n y ω / y) :=
      (measurable_uncurry_pHat
        (fun i hi ↦ hA1.measurable_X (Finset.mem_Icc.mp hi).1)
        (fun i hi ↦ hA1.measurable_Y (Finset.mem_Icc.mp hi).1)).div measurable_fst
    exact (hjoint.stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Ioi (t n)))).measurable
  have hJ_bdd : ∀ ω, |J ω| ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
      Real.log (max (censoredSample X Y i ω) (t n) / t n) := fun ω ↦ by
    dsimp only [J]; rw [integral_Ioi_pHat_div X Y n htn_pos ω]
    have hterm_nn : ∀ i ∈ Finset.Icc 1 n, 0 ≤ Real.log (censoredSample X Y i ω / t n) *
        {ω' | t n ≤ censoredSample X Y i ω'}.indicator 1 ω := fun i _ ↦ by
      by_cases hzi : t n ≤ censoredSample X Y i ω
      · rw [Set.indicator_of_mem hzi, Pi.one_apply, mul_one]
        exact Real.log_nonneg ((one_le_div htn_pos).mpr hzi)
      · rw [Set.indicator_of_notMem hzi, mul_zero]
    rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nn))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    by_cases hzi : t n ≤ censoredSample X Y i ω
    · rw [Set.indicator_of_mem hzi, Pi.one_apply, mul_one, max_eq_left hzi]
    · rw [Set.indicator_of_notMem hzi, mul_zero, max_eq_right (le_of_not_ge hzi),
        div_self htn_pos.ne', Real.log_one]
  have hmem_J : MemLp J (ENNReal.ofReal (2 * m)) μ := by
    have hZ_meas : ∀ i ≥ 1, Measurable (censoredSample X Y i) := fun _ hi ↦
      measurable_censoredSample (hA1.measurable_X hi) (hA1.measurable_Y hi)
    have hterm_mem : ∀ i ∈ Finset.Icc 1 n,
        MemLp (fun ω ↦ Real.log (max (censoredSample X Y i ω) (t n) / t n))
          (ENNReal.ofReal (2 * m)) μ := fun i hi ↦ by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hlog_meas : Measurable (fun ω ↦ Real.log (max (censoredSample X Y i ω) (t n) / t n)) :=
        Real.measurable_log.comp (((hZ_meas i hi1).max measurable_const).div measurable_const)
      refine (integrable_norm_rpow_iff hlog_meas.aestronglyMeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)) ENNReal.ofReal_ne_top).mp ?_
      rw [ENNReal.toReal_ofReal (by linarith)]
      have hident_log : IdentDistrib
          (fun ω ↦ ‖Real.log (max (censoredSample X Y i ω) (t n) / t n)‖ ^ (2 * m))
          (fun ω ↦ ‖Real.log (max (censoredSample X Y 1 ω) (t n) / t n)‖ ^ (2 * m)) μ μ :=
        (hA1.identDistrib_censoredSample hi1).comp
          (((measurable_id.max measurable_const).div measurable_const).log.norm.pow_const (2 * m))
      rw [hident_log.integrable_iff]
      let αHalf : ℝ := αZ / 2
      have hαHalf_pos : 0 < αHalf := half_pos hαZ_pos
      let kNat : ℕ := Nat.ceil (2 * m)
      have hkNat_ge : 2 * m ≤ (kNat : ℝ) := Nat.le_ceil (2 * m)
      have hdom_rpow : ∀ ω, ‖Real.log (max (censoredSample X Y 1 ω) (t n) / t n)‖ ^ (2 * m) ≤
          1 + (kNat.factorial : ℝ) / (αHalf / 2) ^ kNat *
            (max (censoredSample X Y 1 ω) (t n) / t n) ^ (αHalf / 2) := fun ω ↦ by
        let u : ℝ := Real.log (max (censoredSample X Y 1 ω) (t n) / t n)
        have hu_nn : 0 ≤ u := Real.log_nonneg ((one_le_div htn_pos).mpr (le_max_right _ _))
        rw [Real.norm_of_nonneg hu_nn]
        have hu_le : u ^ (2 * m) ≤ 1 + u ^ kNat := by
          by_cases hu1 : u ≤ 1
          · exact (Real.rpow_le_one hu_nn hu1 (by linarith)).trans
              (le_add_of_nonneg_right (pow_nonneg hu_nn _))
          · push Not at hu1; rw [← Real.rpow_natCast u kNat]
            exact (Real.rpow_le_rpow_of_exponent_le hu1.le hkNat_ge).trans
              (le_add_of_nonneg_left zero_le_one)
        have hexp_bound : ((αHalf / 2) * u) ^ kNat / (kNat.factorial : ℝ) ≤
            Real.exp ((αHalf / 2) * u) :=
          (Finset.single_le_sum (fun j _ ↦ div_nonneg
            (pow_nonneg (mul_nonneg (by positivity) hu_nn) j) (Nat.cast_nonneg _))
            (Finset.mem_range.mpr (Nat.lt_succ_self kNat))).trans
            (Real.sum_le_exp_of_nonneg (mul_nonneg (by positivity) hu_nn) (kNat + 1))
        have hu_k : u ^ kNat ≤ (kNat.factorial : ℝ) / (αHalf / 2) ^ kNat *
            (max (censoredSample X Y 1 ω) (t n) / t n) ^ (αHalf / 2) := by
          have hexp_eq : Real.exp ((αHalf / 2) * u) =
              (max (censoredSample X Y 1 ω) (t n) / t n) ^ (αHalf / 2) := by
            dsimp only [u]; rw [mul_comm, Real.exp_mul,
              Real.exp_log (div_pos (lt_of_lt_of_le htn_pos (le_max_right _ _)) htn_pos)]
          rw [← hexp_eq]
          have hfact_pos : (0 : ℝ) < kNat.factorial := Nat.cast_pos.mpr (Nat.factorial_pos kNat)
          have ha_pos : (0 : ℝ) < (αHalf / 2) ^ kNat := pow_pos (by positivity) kNat
          rw [mul_pow] at hexp_bound
          rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos, mul_comm]
          exact ((div_le_iff₀ hfact_pos).mp hexp_bound).trans_eq (mul_comm _ _)
        linarith
      have hmax_int :
          Integrable (fun ω ↦ (max (censoredSample X Y 1 ω) (t n) / t n) ^ (αHalf / 2)) μ := by
        let q : ℝ := αHalf / 2
        have hq_pos : 0 < q := by positivity
        have hq_lt_αHalf : q < αHalf := half_lt_self hαHalf_pos
        have hnonneg : ∀ ω, 0 ≤ (max (censoredSample X Y 1 ω) (t n) / t n) ^ q := fun ω ↦
          Real.rpow_nonneg (div_nonneg (le_trans htn_pos.le (le_max_right _ _)) htn_pos.le) q
        have hmeas_q : Measurable (fun ω ↦ (max (censoredSample X Y 1 ω) (t n) / t n) ^ q) :=
          (((hZ_meas 1 le_rfl).max measurable_const).div measurable_const).pow_const q
        refine ⟨hmeas_q.aestronglyMeasurable, ?_⟩
        change ∫⁻ ω, ‖(max (censoredSample X Y 1 ω) (t n) / t n) ^ q‖ₑ ∂μ < ⊤
        simp_rw [Real.eNorm_of_nonneg (hnonneg _)]
        rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hnonneg) hmeas_q.aemeasurable,
          ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
          lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
        refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
        · calc ∫⁻ r in Set.Ioc (0 : ℝ) 1, μ {ω | r < (max (censoredSample X Y 1 ω) (t n) / t n) ^ q}
              ≤ ∫⁻ _r in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
                setLIntegral_mono' measurableSet_Ioc fun r _ ↦
                  (measure_mono (Set.subset_univ _)).trans_eq measure_univ
            _ < ⊤ := by simp [Real.volume_Ioc]
        · have htail_r : ∀ r ∈ Set.Ioi (1 : ℝ),
              μ {ω | r < (max (censoredSample X Y 1 ω) (t n) / t n) ^ q} ≤
                ENNReal.ofReal (r ^ (-(αHalf / q))) := fun r (hr : 1 < r) ↦ by
            have hr_pos : 0 < r := zero_lt_one.trans hr
            let y : ℝ := t n * r ^ (1 / q)
            have hy_gt : t n < y :=
              lt_mul_of_one_lt_right htn_pos (Real.one_lt_rpow hr (by positivity))
            have hset_sub : {ω | r < (max (censoredSample X Y 1 ω) (t n) / t n) ^ q} ⊆
                {ω | y < censoredSample X Y 1 ω} := fun ω hω ↦ by
              simp only [Set.mem_ofPred_eq] at hω ⊢
              have h1 : r ^ (1 / q) < max (censoredSample X Y 1 ω) (t n) / t n := by
                calc r ^ (1 / q) < ((max (censoredSample X Y 1 ω) (t n) / t n) ^ q) ^ (1 / q) :=
                      Real.rpow_lt_rpow hr_pos.le hω (by positivity)
                  _ = max (censoredSample X Y 1 ω) (t n) / t n := by
                      rw [← Real.rpow_mul
                        (div_nonneg (le_trans htn_pos.le (le_max_right _ _)) htn_pos.le),
                        mul_one_div_cancel hq_pos.ne', Real.rpow_one]
              have h2 : y < max (censoredSample X Y 1 ω) (t n) := by
                dsimp only [y]; rw [mul_comm]; exact (lt_div_iff₀ htn_pos).mp h1
              rcases le_or_gt (censoredSample X Y 1 ω) (t n) with hle | hlt
              · rw [max_eq_right hle] at h2; linarith
              · rwa [max_eq_left hlt.le] at h2
            obtain ⟨hPZy_eq, hLZy_le⟩ := hT₀ y (htn_T₀.trans hy_gt.le)
            have hPZy_le : PZ y ≤ r ^ (-(αHalf / q)) := by
              rw [hPZy_eq]; have hy_pos : 0 < y := htn_pos.trans hy_gt
              calc LZ y * y ^ (-αZ) ≤ y ^ (αZ / 2) * y ^ (-αZ) :=
                    mul_le_mul_of_nonneg_right hLZy_le (Real.rpow_nonneg hy_pos.le _)
                _ = y ^ (-αHalf) := by
                    rw [← Real.rpow_add hy_pos]; dsimp only [αHalf]; congr 1; ring
                _ ≤ (r ^ (1 / q)) ^ (-αHalf) :=
                    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr_pos _)
                      (le_mul_of_one_le_left (Real.rpow_nonneg hr_pos.le _) htn_ge1)
                      (neg_nonpos.mpr hαHalf_pos.le)
                _ = r ^ (-(αHalf / q)) := by rw [← Real.rpow_mul hr_pos.le]; congr 1; ring
            calc μ {ω | r < (max (censoredSample X Y 1 ω) (t n) / t n) ^ q}
                ≤ μ {ω | y < censoredSample X Y 1 ω} := measure_mono hset_sub
              _ = ENNReal.ofReal (PZ y) := by
                  dsimp only [PZ]; rw [tailProb_def, measureReal_def]
                  exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
              _ ≤ ENNReal.ofReal (r ^ (-(αHalf / q))) := ENNReal.ofReal_le_ofReal hPZy_le
          calc ∫⁻ r in Set.Ioi (1 : ℝ), μ {ω | r < (max (censoredSample X Y 1 ω) (t n) / t n) ^ q}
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
          |>.log.norm.pow_const (2 * m)).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hdom_rpow ω)
    exact ((memLp_finsetSum (Finset.Icc 1 n) hterm_mem).const_mul (1 / (n : ℝ))).mono'
      hJ_meas.aestronglyMeasurable (.of_forall hJ_bdd)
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
  have hmem_Φ : MemLp Φ (ENNReal.ofReal (2 * m)) μ := memLp_of_measurable_of_bound hΦ_meas hΦ_bdd
  have hΨ_split : Ψ = (fun ω ↦ (1 / pn) * (J ω - E)) + fun _ : Ω ↦ (1 / pn) * E - γZ := by
    ext ω; dsimp only [Ψ, Pi.add_apply]; field_simp [hpn_pos.ne']; ring
  have hJE_eq : ∀ ω, J ω - E = ∫ y in Set.Ioi (t n), (pHat X Y n y ω - PZ y) / y := fun ω ↦ by
    dsimp only [J, E]; rw [← integral_sub (integrableOn_Ioi_pHat_div X Y n htn_pos ω) hPZ_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  have hmem_J1 : MemLp (fun ω ↦ (1 / pn) * (J ω - E)) (ENNReal.ofReal (2 * m)) μ :=
    (hmem_J.sub (memLp_const E)).const_mul (1 / pn)
  have hmem_J2 : MemLp (fun _ : Ω ↦ (1 / pn) * E - γZ) (ENNReal.ofReal (2 * m)) μ := memLp_const _
  have hmem_Ψ : MemLp Ψ (ENNReal.ofReal (2 * m)) μ := by rw [hΨ_split]; exact hmem_J1.add hmem_J2
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg zero_le_one, mul_one] at h1
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity)] at h2
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) lpNorm_nonneg),
    Real.norm_of_nonneg (by positivity)] at h3
  simp only [Function.comp_apply, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hlogt_pos κ))] at h4
  have hΨ_norm : lpNorm Ψ (ENNReal.ofReal (2 * m)) μ ≤
      K₃ * (1 / (pn * Real.sqrt (n : ℝ))) + K₄ * (1 / Real.log (t n) ^ κ) := by
    rw [hΨ_split]
    calc lpNorm ((fun ω ↦ (1 / pn) * (J ω - E)) + fun _ : Ω ↦ (1 / pn) * E - γZ)
            (ENNReal.ofReal (2 * m)) μ
        ≤ lpNorm (fun ω ↦ (1 / pn) * (J ω - E)) (ENNReal.ofReal (2 * m)) μ +
            lpNorm (fun _ : Ω ↦ (1 / pn) * E - γZ) (ENNReal.ofReal (2 * m)) μ :=
          lpNorm_add_le' hmem_J1 hmem_J2 (ENNReal.one_le_ofReal.mpr (by linarith))
      _ ≤ K₃ * (1 / (pn * Real.sqrt (n : ℝ))) + K₄ * (1 / Real.log (t n) ^ κ) := by
          refine add_le_add ?_ ?_
          · have hcongr_norm : lpNorm (fun ω ↦ J ω - E) (ENNReal.ofReal (2 * m)) μ =
                lpNorm (fun ω ↦ ∫ y in Set.Ioi (t n), (pHat X Y n y ω - PZ y) / y)
                  (ENNReal.ofReal (2 * m)) μ := by congr 1; ext ω; exact hJE_eq ω
            rw [lpNorm_const_mul_eq' (by positivity), hcongr_norm]
            exact h3.trans (mul_le_mul_of_nonneg_right (le_max_left C₃ 0) (by positivity))
          · have hc_norm : lpNorm (fun _ : Ω ↦ (1 / pn) * E - γZ) (ENNReal.ofReal (2 * m)) μ ≤
                |(1 / pn) * E - γZ| := by
              rw [lpNorm_const (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith)))
                (IsProbabilityMeasure.ne_zero μ)]
              simp [Real.norm_eq_abs]
            have h4' : |(1 / pn) * E - γZ| ≤ K₄ * (1 / Real.log (t n) ^ κ) := by
              dsimp only [pn, E]
              exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left C₄ 0) (by positivity))
            exact hc_norm.trans h4'
  have hzeta_split : (fun ω ↦ zetaHat X Y t s n ω - γZ) =
      (fun ω ↦ Ψ ω * Φ ω) + fun ω ↦ γZ * (Φ ω - 1) := by
    ext ω; dsimp only [Ψ, Φ, J, pn, Pi.add_apply]; rw [zetaHat_apply, one_div_mul_eq_div]
    have hcancel : (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / PZ (t n) *
        (PZ (t n) / pHat X Y n (t n) ω) =
        (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / pHat X Y n (t n) ω :=
      div_mul_div_cancel₀ hpn_pos.ne'
    calc (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / pHat X Y n (t n) ω *
          {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - γZ
        = ((∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / PZ (t n)) *
            (PZ (t n) / pHat X Y n (t n) ω *
              {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) - γZ := by
          rw [← mul_assoc, hcancel]
      _ = ((∫ y in Set.Ioi (t n), pHat X Y n y ω / y) / PZ (t n) - γZ) *
            (PZ (t n) / pHat X Y n (t n) ω *
              {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω) +
          γZ * (PZ (t n) / pHat X Y n (t n) ω *
            {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω - 1) := by
          ring
  have hmem_term1 : MemLp (fun ω ↦ Ψ ω * Φ ω) (ENNReal.ofReal m) μ :=
    memLp_mul_of_memLp_two_mul (by linarith) hmem_Ψ hmem_Φ
  have hmem_term2 : MemLp (fun ω ↦ γZ * (Φ ω - 1)) (ENNReal.ofReal m) μ :=
    memLp_of_measurable_of_bound ((hΦ_meas.sub measurable_const).const_mul γZ)
      (C := γZ * (pn / s n + 1)) fun ω ↦ by
      rw [abs_mul, abs_of_pos hγZ_pos]; refine mul_le_mul_of_nonneg_left ?_ hγZ_pos.le
      linarith [abs_sub (Φ ω) (1 : ℝ), abs_one (α := ℝ), hΦ_bdd ω]
  have hΦ_le_K₁ : lpNorm Φ (ENNReal.ofReal (2 * m)) μ ≤ K₁ := h1.trans (le_max_left C₁ 0)
  have hΦ1_le_K₂ : lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal m) μ ≤
      K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ))) :=
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
  rw [Real.norm_of_nonneg lpNorm_nonneg, Real.norm_of_nonneg (by positivity), hzeta_split]
  calc lpNorm ((fun ω ↦ Ψ ω * Φ ω) + fun ω ↦ γZ * (Φ ω - 1)) (ENNReal.ofReal m) μ
      ≤ lpNorm (fun ω ↦ Ψ ω * Φ ω) (ENNReal.ofReal m) μ +
          lpNorm (fun ω ↦ γZ * (Φ ω - 1)) (ENNReal.ofReal m) μ :=
        lpNorm_add_le' hmem_term1 hmem_term2 (ENNReal.one_le_ofReal.mpr (by linarith))
    _ ≤ lpNorm Ψ (ENNReal.ofReal (2 * m)) μ * lpNorm Φ (ENNReal.ofReal (2 * m)) μ +
          γZ * lpNorm (fun ω ↦ Φ ω - 1) (ENNReal.ofReal m) μ := by
        rw [lpNorm_const_mul_eq' hγZ_pos.le]
        exact add_le_add (lpNorm_mul_le_lpNorm_two_mul (by linarith) hmem_Ψ hmem_Φ) le_rfl
    _ ≤ (K₃ * (1 / (pn * Real.sqrt (n : ℝ))) + K₄ * (1 / Real.log (t n) ^ κ)) * K₁ +
          γZ * (K₂ * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ)))) :=
        add_le_add (mul_le_mul hΨ_norm hΦ_le_K₁ lpNorm_nonneg (by positivity))
          (mul_le_mul_of_nonneg_left hΦ1_le_K₂ hγZ_pos.le)
    _ ≤ C * (1 / (s n * Real.sqrt (n : ℝ)) + 1 / (pn * Real.sqrt (n : ℝ)) +
          1 / Real.log (t n) ^ κ) := by
        dsimp only [C]
        have ha : 0 ≤ 1 / (s n * Real.sqrt (n : ℝ)) := by positivity
        have hb : 0 ≤ 1 / (pn * Real.sqrt (n : ℝ)) := by positivity
        have hc : 0 ≤ 1 / Real.log (t n) ^ κ := by positivity
        have hK1 : 0 ≤ K₁ := le_max_right C₁ 0; have hK2 : 0 ≤ K₂ := le_max_right C₂ 0
        have hK3 : 0 ≤ K₃ := le_max_right C₃ 0; have hK4 : 0 ≤ K₄ := le_max_right C₄ 0
        nlinarith [mul_nonneg hK1 hK3, mul_nonneg hK1 hK4, mul_nonneg hγZ_pos.le hK2]
/-- Under `AssumptionA1`, `AssumptionA2`, `AssumptionA3`, `ConditionSTA3 t s γ0`, and `2 ≤ m`,
$\|\widehat{\zeta}_n - \gamma_Z\|_m = O((\log n)^{-\kappa})$. -/
theorem lpNorm_zetaHat_sub_isBigO_of_conditionSTA3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY γ0 κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hA3 : AssumptionA3 γX γY γ0) (hst : ConditionSTA3 t s γ0) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ zetaHat X Y t s n ω - gammaZ γX γY) (ENNReal.ofReal m) μ)
      =O[atTop] (fun n : ℕ ↦ 1 / Real.log (n : ℝ) ^ κ) := by
  obtain ⟨η, -, -, -, hs_b, hPZ_b, ht_b, hη_b⟩ := conditionSTA3_tail_bounds hA1 hA2 hA3 hst
  exact (lpNorm_zetaHat_sub_isBigO hA1 hA2 (conditionST_iff.mpr (Or.inl ⟨γ0, hA3, hst⟩)) hm).trans
    (((hs_b.trans hη_b).add (hPZ_b.trans hη_b)).add ht_b)
/-- Under `AssumptionA1`, `AssumptionA2`, `ConditionSTLog t s`, and `2 ≤ m`,
$\|\widehat{\zeta}_n - \gamma_Z\|_m = O((\log \log n)^{-\kappa})$. -/
theorem lpNorm_zetaHat_sub_isBigO_of_conditionSTLog {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY κ : ℝ} {t s : ℕ → ℝ} {m : ℝ}
    (hA1 : AssumptionA1 μ X Y LX LY γX γY) (hA2 : AssumptionA2 LX LY κ)
    (hst : ConditionSTLog t s) (hm : 2 ≤ m) :
    (fun n : ℕ ↦ lpNorm (fun ω ↦ zetaHat X Y t s n ω - gammaZ γX γY) (ENNReal.ofReal m) μ)
      =O[atTop] (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) ^ κ) := by
  obtain ⟨-, -, hs_b, hPZ_b, ht_b⟩ := conditionSTLog_tail_bounds hA1 hA2 hst
  exact (lpNorm_zetaHat_sub_isBigO hA1 hA2 (conditionST_iff.mpr (Or.inr hst)) hm).trans
    ((hs_b.add hPZ_b).add ht_b)
end ZetaConvergence
end Papers.arxiv_1808_08320
