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

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Statistics.Survival.CompetingRisks

/-!
# Heavy-Tail Censored Sample Statistics, Regularity Assumptions, and Tail Index Estimator

Foundational probabilistic definitions, model assumptions, empirical survival and uncensored
subdistribution estimators, threshold-sequence regimes, and the truncated ratio tail-index estimator
under independent random right censoring.

## Main declarations

- `Papers.arxiv_1808_08320.tailProb`, `Papers.arxiv_1808_08320.tailProb_eq_survivalFun_map`,
  `Papers.arxiv_1808_08320.measure_eq_zero_of_continuousAt_tailProb`,
  `Papers.arxiv_1808_08320.measureReal_le_eq_tailProb_of_continuousAt`: strict upper-tail
  probability function $P_K(x) = \mu(\{K > x\})$, pushforward survival representation, and
  continuity/atomless identities.
- `Papers.arxiv_1808_08320.censoredSample`, `Papers.arxiv_1808_08320.uncensoredIndicator`:
  right-censored sample $Z_i = \min(X_i, Y_i)$ and real-valued uncensored indicator
  $\delta_i = \mathbf{1}_{X_i \le Y_i}$.
- `Papers.arxiv_1808_08320.AssumptionA1`, `Papers.arxiv_1808_08320.ConditionA2`,
  `Papers.arxiv_1808_08320.ConditionA2.isSlowlyVarying`,
  `Papers.arxiv_1808_08320.AssumptionA2`, `Papers.arxiv_1808_08320.AssumptionA3`: standing
  heavy-tail random censoring assumptions A1–A3 and verification that normalized logarithmic
  derivative decay implies Karamata slow variation.
- `Papers.arxiv_1808_08320.pHat`, `Papers.arxiv_1808_08320.qHat`,
  `Papers.arxiv_1808_08320.ConditionSTA3`, `Papers.arxiv_1808_08320.ConditionSTLog`,
  `Papers.arxiv_1808_08320.ConditionST`, `Papers.arxiv_1808_08320.rhoHat`,
  `Papers.arxiv_1808_08320.zetaHat`, `Papers.arxiv_1808_08320.zetaHat_eq_sum_log`: empirical
  tail and uncensored-tail statistics $\widehat{p}(x)$ and $\widehat{q}(x)$, threshold regimes
  $(t(n), s(n))$, intermediate estimators $\widehat{\rho}$ and $\widehat{\zeta}$, and the
  integral-to-logarithmic-sum identity.
- `Papers.arxiv_1808_08320.truncationThreshold`, `Papers.arxiv_1808_08320.tailIndexEstimator`,
  `Papers.arxiv_1808_08320.relativeError`: truncation sequence $H_n = 1 / \log \log n$, truncated
  ratio estimator $(\widehat{\zeta} / \widehat{\rho}) \mathbf{1}_{\widehat{\rho} \ge H_n}$ of
  $\gamma_X$, and finite-sample relative estimation error.

## Source correspondence

Corresponds to Section 1.2 and Section 4 of `Draft_2_Tail_Index.tex` (`arXiv:1808.08320v1`):
- Eq. (1) and Table 1: `tailProb`, `censoredSample`,
  `uncensoredIndicator`, `AssumptionA1`, `ConditionA2`, `AssumptionA2`, `AssumptionA3`.
- Definition 1 (Eqs. (6)–(7)): `pHat`, `qHat`.
- Definition 2 (Eqs. (8)–(9)): `ConditionSTA3`, `ConditionSTLog`, `ConditionST`,
  `rhoHat`.
- Definition 3 (Eq. (10)): `zetaHat`, `integral_Ioi_pHat_div`, `zetaHat_eq_sum_log`.
- Theorem 1, Theorem 2, and Section 4 relative-error display:
  `truncationThreshold`, `tailIndexEstimator`, `relativeError`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_1808_08320

/-! ### 1. Strict upper-tail probability and continuity helpers -/

section TailProb

/-- The strict upper-tail probability $P_K(x) = \mu(\{\omega \mid x < K(\omega)\})$ of a
real-valued random variable $K$ under a measure $\mu$. -/
noncomputable def tailProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → ℝ) (x : ℝ) :
    ℝ :=
  μ.real {ω | x < K ω}

/-- Definitional expansion of `tailProb`. -/
theorem tailProb_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → ℝ) (x : ℝ) :
    tailProb μ K x = μ.real {ω | x < K ω} := by rfl

/-- On a probability space, `tailProb μ K` coincides with the pushforward survival function
`survivalFun (μ.map K)` for any measurable random variable `K`. -/
theorem tailProb_eq_survivalFun_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → ℝ} (hK : Measurable K) (x : ℝ) :
    tailProb μ K x = survivalFun (μ.map K) x := by
  let _ : IsProbabilityMeasure (μ.map K) :=
    ⟨by rw [Measure.map_apply hK MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [tailProb_def, survivalFun_eq_measureReal_Ioi, map_measureReal_apply hK measurableSet_Ioi]
  rfl

/-- On any finite measure space, `tailProb μ K` is antitone. -/
theorem antitone_tailProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (K : Ω → ℝ) : Antitone (tailProb μ K) :=
  fun _ _ hxy ↦ measureReal_mono fun _ h ↦ hxy.trans_lt h

/-- For any measure `μ` and function `K`, `tailProb μ K` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_tailProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → ℝ) :
    Measurable (tailProb μ K) := by
  have hant : Antitone (fun x : ℝ ↦ μ {ω | x < K ω}) :=
    fun _ _ hxy ↦ measure_mono fun _ h ↦ hxy.trans_lt h
  exact ENNReal.measurable_toReal.comp hant.measurable

/-- `tailProb μ K` is everywhere nonnegative. -/
theorem tailProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (K : Ω → ℝ) (x : ℝ) :
    0 ≤ tailProb μ K x := measureReal_nonneg

/-- On a probability space, `tailProb μ K` is everywhere bounded above by `1`. -/
theorem tailProb_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → ℝ) (x : ℝ) : tailProb μ K x ≤ 1 := measureReal_le_one

/-- On a probability space, `tailProb μ K x → 0` as `x → +∞` for measurable `K`. -/
theorem tendsto_tailProb_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → ℝ} (hK : Measurable K) :
    Tendsto (tailProb μ K) atTop (𝓝 0) := by
  rw [funext (tailProb_eq_survivalFun_map hK)]
  exact tendsto_survivalFun_atTop (μ.map K)

/-- Identically distributed real random variables have identical `tailProb` functions. -/
theorem tailProb_congr_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {K₁ : Ω₁ → ℝ} {K₂ : Ω₂ → ℝ}
    (h : IdentDistrib K₁ K₂ μ₁ μ₂) (x : ℝ) :
    tailProb μ₁ K₁ x = tailProb μ₂ K₂ x := by
  rw [tailProb_def, tailProb_def, measureReal_def, measureReal_def]
  exact congr_arg ENNReal.toReal (h.measure_mem_eq measurableSet_Ioi)

/-- If `tailProb μ K` is continuous at `x` for measurable `K` on a probability space, then `K` has
no atom at `x`: `μ {ω | K ω = x} = 0`. -/
theorem measure_eq_zero_of_continuousAt_tailProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → ℝ} (hK : Measurable K) {x : ℝ}
    (hc : ContinuousAt (tailProb μ K) x) :
    μ {ω | K ω = x} = 0 := by
  let _ : IsProbabilityMeasure (μ.map K) :=
    ⟨by rw [Measure.map_apply hK MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsurv : ContinuousAt (survivalFun (μ.map K)) x := by
    rwa [← funext (tailProb_eq_survivalFun_map hK)]
  have hmap := (continuousAt_survivalFun_iff (μ.map K) x).mp hsurv
  rwa [Measure.map_apply hK (measurableSet_singleton x)] at hmap

/-- At any continuity point `x` of `tailProb μ K`, the weak upper-tail probability
`μ.real {ω | x ≤ K ω}` coincides with `tailProb μ K x`. -/
theorem measureReal_le_eq_tailProb_of_continuousAt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : Ω → ℝ} (hK : Measurable K) {x : ℝ}
    (hc : ContinuousAt (tailProb μ K) x) :
    μ.real {ω | x ≤ K ω} = tailProb μ K x := by
  let _ : IsProbabilityMeasure (μ.map K) :=
    ⟨by rw [Measure.map_apply hK MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsing := measureReal_singleton_eq_sub_survivalFun (μ.map K) x
  have h0 : (μ.map K) {x} = 0 := by
    rw [Measure.map_apply hK (measurableSet_singleton x)]
    exact measure_eq_zero_of_continuousAt_tailProb hK hc
  rw [measureReal_def, h0, ENNReal.toReal_zero] at hsing
  rw [tailProb_eq_survivalFun_map hK, ← sub_eq_zero.mp hsing.symm,
    map_measureReal_apply hK measurableSet_Ici]
  rfl

end TailProb

/-! ### 2. Right-censored sample and uncensored indicator -/

section CensoredSample

/-- The $i$-th right-censored observation $Z_i(\omega) = \min(X_i(\omega), Y_i(\omega))$. -/
def censoredSample {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := min (X i ω) (Y i ω)

/-- Definitional expansion of `censoredSample`. -/
theorem censoredSample_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) :
    censoredSample X Y i = fun ω ↦ min (X i ω) (Y i ω) := by rfl

@[simp, grind =]
theorem censoredSample_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    censoredSample X Y i ω = min (X i ω) (Y i ω) := by rfl

/-- `censoredSample X Y i` agrees with `censoredTime (X i) (Y i)`. -/
theorem censoredSample_eq_censoredTime {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) :
    censoredSample X Y i = censoredTime (X i) (Y i) := by
  ext ω; rw [censoredSample_apply, censoredTime_apply]

/-- For measurable `X i` and `Y i`, `censoredSample X Y i` is Borel measurable. -/
@[fun_prop]
theorem measurable_censoredSample {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {i : ℕ}
    (hX : Measurable (X i)) (hY : Measurable (Y i)) :
    Measurable (censoredSample X Y i) := hX.min hY

/-- The real-valued uncensored event indicator $\delta_i(\omega) = \mathbf{1}_{X_i \le Y_i}(\omega)$
of the $i$-th observation. -/
noncomputable def uncensoredIndicator {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  {ω' | X i ω' ≤ Y i ω'}.indicator 1 ω

/-- Definitional expansion of `uncensoredIndicator`. -/
theorem uncensoredIndicator_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) :
    uncensoredIndicator X Y i = {ω' | X i ω' ≤ Y i ω'}.indicator 1 := by rfl

@[simp, grind =]
theorem uncensoredIndicator_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    uncensoredIndicator X Y i ω = {ω' | X i ω' ≤ Y i ω'}.indicator 1 ω := by rfl

/-- When `X i ω ≤ Y i ω`, `uncensoredIndicator X Y i ω = 1`. -/
theorem uncensoredIndicator_of_le {Ω : Type*} {X Y : ℕ → Ω → ℝ} {i : ℕ} {ω : Ω}
    (h : X i ω ≤ Y i ω) : uncensoredIndicator X Y i ω = 1 :=
  Set.indicator_of_mem h 1

/-- When `Y i ω < X i ω`, `uncensoredIndicator X Y i ω = 0`. -/
theorem uncensoredIndicator_of_lt {Ω : Type*} {X Y : ℕ → Ω → ℝ} {i : ℕ} {ω : Ω}
    (h : Y i ω < X i ω) : uncensoredIndicator X Y i ω = 0 :=
  Set.indicator_of_notMem h.not_ge 1

/-- Bridge between the real-valued `uncensoredIndicator` and the Boolean `eventIndicator`. -/
theorem uncensoredIndicator_eq_ite_eventIndicator {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    uncensoredIndicator X Y i ω = if eventIndicator (X i) (Y i) ω then 1 else 0 := by
  by_cases h : X i ω ≤ Y i ω
  · rw [uncensoredIndicator_of_le h, ite_eq_left (eventIndicator_eq_true_iff.mpr h)]
  · rw [uncensoredIndicator_of_lt (lt_of_not_ge h),
      ite_eq_right (by rw [eventIndicator_eq_true_iff]; exact h)]

/-- For measurable `X i` and `Y i`, `uncensoredIndicator X Y i` is Borel measurable. -/
@[fun_prop]
theorem measurable_uncensoredIndicator {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {i : ℕ}
    (hX : Measurable (X i)) (hY : Measurable (Y i)) :
    Measurable (uncensoredIndicator X Y i) :=
  measurable_const.indicator (measurableSet_le hX hY)

/-- `uncensoredIndicator X Y i ω` is nonnegative. -/
theorem uncensoredIndicator_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    0 ≤ uncensoredIndicator X Y i ω :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- `uncensoredIndicator X Y i ω` is bounded above by `1`. -/
theorem uncensoredIndicator_le_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    uncensoredIndicator X Y i ω ≤ 1 := by
  rw [uncensoredIndicator_eq_ite_eventIndicator]
  split_ifs <;> norm_num

/-- Idempotence `δ_i^2 = δ_i` of the `{0, 1}`-valued `uncensoredIndicator`. -/
theorem uncensoredIndicator_mul_self {Ω : Type*} (X Y : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    uncensoredIndicator X Y i ω * uncensoredIndicator X Y i ω = uncensoredIndicator X Y i ω := by
  by_cases h : X i ω ≤ Y i ω
  · rw [uncensoredIndicator_of_le h, mul_one]
  · rw [uncensoredIndicator_of_lt (lt_of_not_ge h), mul_zero]

end CensoredSample

/-! ### 3. Standing heavy-tail random censoring assumptions A1, A2, and A3 -/

section Assumptions

/-- Standing model assumption A1: $(X_i)_{i \ge 1}$ and $(Y_i)_{i \ge 1}$ are mutually independent
sequences of i.i.d. real random variables under $\mu$ with positive tail indices $\gamma_X$ and
$\gamma_Y$, and regularly varying upper tails $P_X(x) = L_X(x) x^{-1/\gamma_X}$ and
$P_Y(x) = L_Y(x) x^{-1/\gamma_Y}$ for slowly varying $L_X, L_Y$. -/
def AssumptionA1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : ℕ → Ω → ℝ)
    (LX LY : ℝ → ℝ) (γX γY : ℝ) : Prop :=
  0 < γX ∧ 0 < γY ∧ (∀ i ≥ 1, Measurable (X i)) ∧ (∀ i ≥ 1, Measurable (Y i)) ∧
    iIndepFun (Sum.elim (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1) (fun i : {k : ℕ // 1 ≤ k} ↦ Y i.1)) μ ∧
    (∀ i ≥ 1, IdentDistrib (X i) (X 1) μ μ) ∧ (∀ i ≥ 1, IdentDistrib (Y i) (Y 1) μ μ) ∧
    Asymptotics.IsSlowlyVarying LX ∧ Asymptotics.IsSlowlyVarying LY ∧
    (∀ᶠ x in atTop, tailProb μ (X 1) x = LX x * x ^ (-1 / γX)) ∧
    (∀ᶠ x in atTop, tailProb μ (Y 1) x = LY x * x ^ (-1 / γY))

/-- Definitional expansion of `AssumptionA1`. -/
theorem assumptionA1_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : ℕ → Ω → ℝ)
    (LX LY : ℝ → ℝ) (γX γY : ℝ) :
    AssumptionA1 μ X Y LX LY γX γY =
      (0 < γX ∧ 0 < γY ∧ (∀ i ≥ 1, Measurable (X i)) ∧ (∀ i ≥ 1, Measurable (Y i)) ∧
        iIndepFun (Sum.elim (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1)
          (fun i : {k : ℕ // 1 ≤ k} ↦ Y i.1)) μ ∧
        (∀ i ≥ 1, IdentDistrib (X i) (X 1) μ μ) ∧ (∀ i ≥ 1, IdentDistrib (Y i) (Y 1) μ μ) ∧
        Asymptotics.IsSlowlyVarying LX ∧ Asymptotics.IsSlowlyVarying LY ∧
        (∀ᶠ x in atTop, tailProb μ (X 1) x = LX x * x ^ (-1 / γX)) ∧
        (∀ᶠ x in atTop, tailProb μ (Y 1) x = LY x * x ^ (-1 / γY))) := by rfl

@[simp, grind =]
theorem assumptionA1_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    {LX LY : ℝ → ℝ} {γX γY : ℝ} :
    AssumptionA1 μ X Y LX LY γX γY ↔
      0 < γX ∧ 0 < γY ∧ (∀ i ≥ 1, Measurable (X i)) ∧ (∀ i ≥ 1, Measurable (Y i)) ∧
        iIndepFun (Sum.elim (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1)
          (fun i : {k : ℕ // 1 ≤ k} ↦ Y i.1)) μ ∧
        (∀ i ≥ 1, IdentDistrib (X i) (X 1) μ μ) ∧ (∀ i ≥ 1, IdentDistrib (Y i) (Y 1) μ μ) ∧
        Asymptotics.IsSlowlyVarying LX ∧ Asymptotics.IsSlowlyVarying LY ∧
        (∀ᶠ x in atTop, tailProb μ (X 1) x = LX x * x ^ (-1 / γX)) ∧
        (∀ᶠ x in atTop, tailProb μ (Y 1) x = LY x * x ^ (-1 / γY)) := by rfl

/-- Positivity `0 < γX` under `AssumptionA1`. -/
theorem AssumptionA1.γX_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) : 0 < γX :=
  (assumptionA1_iff.mp h).1

/-- Positivity `0 < γY` under `AssumptionA1`. -/
theorem AssumptionA1.γY_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) : 0 < γY :=
  (assumptionA1_iff.mp h).2.1

/-- Measurability of `X i` for `1 ≤ i` under `AssumptionA1`. -/
theorem AssumptionA1.measurable_X {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) : Measurable (X i) :=
  (assumptionA1_iff.mp h).2.2.1 i hi

/-- Measurability of `Y i` for `1 ≤ i` under `AssumptionA1`. -/
theorem AssumptionA1.measurable_Y {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) : Measurable (Y i) :=
  (assumptionA1_iff.mp h).2.2.2.1 i hi

/-- Joint mutual independence of all `(X_i)_{i ≥ 1}` and `(Y_i)_{i ≥ 1}` under `AssumptionA1`. -/
theorem AssumptionA1.indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : ℕ → Ω → ℝ}
    {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    iIndepFun (Sum.elim (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1)
      (fun i : {k : ℕ // 1 ≤ k} ↦ Y i.1)) μ :=
  (assumptionA1_iff.mp h).2.2.2.2.1

/-- `AssumptionA1` implies that the underlying measure `μ` is a probability measure. -/
theorem AssumptionA1.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    IsProbabilityMeasure μ :=
  h.indep.isProbabilityMeasure

/-- Identical distribution of `X i` and `X 1` for `1 ≤ i` under `AssumptionA1`. -/
theorem AssumptionA1.identDistrib_X {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) : IdentDistrib (X i) (X 1) μ μ :=
  (assumptionA1_iff.mp h).2.2.2.2.2.1 i hi

/-- Identical distribution of `Y i` and `Y 1` for `1 ≤ i` under `AssumptionA1`. -/
theorem AssumptionA1.identDistrib_Y {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) : IdentDistrib (Y i) (Y 1) μ μ :=
  (assumptionA1_iff.mp h).2.2.2.2.2.2.1 i hi

/-- Slow variation of `LX` under `AssumptionA1`. -/
theorem AssumptionA1.isSlowlyVarying_LX {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    Asymptotics.IsSlowlyVarying LX :=
  (assumptionA1_iff.mp h).2.2.2.2.2.2.2.1

/-- Slow variation of `LY` under `AssumptionA1`. -/
theorem AssumptionA1.isSlowlyVarying_LY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    Asymptotics.IsSlowlyVarying LY :=
  (assumptionA1_iff.mp h).2.2.2.2.2.2.2.2.1

/-- Eventual Pareto-type representation of `tailProb μ (X 1)` under `AssumptionA1`. -/
theorem AssumptionA1.eventually_tailProb_X {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    ∀ᶠ x in atTop, tailProb μ (X 1) x = LX x * x ^ (-1 / γX) :=
  (assumptionA1_iff.mp h).2.2.2.2.2.2.2.2.2.1

/-- Eventual Pareto-type representation of `tailProb μ (Y 1)` under `AssumptionA1`. -/
theorem AssumptionA1.eventually_tailProb_Y {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    ∀ᶠ x in atTop, tailProb μ (Y 1) x = LY x * x ^ (-1 / γY) :=
  (assumptionA1_iff.mp h).2.2.2.2.2.2.2.2.2.2

/-- Independence of `X i` and `Y i` for each `1 ≤ i` under `AssumptionA1`. -/
theorem AssumptionA1.indepFun_XY {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) : IndepFun (X i) (Y i) μ := by
  simpa using h.indep.indepFun (i := Sum.inl ⟨i, hi⟩) (j := Sum.inr ⟨i, hi⟩) Sum.inl_ne_inr

/-- Mutual independence of the observation-censoring pairs `(X i, Y i)` for `i ≥ 1` under
`AssumptionA1`. -/
theorem AssumptionA1.iIndepFun_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ fun ω ↦ (X i.1 ω, Y i.1 ω)) μ := by
  classical
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  let Idx := {k : ℕ // 1 ≤ k}
  let W : Idx ⊕ Idx → Ω → ℝ := Sum.elim (fun i ↦ X i.1) (fun i ↦ Y i.1)
  have hW : ∀ u, Measurable (W u) := by
    rintro (i | i)
    · exact h.measurable_X i.2
    · exact h.measurable_Y i.2
  let S : Idx → Finset (Idx ⊕ Idx) := fun i ↦ {Sum.inl i, Sum.inr i}
  have hdisj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    simp [Function.onFun, S, hij.symm]
  let P : Idx → Ω → ℝ × ℝ := fun i ω ↦ (X i.1 ω, Y i.1 ω)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F sets hsets
  induction F using Finset.induction with
  | empty => simp
  | insert j₀ F' hj₀ ih =>
    have hdisj_union : Disjoint (S j₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ hdisj fun heq ↦ hj₀ (heq ▸ hj)
    have hind_two := h.indep.indepFun_finset (S j₀) (F'.biUnion S) hdisj_union hW
    let φ : (S j₀ → ℝ) → ℝ × ℝ := fun u ↦
      (u ⟨Sum.inl j₀, by simp [S]⟩, u ⟨Sum.inr j₀, by simp [S]⟩)
    have hφ : Measurable φ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    let ψ : (F'.biUnion S → ℝ) → (F' → ℝ × ℝ) := fun u j ↦
      (u ⟨Sum.inl j.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp [S]⟩⟩,
       u ⟨Sum.inr j.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp [S]⟩⟩)
    have hψ : Measurable ψ :=
      measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    let E : Set (F' → ℝ × ℝ) := Set.univ.pi fun j : F' ↦ sets j.1
    have hmul := (hind_two.comp hφ hψ).measure_inter_preimage_eq_mul (sets j₀) E
      (hsets j₀ (Finset.mem_insert_self j₀ F'))
      (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hleft : (φ ∘ fun ω (k : S j₀) ↦ W k.1 ω) = P j₀ := rfl
    have hright : (ψ ∘ fun ω (k : F'.biUnion S) ↦ W k.1 ω) ⁻¹' E = ⋂ j ∈ F', P j ⁻¹' sets j := by
      ext ω; simp [E, ψ, W, P]
    rw [hleft, hright] at hmul
    change μ (⋂ j ∈ insert j₀ F', P j ⁻¹' sets j) = ∏ j ∈ insert j₀ F', μ (P j ⁻¹' sets j)
    rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hj₀,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

/-- Identical joint distribution of `(X i, Y i)` and `(X 1, Y 1)` for `1 ≤ i` under
`AssumptionA1`. -/
theorem AssumptionA1.identDistrib_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) :
    IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 1 ω, Y 1 ω)) μ μ := by
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  refine ⟨((h.measurable_X hi).prodMk (h.measurable_Y hi)).aemeasurable,
    ((h.measurable_X le_rfl).prodMk (h.measurable_Y le_rfl)).aemeasurable, ?_⟩
  rw [(h.indepFun_XY hi).map_prod_eq_prod_map_map
      (h.measurable_X hi).aemeasurable (h.measurable_Y hi).aemeasurable,
    (h.identDistrib_X hi).map_eq, (h.identDistrib_Y hi).map_eq,
    ← (h.indepFun_XY le_rfl).map_prod_eq_prod_map_map
      (h.measurable_X le_rfl).aemeasurable (h.measurable_Y le_rfl).aemeasurable]

/-- Mutual independence of the censored sample `(censoredSample X Y i)_{i ≥ 1}` under
`AssumptionA1`. -/
theorem AssumptionA1.iIndepFun_censoredSample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY) :
    iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ censoredSample X Y i.1) μ :=
  h.iIndepFun_pair.comp (fun _ (p : ℝ × ℝ) ↦ min p.1 p.2)
    (fun _ ↦ measurable_fst.min measurable_snd)

/-- Identical distribution of `censoredSample X Y i` and `censoredSample X Y 1` for `1 ≤ i` under
`AssumptionA1`. -/
theorem AssumptionA1.identDistrib_censoredSample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ} (h : AssumptionA1 μ X Y LX LY γX γY)
    {i : ℕ} (hi : 1 ≤ i) :
    IdentDistrib (censoredSample X Y i) (censoredSample X Y 1) μ μ :=
  (h.identDistrib_pair hi).comp (measurable_fst.min measurable_snd)

/-- Product upper-tail formula $P_Z(x) = P_X(x) P_Y(x)$ for `censoredSample X Y 1` under
`AssumptionA1`. -/
theorem AssumptionA1.tailProb_censoredSample_eq_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {LX LY : ℝ → ℝ} {γX γY : ℝ}
    (h : AssumptionA1 μ X Y LX LY γX γY) (x : ℝ) :
    tailProb μ (censoredSample X Y 1) x = tailProb μ (X 1) x * tailProb μ (Y 1) x := by
  have hX1 : Measurable (X 1) := h.measurable_X le_rfl
  have hY1 : Measurable (Y 1) := h.measurable_Y le_rfl
  rw [tailProb_eq_survivalFun_map (measurable_censoredSample hX1 hY1),
    censoredSample_eq_censoredTime, tailProb_eq_survivalFun_map hX1,
    tailProb_eq_survivalFun_map hY1]
  exact survivalFun_map_censoredTime_eq_mul (h.indepFun_XY le_rfl)
    ⟨hX1.aemeasurable, rfl⟩ ⟨hY1.aemeasurable, rfl⟩ x

/-- Single-function second-order slow-variation regularity condition: $L$ is eventually
differentiable and strictly positive at $+\infty$, and $x L'(x) / L(x) = O(1 / (\log x)^\kappa)$
with $\kappa > 0$. -/
def ConditionA2 (L : ℝ → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ (∀ᶠ x in atTop, DifferentiableAt ℝ L x ∧ 0 < L x) ∧
    (fun x ↦ x * deriv L x / L x) =O[atTop] (fun x ↦ 1 / Real.log x ^ κ)

/-- Definitional expansion of `ConditionA2`. -/
theorem conditionA2_def (L : ℝ → ℝ) (κ : ℝ) :
    ConditionA2 L κ =
      (0 < κ ∧ (∀ᶠ x in atTop, DifferentiableAt ℝ L x ∧ 0 < L x) ∧
        (fun x ↦ x * deriv L x / L x) =O[atTop] (fun x ↦ 1 / Real.log x ^ κ)) := by rfl

@[simp, grind =]
theorem conditionA2_iff {L : ℝ → ℝ} {κ : ℝ} :
    ConditionA2 L κ ↔
      0 < κ ∧ (∀ᶠ x in atTop, DifferentiableAt ℝ L x ∧ 0 < L x) ∧
        (fun x ↦ x * deriv L x / L x) =O[atTop] (fun x ↦ 1 / Real.log x ^ κ) := by rfl

/-- Positivity `0 < κ` under `ConditionA2 L κ`. -/
theorem ConditionA2.κ_pos {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ) : 0 < κ :=
  (conditionA2_iff.mp h).1

/-- Eventual differentiability of `L` at `+∞` under `ConditionA2`. -/
theorem ConditionA2.eventually_differentiableAt {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ) :
    ∀ᶠ x in atTop, DifferentiableAt ℝ L x :=
  (conditionA2_iff.mp h).2.1.mono fun _ hx ↦ hx.1

/-- Eventual strict positivity of `L` at `+∞` under `ConditionA2`. -/
theorem ConditionA2.eventually_pos {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ) :
    ∀ᶠ x in atTop, 0 < L x :=
  (conditionA2_iff.mp h).2.1.mono fun _ hx ↦ hx.2

/-- Asymptotic bound `(fun x ↦ x * deriv L x / L x) =O[atTop] (fun x ↦ 1 / Real.log x ^ κ)` under
`ConditionA2`. -/
theorem ConditionA2.isBigO {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ) :
    (fun x ↦ x * deriv L x / L x) =O[atTop] (fun x ↦ 1 / Real.log x ^ κ) :=
  (conditionA2_iff.mp h).2.2

/-- Under `ConditionA2 L κ`, the normalized logarithmic derivative `x * deriv L x / L x` tends to
`0` as `x → +∞`. -/
theorem ConditionA2.tendsto_mul_deriv_div_zero {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ) :
    Tendsto (fun x ↦ x * deriv L x / L x) atTop (𝓝 0) :=
  h.isBigO.trans_tendsto
    (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop h.κ_pos).comp Real.tendsto_log_atTop))

/-- Every function satisfying `ConditionA2 L κ` is slowly varying at `+∞`. -/
theorem ConditionA2.isSlowlyVarying {L : ℝ → ℝ} {κ : ℝ} (h : ConditionA2 L κ) :
    Asymptotics.IsSlowlyVarying L := by
  rw [Asymptotics.isSlowlyVarying_iff]
  refine ⟨h.eventually_pos, fun c hc ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦ Real.log (L (Real.exp u))
  have hlog_lim : Tendsto (fun x ↦ Real.log (L (c * x) / L x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let s : ℝ := Real.log c
    let δ : ℝ := ε / (|s| + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hev_x : ∀ᶠ x in atTop,
        DifferentiableAt ℝ L x ∧ 0 < L x ∧ ‖x * deriv L x / L x‖ ≤ δ := by
      filter_upwards [(conditionA2_iff.mp h).2.1,
        h.tendsto_mul_deriv_div_zero.eventually (Metric.closedBall_mem_nhds 0 hδ)]
        with x hx hball
      exact ⟨hx.1, hx.2, by simpa using hball⟩
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually hev_x)
    have hg_deriv : ∀ u ∈ Set.Ici U₀,
        HasDerivWithinAt g (Real.exp u * deriv L (Real.exp u) / L (Real.exp u))
          (Set.Ici U₀) u := fun u hu ↦ by
      obtain ⟨hd, hpos, -⟩ := hU₀ u hu
      have hcomp : HasDerivAt (fun w ↦ L (Real.exp w))
          (deriv L (Real.exp u) * Real.exp u) u :=
        hd.hasDerivAt.comp u (Real.hasDerivAt_exp u)
      simpa [g, mul_comm] using (hcomp.log hpos.ne').hasDerivWithinAt
    refine ⟨max 1 (max (Real.exp U₀) (Real.exp (U₀ - s))), fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
    have hexp1 : Real.exp U₀ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hexp2 : Real.exp (U₀ - s) ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hu_mem : Real.log x ∈ Set.Ici U₀ := by
      rw [Set.mem_Ici, ← Real.log_exp U₀]
      exact Real.log_le_log (Real.exp_pos U₀) hexp1
    have hv_mem : Real.log (c * x) ∈ Set.Ici U₀ := by
      rw [Set.mem_Ici, Real.log_mul hc.ne' hx_pos.ne', add_comm]
      have hle := Real.log_le_log (Real.exp_pos (U₀ - s)) hexp2
      rw [Real.log_exp] at hle
      linarith
    have hmvt := (convex_Ici U₀).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
      (fun u hu ↦ (hU₀ u hu).2.2) hu_mem hv_mem
    have hLx : 0 < L x := by simpa [Real.exp_log hx_pos] using (hU₀ (Real.log x) hu_mem).2.1
    have hLcx : 0 < L (c * x) := by
      simpa [Real.exp_log (mul_pos hc hx_pos)] using (hU₀ (Real.log (c * x)) hv_mem).2.1
    have hsub_eq : g (Real.log (c * x)) - g (Real.log x) = Real.log (L (c * x) / L x) := by
      simp only [g, Real.exp_log hx_pos, Real.exp_log (mul_pos hc hx_pos)]
      rw [Real.log_div hLcx.ne' hLx.ne']
    have hv_sub_u : Real.log (c * x) - Real.log x = s := by
      rw [Real.log_mul hc.ne' hx_pos.ne']; ring
    rw [hsub_eq, hv_sub_u, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    rw [Real.dist_eq, sub_zero]
    calc |Real.log (L (c * x) / L x)|
        ≤ δ * |s| := hmvt
      _ < δ * (|s| + 1) := mul_lt_mul_of_pos_left (lt_add_one |s|) hδ
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hexp_lim := (Real.continuous_exp.tendsto 0).comp hlog_lim
  rw [Real.exp_zero] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [h.eventually_pos, (tendsto_id.const_mul_atTop hc).eventually h.eventually_pos]
    with x hLx hLcx
  exact Real.exp_log (div_pos hLcx hLx)

/-- Standing assumption A2: both slowly varying factors $L_X$ and $L_Y$ satisfy `ConditionA2` with a
common logarithmic decay exponent $\kappa > 0$. -/
def AssumptionA2 (LX LY : ℝ → ℝ) (κ : ℝ) : Prop := ConditionA2 LX κ ∧ ConditionA2 LY κ

/-- Definitional expansion of `AssumptionA2`. -/
theorem assumptionA2_def (LX LY : ℝ → ℝ) (κ : ℝ) :
    AssumptionA2 LX LY κ = (ConditionA2 LX κ ∧ ConditionA2 LY κ) := by rfl

@[simp, grind =]
theorem assumptionA2_iff {LX LY : ℝ → ℝ} {κ : ℝ} :
    AssumptionA2 LX LY κ ↔ ConditionA2 LX κ ∧ ConditionA2 LY κ := by rfl

/-- First component `ConditionA2 LX κ` of `AssumptionA2`. -/
theorem AssumptionA2.left {LX LY : ℝ → ℝ} {κ : ℝ} (h : AssumptionA2 LX LY κ) :
    ConditionA2 LX κ := (assumptionA2_iff.mp h).1

/-- Second component `ConditionA2 LY κ` of `AssumptionA2`. -/
theorem AssumptionA2.right {LX LY : ℝ → ℝ} {κ : ℝ} (h : AssumptionA2 LX LY κ) :
    ConditionA2 LY κ := (assumptionA2_iff.mp h).2

/-- Positivity `0 < κ` under `AssumptionA2 LX LY κ`. -/
theorem AssumptionA2.κ_pos {LX LY : ℝ → ℝ} {κ : ℝ} (h : AssumptionA2 LX LY κ) : 0 < κ :=
  h.left.κ_pos

/-- Standing assumption A3: known positive lower bound $\gamma_0 > 0$ satisfying
$\gamma_X \ge 2 \gamma_0$ and $\gamma_Y \ge 2 \gamma_0$. -/
def AssumptionA3 (γX γY γ0 : ℝ) : Prop := 0 < γ0 ∧ 2 * γ0 ≤ γX ∧ 2 * γ0 ≤ γY

/-- Definitional expansion of `AssumptionA3`. -/
theorem assumptionA3_def (γX γY γ0 : ℝ) :
    AssumptionA3 γX γY γ0 = (0 < γ0 ∧ 2 * γ0 ≤ γX ∧ 2 * γ0 ≤ γY) := by rfl

@[simp, grind =]
theorem assumptionA3_iff {γX γY γ0 : ℝ} :
    AssumptionA3 γX γY γ0 ↔ 0 < γ0 ∧ 2 * γ0 ≤ γX ∧ 2 * γ0 ≤ γY := by rfl

/-- Positivity `0 < γ0` under `AssumptionA3`. -/
theorem AssumptionA3.γ0_pos {γX γY γ0 : ℝ} (h : AssumptionA3 γX γY γ0) : 0 < γ0 :=
  (assumptionA3_iff.mp h).1

/-- Bound `2 * γ0 ≤ γX` under `AssumptionA3`. -/
theorem AssumptionA3.two_mul_le_γX {γX γY γ0 : ℝ} (h : AssumptionA3 γX γY γ0) : 2 * γ0 ≤ γX :=
  (assumptionA3_iff.mp h).2.1

/-- Bound `2 * γ0 ≤ γY` under `AssumptionA3`. -/
theorem AssumptionA3.two_mul_le_γY {γX γY γ0 : ℝ} (h : AssumptionA3 γX γY γ0) : 2 * γ0 ≤ γY :=
  (assumptionA3_iff.mp h).2.2

end Assumptions

/-! ### 4. Empirical tail statistics, threshold regimes, and tail-index estimator -/

section Estimators

private lemma indicator_one_le_one {α : Type*} (s : Set α) (a : α) :
    s.indicator (1 : α → ℝ) a ≤ 1 := by
  by_cases h : a ∈ s <;> simp [h]

/-- Empirical survival estimator $\widehat{p}(x) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}_{Z_i \ge x}$
of $P_Z(x)$ from sample size $n$. -/
noncomputable def pHat {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, {ω' | x ≤ censoredSample X Y i ω'}.indicator 1 ω

/-- Definitional expansion of `pHat`. -/
theorem pHat_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) :
    pHat X Y n x = fun ω ↦
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, {ω' | x ≤ censoredSample X Y i ω'}.indicator 1 ω := by
  rfl

@[simp, grind =]
theorem pHat_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    pHat X Y n x ω =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n, {ω' | x ≤ censoredSample X Y i ω'}.indicator 1 ω := by
  rfl

/-- At sample size `0`, `pHat X Y 0 x ω = 0`. -/
theorem pHat_zero {Ω : Type*} (X Y : ℕ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    pHat X Y 0 x ω = 0 := by simp [pHat_apply]

/-- `pHat X Y n x ω` is everywhere nonnegative. -/
theorem pHat_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    0 ≤ pHat X Y n x ω := by
  rw [pHat_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- `pHat X Y n x ω` is everywhere bounded above by `1`. -/
theorem pHat_le_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    pHat X Y n x ω ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pHat_zero]; exact zero_le_one
  · rw [pHat_apply]
    have hsum : (∑ i ∈ Finset.Icc 1 n,
        {ω' | x ≤ censoredSample X Y i ω'}.indicator (1 : Ω → ℝ) ω) ≤ (n : ℝ) := by
      calc (∑ i ∈ Finset.Icc 1 n,
            {ω' | x ≤ censoredSample X Y i ω'}.indicator (1 : Ω → ℝ) ω)
          ≤ ∑ _i ∈ Finset.Icc 1 n, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ indicator_one_le_one _ ω
        _ = (n : ℝ) := by simp [Nat.card_Icc]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    calc (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
          {ω' | x ≤ censoredSample X Y i ω'}.indicator (1 : Ω → ℝ) ω
        ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hn_pos.ne'

/-- Empirical uncensored upper-tail estimator
$\widehat{q}(x) = \frac{1}{n} \sum_{i=1}^n \delta_i \mathbf{1}_{Z_i \ge x}$ from sample size $n$. -/
noncomputable def qHat {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
    uncensoredIndicator X Y i ω * {ω' | x ≤ censoredSample X Y i ω'}.indicator 1 ω

/-- Definitional expansion of `qHat`. -/
theorem qHat_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) :
    qHat X Y n x = fun ω ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
      uncensoredIndicator X Y i ω * {ω' | x ≤ censoredSample X Y i ω'}.indicator 1 ω := by rfl

@[simp, grind =]
theorem qHat_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    qHat X Y n x ω = (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
      uncensoredIndicator X Y i ω * {ω' | x ≤ censoredSample X Y i ω'}.indicator 1 ω := by rfl

/-- At sample size `0`, `qHat X Y 0 x ω = 0`. -/
theorem qHat_zero {Ω : Type*} (X Y : ℕ → Ω → ℝ) (x : ℝ) (ω : Ω) :
    qHat X Y 0 x ω = 0 := by simp [qHat_apply]

/-- `qHat X Y n x ω` is everywhere nonnegative. -/
theorem qHat_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    0 ≤ qHat X Y n x ω := by
  rw [qHat_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (uncensoredIndicator_nonneg X Y i ω)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω))

/-- Pointwise dominance `qHat X Y n x ω ≤ pHat X Y n x ω`. -/
theorem qHat_le_pHat {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    qHat X Y n x ω ≤ pHat X Y n x ω := by
  rw [qHat_apply, pHat_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact mul_le_of_le_one_left (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (uncensoredIndicator_le_one X Y i ω)

/-- `qHat X Y n x ω` is everywhere bounded above by `1`. -/
theorem qHat_le_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) :
    qHat X Y n x ω ≤ 1 :=
  (qHat_le_pHat X Y n x ω).trans (pHat_le_one X Y n x ω)

/-- Measurability of `pHat X Y n x` when `X i` and `Y i` are measurable for `1 ≤ i ≤ n`. -/
theorem measurable_pHat {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) (x : ℝ) :
    Measurable (pHat X Y n x) := by
  rw [pHat_def]
  refine measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 n) fun i hi ↦ ?_)
  exact measurable_const.indicator
    (measurableSet_le measurable_const (measurable_censoredSample (hX i hi) (hY i hi)))

/-- Measurability of `qHat X Y n x` when `X i` and `Y i` are measurable for `1 ≤ i ≤ n`. -/
theorem measurable_qHat {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) (x : ℝ) :
    Measurable (qHat X Y n x) := by
  rw [qHat_def]
  refine measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 n) fun i hi ↦ ?_)
  exact (measurable_uncensoredIndicator (hX i hi) (hY i hi)).mul
    (measurable_const.indicator
      (measurableSet_le measurable_const (measurable_censoredSample (hX i hi) (hY i hi))))

/-- Joint Borel measurability of `(y, ω) ↦ pHat X Y n y ω` on `ℝ × Ω`. -/
theorem measurable_uncurry_pHat {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ} {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) :
    Measurable (Function.uncurry fun y ω ↦ pHat X Y n y ω) := by
  have heq : (Function.uncurry fun y ω ↦ pHat X Y n y ω) =
      fun q : ℝ × Ω ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
        {r : ℝ × Ω | r.1 ≤ censoredSample X Y i r.2}.indicator (1 : ℝ × Ω → ℝ) q := by
    ext ⟨y, ω⟩
    simp only [Function.uncurry_apply_pair, pHat_apply]
    congr 1
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 n) fun i hi ↦ ?_)
  exact measurable_const.indicator
    (measurableSet_le measurable_fst
      ((measurable_censoredSample (hX i hi) (hY i hi)).comp measurable_snd))

/-- Characterization of `Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop` by `0 < β`. -/
theorem tendsto_natCast_rpow_atTop_iff {β : ℝ} :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) atTop atTop ↔ 0 < β := by
  refine ⟨fun h ↦ ?_, fun hβ ↦ (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop⟩
  by_contra hle
  push Not at hle
  obtain ⟨n, hn1, hgt⟩ :=
    ((eventually_ge_atTop (1 : ℕ)).and (h.eventually (eventually_gt_atTop (1 : ℝ)))).exists
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hle1 : (n : ℝ) ^ β ≤ 1 := by simpa using Real.rpow_le_rpow_of_exponent_le hn_cast hle
  linarith

/-- Polynomial threshold-sequence regime under `AssumptionA3`: $t(n) = n^\beta$ and $s(n) = n^{-c}$
eventually, with $0 < \beta < \gamma_0 / 2$ and $\beta / \gamma_0 < c < 1 / 2$. -/
def ConditionSTA3 (t s : ℕ → ℝ) (γ0 : ℝ) : Prop :=
  ∃ β c : ℝ, 0 < β ∧ β < γ0 / 2 ∧ β / γ0 < c ∧ c < 1 / 2 ∧
    (∀ᶠ n in atTop, t n = (n : ℝ) ^ β) ∧ (∀ᶠ n in atTop, s n = (n : ℝ) ^ (-c))

/-- Definitional expansion of `ConditionSTA3`. -/
theorem conditionSTA3_def (t s : ℕ → ℝ) (γ0 : ℝ) :
    ConditionSTA3 t s γ0 =
      (∃ β c : ℝ, 0 < β ∧ β < γ0 / 2 ∧ β / γ0 < c ∧ c < 1 / 2 ∧
        (∀ᶠ n in atTop, t n = (n : ℝ) ^ β) ∧ (∀ᶠ n in atTop, s n = (n : ℝ) ^ (-c))) := by rfl

@[simp, grind =]
theorem conditionSTA3_iff {t s : ℕ → ℝ} {γ0 : ℝ} :
    ConditionSTA3 t s γ0 ↔
      ∃ β c : ℝ, 0 < β ∧ β < γ0 / 2 ∧ β / γ0 < c ∧ c < 1 / 2 ∧
        (∀ᶠ n in atTop, t n = (n : ℝ) ^ β) ∧ (∀ᶠ n in atTop, s n = (n : ℝ) ^ (-c)) := by rfl

/-- Under `ConditionSTA3 t s γ0`, `t n → +∞` as `n → +∞`. -/
theorem ConditionSTA3.tendsto_t_atTop {t s : ℕ → ℝ} {γ0 : ℝ} (h : ConditionSTA3 t s γ0) :
    Tendsto t atTop atTop := by
  obtain ⟨β, _, hβ, -, -, -, ht, -⟩ := conditionSTA3_iff.mp h
  exact (tendsto_natCast_rpow_atTop_iff.mpr hβ).congr' (ht.mono fun _ hn ↦ hn.symm)

/-- Under `ConditionSTA3 t s γ0`, `s n → 0` as `n → +∞`. -/
theorem ConditionSTA3.tendsto_s_zero {t s : ℕ → ℝ} {γ0 : ℝ} (h : ConditionSTA3 t s γ0) :
    Tendsto s atTop (𝓝 0) := by
  obtain ⟨β, c, hβ, hβγ, hc_low, -, -, hs⟩ := conditionSTA3_iff.mp h
  have hγ0 : 0 < γ0 := by linarith
  have hc : 0 < c := (div_pos hβ hγ0).trans hc_low
  exact ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).congr'
    (hs.mono fun _ hn ↦ hn.symm)

/-- Under `ConditionSTA3 t s γ0`, `t n` is eventually strictly positive. -/
theorem ConditionSTA3.eventually_t_pos {t s : ℕ → ℝ} {γ0 : ℝ} (h : ConditionSTA3 t s γ0) :
    ∀ᶠ n in atTop, 0 < t n :=
  h.tendsto_t_atTop.eventually (eventually_gt_atTop 0)

/-- Under `ConditionSTA3 t s γ0`, `s n` is eventually strictly positive. -/
theorem ConditionSTA3.eventually_s_pos {t s : ℕ → ℝ} {γ0 : ℝ} (h : ConditionSTA3 t s γ0) :
    ∀ᶠ n in atTop, 0 < s n := by
  obtain ⟨_, c, -, -, -, -, -, hs⟩ := conditionSTA3_iff.mp h
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs] with n hn hsn
  rw [hsn]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)

/-- Logarithmic threshold-sequence regime when `AssumptionA3` is not assumed:
$t(n) = (\log n)^\beta$ and $s(n) = n^{-c}$ eventually, with $\beta > 0$ and $0 < c < 1 / 2$. -/
def ConditionSTLog (t s : ℕ → ℝ) : Prop :=
  ∃ β c : ℝ, 0 < β ∧ 0 < c ∧ c < 1 / 2 ∧
    (∀ᶠ n in atTop, t n = Real.log (n : ℝ) ^ β) ∧ (∀ᶠ n in atTop, s n = (n : ℝ) ^ (-c))

/-- Definitional expansion of `ConditionSTLog`. -/
theorem conditionSTLog_def (t s : ℕ → ℝ) :
    ConditionSTLog t s =
      (∃ β c : ℝ, 0 < β ∧ 0 < c ∧ c < 1 / 2 ∧
        (∀ᶠ n in atTop, t n = Real.log (n : ℝ) ^ β) ∧
          (∀ᶠ n in atTop, s n = (n : ℝ) ^ (-c))) := by rfl

@[simp, grind =]
theorem conditionSTLog_iff {t s : ℕ → ℝ} :
    ConditionSTLog t s ↔
      ∃ β c : ℝ, 0 < β ∧ 0 < c ∧ c < 1 / 2 ∧
        (∀ᶠ n in atTop, t n = Real.log (n : ℝ) ^ β) ∧
          (∀ᶠ n in atTop, s n = (n : ℝ) ^ (-c)) := by rfl

/-- Under `ConditionSTLog t s`, `t n → +∞` as `n → +∞`. -/
theorem ConditionSTLog.tendsto_t_atTop {t s : ℕ → ℝ} (h : ConditionSTLog t s) :
    Tendsto t atTop atTop := by
  obtain ⟨β, _, hβ, -, -, ht, -⟩ := conditionSTLog_iff.mp h
  exact ((tendsto_rpow_atTop hβ).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr'
      (ht.mono fun _ hn ↦ hn.symm)

/-- Under `ConditionSTLog t s`, `s n → 0` as `n → +∞`. -/
theorem ConditionSTLog.tendsto_s_zero {t s : ℕ → ℝ} (h : ConditionSTLog t s) :
    Tendsto s atTop (𝓝 0) := by
  obtain ⟨_, c, -, hc, -, -, hs⟩ := conditionSTLog_iff.mp h
  exact ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).congr'
    (hs.mono fun _ hn ↦ hn.symm)

/-- Under `ConditionSTLog t s`, `t n` is eventually strictly positive. -/
theorem ConditionSTLog.eventually_t_pos {t s : ℕ → ℝ} (h : ConditionSTLog t s) :
    ∀ᶠ n in atTop, 0 < t n :=
  h.tendsto_t_atTop.eventually (eventually_gt_atTop 0)

/-- Under `ConditionSTLog t s`, `s n` is eventually strictly positive. -/
theorem ConditionSTLog.eventually_s_pos {t s : ℕ → ℝ} (h : ConditionSTLog t s) :
    ∀ᶠ n in atTop, 0 < s n := by
  obtain ⟨_, c, -, -, -, -, hs⟩ := conditionSTLog_iff.mp h
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs] with n hn hsn
  rw [hsn]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (-c)

/-- Combined threshold-sequence condition: either `AssumptionA3` holds for some $\gamma_0 > 0$ with
`ConditionSTA3 t s γ0`, or `ConditionSTLog t s` holds. -/
def ConditionST (γX γY : ℝ) (t s : ℕ → ℝ) : Prop :=
  (∃ γ0 : ℝ, AssumptionA3 γX γY γ0 ∧ ConditionSTA3 t s γ0) ∨ ConditionSTLog t s

/-- Definitional expansion of `ConditionST`. -/
theorem conditionST_def (γX γY : ℝ) (t s : ℕ → ℝ) :
    ConditionST γX γY t s =
      ((∃ γ0 : ℝ, AssumptionA3 γX γY γ0 ∧ ConditionSTA3 t s γ0) ∨ ConditionSTLog t s) := by rfl

@[simp, grind =]
theorem conditionST_iff {γX γY : ℝ} {t s : ℕ → ℝ} :
    ConditionST γX γY t s ↔
      (∃ γ0 : ℝ, AssumptionA3 γX γY γ0 ∧ ConditionSTA3 t s γ0) ∨ ConditionSTLog t s := by rfl

/-- Under `ConditionST γX γY t s`, `t n → +∞` as `n → +∞`. -/
theorem ConditionST.tendsto_t_atTop {γX γY : ℝ} {t s : ℕ → ℝ} (h : ConditionST γX γY t s) :
    Tendsto t atTop atTop := by
  rcases conditionST_iff.mp h with ⟨_, -, hst⟩ | hlog
  · exact hst.tendsto_t_atTop
  · exact hlog.tendsto_t_atTop

/-- Under `ConditionST γX γY t s`, `s n → 0` as `n → +∞`. -/
theorem ConditionST.tendsto_s_zero {γX γY : ℝ} {t s : ℕ → ℝ} (h : ConditionST γX γY t s) :
    Tendsto s atTop (𝓝 0) := by
  rcases conditionST_iff.mp h with ⟨_, -, hst⟩ | hlog
  · exact hst.tendsto_s_zero
  · exact hlog.tendsto_s_zero

/-- Under `ConditionST γX γY t s`, `t n` is eventually strictly positive. -/
theorem ConditionST.eventually_t_pos {γX γY : ℝ} {t s : ℕ → ℝ} (h : ConditionST γX γY t s) :
    ∀ᶠ n in atTop, 0 < t n :=
  h.tendsto_t_atTop.eventually (eventually_gt_atTop 0)

/-- Under `ConditionST γX γY t s`, `s n` is eventually strictly positive. -/
theorem ConditionST.eventually_s_pos {γX γY : ℝ} {t s : ℕ → ℝ} (h : ConditionST γX γY t s) :
    ∀ᶠ n in atTop, 0 < s n := by
  rcases conditionST_iff.mp h with ⟨_, -, hst⟩ | hlog
  · exact hst.eventually_s_pos
  · exact hlog.eventually_s_pos

/-- Truncated uncensored-proportion estimator
$\widehat{\rho} = (\widehat{q}(t(n)) / \widehat{p}(t(n))) \mathbf{1}_{\widehat{p}(t(n)) \ge s(n)}$
of $\gamma_Y / (\gamma_X + \gamma_Y)$. -/
noncomputable def rhoHat {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (qHat X Y n (t n) ω / pHat X Y n (t n) ω) * {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω

/-- Definitional expansion of `rhoHat`. -/
theorem rhoHat_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) :
    rhoHat X Y t s n = fun ω ↦
      (qHat X Y n (t n) ω / pHat X Y n (t n) ω) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω := by rfl

@[simp, grind =]
theorem rhoHat_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    rhoHat X Y t s n ω =
      (qHat X Y n (t n) ω / pHat X Y n (t n) ω) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω := by rfl

/-- `rhoHat X Y t s n ω` is everywhere nonnegative. -/
theorem rhoHat_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ rhoHat X Y t s n ω :=
  mul_nonneg (div_nonneg (qHat_nonneg X Y n (t n) ω) (pHat_nonneg X Y n (t n) ω))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- `rhoHat X Y t s n ω` is everywhere bounded above by `1`. -/
theorem rhoHat_le_one {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    rhoHat X Y t s n ω ≤ 1 := by
  rw [rhoHat_apply]
  have hdiv : qHat X Y n (t n) ω / pHat X Y n (t n) ω ≤ 1 :=
    div_le_one_of_le₀ (qHat_le_pHat X Y n (t n) ω) (pHat_nonneg X Y n (t n) ω)
  exact (mul_le_of_le_one_right (div_nonneg (qHat_nonneg X Y n (t n) ω)
    (pHat_nonneg X Y n (t n) ω)) (indicator_one_le_one _ ω)).trans hdiv

/-- Measurability of `rhoHat X Y t s n` when `X i` and `Y i` are measurable for `1 ≤ i ≤ n`. -/
theorem measurable_rhoHat {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (t s : ℕ → ℝ) {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) :
    Measurable (rhoHat X Y t s n) := by
  rw [rhoHat_def]
  have hp := measurable_pHat hX hY (t n)
  exact ((measurable_qHat hX hY (t n)).div hp).mul
    (measurable_const.indicator (measurableSet_le measurable_const hp))

/-- Censored-sample tail-index estimator
$\widehat{\zeta} = \widehat{p}(t(n))^{-1} \int_{t(n)}^\infty (\widehat{p}(y) / y)\,\mathrm{d}y \cdot
\mathbf{1}_{\widehat{p}(t(n)) \ge s(n)}$ of $\gamma_Z = \gamma_X \gamma_Y / (\gamma_X + \gamma_Y)$.
-/
noncomputable def zetaHat {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / pHat X Y n (t n) ω) * (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) *
    {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω

/-- Definitional expansion of `zetaHat`. -/
theorem zetaHat_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) :
    zetaHat X Y t s n = fun ω ↦
      (1 / pHat X Y n (t n) ω) * (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω := by rfl

@[simp, grind =]
theorem zetaHat_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    zetaHat X Y t s n ω =
      (1 / pHat X Y n (t n) ω) * (∫ y in Set.Ioi (t n), pHat X Y n y ω / y) *
        {ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω := by rfl

/-- When `0 ≤ t n`, `zetaHat X Y t s n ω` is nonnegative. -/
theorem zetaHat_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) {n : ℕ}
    (ht : 0 ≤ t n) (ω : Ω) :
    0 ≤ zetaHat X Y t s n ω := by
  rw [zetaHat_apply]
  have hint : 0 ≤ ∫ y in Set.Ioi (t n), pHat X Y n y ω / y :=
    setIntegral_nonneg measurableSet_Ioi fun y (hy : t n < y) ↦
      div_nonneg (pHat_nonneg X Y n y ω) (ht.trans hy.le)
  exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (pHat_nonneg X Y n (t n) ω)) hint)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- Measurability of `zetaHat X Y t s n` when `X i` and `Y i` are measurable for `1 ≤ i ≤ n`. -/
theorem measurable_zetaHat {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (t s : ℕ → ℝ) {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) :
    Measurable (zetaHat X Y t s n) := by
  rw [zetaHat_def]
  have hp := measurable_pHat hX hY (t n)
  have hjoint : Measurable (Function.uncurry fun y (ω : Ω) ↦ pHat X Y n y ω / y) :=
    (measurable_uncurry_pHat hX hY).div measurable_fst
  have hint : Measurable (fun ω : Ω ↦ ∫ y in Set.Ioi (t n), pHat X Y n y ω / y) :=
    (hjoint.stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (Set.Ioi (t n)))).measurable
  exact ((measurable_const.div hp).mul hint).mul
    (measurable_const.indicator (measurableSet_le measurable_const hp))

private lemma integrable_finsetSum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ S, f i x) μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i₀ S' hi₀ ih =>
    have hadd := (hf i₀ (Finset.mem_insert_self i₀ S')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    exact hadd.congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.add_apply]; exact (Finset.sum_insert (f := fun i ↦ f i x) hi₀).symm)

private lemma integral_finsetSum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (S : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ S, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ S, f i x) ∂μ) = ∑ i ∈ S, ∫ x, f i x ∂μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i₀ S' hi₀ ih =>
    have hi_int := hf i₀ (Finset.mem_insert_self i₀ S')
    have hs_int := integrable_finsetSum_aux S' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    calc (∫ x, (∑ i ∈ insert i₀ S', f i x) ∂μ)
        = ∫ x, (f i₀ x + ∑ i ∈ S', f i x) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ Finset.sum_insert hi₀)
      _ = (∫ x, f i₀ x ∂μ) + ∫ x, (∑ i ∈ S', f i x) ∂μ := integral_add hi_int hs_int
      _ = ∑ i ∈ insert i₀ S', ∫ x, f i x ∂μ := by
          rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hi₀]

private lemma integrableOn_indicator_le_div {Ω : Type*} (Z : Ω → ℝ) {a : ℝ} (ha : 0 < a)
    (ω : Ω) :
    IntegrableOn (fun y : ℝ ↦ {ω' | y ≤ Z ω'}.indicator (1 : Ω → ℝ) ω / y) (Set.Ioi a) volume := by
  by_cases haz : a ≤ Z ω
  · have hcont : ContinuousOn (fun y : ℝ ↦ (1 : ℝ) / y) (Set.Icc a (Z ω)) :=
      continuousOn_const.div continuousOn_id fun y hy ↦ (ha.trans_le hy.1).ne'
    have hint_ioc : IntegrableOn (fun y : ℝ ↦ (1 : ℝ) / y) (Set.Ioc a (Z ω)) volume :=
      hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hind : Integrable ((Set.Ioc a (Z ω)).indicator fun y : ℝ ↦ (1 : ℝ) / y)
        (volume.restrict (Set.Ioi a)) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        (hint_ioc.mono_measure Measure.restrict_le_self)
    refine hind.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : a < y)
    by_cases hyz : y ≤ Z ω
    · simp [Set.mem_Ioc.mpr ⟨hy, hyz⟩, hyz]
    · simp [Set.mem_Ioc, hy, hyz]
  · refine (integrableOn_zero (s := Set.Ioi a) (μ := volume)).congr_fun
      (fun y (hy : a < y) ↦ ?_) measurableSet_Ioi
    have hnot : ¬ y ≤ Z ω := fun hyz ↦ haz (hy.le.trans hyz)
    simp [hnot]

private lemma setIntegral_indicator_le_div {Ω : Type*} (Z : Ω → ℝ) {a : ℝ} (ha : 0 < a) (ω : Ω) :
    (∫ y in Set.Ioi a, {ω' | y ≤ Z ω'}.indicator (1 : Ω → ℝ) ω / y) =
      Real.log (Z ω / a) * {ω' | a ≤ Z ω'}.indicator (1 : Ω → ℝ) ω := by
  by_cases haz : a ≤ Z ω
  · have hcongr : (∫ y in Set.Ioi a, {ω' | y ≤ Z ω'}.indicator (1 : Ω → ℝ) ω / y) =
        ∫ y in Set.Ioc a (Z ω), (1 : ℝ) / y := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : a < y
      · by_cases hyz : y ≤ Z ω
        · simp [Set.mem_Ioi.mpr hy, Set.mem_Ioc.mpr ⟨hy, hyz⟩, hyz]
        · simp [Set.mem_Ioi.mpr hy, Set.mem_Ioc, hy, hyz]
      · simp [Set.mem_Ioi, Set.mem_Ioc, hy]
    have hderiv : ∀ y ∈ Set.uIcc a (Z ω), HasDerivAt Real.log ((1 : ℝ) / y) y := fun y hy ↦ by
      have hy_pos : 0 < y := ha.trans_le (Set.uIcc_of_le haz ▸ hy).1
      simpa [one_div] using Real.hasDerivAt_log hy_pos.ne'
    have hint : IntervalIntegrable (fun y : ℝ ↦ (1 : ℝ) / y) volume a (Z ω) :=
      (continuousOn_const.div continuousOn_id fun y hy ↦
        (ha.trans_le (Set.uIcc_of_le haz ▸ hy).1).ne').intervalIntegrable
    rw [hcongr, ← intervalIntegral.integral_of_le haz,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      ← Real.log_div (ha.trans_le haz).ne' ha.ne', Set.indicator_of_mem haz, Pi.one_apply, mul_one]
  · have h0 : (∫ y in Set.Ioi a, {ω' | y ≤ Z ω'}.indicator (1 : Ω → ℝ) ω / y) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : a < y) ↦ ?_
      have hnot : ¬ y ≤ Z ω := fun hyz ↦ haz (hy.le.trans hyz)
      simp [hnot]
    rw [h0, Set.indicator_of_notMem haz, mul_zero]

/-- For every `a > 0`, `y ↦ pHat X Y n y ω / y` is Lebesgue integrable on `(a, ∞)`. -/
theorem integrableOn_Ioi_pHat_div {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (ω : Ω) :
    IntegrableOn (fun y ↦ pHat X Y n y ω / y) (Set.Ioi a) volume := by
  have heq : (fun y ↦ pHat X Y n y ω / y) =
      fun y ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
        {ω' | y ≤ censoredSample X Y i ω'}.indicator (1 : Ω → ℝ) ω / y := by
    ext y; rw [pHat_apply, mul_div_assoc, Finset.sum_div]
  rw [heq]
  exact (integrable_finsetSum_aux (Finset.Icc 1 n) fun i _ ↦
    integrableOn_indicator_le_div (censoredSample X Y i) ha ω).const_mul (1 / (n : ℝ))

/-- Exact Fubini identity $\int_a^\infty (\widehat{p}(y) / y)\,\mathrm{d}y =
\frac{1}{n} \sum_{i=1}^n \log(Z_i / a)\,\mathbf{1}_{Z_i \ge a}$ for `a > 0`. -/
theorem integral_Ioi_pHat_div {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (ω : Ω) :
    (∫ y in Set.Ioi a, pHat X Y n y ω / y) =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
        Real.log (censoredSample X Y i ω / a) *
          {ω' | a ≤ censoredSample X Y i ω'}.indicator 1 ω := by
  have heq : (fun y ↦ pHat X Y n y ω / y) =
      fun y ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 n,
        {ω' | y ≤ censoredSample X Y i ω'}.indicator (1 : Ω → ℝ) ω / y := by
    ext y; rw [pHat_apply, mul_div_assoc, Finset.sum_div]
  rw [heq, integral_const_mul,
    integral_finsetSum_aux (Finset.Icc 1 n) fun i _ ↦
      integrableOn_indicator_le_div (censoredSample X Y i) ha ω]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ setIntegral_indicator_le_div (censoredSample X Y i) ha ω

/-- Logarithmic sample-sum representation of `zetaHat` when `0 < t n`:
$\widehat{\zeta} = \frac{\mathbf{1}_{\widehat{p}(t(n)) \ge s(n)}}{n \widehat{p}(t(n))}
\sum_{i=1}^n \log(Z_i / t(n)) \mathbf{1}_{Z_i \ge t(n)}$. -/
theorem zetaHat_eq_sum_log {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) {n : ℕ}
    (ht : 0 < t n) (ω : Ω) :
    zetaHat X Y t s n ω =
      ({ω' | s n ≤ pHat X Y n (t n) ω'}.indicator 1 ω / ((n : ℝ) * pHat X Y n (t n) ω)) *
        ∑ i ∈ Finset.Icc 1 n,
          Real.log (censoredSample X Y i ω / t n) *
            {ω' | t n ≤ censoredSample X Y i ω'}.indicator 1 ω := by
  rw [zetaHat_apply, integral_Ioi_pHat_div X Y n ht ω]
  ring

/-- Double-logarithmic denominator truncation sequence $H_n = 1 / \log(\log n)$. -/
noncomputable def truncationThreshold (n : ℕ) : ℝ := 1 / Real.log (Real.log (n : ℝ))

/-- Definitional expansion of `truncationThreshold`. -/
theorem truncationThreshold_def (n : ℕ) :
    truncationThreshold n = 1 / Real.log (Real.log (n : ℝ)) := by rfl

/-- For every `n ≥ 3`, `truncationThreshold n > 0`. -/
theorem truncationThreshold_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < truncationThreshold n := by
  rw [truncationThreshold_def]
  have hexp_lt : Real.exp 1 < (n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hlog_gt : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  exact div_pos one_pos (Real.log_pos hlog_gt)

/-- `truncationThreshold n` is eventually strictly positive as `n → +∞`. -/
theorem eventually_truncationThreshold_pos :
    ∀ᶠ n in atTop, 0 < truncationThreshold n :=
  (eventually_ge_atTop 3).mono fun _ ↦ truncationThreshold_pos_of_three_le

/-- `truncationThreshold n → 0` as `n → +∞`. -/
theorem tendsto_truncationThreshold_zero :
    Tendsto truncationThreshold atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- Truncated ratio estimator
$(\widehat{\zeta} / \widehat{\rho}) \mathbf{1}_{\widehat{\rho} \ge H_n}$ for the latent data tail
index $\gamma_X$. -/
noncomputable def tailIndexEstimator {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  (zetaHat X Y t s n ω / rhoHat X Y t s n ω) *
    {ω' | truncationThreshold n ≤ rhoHat X Y t s n ω'}.indicator 1 ω

/-- Definitional expansion of `tailIndexEstimator`. -/
theorem tailIndexEstimator_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) :
    tailIndexEstimator X Y t s n = fun ω ↦
      (zetaHat X Y t s n ω / rhoHat X Y t s n ω) *
        {ω' | truncationThreshold n ≤ rhoHat X Y t s n ω'}.indicator 1 ω := by rfl

@[simp, grind =]
theorem tailIndexEstimator_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    tailIndexEstimator X Y t s n ω =
      (zetaHat X Y t s n ω / rhoHat X Y t s n ω) *
        {ω' | truncationThreshold n ≤ rhoHat X Y t s n ω'}.indicator 1 ω := by rfl

/-- When `0 ≤ t n`, `tailIndexEstimator X Y t s n ω` is nonnegative. -/
theorem tailIndexEstimator_nonneg {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) {n : ℕ}
    (ht : 0 ≤ t n) (ω : Ω) :
    0 ≤ tailIndexEstimator X Y t s n ω :=
  mul_nonneg (div_nonneg (zetaHat_nonneg X Y t s ht ω) (rhoHat_nonneg X Y t s n ω))
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- Measurability of `tailIndexEstimator X Y t s n` when `X i` and `Y i` are measurable for
`1 ≤ i ≤ n`. -/
theorem measurable_tailIndexEstimator {Ω : Type*} [MeasurableSpace Ω] {X Y : ℕ → Ω → ℝ}
    (t s : ℕ → ℝ) {n : ℕ}
    (hX : ∀ i ∈ Finset.Icc 1 n, Measurable (X i))
    (hY : ∀ i ∈ Finset.Icc 1 n, Measurable (Y i)) :
    Measurable (tailIndexEstimator X Y t s n) := by
  rw [tailIndexEstimator_def]
  have hρ := measurable_rhoHat t s hX hY
  exact ((measurable_zetaHat t s hX hY).div hρ).mul
    (measurable_const.indicator (measurableSet_le measurable_const hρ))

/-- Finite-sample relative estimation error
$\delta = |\widehat{\gamma}_X - \gamma_X| / \gamma_X$ of `tailIndexEstimator`. -/
noncomputable def relativeError {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (γX : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  |tailIndexEstimator X Y t s n ω - γX| / γX

/-- Definitional expansion of `relativeError`. -/
theorem relativeError_def {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (γX : ℝ) (n : ℕ) :
    relativeError X Y t s γX n = fun ω ↦ |tailIndexEstimator X Y t s n ω - γX| / γX := by rfl

@[simp, grind =]
theorem relativeError_apply {Ω : Type*} (X Y : ℕ → Ω → ℝ) (t s : ℕ → ℝ) (γX : ℝ) (n : ℕ)
    (ω : Ω) :
    relativeError X Y t s γX n ω = |tailIndexEstimator X Y t s n ω - γX| / γX := by rfl

end Estimators

end Papers.arxiv_1808_08320
