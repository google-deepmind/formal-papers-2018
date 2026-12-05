module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingo Schoolmann, "On Bohr's theorem for
   general Dirichlet series", arXiv:1812.04925, https://arxiv.org/abs/1812.04925. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04925.RieszSummation

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Riesz Mean Shift Kernels, Phragmén–Lindelöf Strip Bounds, and Beta Convolution

Formalization of the analytic building blocks for Lemma 3.8 (Eqs. (17), (18), (19), (21), and
(22), `main.tex:437–494`) of Ingo Schoolmann, *On Bohr's theorem for general Dirichlet
series* (`arXiv:1812.04925v1`):

* **Supremum norm and Phragmén–Lindelöf vertical-line bounds**: `rieszMeanSupNorm`,
  `rieszGrowthTerm`, `norm_entire_le_of_verticalLine`, `norm_rieszMean_diff_le_of_verticalLine`,
  and `norm_rieszMean_le_of_verticalLine`.
* **Shift kernels and integration by parts (Eqs. (17)–(18))**:
  `rieszShiftKernel1`, `rieszShiftKernel2`, `rieszMean_shift_eq`, and `rieszMean_shift_ibp`.
* **Beta-function fractional Riesz convolution (Eqs. (19), (21))**:
  `beta_integral_rpow_identity`, `rieszSum_beta_conv`, and `rieszSum_one_eq_beta_integral`.
* **Positive lower bound on $\|R_x^k(D)\|_\infty$**: `exists_pos_lower_bound_rieszMeanSupNorm`.

## Main declarations

- `rieszMeanSupNorm`, `rieszGrowthTerm`, `isBoundedHolomorphicOn_rieszMean`
- `norm_entire_le_of_verticalLine`, `norm_rieszMean_diff_le_of_verticalLine`,
  `norm_rieszMean_le_of_verticalLine`
- `rieszShiftKernel1`, `rieszShiftKernel2`, `rieszMean_shift_eq`, `rieszMean_shift_ibp`
- `beta_integral_rpow_identity`, `rieszSum_beta_conv`, `rieszSum_one_eq_beta_integral`
- `exists_pos_lower_bound_rieszMeanSupNorm`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Section 3 (Eqs. (17)–(19), (21)–(22), lines 437–494).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

/-! ### Riesz mean supremum norm and Phragmén–Lindelöf vertical-line bounds -/

/-- The $H^\infty([\mathrm{Re} > 0])$ supremum norm $\|R_x^k(D)\|_\infty$ of the $x$-th Riesz mean
of order $k$. -/
noncomputable def rieszMeanSupNorm (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) : ℝ :=
  supNormOn rightHalfPlane (fun s ↦ rieszMean lam a k x s)

/-- Guarded logarithmic growth term $\frac{\log \|R_x^k(D)\|_\infty}{x} \in [-\infty, +\infty]$
(taking value $\bot$ when $\|R_x^k(D)\|_\infty \le 0$ or $x \le 0$). -/
noncomputable def rieszGrowthTerm (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) : EReal :=
  if rieszMeanSupNorm lam a k x ≤ 0 ∨ x ≤ 0 then ⊥
  else ((Real.log (rieszMeanSupNorm lam a k x) / x : ℝ) : EReal)

lemma rieszGrowthTerm_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) :
    rieszGrowthTerm lam a k x =
      if rieszMeanSupNorm lam a k x ≤ 0 ∨ x ≤ 0 then ⊥
      else ((Real.log (rieszMeanSupNorm lam a k x) / x : ℝ) : EReal) := rfl

lemma rieszMeanSupNorm_nonneg (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) :
    0 ≤ rieszMeanSupNorm lam a k x :=
  supNormOn_nonneg rightHalfPlane _

lemma differentiable_rieszMean (lam : ℕ → ℝ) (a : ℕ → ℂ) (k x : ℝ) :
    Differentiable ℂ (fun s ↦ rieszMean lam a k x s) := by
  by_cases hx : x ≤ 0
  · have : (fun s ↦ rieszMean lam a k x s) = 0 := by ext s; simp [hx]
    rw [this]; exact differentiable_const 0
  · have : (fun s ↦ rieszMean lam a k x s) = fun s ↦
        ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
          (((1 - lam n / x) ^ k : ℝ) : ℂ) * (a n * Complex.exp (-(lam n : ℂ) * s)) := by
      ext s; simp [rieszMean_def, hx, dirichletTerm_def]
    rw [this]; fun_prop

lemma isBoundedHolomorphicOn_rieszMean {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    IsBoundedHolomorphicOn rightHalfPlane (fun s ↦ rieszMean lam a k x s) := by
  refine ⟨(differentiable_rieszMean lam a k x).differentiableOn, ?_⟩
  by_cases hx : x ≤ 0
  · exact ⟨0, le_rfl, fun s _ ↦ by simp [hx]⟩
  · let F := (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x)
    refine ⟨∑ n ∈ F, ‖a n‖, by positivity, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s.re := hs
    dsimp only; rw [rieszMean_of_pos _ _ _ (not_le.mp hx)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hlt : lam n < x := (Finset.mem_filter.mp hn).2
    have h01 : 0 ≤ 1 - lam n / x := sub_nonneg.mpr ((div_le_one (not_le.mp hx)).mpr hlt.le)
    have hle1 : 1 - lam n / x ≤ 1 := by
      have : 0 ≤ lam n / x := div_nonneg (hlam.nonneg n) (not_le.mp hx).le
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h01 _),
      norm_dirichletTerm]
    calc (1 - lam n / x) ^ k * (‖a n‖ * Real.exp (-lam n * s.re))
        ≤ 1 * (‖a n‖ * 1) := mul_le_mul (Real.rpow_le_one h01 hle1 hk)
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
            nlinarith [hlam.nonneg n])) (norm_nonneg _)) (by positivity) zero_le_one
      _ = ‖a n‖ := by ring

lemma norm_rieszMean_apply_le_supNorm {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k : ℝ} (hk : 0 ≤ k) (x : ℝ) {s : ℂ} (hs : s ∈ rightHalfPlane) :
    ‖rieszMean lam a k x s‖ ≤ rieszMeanSupNorm lam a k x :=
  norm_apply_le_supNormOn
    (isBoundedHolomorphicOn_rieszMean hlam a hk x) hs

lemma norm_rieszMean_verticalLine_zero_le_supNorm {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {k : ℝ} (hk : 0 ≤ k) (x τ : ℝ) :
    ‖rieszMean lam a k x ((τ : ℝ) * Complex.I)‖ ≤ rieszMeanSupNorm lam a k x := by
  let z : ℕ → ℂ := fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (τ : ℝ) * Complex.I
  have hlim : Tendsto z atTop (𝓝 ((τ : ℝ) * Complex.I)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto z atTop (𝓝 (0 + (τ : ℝ) * Complex.I)) := h0.add tendsto_const_nhds
    rwa [zero_add] at h1
  have hcont : Continuous fun s : ℂ ↦ ‖rieszMean lam a k x s‖ :=
    (differentiable_rieszMean lam a k x).continuous.norm
  refine le_of_tendsto (hcont.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n ↦ ?_)
  refine norm_rieszMean_apply_le_supNorm hlam a hk x ?_
  simp only [z, mem_rightHalfPlane, add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero]
  positivity

lemma rieszMeanSupNorm_le_of_forall {lam : ℕ → ℝ} (a : ℕ → ℂ) (k x : ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ s ∈ rightHalfPlane, ‖rieszMean lam a k x s‖ ≤ M) :
    rieszMeanSupNorm lam a k x ≤ M :=
  supNormOn_le_of_forall_norm_le hM0 hM

/-- Phragmén–Lindelöf vertical-line bound: if an entire function $f$ is bounded on
$[\mathrm{Re} \ge x_0]$ and satisfies $|f(x_0 + i\tau)| \le M$ for all $\tau \in \mathbb{R}$,
then $|f(z)| \le M$ for all $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ge x_0$. -/
lemma norm_entire_le_of_verticalLine {f : ℂ → ℂ} (hf : Differentiable ℂ f) {x₀ B₀ M : ℝ}
    (hM : 0 ≤ M)
    (h_half : ∀ w : ℂ, x₀ ≤ w.re → ‖f w‖ ≤ B₀)
    (h_line : ∀ τ : ℝ, ‖f ((x₀ : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ M)
    {z : ℂ} (hz : x₀ ≤ z.re) : ‖f z‖ ≤ M := by
  rcases eq_or_lt_of_le hz with heq | hlt
  · have hzeq : z = (x₀ : ℂ) + (z.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [heq]
    rw [hzeq]; exact h_line z.im
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let B := max B₀ 1
    have hB1 : 1 ≤ B := le_max_right _ _
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    have hMε : 0 < M + ε := by linarith
    have h_strip : ∀ b : ℝ, z.re < b →
        ‖f z‖ ≤ (M + ε) ^ (1 - (z.re - x₀) / (b - x₀)) * B ^ ((z.re - x₀) / (b - x₀)) := by
      intro b hb
      have hab : x₀ < b := hlt.trans hb
      refine TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow hab
        ⟨hf.differentiableOn, hf.continuous.continuousOn⟩ ?_ ?_ ?_ ⟨hz, hb.le⟩
      · refine ⟨0, Real.log B, ?_⟩
        rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
        have hw0 : x₀ ≤ w.re := hw.1.le
        simp only [Real.norm_eq_abs, abs_of_pos hBpos, one_mul, Real.rpow_zero, mul_one,
          Real.exp_log hBpos]
        exact (h_half w hw0).trans (le_max_left _ _)
      · intro w hw
        have hweq : w = (x₀ : ℂ) + (w.im : ℝ) * Complex.I := by
          apply Complex.ext <;> simp [hw]
        rw [hweq]; exact (h_line w.im).trans (by linarith)
      · intro w hw
        exact (h_half w (hw ▸ hab.le)).trans (le_max_left _ _)
    have ht_zero : Tendsto (fun b : ℝ ↦ (z.re - x₀) / (b - x₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    have h1_lim : Tendsto (fun b : ℝ ↦ 1 - (z.re - x₀) / (b - x₀)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ht_zero
    have hrhs_lim : Tendsto
        (fun b : ℝ ↦ (M + ε) ^ (1 - (z.re - x₀) / (b - x₀)) * B ^ ((z.re - x₀) / (b - x₀)))
        atTop (𝓝 ((M + ε) ^ (1 - (0 : ℝ)) * B ^ (0 : ℝ))) :=
      (Filter.Tendsto.rpow tendsto_const_nhds h1_lim (Or.inl hMε.ne')).mul
        (Filter.Tendsto.rpow tendsto_const_nhds ht_zero (Or.inl hBpos.ne'))
    simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at hrhs_lim
    refine ge_of_tendsto hrhs_lim ?_
    filter_upwards [eventually_gt_atTop z.re] with b hb
    exact h_strip b hb

/-- Vertical-line bound for `rieszMean` (and differences of `rieszMean`s). -/
lemma norm_rieszMean_diff_le_of_verticalLine {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {k : ℝ} (hk : 0 ≤ k) (x₁ x₂ x₀ M : ℝ) (hM : 0 ≤ M)
    (h_line : ∀ τ : ℝ, ‖rieszMean lam a k x₁ ((x₀ : ℂ) + (τ : ℝ) * Complex.I) -
      rieszMean lam a k x₂ ((x₀ : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ M)
    {z : ℂ} (hz : x₀ ≤ z.re) :
    ‖rieszMean lam a k x₁ z - rieszMean lam a k x₂ z‖ ≤ M := by
  have hsingle : ∀ x : ℝ, ∃ B ≥ 0, ∀ w : ℂ, x₀ ≤ w.re → ‖rieszMean lam a k x w‖ ≤ B := by
    intro x
    by_cases hx : x ≤ 0
    · exact ⟨0, le_rfl, fun w _ ↦ by simp [hx]⟩
    · let F := (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x)
      refine ⟨∑ n ∈ F, ‖a n‖ * Real.exp (-lam n * x₀), by positivity, fun w hw ↦ ?_⟩
      rw [rieszMean_of_pos _ _ _ (not_le.mp hx)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      have hlt : lam n < x := (Finset.mem_filter.mp hn).2
      have h01 : 0 ≤ 1 - lam n / x := sub_nonneg.mpr ((div_le_one (not_le.mp hx)).mpr hlt.le)
      have hle1 : 1 - lam n / x ≤ 1 := by
        have : 0 ≤ lam n / x := div_nonneg (hlam.nonneg n) (not_le.mp hx).le
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h01 _),
        norm_dirichletTerm]
      have hexp : Real.exp (-lam n * w.re) ≤ Real.exp (-lam n * x₀) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg n])
      calc (1 - lam n / x) ^ k * (‖a n‖ * Real.exp (-lam n * w.re))
          ≤ 1 * (‖a n‖ * Real.exp (-lam n * x₀)) :=
            mul_le_mul (Real.rpow_le_one h01 hle1 hk)
              (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) (by positivity) zero_le_one
        _ = ‖a n‖ * Real.exp (-lam n * x₀) := one_mul _
  obtain ⟨B₁, _, hb₁⟩ := hsingle x₁
  obtain ⟨B₂, _, hb₂⟩ := hsingle x₂
  refine norm_entire_le_of_verticalLine
    ((differentiable_rieszMean lam a k x₁).sub (differentiable_rieszMean lam a k x₂))
    hM (fun w hw ↦ (norm_sub_le _ _).trans (add_le_add (hb₁ w hw) (hb₂ w hw)))
    h_line hz

lemma norm_rieszMean_le_of_verticalLine {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {k : ℝ} (hk : 0 ≤ k) (x x₀ M : ℝ) (hM : 0 ≤ M)
    (h_line : ∀ τ : ℝ, ‖rieszMean lam a k x ((x₀ : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ M)
    {z : ℂ} (hz : x₀ ≤ z.re) : ‖rieszMean lam a k x z‖ ≤ M := by
  have h0 : ∀ w : ℂ, rieszMean lam a k 0 w = 0 := fun w ↦ by simp
  have h := norm_rieszMean_diff_le_of_verticalLine hlam a hk x 0 x₀ M hM
    (fun τ ↦ by simpa [h0] using h_line τ) hz
  simpa [h0] using h

/-! ### Shift kernels and integration by parts (`blau2`, `finally`) -/

lemma intervalIntegrable_sub_rpow_of_le {x r a b : ℝ} (hr : -1 < r)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ r) volume a b :=
  (intervalIntegrable_sub_rpow hr).mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb)

lemma intervalIntegrable_ofReal_sub_rpow {x r a b : ℝ} (hr : -1 < r)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (((x - t) ^ r : ℝ) : ℂ)) volume a b := by
  have h := intervalIntegrable_sub_rpow_of_le hr ha hab hb
  have h' : IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ r • (1 : ℂ)) volume a b :=
    ⟨h.1.smul_const (1 : ℂ), h.2.smul_const (1 : ℂ)⟩
  exact h'.congr fun t _ ↦ by simp [Complex.real_smul]

lemma integral_sub_rpow_eq {x r a b : ℝ} (hr : -1 < r) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ x) :
    (∫ t in a..b, (x - t) ^ r) = ((x - a) ^ (r + 1) - (x - b) ^ (r + 1)) / (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  have hsub := intervalIntegrable_sub_rpow_of_le (x := x) hr ha hab hb
  have hcont : ContinuousOn (fun v : ℝ ↦ -(x - v) ^ (r + 1) / (r + 1)) (Icc a b) :=
    (((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hr1.le).neg.div_const
      (r + 1)).continuousOn
  have hanti : ∀ t ∈ Ioo a b,
      HasDerivAt (fun v : ℝ ↦ -(x - v) ^ (r + 1) / (r + 1)) ((x - t) ^ r) t := by
    intro t ht
    have hd : HasDerivAt (fun v : ℝ ↦ x - v) (-1) t := (hasDerivAt_id t).const_sub x
    convert (hd.rpow_const (Or.inl (sub_pos.mpr (ht.2.trans_le hb)).ne')).neg.div_const
      (r + 1) using 1
    have : r + 1 - 1 = r := by ring
    rw [this]; field_simp [hr1.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hanti hsub]
  ring

lemma abs_real_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp (max a b) * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, max_eq_right hab]
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos b]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left hba]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [Real.exp_pos a]

/-- First-order derivative kernel $\frac{d}{dt}((e^{-st} - e^{-sx})(x - t)^k)$ appearing in
equation (`blau2`). -/
noncomputable def rieszShiftKernel1 (s : ℂ) (k x t : ℝ) : ℂ :=
  -s * Complex.exp (-s * (t : ℂ)) * (((x - t) ^ k : ℝ) : ℂ) -
    (Complex.exp (-s * (t : ℂ)) - Complex.exp (-s * (x : ℂ))) *
      ((k : ℂ) * (((x - t) ^ (k - 1) : ℝ) : ℂ))

/-- Second-order derivative kernel $\frac{d^2}{dt^2}((e^{-ut} - e^{-ux})(x - t)^k)$ appearing in
equation (`finally`). -/
noncomputable def rieszShiftKernel2 (u k x t : ℝ) : ℂ :=
  ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ) +
    ((2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) : ℝ) : ℂ) +
    ((k * (k - 1) * (Real.exp (-u * t) - Real.exp (-u * x)) * (x - t) ^ (k - 2) : ℝ) : ℂ)

lemma rieszShiftKernel2_def (u k x t : ℝ) :
    rieszShiftKernel2 u k x t =
      ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ) +
        ((2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) : ℝ) : ℂ) +
        ((k * (k - 1) * (Real.exp (-u * t) - Real.exp (-u * x)) * (x - t) ^ (k - 2) : ℝ) : ℂ) :=
  rfl

lemma self_mul_rpow_sub_two {y k : ℝ} (hy : 0 < y) : y * y ^ (k - 2) = y ^ (k - 1) := by
  calc y * y ^ (k - 2) = y ^ (1 : ℝ) * y ^ (k - 2) := by rw [Real.rpow_one]
    _ = y ^ (1 + (k - 2)) := (Real.rpow_add hy 1 (k - 2)).symm
    _ = y ^ (k - 1) := by ring_nf

lemma abs_exp_neg_mul_sub_le {u x t : ℝ} (hu : 0 < u) (htx : t ≤ x) :
    |Real.exp (-u * t) - Real.exp (-u * x)| ≤ u * (x - t) * Real.exp (-u * t) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))]
  have h1 := Real.add_one_le_exp (-u * (x - t))
  have h2 : Real.exp (-u * x) = Real.exp (-u * t) * Real.exp (-u * (x - t)) := by
    rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (-u * t)]

private lemma hasDerivAt_rieszShiftPhi {s : ℂ} {k x t : ℝ} (htx : t < x) :
    HasDerivAt
      (fun u : ℝ ↦ (Complex.exp (-s * (u : ℂ)) - Complex.exp (-s * (x : ℂ))) *
        (((x - u) ^ k : ℝ) : ℂ))
      (rieszShiftKernel1 s k x t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-s * (u : ℂ)) - Complex.exp (-s * (x : ℂ)))
      (-s * Complex.exp (-s * (t : ℂ))) t := by
    simpa [mul_comm] using
      (hasDerivAt_cexp_mul_ofReal (-s) t).sub_const (Complex.exp (-s * (x : ℂ)))
  have h2 : HasDerivAt (fun u : ℝ ↦ (((x - u) ^ k : ℝ) : ℂ))
      (((k * (x - t) ^ (k - 1) * (-1) : ℝ) : ℂ)) t := by
    have hd : HasDerivAt (fun u : ℝ ↦ x - u) (-1) t := (hasDerivAt_id t).const_sub x
    convert (hd.rpow_const (Or.inl (sub_pos.mpr htx).ne')).ofReal_comp using 1
    push_cast; ring
  convert h1.mul h2 using 1
  dsimp [rieszShiftKernel1]; push_cast; ring

private lemma intervalIntegrable_rieszShiftKernel1 {s : ℂ} {k x a b : ℝ} (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
    IntervalIntegrable (rieszShiftKernel1 s k x) volume a b := by
  have hsub1 := intervalIntegrable_ofReal_sub_rpow (x := x)
    (by linarith : (-1 : ℝ) < k - 1) ha hab hb
  have hcont1 : Continuous fun t : ℝ ↦
      -s * Complex.exp (-s * (t : ℂ)) * (((x - t) ^ k : ℝ) : ℂ) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ -s * Complex.exp (-s * (t : ℂ))).mul
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hk.le)))
  have hcont2 : Continuous fun t : ℝ ↦
      (Complex.exp (-s * (t : ℂ)) - Complex.exp (-s * (x : ℂ))) * (k : ℂ) := by fun_prop
  have heq : rieszShiftKernel1 s k x = fun t : ℝ ↦
      (-s * Complex.exp (-s * (t : ℂ)) * (((x - t) ^ k : ℝ) : ℂ)) -
        ((Complex.exp (-s * (t : ℂ)) - Complex.exp (-s * (x : ℂ))) * (k : ℂ)) *
          (((x - t) ^ (k - 1) : ℝ) : ℂ) := by
    ext t; dsimp [rieszShiftKernel1]; ring
  rw [heq]
  exact hcont1.intervalIntegrable a b |>.sub (hsub1.continuousOn_mul hcont2.continuousOn)

private lemma integral_rieszSum_zero_trunc {lam : ℕ → ℝ} (hlam : IsFrequency lam) (b : ℕ → ℂ)
    {x : ℝ} (hx : 0 < x) {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 x) :
    (∫ t in (0 : ℝ)..x, rieszSum lam b 0 t * g t) =
      ∑ n ∈ (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x),
        b n * ∫ t in (lam n)..x, g t := by
  let M : ℕ := rieszIndexBound lam x
  have hM : ∀ n, M ≤ n → x ≤ lam n := fun n hn ↦ by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam x hlt)
  let F := (Finset.range M).filter (fun n ↦ lam n < x)
  have h_eq : EqOn (fun t : ℝ ↦ rieszSum lam b 0 t * g t)
      (fun t : ℝ ↦ ∑ n ∈ F, if lam n < t then b n * g t else 0) (uIcc (0 : ℝ) x) := by
    intro t ht; dsimp only; rw [uIcc_of_le hx.le] at ht
    have hF_filt : F.filter (fun n ↦ lam n < t) = (Finset.range M).filter (fun n ↦ lam n < t) := by
      ext n; simp only [F, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_le ht.2⟩, h3⟩⟩
    rw [rieszSum_zero_eq_sum_of_le hlam b t (fun n hn ↦ ht.2.trans (hM n hn)),
      ← hF_filt, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> ring
  rw [intervalIntegral.integral_congr h_eq, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : lam n < x := (Finset.mem_filter.mp hn).2
    have hgi : IntervalIntegrable (fun t : ℝ ↦ b n * g t) volume (lam n) x :=
      (hg.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le hx.le]
        exact Icc_subset_Icc (hlam.nonneg n) le_rfl)).const_mul _
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := lam n)
      ((intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht ↦ by
        rw [uIoc_of_le (hlam.nonneg n)] at ht; simp only [not_lt.mpr ht.2, ↓reduceIte])
      (hgi.congr fun t ht ↦ by rw [uIoc_of_le hlt.le] at ht; simp only [ht.1, ↓reduceIte]),
      intervalIntegral.integral_of_le (hlam.nonneg n),
      setIntegral_eq_zero_of_forall_eq_zero (fun _ ht ↦ by
        simp only [mem_Ioc] at ht; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.2))]
    rw [zero_add, intervalIntegral.integral_of_le hlt.le,
      (setIntegral_congr_fun (g := fun t : ℝ ↦ b n * g t) measurableSet_Ioc
        fun t ht ↦ by simp only [ht.1, ↓reduceIte])]
    rw [← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul]
  · intro n hn
    have hlt : lam n < x := (Finset.mem_filter.mp hn).2
    have hgi : IntervalIntegrable (fun t : ℝ ↦ b n * g t) volume (lam n) x :=
      (hg.mono_set (by
        rw [uIcc_of_le hlt.le, uIcc_of_le hx.le]
        exact Icc_subset_Icc (hlam.nonneg n) le_rfl)).const_mul _
    exact ((intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht ↦ by
      rw [uIoc_of_le (hlam.nonneg n)] at ht; simp only [not_lt.mpr ht.2, ↓reduceIte]).trans
      (hgi.congr fun t ht ↦ by rw [uIoc_of_le hlt.le] at ht; simp only [ht.1, ↓reduceIte])

/-- Abel summation identity (Eq. (17), `main.tex:440`) for shifted Riesz means:
$R_x^k(D)(s + w) = e^{-sx} R_x^k(D)(w) -
\frac{1}{x^k}\int_0^x A_w^0(t) \frac{d}{dt}((e^{-st} - e^{-sx})(x - t)^k)\,dt$. -/
theorem rieszMean_shift_eq {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 < x) (s w : ℂ) :
    rieszMean lam a k x (s + w) =
      Complex.exp (-s * (x : ℂ)) * rieszMean lam a k x w -
        (((x ^ (-k) : ℝ) : ℂ)) *
          ∫ t in (0 : ℝ)..x, rieszSum lam (fun n ↦ dirichletTerm lam a n w) 0 t *
            rieszShiftKernel1 s k x t := by
  let b : ℕ → ℂ := fun n ↦ dirichletTerm lam a n w
  let F := (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x)
  have h_term : ∀ n ∈ F,
      dirichletTerm lam a n (s + w) * (((x - lam n) ^ k : ℝ) : ℂ) -
        Complex.exp (-s * (x : ℂ)) * (b n * (((x - lam n) ^ k : ℝ) : ℂ)) =
      -(b n * ∫ t in (lam n)..x, rieszShiftKernel1 s k x t) := by
    intro n hn
    have hlt : lam n < x := (Finset.mem_filter.mp hn).2
    have hphi_cont : ContinuousOn (fun u : ℝ ↦
        (Complex.exp (-s * (u : ℂ)) - Complex.exp (-s * (x : ℂ))) *
          (((x - u) ^ k : ℝ) : ℂ)) (Icc (lam n) x) :=
      ((by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-s * (u : ℂ)) - Complex.exp (-s * (x : ℂ))).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hk.le).continuousOn)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hphi_cont
      (fun t ht ↦ hasDerivAt_rieszShiftPhi ht.2)
      (intervalIntegrable_rieszShiftKernel1 hk (hlam.nonneg n) hlt.le le_rfl)]
    simp only [sub_self, Real.zero_rpow hk.ne', Complex.ofReal_zero, mul_zero, zero_sub, mul_neg,
      neg_neg]
    simp only [b, dirichletTerm_def]
    have hexp_add : Complex.exp (-(lam n : ℂ) * (s + w)) =
        Complex.exp (-s * (lam n : ℂ)) * Complex.exp (-(lam n : ℂ) * w) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp_add]; ring
  rw [rieszMean_eq_div_rpow a k hx (s + w), rieszMean_eq_div_rpow a k hx w,
    rieszSum_def, rieszSum_def,
    integral_rieszSum_zero_trunc hlam b hx
      (intervalIntegrable_rieszShiftKernel1 hk le_rfl hx.le le_rfl)]
  have hsum :
      (∑ n ∈ F, dirichletTerm lam a n (s + w) * (((x - lam n) ^ k : ℝ) : ℂ)) -
        Complex.exp (-s * (x : ℂ)) * (∑ n ∈ F, b n * (((x - lam n) ^ k : ℝ) : ℂ)) =
      -(∑ n ∈ F, b n * ∫ t in (lam n)..x, rieszShiftKernel1 s k x t) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl h_term
  calc ((x ^ (-k) : ℝ) : ℂ) * ∑ n ∈ F, dirichletTerm lam a n (s + w) * (((x - lam n) ^ k : ℝ) : ℂ)
      = ((x ^ (-k) : ℝ) : ℂ) *
          (Complex.exp (-s * (x : ℂ)) * (∑ n ∈ F, b n * (((x - lam n) ^ k : ℝ) : ℂ)) -
            ∑ n ∈ F, b n * ∫ t in (lam n)..x, rieszShiftKernel1 s k x t) := by
        congr 1; linear_combination hsum
    _ = _ := by ring

private lemma hasDerivAt_rieszShiftKernel1 {u k x t : ℝ} (htx : t < x) :
    HasDerivAt (rieszShiftKernel1 (u : ℂ) k x) (rieszShiftKernel2 u k x t) t := by
  have hxp : 0 < x - t := sub_pos.mpr htx
  have h_e : HasDerivAt (fun v : ℝ ↦ Real.exp (-u * v)) (-u * Real.exp (-u * t)) t := by
    simpa [mul_comm] using hasDerivAt_real_exp_mul (-u) t
  have hd_sub : HasDerivAt (fun v : ℝ ↦ x - v) (-1) t := (hasDerivAt_id t).const_sub x
  have h_xk : HasDerivAt (fun v : ℝ ↦ (x - v) ^ k) (k * (x - t) ^ (k - 1) * (-1)) t := by
    convert hd_sub.rpow_const (Or.inl hxp.ne') using 1; ring
  have h_xk1 : HasDerivAt (fun v : ℝ ↦ (x - v) ^ (k - 1))
      ((k - 1) * (x - t) ^ (k - 1 - 1) * (-1)) t := by
    convert hd_sub.rpow_const (Or.inl hxp.ne') using 1; ring
  have hr : HasDerivAt (fun v : ℝ ↦
      -u * Real.exp (-u * v) * (x - v) ^ k -
        (Real.exp (-u * v) - Real.exp (-u * x)) * (k * (x - v) ^ (k - 1)))
      (u ^ 2 * Real.exp (-u * t) * (x - t) ^ k +
        2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) +
        k * (k - 1) * (Real.exp (-u * t) - Real.exp (-u * x)) * (x - t) ^ (k - 2)) t := by
    convert ((h_e.const_mul (-u)).mul h_xk).sub
      ((h_e.sub_const (Real.exp (-u * x))).mul (h_xk1.const_mul k)) using 1
    have hsub2 : k - 1 - 1 = k - 2 := by ring
    rw [hsub2]; ring
  have hc := hr.ofReal_comp
  have heq1 : (fun v : ℝ ↦ ((-u * Real.exp (-u * v) * (x - v) ^ k -
      (Real.exp (-u * v) - Real.exp (-u * x)) * (k * (x - v) ^ (k - 1)) : ℝ) : ℂ)) =
      rieszShiftKernel1 (u : ℂ) k x := by
    ext v; dsimp [rieszShiftKernel1]; push_cast; ring
  rw [heq1] at hc
  convert hc using 1
  dsimp [rieszShiftKernel2]; push_cast; ring

private lemma intervalIntegrable_mul_rieszShiftKernel2 {u k x c : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hc : 0 ≤ c) (hcx : c ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) * rieszShiftKernel2 u k x t) volume c x := by
  have hx : 0 ≤ x := hc.trans hcx
  have h1 : IntervalIntegrable
      (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) * ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ))
      volume c x :=
    ((by fun_prop : Continuous fun t : ℝ ↦ ((t - c : ℝ) : ℂ)).mul
      (Complex.continuous_ofReal.comp
        ((by fun_prop : Continuous fun t : ℝ ↦ u ^ 2 * Real.exp (-u * t)).mul
          ((continuous_const.sub continuous_id).rpow_const
            fun _ ↦ Or.inr hk.le)))).intervalIntegrable c x
  have h2 : IntervalIntegrable
      (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) *
        ((2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) : ℝ) : ℂ))
      volume c x :=
    ((intervalIntegrable_ofReal_sub_rpow (x := x)
      (by linarith : (-1 : ℝ) < k - 1) hc hcx le_rfl).continuousOn_mul
      (by fun_prop :
        Continuous fun t : ℝ ↦
          (((t - c) * (2 * k * u * Real.exp (-u * t)) : ℝ) : ℂ)).continuousOn).congr
      fun _ _ ↦ by push_cast; ring
  have h3 : IntervalIntegrable
      (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) *
        ((k * (k - 1) * (Real.exp (-u * t) - Real.exp (-u * x)) * (x - t) ^ (k - 2) : ℝ) : ℂ))
      volume c x := by
    rcases eq_or_lt_of_le hk1 with hk_eq | hk_lt
    · subst hk_eq; simp
    · have hsub := intervalIntegrable_sub_rpow_of_le (x := x)
        (by linarith : (-1 : ℝ) < k - 1) hc hcx le_rfl
      refine (hsub.const_mul
        ((x + |c|) * (k * (1 - k) * (|u| * Real.exp (|u| * x))))).mono_fun' ?_ ?_
      · have hmeas_eq : volume.restrict (uIoc c x) = volume.restrict (Ioo c x) := by
          rw [uIoc_of_le hcx]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        rw [hmeas_eq]
        refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) isOpen_Ioo.measurableSet
        exact (((by fun_prop : Continuous fun v : ℝ ↦ ((v - c : ℝ) : ℂ)).continuousAt.mul
          (Complex.continuous_ofReal.continuousAt.comp
            ((by fun_prop : Continuous fun v : ℝ ↦
                k * (k - 1) * (Real.exp (-u * v) - Real.exp (-u * x))).continuousAt.mul
              ((continuousAt_id.const_sub x).rpow_const
                (Or.inl (sub_pos.mpr ht.2).ne')))))).continuousWithinAt
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
        rw [uIoc_of_le hcx] at ht
        rcases eq_or_lt_of_le ht.2 with rfl | hlt_x
        · simp only [sub_self, mul_zero, zero_mul, Complex.ofReal_zero, norm_zero]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl (k - 1))
        · have htx : 0 < x - t := sub_pos.mpr hlt_x
          have htabs : |t| ≤ x := by rw [abs_of_nonneg (hc.trans ht.1.le)]; exact hlt_x.le
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htx _),
            abs_of_pos hk, abs_of_neg (sub_neg.mpr hk_lt), neg_sub]
          have htc : |t - c| ≤ x + |c| := (abs_sub t c).trans (add_le_add_left htabs _)
          have hexp_diff : |Real.exp (-u * t) - Real.exp (-u * x)| ≤
              |u| * Real.exp (|u| * x) * (x - t) := by
            have h1 : |-u * t - -u * x| ≤ |u| * (x - t) := by
              have : -u * t - -u * x = u * (x - t) := by ring
              rw [this, abs_mul, abs_of_pos htx]
            have h2 : max (-u * t) (-u * x) ≤ |u| * x := max_le
              ((le_abs_self _).trans (by
                rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left htabs (abs_nonneg u)))
              ((le_abs_self _).trans (by rw [abs_mul, abs_neg, abs_of_nonneg hx]))
            calc |Real.exp (-u * t) - Real.exp (-u * x)|
                ≤ Real.exp (max (-u * t) (-u * x)) * |-u * t - -u * x| :=
                  abs_real_exp_sub_exp_le _ _
              _ ≤ Real.exp (|u| * x) * (|u| * (x - t)) :=
                  mul_le_mul (Real.exp_le_exp.mpr h2) h1 (abs_nonneg _) (Real.exp_pos _).le
              _ = |u| * Real.exp (|u| * x) * (x - t) := by ring
          calc |t - c| * (k * (1 - k) * |Real.exp (-u * t) - Real.exp (-u * x)| * (x - t) ^ (k - 2))
              ≤ (x + |c|) *
                  (k * (1 - k) * (|u| * Real.exp (|u| * x) * (x - t)) * (x - t) ^ (k - 2)) :=
                mul_le_mul htc (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_diff (by positivity))
                  (Real.rpow_nonneg htx.le _)) (by positivity) (by positivity)
            _ = (x + |c|) * (k * (1 - k) * (|u| * Real.exp (|u| * x))) *
                  ((x - t) * (x - t) ^ (k - 2)) := by ring
            _ = _ := by rw [self_mul_rpow_sub_two htx]
  have heq : (fun t : ℝ ↦ ((t - c : ℝ) : ℂ) * rieszShiftKernel2 u k x t) = fun t : ℝ ↦
      ((t - c : ℝ) : ℂ) * ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ) +
      ((t - c : ℝ) : ℂ) * ((2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) : ℝ) : ℂ) +
      ((t - c : ℝ) : ℂ) * ((k * (k - 1) * (Real.exp (-u * t) - Real.exp (-u * x)) *
        (x - t) ^ (k - 2) : ℝ) : ℂ) := by
    ext t; dsimp [rieszShiftKernel2]; ring
  rw [heq]; exact (h1.add h2).add h3

/-- Integration-by-parts identity (Eq. (18), `main.tex:444`) for $0 < k \le 1$:
$-\int_0^x A_w^0(t) \frac{d}{dt}((e^{-ut} - e^{-ux})(x - t)^k)\,dt =
\int_0^x A_w^1(t) \frac{d^2}{dt^2}((e^{-ut} - e^{-ux})(x - t)^k)\,dt$. -/
theorem rieszMean_shift_ibp {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) {x : ℝ} (hx : 0 < x) (u : ℝ) (w : ℂ) :
    -(∫ t in (0 : ℝ)..x, rieszSum lam (fun n ↦ dirichletTerm lam a n w) 0 t *
        rieszShiftKernel1 (u : ℂ) k x t) =
      ∫ t in (0 : ℝ)..x, rieszSum lam (fun n ↦ dirichletTerm lam a n w) 1 t *
        rieszShiftKernel2 u k x t := by
  let b : ℕ → ℂ := fun n ↦ dirichletTerm lam a n w
  let M : ℕ := rieszIndexBound lam x
  have hM : ∀ n, M ≤ n → x ≤ lam n := fun n hn ↦ by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam x hlt)
  let F := (Finset.range M).filter (fun n ↦ lam n < x)
  have h_term : ∀ n ∈ F,
      -(∫ t in (lam n)..x, rieszShiftKernel1 (u : ℂ) k x t) =
        ∫ t in (lam n)..x, ((t - lam n : ℝ) : ℂ) * rieszShiftKernel2 u k x t := by
    intro n hn
    have hlt : lam n < x := (Finset.mem_filter.mp hn).2
    have hcont : ContinuousOn
        (fun t : ℝ ↦ ((t - lam n : ℝ) : ℂ) * rieszShiftKernel1 (u : ℂ) k x t)
        (Icc (lam n) x) := by
      refine ((by fun_prop : Continuous fun t : ℝ ↦ ((t - lam n : ℝ) : ℂ)).continuousOn).mul
        (ContinuousOn.sub ?_ ?_)
      · exact ((by fun_prop : Continuous fun t : ℝ ↦
            -(u : ℂ) * Complex.exp (-(u : ℂ) * (t : ℂ))).continuousOn).mul
          (Complex.continuous_ofReal.comp_continuousOn
            ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hk.le).continuousOn)
      · intro t ht
        rcases eq_or_lt_of_le ht.2 with ht_eq | htx
        · subst ht_eq
          have hlim : Tendsto (fun v : ℝ ↦
              (Complex.exp (-(u : ℂ) * (v : ℂ)) - Complex.exp (-(u : ℂ) * (t : ℂ))) *
                ((k : ℂ) * (((t - v) ^ (k - 1) : ℝ) : ℂ))) (𝓝[Icc (lam n) t] t) (𝓝 0) := by
            refine squeeze_zero_norm' (a := fun v : ℝ ↦
                |u| * Real.exp (|u| * t) * k * (t - v) ^ k) ?_ ?_
            · filter_upwards [self_mem_nhdsWithin] with v hv
              have hvx : 0 ≤ t - v := sub_nonneg.mpr hv.2
              have hv0 : 0 ≤ v := (hlam.nonneg n).trans hv.1
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg hvx _), Real.norm_of_nonneg hk.le]
              have hexp :
                  ‖Complex.exp (-(u : ℂ) * (v : ℂ)) - Complex.exp (-(u : ℂ) * (t : ℂ))‖ ≤
                  |u| * Real.exp (|u| * t) * (t - v) := by
                have heq_re :
                    Complex.exp (-(u : ℂ) * (v : ℂ)) - Complex.exp (-(u : ℂ) * (t : ℂ)) =
                    ((Real.exp (-u * v) - Real.exp (-u * t) : ℝ) : ℂ) := by push_cast; rfl
                rw [heq_re, Complex.norm_real, Real.norm_eq_abs]
                have h1 : |-u * v - -u * t| ≤ |u| * (t - v) := by
                  have : -u * v - -u * t = u * (t - v) := by ring
                  rw [this, abs_mul, abs_of_nonneg hvx]
                have h2 : max (-u * v) (-u * t) ≤ |u| * t := max_le
                  ((le_abs_self _).trans (by
                    rw [abs_mul, abs_neg, abs_of_nonneg hv0]
                    exact mul_le_mul_of_nonneg_left hv.2 (abs_nonneg u)))
                  ((le_abs_self _).trans (by rw [abs_mul, abs_neg, abs_of_nonneg hx.le]))
                calc |Real.exp (-u * v) - Real.exp (-u * t)|
                    ≤ Real.exp (max (-u * v) (-u * t)) * |-u * v - -u * t| :=
                      abs_real_exp_sub_exp_le _ _
                  _ ≤ Real.exp (|u| * t) * (|u| * (t - v)) :=
                      mul_le_mul (Real.exp_le_exp.mpr h2) h1 (abs_nonneg _) (Real.exp_pos _).le
                  _ = |u| * Real.exp (|u| * t) * (t - v) := by ring
              have hrpow_k : (t - v) * (t - v) ^ (k - 1) = (t - v) ^ k := by
                rcases eq_or_lt_of_le hvx with h0 | hpos
                · simp [← h0, hk.ne']
                · calc (t - v) * (t - v) ^ (k - 1)
                      = (t - v) ^ (1 : ℝ) * (t - v) ^ (k - 1) := by rw [Real.rpow_one]
                    _ = (t - v) ^ (1 + (k - 1)) := (Real.rpow_add hpos 1 (k - 1)).symm
                    _ = (t - v) ^ k := by ring_nf
              calc ‖Complex.exp (-(u : ℂ) * (v : ℂ)) - Complex.exp (-(u : ℂ) * (t : ℂ))‖ *
                    (k * (t - v) ^ (k - 1))
                  ≤ (|u| * Real.exp (|u| * t) * (t - v)) * (k * (t - v) ^ (k - 1)) :=
                    mul_le_mul_of_nonneg_right hexp (by positivity)
                _ = |u| * Real.exp (|u| * t) * k * ((t - v) * (t - v) ^ (k - 1)) := by ring
                _ = |u| * Real.exp (|u| * t) * k * (t - v) ^ k := by rw [hrpow_k]
            · have hlim0 : Tendsto (fun v : ℝ ↦ |u| * Real.exp (|u| * t) * k * (t - v) ^ k)
                  (𝓝[Icc (lam n) t] t) (𝓝 (|u| * Real.exp (|u| * t) * k * (t - t) ^ k)) :=
                tendsto_nhdsWithin_of_tendsto_nhds
                  ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
                    fun _ ↦ Or.inr hk.le)).continuousAt)
              simpa [hk.ne'] using hlim0
          have hft : (Complex.exp (-(u : ℂ) * (t : ℂ)) - Complex.exp (-(u : ℂ) * (t : ℂ))) *
              ((k : ℂ) * (((t - t) ^ (k - 1) : ℝ) : ℂ)) = 0 := by simp
          rw [ContinuousWithinAt, hft]; exact hlim
        · have hc1 : ContinuousWithinAt (fun v : ℝ ↦
              (Complex.exp (-(u : ℂ) * (v : ℂ)) - Complex.exp (-(u : ℂ) * (x : ℂ))) * (k : ℂ))
              (Icc (lam n) x) t := by fun_prop
          have hc2 : ContinuousWithinAt (fun v : ℝ ↦ (((x - v) ^ (k - 1) : ℝ) : ℂ))
              (Icc (lam n) x) t :=
            (Complex.continuous_ofReal.continuousAt.comp
              ((continuousAt_id.const_sub x).rpow_const
                (Or.inl (sub_pos.mpr htx).ne'))).continuousWithinAt
          exact (hc1.mul hc2).congr (fun v _ ↦ by rw [Pi.mul_apply]; ring)
            (by rw [Pi.mul_apply]; ring)
    have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont
      (fun t ht ↦ by
        have hd1 : HasDerivAt (fun v : ℝ ↦ ((v - lam n : ℝ) : ℂ)) 1 t := by
          simpa using ((hasDerivAt_id t).sub_const (lam n)).ofReal_comp
        convert hd1.mul (hasDerivAt_rieszShiftKernel1 ht.2) using 1; ring)
      ((intervalIntegrable_rieszShiftKernel1 hk (hlam.nonneg n) hlt.le le_rfl).add
        (intervalIntegrable_mul_rieszShiftKernel2 hk hk1 (hlam.nonneg n) hlt.le))
    have hx_val : ((x - lam n : ℝ) : ℂ) * rieszShiftKernel1 (u : ℂ) k x x = 0 := by
      dsimp [rieszShiftKernel1]; simp [hk.ne']
    rw [hx_val] at hibp
    simp only [sub_self, Complex.ofReal_zero, zero_mul] at hibp
    rw [intervalIntegral.integral_add
      (intervalIntegrable_rieszShiftKernel1 hk (hlam.nonneg n) hlt.le le_rfl)
      (intervalIntegrable_mul_rieszShiftKernel2 hk hk1 (hlam.nonneg n) hlt.le)] at hibp
    exact neg_eq_iff_add_eq_zero.mpr hibp
  have h_rhs :
      (∫ t in (0 : ℝ)..x, rieszSum lam b 1 t * rieszShiftKernel2 u k x t) =
        ∑ n ∈ F, b n * ∫ t in (lam n)..x, ((t - lam n : ℝ) : ℂ) * rieszShiftKernel2 u k x t := by
    have h_eq : EqOn (fun t : ℝ ↦ rieszSum lam b 1 t * rieszShiftKernel2 u k x t)
        (fun t : ℝ ↦ ∑ n ∈ F, if lam n < t then
          b n * (((t - lam n : ℝ) : ℂ) * rieszShiftKernel2 u k x t) else 0)
        (uIcc (0 : ℝ) x) := by
      intro t ht; dsimp only; rw [uIcc_of_le hx.le] at ht
      have hF_filt : F.filter (fun n ↦ lam n < t) =
          (Finset.range M).filter (fun n ↦ lam n < t) := by
        ext n; simp only [F, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_le ht.2⟩, h3⟩⟩
      rw [rieszSum_eq_sum_of_le hlam b 1 t (fun n hn ↦ ht.2.trans (hM n hn)),
        ← hF_filt, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp [Real.rpow_one]; ring
    rw [intervalIntegral.integral_congr h_eq, intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : lam n < x := (Finset.mem_filter.mp hn).2
      have hk2_int := (intervalIntegrable_mul_rieszShiftKernel2 (u := u) hk hk1
        (hlam.nonneg n) hlt.le).const_mul (b n)
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := lam n)
        ((intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht ↦ by
          rw [uIoc_of_le (hlam.nonneg n)] at ht; simp only [not_lt.mpr ht.2, ↓reduceIte])
        (hk2_int.congr fun t ht ↦ by
          rw [uIoc_of_le hlt.le] at ht; simp only [ht.1, ↓reduceIte]),
        intervalIntegral.integral_of_le (hlam.nonneg n),
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp only [not_lt.mpr ht.2, ↓reduceIte],
        zero_add, intervalIntegral.integral_of_le hlt.le,
        setIntegral_congr_fun
          (g := fun t : ℝ ↦ b n * (((t - lam n : ℝ) : ℂ) * rieszShiftKernel2 u k x t))
          measurableSet_Ioc fun t ht ↦ by simp only [ht.1, ↓reduceIte],
        ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul]
    · intro n hn
      have hlt : lam n < x := (Finset.mem_filter.mp hn).2
      have hk2_int := (intervalIntegrable_mul_rieszShiftKernel2 (u := u) hk hk1
        (hlam.nonneg n) hlt.le).const_mul (b n)
      exact ((intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht ↦ by
        rw [uIoc_of_le (hlam.nonneg n)] at ht; simp only [not_lt.mpr ht.2, ↓reduceIte]).trans
        (hk2_int.congr fun t ht ↦ by
          rw [uIoc_of_le hlt.le] at ht; simp only [ht.1, ↓reduceIte])
  rw [integral_rieszSum_zero_trunc hlam b hx
    (intervalIntegrable_rieszShiftKernel1 hk le_rfl hx.le le_rfl), h_rhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← mul_neg, h_term n hn]

/-! ### Beta-function fractional Riesz convolution and lower bound -/

/-- Beta-function integral identity (Eq. (21), `main.tex:488`):
$\int_0^t y^\alpha (t - y)^{\beta - 1}\,dy =
t^{\alpha + \beta} \frac{\Gamma(\alpha + 1)\Gamma(\beta)}{\Gamma(\alpha + \beta + 1)}$
for $\alpha, \beta, t > 0$. -/
theorem beta_integral_rpow_identity {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    (∫ y in (0 : ℝ)..t, y ^ α * (t - y) ^ (β - 1)) =
      t ^ (α + β) * (Real.Gamma (α + 1) * Real.Gamma β / Real.Gamma (α + β + 1)) := by
  have hc := Complex.betaIntegral_scaled ((α + 1 : ℝ) : ℂ) ((β : ℝ) : ℂ) ht
  have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := ((α + 1 : ℝ) : ℂ)) (t := ((β : ℝ) : ℂ)) (by simp; linarith) (by simp [hβ])
  have hgam_ne : Complex.Gamma (((α + 1 : ℝ) : ℂ) + ((β : ℝ) : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hbeta : Complex.betaIntegral ((α + 1 : ℝ) : ℂ) ((β : ℝ) : ℂ) =
      Complex.Gamma ((α + 1 : ℝ) : ℂ) * Complex.Gamma ((β : ℝ) : ℂ) /
        Complex.Gamma (((α + 1 : ℝ) : ℂ) + ((β : ℝ) : ℂ)) :=
    eq_div_of_mul_eq hgam_ne ((mul_comm _ _).trans hgam.symm)
  rw [hbeta] at hc
  have h_lhs : (∫ y in (0 : ℝ)..t,
      ((y : ℂ) ^ (((α + 1 : ℝ) : ℂ) - 1)) * (((t : ℂ) - y) ^ (((β : ℝ) : ℂ) - 1))) =
      (((∫ y in (0 : ℝ)..t, y ^ α * (t - y) ^ (β - 1)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∀ y ∈ Ioo (0 : ℝ) t,
        ((y : ℂ) ^ (((α + 1 : ℝ) : ℂ) - 1)) * (((t : ℂ) - y) ^ (((β : ℝ) : ℂ) - 1)) =
          ((y ^ α * (t - y) ^ (β - 1) : ℝ) : ℂ) := by
      intro y hy
      have h1 : (((α + 1 : ℝ) : ℂ) - 1) = (α : ℂ) := by push_cast; ring
      have h2 : (((β : ℝ) : ℂ) - 1) = ((β - 1 : ℝ) : ℂ) := by push_cast; ring
      have h3 : (t : ℂ) - (y : ℂ) = ((t - y : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, h3, ← Complex.ofReal_cpow hy.1.le, ← Complex.ofReal_cpow (sub_pos.mpr hy.2).le,
        ← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    exact integral_ofReal
  have h_rhs : (t : ℂ) ^ (((α + 1 : ℝ) : ℂ) + ((β : ℝ) : ℂ) - 1) *
      (Complex.Gamma ((α + 1 : ℝ) : ℂ) * Complex.Gamma ((β : ℝ) : ℂ) /
        Complex.Gamma (((α + 1 : ℝ) : ℂ) + ((β : ℝ) : ℂ))) =
      ((t ^ (α + β) * (Real.Gamma (α + 1) * Real.Gamma β / Real.Gamma (α + β + 1)) : ℝ) : ℂ) := by
    have hexp : (((α + 1 : ℝ) : ℂ) + ((β : ℝ) : ℂ) - 1) = ((α + β : ℝ) : ℂ) := by push_cast; ring
    have hsum : (((α + 1 : ℝ) : ℂ) + ((β : ℝ) : ℂ)) = ((α + β + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, hsum, ← Complex.ofReal_cpow ht.le, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  rw [h_lhs, h_rhs] at hc
  exact Complex.ofReal_injective hc

/-- Hardy–Riesz fractional Riesz sum convolution identity (`HardyRiesz`, Lemma 6, p. 27):
$\frac{\Gamma(\alpha + 1)\Gamma(\beta)}{\Gamma(\alpha + \beta + 1)} A^{\alpha + \beta}(t) =
\int_0^t A^\alpha(y) (t - y)^{\beta - 1}\,dy$ for $\alpha, \beta > 0$ and $t \ge 0$. -/
theorem rieszSum_beta_conv {lam : ℕ → ℝ} (hlam : IsFrequency lam) (b : ℕ → ℂ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) :
    (((Real.Gamma (α + 1) * Real.Gamma β / Real.Gamma (α + β + 1) : ℝ) : ℂ)) *
        rieszSum lam b (α + β) t =
      ∫ y in (0 : ℝ)..t, rieszSum lam b α y * (((t - y) ^ (β - 1) : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [rieszSum_of_nonpos hlam b _ le_rfl]
  let M : ℕ := rieszIndexBound lam t
  have hM : ∀ n, M ≤ n → t ≤ lam n := fun n hn ↦ by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam t hlt)
  let F := (Finset.range M).filter (fun n ↦ lam n < t)
  have h_eq : EqOn (fun y : ℝ ↦ rieszSum lam b α y * (((t - y) ^ (β - 1) : ℝ) : ℂ))
      (fun y : ℝ ↦ ∑ n ∈ F, if lam n < y then
        b n * ((((y - lam n) ^ α * (t - y) ^ (β - 1) : ℝ) : ℂ)) else 0)
      (uIcc (0 : ℝ) t) := by
    intro y hy; dsimp only; rw [uIcc_of_le ht_pos.le] at hy
    have hF_filt : F.filter (fun n ↦ lam n < y) =
        (Finset.range M).filter (fun n ↦ lam n < y) := by
      ext n; simp only [F, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_le hy.2⟩, h3⟩⟩
    rw [rieszSum_eq_sum_of_le hlam b α y (fun n hn ↦ hy.2.trans (hM n hn)),
      ← hF_filt, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp [mul_assoc]
  have hsub_int : ∀ n ∈ F, IntervalIntegrable
      (fun y : ℝ ↦ (((y - lam n) ^ α * (t - y) ^ (β - 1) : ℝ) : ℂ)) volume (lam n) t := by
    intro n hn
    have hlt : lam n < t := (Finset.mem_filter.mp hn).2
    have h1 := intervalIntegrable_ofReal_sub_rpow (x := t) (by linarith : (-1 : ℝ) < β - 1)
      (hlam.nonneg n) hlt.le le_rfl
    have hcont : ContinuousOn (fun y : ℝ ↦ (((y - lam n) ^ α : ℝ) : ℂ)) (uIcc (lam n) t) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hα.le).continuousOn
    exact (h1.continuousOn_mul hcont).congr fun y _ ↦ by push_cast; ring
  have hint_n : ∀ n ∈ F,
      (∫ y in (0 : ℝ)..t, if lam n < y then
          b n * ((((y - lam n) ^ α * (t - y) ^ (β - 1) : ℝ) : ℂ)) else 0) =
        b n * ((((t - lam n) ^ (α + β) *
          (Real.Gamma (α + 1) * Real.Gamma β / Real.Gamma (α + β + 1)) : ℝ) : ℂ)) := by
    intro n hn
    have hlt : lam n < t := (Finset.mem_filter.mp hn).2
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := lam n)
      ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
        rw [uIoc_of_le (hlam.nonneg n)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte])
      (((hsub_int n hn).const_mul (b n)).congr fun y hy ↦ by
        rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte]),
      intervalIntegral.integral_of_le (hlam.nonneg n),
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp only [not_lt.mpr hy.2, ↓reduceIte],
      zero_add, intervalIntegral.integral_of_le hlt.le,
      setIntegral_congr_fun
        (g := fun y : ℝ ↦ b n * (((y - lam n) ^ α * (t - y) ^ (β - 1) : ℝ) : ℂ))
        measurableSet_Ioc fun y hy ↦ by simp only [hy.1, ↓reduceIte],
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul]
    congr 1
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ ↦ (((u ^ α * ((t - lam n) - u) ^ (β - 1) : ℝ) : ℂ))) (lam n)
      (a := lam n) (b := t)
    simp only [sub_self] at hshift
    have heq_sub :
        (fun y : ℝ ↦ (((y - lam n) ^ α * ((t - lam n) - (y - lam n)) ^ (β - 1) : ℝ) : ℂ)) =
        fun y : ℝ ↦ (((y - lam n) ^ α * (t - y) ^ (β - 1) : ℝ) : ℂ) := by
      ext y; congr 3; ring
    rw [heq_sub] at hshift
    rw [hshift, intervalIntegral.integral_of_le (sub_nonneg.mpr hlt.le)]
    refine integral_ofReal.trans (congr_arg Complex.ofReal ?_)
    change (∫ y in Ioc (0 : ℝ) (t - lam n), y ^ α * (t - lam n - y) ^ (β - 1)) = _
    rw [← intervalIntegral.integral_of_le (sub_nonneg.mpr hlt.le)]
    exact beta_integral_rpow_identity hα hβ (sub_pos.mpr hlt)
  rw [intervalIntegral.integral_congr h_eq, intervalIntegral_finset_sum]
  · rw [rieszSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hint_n n hn]; push_cast; ring
  · intro n hn
    have hlt : lam n < t := (Finset.mem_filter.mp hn).2
    exact ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
      rw [uIoc_of_le (hlam.nonneg n)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte]).trans
      (((hsub_int n hn).const_mul (b n)).congr fun y hy ↦ by
        rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte])

/-- Special case (Eq. (19), `main.tex:456`) for $0 < k < 1$:
$\Gamma(k + 1)\Gamma(1 - k) A^1(t) = \int_0^t A^k(y) (t - y)^{-k}\,dy$. -/
theorem rieszSum_one_eq_beta_integral {lam : ℕ → ℝ} (hlam : IsFrequency lam) (b : ℕ → ℂ)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) {t : ℝ} (ht : 0 ≤ t) :
    ((Real.Gamma (k + 1) * Real.Gamma (1 - k) : ℝ) : ℂ) * rieszSum lam b 1 t =
      ∫ y in (0 : ℝ)..t, rieszSum lam b k y * (((t - y) ^ (-k) : ℝ) : ℂ) := by
  have h := rieszSum_beta_conv hlam b hk0 (sub_pos.mpr hk1) ht
  have hk_add : k + (1 - k) = 1 := by ring
  have hgam11 : Real.Gamma (1 + 1) = 1 := by simpa using Real.Gamma_nat_eq_factorial 1
  have hsub1 : (1 - k) - 1 = -k := by ring
  rw [hk_add, hgam11, div_one, hsub1] at h
  exact h

/-- Positive uniform lower bound on $\|R_x^k(D)\|_\infty$ for large $x$ whenever $a_{n_0} \ne 0$,
obtained by orthogonality on the imaginary axis. -/
lemma exists_pos_lower_bound_rieszMeanSupNorm {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {a : ℕ → ℂ} {n₀ : ℕ} (ha₀ : a n₀ ≠ 0) {k : ℝ} (hk : 0 ≤ k) :
    ∃ c > 0, ∀ x : ℝ, lam n₀ + 1 ≤ x → c ≤ rieszMeanSupNorm lam a k x := by
  let target : ℝ := ‖a n₀‖ * (lam n₀ + 1) ^ (-k)
  have hlam0_pos : 0 < lam n₀ + 1 := by linarith [hlam.nonneg n₀]
  have htarget : 0 < target := mul_pos (norm_pos_iff.mpr ha₀) (Real.rpow_pos_of_pos hlam0_pos _)
  refine ⟨target / 2, half_pos htarget, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hlam0_pos hx
  have hlt_n₀ : lam n₀ < x := by linarith
  let F := (Finset.range (rieszIndexBound lam x)).filter (fun n ↦ lam n < x)
  have hn₀F : n₀ ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (rieszIndexBound_spec hlam x hlt_n₀), hlt_n₀⟩
  let S_err : ℝ := ∑ n ∈ F.erase n₀, ‖a n‖ * (2 / |lam n₀ - lam n|)
  have hS_nonneg : 0 ≤ S_err := Finset.sum_nonneg fun n _ ↦ by positivity
  let T : ℝ := (S_err + 1) / target
  have hT : 0 < T := by positivity
  let g : ℕ → ℝ → ℂ := fun n τ ↦
    a n * (((1 - lam n / x) ^ k : ℝ) : ℂ) *
      Complex.exp (((lam n₀ - lam n : ℝ) : ℂ) * Complex.I * (τ : ℂ))
  have hint_eq :
      (∫ τ in (-T)..T,
        rieszMean lam a k x ((τ : ℝ) * Complex.I) *
          Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ))) =
        ∑ n ∈ F, ∫ τ in (-T)..T, g n τ := by
    have hfun :
        (fun τ : ℝ ↦
          rieszMean lam a k x ((τ : ℝ) * Complex.I) *
            Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ))) =
        fun τ : ℝ ↦ ∑ n ∈ F, g n τ := by
      ext τ
      rw [rieszMean_of_pos _ _ _ hx_pos, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp [g]; rw [dirichletTerm_def]
      have hexp :
          Complex.exp (-(lam n : ℂ) * ((τ : ℝ) * Complex.I)) *
            Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ)) =
          Complex.exp (((lam n₀ - lam n : ℝ) : ℂ) * Complex.I * (τ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (((1 - lam n / x) ^ k : ℝ) : ℂ) *
            (a n * Complex.exp (-(lam n : ℂ) * ((τ : ℝ) * Complex.I))) *
            Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ))
          = a n * (((1 - lam n / x) ^ k : ℝ) : ℂ) *
              (Complex.exp (-(lam n : ℂ) * ((τ : ℝ) * Complex.I)) *
                Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ))) := by ring
        _ = g n τ := by rw [hexp]
    rw [hfun, intervalIntegral_finset_sum]
    exact fun n _ ↦ (by fun_prop : Continuous fun τ : ℝ ↦ g n τ).intervalIntegrable (-T) T
  have hterm_n₀ : (∫ τ in (-T)..T, g n₀ τ) =
      a n₀ * (((1 - lam n₀ / x) ^ k : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ) := by
    have hg0 : g n₀ = fun _ : ℝ ↦ a n₀ * (((1 - lam n₀ / x) ^ k : ℝ) : ℂ) := by
      ext τ; simp [g]
    rw [hg0, intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  have hterm_ne : ∀ n ∈ F.erase n₀,
      ‖∫ τ in (-T)..T, g n τ‖ ≤ ‖a n‖ * (2 / |lam n₀ - lam n|) := by
    intro n hn
    have hne : n ≠ n₀ := (Finset.mem_erase.mp hn).1
    have hlt : lam n < x := (Finset.mem_filter.mp (Finset.mem_erase.mp hn).2).2
    let c : ℂ := ((lam n₀ - lam n : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hlam.strictMono.injective.ne hne.symm)))
      Complex.I_ne_zero
    have h_int : (∫ τ in (-T)..T, g n τ) =
        a n * (((1 - lam n / x) ^ k : ℝ) : ℂ) *
          ((Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))) / c) := by
      have hg_eq : g n = fun τ : ℝ ↦
          (a n * (((1 - lam n / x) ^ k : ℝ) : ℂ)) * Complex.exp (c * (τ : ℂ)) := by
        ext τ; dsimp [g, c]
      rw [hg_eq, intervalIntegral.integral_const_mul, integral_cexp_mul_ofReal_sub hc_ne]
    rw [h_int, norm_mul, norm_mul, norm_div]
    have h01 : 0 ≤ 1 - lam n / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hlt.le)
    have hle1 : 1 - lam n / x ≤ 1 := by
      have : 0 ≤ lam n / x := div_nonneg (hlam.nonneg n) hx_pos.le; linarith
    have hrpow_le : ‖(((1 - lam n / x) ^ k : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h01 _)]
      exact Real.rpow_le_one h01 hle1 hk
    have hnum_le : ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have hre1 : (c * (T : ℂ)).re = 0 := by simp [c]
      have hre2 : (c * ((-T : ℝ) : ℂ)).re = 0 := by simp [c]
      rw [Complex.norm_exp, Complex.norm_exp, hre1, hre2, Real.exp_zero]; norm_num
    have hcnorm : ‖c‖ = |lam n₀ - lam n| := by
      dsimp [c]; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc ‖a n‖ * ‖(((1 - lam n / x) ^ k : ℝ) : ℂ)‖ *
          (‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ / ‖c‖)
        ≤ ‖a n‖ * 1 * (2 / |lam n₀ - lam n|) := by
          rw [hcnorm]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _))
            (div_le_div_of_nonneg_right hnum_le (abs_nonneg _)) (by positivity) (by positivity)
      _ = ‖a n‖ * (2 / |lam n₀ - lam n|) := by ring
  have h_upper :
      ‖∫ τ in (-T)..T,
        rieszMean lam a k x ((τ : ℝ) * Complex.I) *
          Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ))‖ ≤
        rieszMeanSupNorm lam a k x * (2 * T) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := rieszMeanSupNorm lam a k x)
      fun τ _ ↦ ?_).trans ?_
    · rw [norm_mul, Complex.norm_exp]
      have hre : (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
      exact norm_rieszMean_verticalLine_zero_le_supNorm hlam a hk x τ
    · rw [abs_of_nonneg (by linarith : 0 ≤ T - -T)]
      have hsub : T - -T = 2 * T := by ring
      rw [hsub]
  have h_lower :
      2 * T * target - S_err ≤
        ‖∫ τ in (-T)..T,
          rieszMean lam a k x ((τ : ℝ) * Complex.I) *
            Complex.exp (((lam n₀ : ℝ) : ℂ) * Complex.I * (τ : ℂ))‖ := by
    rw [hint_eq, (Finset.add_sum_erase F _ hn₀F).symm, hterm_n₀]
    have htri :
        ‖a n₀ * (((1 - lam n₀ / x) ^ k : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ)‖ -
          ‖∑ n ∈ F.erase n₀, ∫ τ in (-T)..T, g n τ‖ ≤
        ‖a n₀ * (((1 - lam n₀ / x) ^ k : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ) +
          ∑ n ∈ F.erase n₀, ∫ τ in (-T)..T, g n τ‖ := by
      simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le
        (a n₀ * (((1 - lam n₀ / x) ^ k : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ))
        (-(∑ n ∈ F.erase n₀, ∫ τ in (-T)..T, g n τ))
    have hmain_norm :
        2 * T * target ≤
          ‖a n₀ * (((1 - lam n₀ / x) ^ k : ℝ) : ℂ) * ((2 * T : ℝ) : ℂ)‖ := by
      have h01 : 0 ≤ 1 - lam n₀ / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hlt_n₀.le)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg h01 _),
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * T)]
      have hfrac : (lam n₀ + 1)⁻¹ ≤ 1 - lam n₀ / x := by
        have h1 : 1 - lam n₀ / x = (x - lam n₀) / x := by field_simp [hx_pos.ne']
        have h2 : (lam n₀ + 1)⁻¹ = 1 / (lam n₀ + 1) := (one_div _).symm
        rw [h1, h2, div_le_div_iff₀ hlam0_pos hx_pos]
        nlinarith [hlam.nonneg n₀]
      have hrpow_ge : (lam n₀ + 1) ^ (-k) ≤ (1 - lam n₀ / x) ^ k := by
        rw [Real.rpow_neg hlam0_pos.le, (Real.inv_rpow hlam0_pos.le k).symm]
        exact Real.rpow_le_rpow (inv_nonneg.mpr hlam0_pos.le) hfrac hk
      calc 2 * T * target = ‖a n₀‖ * (lam n₀ + 1) ^ (-k) * (2 * T) := by dsimp [target]; ring
        _ ≤ ‖a n₀‖ * (1 - lam n₀ / x) ^ k * (2 * T) := by gcongr
    have herr_norm : ‖∑ n ∈ F.erase n₀, ∫ τ in (-T)..T, g n τ‖ ≤ S_err :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_ne)
    linarith
  have hS_div : S_err ≤ target * T := by
    calc S_err ≤ S_err + 1 := by linarith
      _ = target * T := by dsimp [T]; field_simp [htarget.ne']
  have h_final : target * T ≤ rieszMeanSupNorm lam a k x * (2 * T) := by linarith
  have h2T : 0 < 2 * T := by positivity
  calc target / 2 = (target * T) / (2 * T) := by field_simp [hT.ne']
    _ ≤ (rieszMeanSupNorm lam a k x * (2 * T)) / (2 * T) :=
        div_le_div_of_nonneg_right h_final h2T.le
    _ = rieszMeanSupNorm lam a k x := by field_simp [h2T.ne']

end Papers.arxiv_1812_04925
