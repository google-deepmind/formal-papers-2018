module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilel Selmi, "Multifractal dimensions for
   projections of measures", arXiv:1806.04636, https://arxiv.org/abs/1806.04636, DOI:
   https://doi.org/10.5269/bspm.44913. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04636.LocalDimension
public import Papers.arxiv_1806_04636.ProjectionBallEstimate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Projection Dimensions of Measures (Propositions 4.1–4.2, Theorem 4.1, and Remark 4.1)

Formalization of Section 4 of Bilel Selmi, *Multifractal dimensions for projections of measures*
(`arXiv:1806.04636v2`, `main.tex:1157-1286`), under standard Lean
axioms: convolution indices, Propositions 4.1–4.2, Theorem 4.1(1)–(2), Remark 4.1 (`q = 0`), and a
joint non-vacuity witness on `ℝ²`.

## Formalization notes

Proposition 4.2 uses the sharp Fubini repair of Lemma 4.3 (2) from
`ProjectionBallEstimate.lean` (see `README.md` `## Formalization Notes`, item 3).
-/

public section

open MeasureTheory PaperLib.MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1806_04636

/-! ### 1. Convolution Local Multifractal Ratio and Indices -/

section ConvolutionIndices

/-- Convolution local multifractal ratio
$(\log(\nu * \phi_r^m(x)) - q \log(\mu * \phi_r^m(x))) / \log r \in [-\infty, \infty]$. -/
noncomputable def convLocalMultifractalRatio {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : EReal :=
  (((Real.log (radialConv ν m r x) - q * Real.log (radialConv μ m r x)) / Real.log r : ℝ) :
    EReal)

/-- Definitional unfolding of `convLocalMultifractalRatio`. -/
theorem convLocalMultifractalRatio_def {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    convLocalMultifractalRatio μ ν m q x r = (((Real.log (radialConv ν m r x) -
      q * Real.log (radialConv μ m r x)) / Real.log r : ℝ) : EReal) := by rfl

/-- Evaluation of `convLocalMultifractalRatio` at $q = 0$. -/
@[simp]
theorem convLocalMultifractalRatio_zero {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    convLocalMultifractalRatio μ ν m 0 x r =
      ((Real.log (radialConv ν m r x) / Real.log r : ℝ) : EReal) := by
  simp [convLocalMultifractalRatio_def]

/-- Lower convolution local multifractal dimension $\underline{\alpha}_{\mu,\nu}^{q,m}(x)$. -/
noncomputable def lowerConvMultifractalDim {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Filter.liminf (convLocalMultifractalRatio μ ν m q x) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `lowerConvMultifractalDim`. -/
theorem lowerConvMultifractalDim_def {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : lowerConvMultifractalDim μ ν m q x =
    Filter.liminf (convLocalMultifractalRatio μ ν m q x) (𝓝[>] (0 : ℝ)) := by rfl

/-- Upper convolution local multifractal dimension $\overline{\alpha}_{\mu,\nu}^{q,m}(x)$. -/
noncomputable def upperConvMultifractalDim {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  Filter.limsup (convLocalMultifractalRatio μ ν m q x) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `upperConvMultifractalDim`. -/
theorem upperConvMultifractalDim_def {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : upperConvMultifractalDim μ ν m q x =
    Filter.limsup (convLocalMultifractalRatio μ ν m q x) (𝓝[>] (0 : ℝ)) := by rfl

/-- $\underline{\alpha}_{\mu,\nu}^{q,m}(x) \le \overline{\alpha}_{\mu,\nu}^{q,m}(x)$. -/
theorem lowerConvMultifractalDim_le_upper {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n)))
    (m : ℕ) (q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lowerConvMultifractalDim μ ν m q x ≤ upperConvMultifractalDim μ ν m q x :=
  Filter.liminf_le_limsup

end ConvolutionIndices

/-! ### 2. Asymptotic Ratio Comparison Helpers -/

section RatioComparison

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ t : ℝ, (t : EReal) < a → (t : EReal) ≤ b) : a ≤ b :=
  le_of_not_gt fun hlt ↦
    let ⟨t, hbt, hta⟩ := EReal.lt_iff_exists_real_btwn.mp hlt; hbt.not_ge (h t hta)

private lemma ereal_le_of_forall_add_pos {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) : a ≤ (b : EReal) :=
  ereal_le_of_forall_coe_lt fun t ht ↦ le_of_not_gt fun hlt ↦
    ht.not_ge ((h (t - b) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hlt))).trans_eq (by ring_nf))

private lemma eventually_lt_of_tendsto_zero {l : Filter ℝ} {g : ℝ → ℝ}
    (h : Tendsto g l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in l, g r < ε :=
  (Metric.tendsto_nhds.mp h ε hε).mono fun _ hr ↦
    (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hr)

private lemma tendsto_const_div_log_nhdsGT_zero (C : ℝ) :
    Tendsto (fun r : ℝ ↦ C / Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Tendsto.const_div_atBot (g := Real.log) Real.tendsto_log_nhdsGT_zero C

private lemma liminf_le_of_eventually_sub_le {u v : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), u r - v r ≤ ε) :
    Filter.liminf (fun r ↦ (u r : EReal)) (𝓝[>] (0 : ℝ)) ≤
      Filter.liminf (fun r ↦ (v r : EReal)) (𝓝[>] (0 : ℝ)) :=
  ereal_le_of_forall_coe_lt fun t ht ↦ by
    obtain ⟨t', htt', ht'_lt⟩ := EReal.lt_iff_exists_real_btwn.mp ht
    have h1 := (Filter.eventually_lt_of_lt_liminf ht'_lt).mono fun _ ↦ EReal.coe_lt_coe_iff.mp
    exact Filter.le_liminf_of_le (h := (h1.and (h (t' - t) (sub_pos.mpr
      (EReal.coe_lt_coe_iff.mp htt')))).mono fun _ ⟨hu, hv⟩ ↦
        EReal.coe_le_coe_iff.mpr (by linarith))

private lemma limsup_le_of_eventually_sub_le {u v : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), u r - v r ≤ ε) :
    Filter.limsup (fun r ↦ (u r : EReal)) (𝓝[>] (0 : ℝ)) ≤
      Filter.limsup (fun r ↦ (v r : EReal)) (𝓝[>] (0 : ℝ)) :=
  ereal_le_of_forall_coe_lt fun t ht ↦ by
    obtain ⟨t', htt', ht'_lt⟩ := EReal.lt_iff_exists_real_btwn.mp ht
    have hfreq := (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) ht'_lt).mono fun _ ↦
      EReal.coe_lt_coe_iff.mp
    exact Filter.le_limsup_of_frequently_le' ((hfreq.and_eventually (h (t' - t) (sub_pos.mpr
      (EReal.coe_lt_coe_iff.mp htt')))).mono fun _ ⟨hu, hv⟩ ↦
        EReal.coe_le_coe_iff.mpr (by linarith))

private lemma tendsto_log_ratio_zero_of_rpow_bounds {f₁ f₂ : ℝ → ℝ}
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < f₁ r ∧ 0 < f₂ r)
    (hbounds : ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      f₁ r ≤ c₁ * r ^ (-(1 / (k + 1 : ℝ))) * f₂ r ∧
      f₂ r ≤ c₂ * r ^ (-(1 / (k + 1 : ℝ))) * f₁ r) :
    Tendsto (fun r ↦ (Real.log (f₁ r) - Real.log (f₂ r)) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd⟩ := hbounds k
  let C : ℝ := max (Real.log c₁) (Real.log c₂)
  have hlogC : Tendsto (fun r : ℝ ↦ |C| / (-Real.log r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [div_neg, neg_div] using (tendsto_const_div_log_nhdsGT_zero |C|).neg
  filter_upwards [hpos, hbd, Ioo_mem_nhdsGT zero_lt_one,
    eventually_lt_of_tendsto_zero hlogC (half_pos hε)] with r hr_pos hr_bd hr01 hrC
  have hr_neg := Real.log_neg hr01.1 hr01.2
  have hsub : ∀ {u v c : ℝ}, 0 < c → Real.log c ≤ C → 0 < u → 0 < v →
      u ≤ c * r ^ (-(1 / (k + 1 : ℝ))) * v →
      Real.log u - Real.log v ≤ C - 1 / (k + 1 : ℝ) * Real.log r := fun hc _ hu hv huv ↦ by
    have hl := Real.log_le_log hu huv
    rw [Real.log_mul (mul_pos hc (Real.rpow_pos_of_pos hr01.1 _)).ne' hv.ne',
      Real.log_mul hc.ne' (Real.rpow_pos_of_pos hr01.1 _).ne', Real.log_rpow hr01.1] at hl
    linarith
  have h1 := hsub hc₁ (le_max_left _ _) hr_pos.1 hr_pos.2 hr_bd.1
  have h2 := hsub hc₂ (le_max_right _ _) hr_pos.2 hr_pos.1 hr_bd.2
  have habs : |Real.log (f₁ r) - Real.log (f₂ r)| ≤ |C| + 1 / (k + 1 : ℝ) * (-Real.log r) :=
    abs_le.mpr ⟨by linarith [le_abs_self C], by linarith [le_abs_self C]⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_neg hr_neg]
  have hdiv := div_le_div_of_nonneg_right habs (neg_pos.mpr hr_neg).le
  rw [add_div, mul_div_cancel_right₀ _ (neg_pos.mpr hr_neg).ne'] at hdiv; linarith

private lemma liminf_limsup_eq_of_rpow_bounds (q : ℝ) {a₁ a₂ b₁ b₂ : ℝ → ℝ}
    {r₁ r₂ : ℝ → EReal}
    (hr₁ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r₁ r = (((Real.log (a₁ r) - q * Real.log (b₁ r)) / Real.log r : ℝ) : EReal))
    (hr₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r₂ r = (((Real.log (a₂ r) - q * Real.log (b₂ r)) / Real.log r : ℝ) : EReal))
    (ha_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < a₁ r ∧ 0 < a₂ r)
    (hb_pos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < b₁ r ∧ 0 < b₂ r)
    (ha_bd : ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      a₁ r ≤ c₁ * r ^ (-(1 / (k + 1 : ℝ))) * a₂ r ∧
      a₂ r ≤ c₂ * r ^ (-(1 / (k + 1 : ℝ))) * a₁ r)
    (hb_bd : ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      b₁ r ≤ c₁ * r ^ (-(1 / (k + 1 : ℝ))) * b₂ r ∧
      b₂ r ≤ c₂ * r ^ (-(1 / (k + 1 : ℝ))) * b₁ r) :
    Filter.liminf r₁ (𝓝[>] (0 : ℝ)) = Filter.liminf r₂ (𝓝[>] (0 : ℝ)) ∧
    Filter.limsup r₁ (𝓝[>] (0 : ℝ)) = Filter.limsup r₂ (𝓝[>] (0 : ℝ)) := by
  let u : ℝ → ℝ := fun r ↦ (Real.log (a₁ r) - q * Real.log (b₁ r)) / Real.log r
  let v : ℝ → ℝ := fun r ↦ (Real.log (a₂ r) - q * Real.log (b₂ r)) / Real.log r
  have hsub : Tendsto (fun r ↦ u r - v r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have heq : (fun r ↦ u r - v r) = fun r ↦ (Real.log (a₁ r) - Real.log (a₂ r)) / Real.log r -
        q * ((Real.log (b₁ r) - Real.log (b₂ r)) / Real.log r) := by ext r; dsimp [u, v]; ring
    rw [heq]; simpa using (tendsto_log_ratio_zero_of_rpow_bounds ha_pos ha_bd).sub
      (tendsto_const_nhds.mul (tendsto_log_ratio_zero_of_rpow_bounds hb_pos hb_bd))
  have h1 : ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), u r - v r ≤ ε :=
    fun _ hε ↦ (eventually_lt_of_tendsto_zero hsub hε).mono fun _ h ↦ h.le
  have h2 : ∀ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), v r - u r ≤ ε := fun _ hε ↦
    (eventually_lt_of_tendsto_zero (by simpa [neg_sub] using hsub.neg) hε).mono fun _ h ↦ h.le
  rw [Filter.liminf_congr hr₁, Filter.liminf_congr hr₂,
    Filter.limsup_congr hr₁, Filter.limsup_congr hr₂]
  exact ⟨le_antisymm (liminf_le_of_eventually_sub_le h1) (liminf_le_of_eventually_sub_le h2),
    le_antisymm (limsup_le_of_eventually_sub_le h1) (limsup_le_of_eventually_sub_le h2)⟩

end RatioComparison

/-! ### 3. Proposition 4.1: Convolution vs. Ball Local Indices -/

section Proposition41

private lemma support_ball_pos {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < μ (Metric.closedBall x r) :=
  ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x r)
    (Metric.ball_mem_nhds x hr)).trans_le (measure_mono Metric.ball_subset_closedBall)

private lemma ae_rpow_bounds_conv_vs_ball {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E) :
    ∀ᵐ x ∂μ, x ∈ μ.support ∧
      ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        radialConv μ m r x ≤ c₁ * r ^ (-(1 / (k + 1 : ℝ))) * μ.real (Metric.closedBall x r) ∧
        μ.real (Metric.closedBall x r) ≤
          c₂ * r ^ (-(1 / (k + 1 : ℝ))) * radialConv μ m r x := by
  have hdecay := fun k : ℕ ↦ ae_radialConv_le_rpow_mul_measure_closedBall hm1 hmn μ hK hs0 hsm hE
    (Nat.one_div_pos_of_nat (n := k))
  filter_upwards [Measure.support_mem_ae (μ := μ), ae_all_iff.mpr hdecay] with x hx hxk
  refine ⟨hx, fun k ↦ ?_⟩
  obtain ⟨c, hc, hrc⟩ := hxk k
  refine ⟨c, hc, 1, zero_lt_one, ?_⟩
  filter_upwards [hrc, Ioo_mem_nhdsGT zero_lt_one] with r hr hr01
  have hrpow : 1 ≤ r ^ (-(1 / (k + 1 : ℝ))) := by
    rw [Real.rpow_neg hr01.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hr01.1 _)).mpr
      (Real.rpow_le_one hr01.1.le hr01.2.le (by positivity))
  exact ⟨hr, (measure_closedBall_le_radialConv hm1 hmn μ x hr01.1).trans (by
    simpa [one_mul] using le_mul_of_one_le_left (radialConv_nonneg μ m hr01.1.le x) hrpow)⟩

/-- When $q \le 0$, $\overline{\alpha}_{\mu,\nu}^{q,m}(x) \le m(1 - q)$ everywhere on
$\mathbb{R}^n$. -/
theorem upperConvMultifractalDim_le_of_nonpos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) (hKν : IsCompact ν.support) {q : ℝ} (hq : q ≤ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    upperConvMultifractalDim μ ν m q x ≤ ((m : ℝ) * (1 - q) : EReal) := by
  obtain ⟨cν, hcν, hν⟩ := exists_pos_mul_rpow_le_radialConv hm1 hmn ν hKν x
  obtain ⟨cμ, hcμ, hμ⟩ := exists_pos_mul_rpow_le_radialConv hm1 hmn μ hKμ x
  rw [upperConvMultifractalDim_def]
  refine ereal_le_of_forall_add_pos fun ε hε ↦ Filter.limsup_le_of_le (h := ?_)
  have hlog := eventually_lt_of_tendsto_zero
    (tendsto_const_div_log_nhdsGT_zero (Real.log cν - q * Real.log cμ)) hε
  filter_upwards [hν, hμ, Ioo_mem_nhdsGT zero_lt_one, hlog] with r hrν hrμ hr01 hrC
  have hlogr : Real.log r < 0 := Real.log_neg hr01.1 hr01.2
  have hlc : ∀ {η : Measure (EuclideanSpace ℝ (Fin n))} {c : ℝ},
      0 < c → c * r ^ m ≤ radialConv η m r x →
        Real.log c + (m : ℝ) * Real.log r ≤ Real.log (radialConv η m r x) := fun hc h ↦ by
    have h' := Real.log_le_log (mul_pos hc (pow_pos hr01.1 m)) h
    rwa [Real.log_mul hc.ne' (pow_ne_zero m hr01.1.ne'), Real.log_pow] at h'
  have hdiv : (Real.log (radialConv ν m r x) - q * Real.log (radialConv μ m r x)) / Real.log r ≤
      (m : ℝ) * (1 - q) + (Real.log cν - q * Real.log cμ) / Real.log r := by
    rw [div_le_iff_of_neg hlogr, add_mul, div_mul_cancel₀ _ hlogr.ne]
    linarith [hlc hcν hrν, mul_le_mul_of_nonneg_left (hlc hcμ hrμ) (neg_nonneg.mpr hq)]
  rw [convLocalMultifractalRatio_def, EReal.coe_le_coe_iff]; linarith

/-- When $q \le 0$, $\underline{\alpha}_{\mu,\nu}^{q,m}(x) \le m(1 - q)$ everywhere on
$\mathbb{R}^n$. -/
theorem lowerConvMultifractalDim_le_of_nonpos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) (hKν : IsCompact ν.support) {q : ℝ} (hq : q ≤ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    lowerConvMultifractalDim μ ν m q x ≤ ((m : ℝ) * (1 - q) : EReal) :=
  (lowerConvMultifractalDim_le_upper μ ν m q x).trans
    (upperConvMultifractalDim_le_of_nonpos hm1 hmn μ ν hKμ hKν hq x)

private lemma eventually_localMultifractalRatio_eq_real {n : ℕ}
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hxμ : x ∈ μ.support) (hxν : x ∈ ν.support) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), localMultifractalRatio μ ν q x r =
      (((Real.log (ν.real (Metric.closedBall x r)) -
          q * Real.log (μ.real (Metric.closedBall x r))) / Real.log r : ℝ) : EReal) :=
  Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hr ↦
    localMultifractalRatio_eq_real_of_pos_ne_top q (support_ball_pos ν hxν hr.1)
      (measure_ne_top ν _) (support_ball_pos μ hxμ hr.1) (measure_ne_top μ _)

/-- **Proposition 4.1** (`main.tex:1177-1189`, unconditional form for all
$q \in \mathbb{R}$): for $\nu$-almost every $x$, $\underline{\alpha}_{\mu,\nu}^{q,m}(x) =
\underline{\alpha}_{\mu,\nu}^q(x)$ and
$\overline{\alpha}_{\mu,\nu}^{q,m}(x) = \overline{\alpha}_{\mu,\nu}^q(x)$. -/
theorem ae_convLocalMultifractalDim_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ) :
    ∀ᵐ x ∂ν,
      lowerConvMultifractalDim μ ν m q x = lowerLocalMultifractalDim μ ν q x ∧
      upperConvMultifractalDim μ ν m q x = upperLocalMultifractalDim μ ν q x := by
  have hKν : IsCompact ν.support := hKμ.of_isClosed_subset Measure.isClosed_support hsupp
  obtain ⟨E, hμE, hEreg⟩ := hE
  have hμ_ae := ae_iff.mpr (hνμ (ae_iff.mp
    (ae_rpow_bounds_conv_vs_ball hm1 hmn.le μ hKμ hs0 hsm ⟨E, hμE, hEreg⟩)))
  have hν_ae := ae_rpow_bounds_conv_vs_ball hm1 hmn.le ν hKν hs0 hsm ⟨E, hsupp.trans hμE, hEreg⟩
  filter_upwards [hμ_ae, hν_ae] with x ⟨hxμ, hxμ_bd⟩ ⟨hxν, hxν_bd⟩
  have hpos : ∀ {η : Measure (EuclideanSpace ℝ (Fin n))}, IsProbabilityMeasure η →
      x ∈ η.support → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < radialConv η m r x ∧ 0 < η.real (Metric.closedBall x r) :=
    fun _ hx ↦ Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦
      ⟨radialConv_pos _ m hr.1 x, ENNReal.toReal_pos (support_ball_pos _ hx hr.1).ne'
        (measure_ne_top _ _)⟩
  have hconv_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), convLocalMultifractalRatio μ ν m q x r =
      (((Real.log (radialConv ν m r x) - q * Real.log (radialConv μ m r x)) / Real.log r : ℝ) :
        EReal) := Filter.Eventually.of_forall fun r ↦ convLocalMultifractalRatio_def μ ν m q x r
  rw [lowerConvMultifractalDim_def, lowerLocalMultifractalDim_def,
    upperConvMultifractalDim_def, upperLocalMultifractalDim_def]
  exact liminf_limsup_eq_of_rpow_bounds q hconv_eq
    (eventually_localMultifractalRatio_eq_real μ ν hxμ hxν)
    (hpos inferInstance hxν) (hpos inferInstance hxμ) hxν_bd hxμ_bd

/-- **Proposition 4.1 (lower index)** (`main.tex:1177-1188`): for all
$q \in \mathbb{R}$, $\underline{\alpha}_{\mu,\nu}^{q,m}(x) = \underline{\alpha}_{\mu,\nu}^q(x)$
for $\nu$-a.e. $x$. -/
theorem ae_lowerConvMultifractalDim_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ) :
    ∀ᵐ x ∂ν, lowerConvMultifractalDim μ ν m q x = lowerLocalMultifractalDim μ ν q x :=
  (ae_convLocalMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q).mono fun _ h ↦ h.1

/-- **Proposition 4.1 (upper index)** (`main.tex:1177-1188`): for all
$q \in \mathbb{R}$, $\overline{\alpha}_{\mu,\nu}^{q,m}(x) = \overline{\alpha}_{\mu,\nu}^q(x)$
for $\nu$-a.e. $x$. -/
theorem ae_upperConvMultifractalDim_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ) :
    ∀ᵐ x ∂ν, upperConvMultifractalDim μ ν m q x = upperLocalMultifractalDim μ ν q x :=
  (ae_convLocalMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q).mono fun _ h ↦ h.2

/-- **Proposition 4.1 (1)** (`main.tex:1180-1183`): if $q > 0$, then
$\underline{\alpha}_{\mu,\nu}^{q,m}(x) = \underline{\alpha}_{\mu,\nu}^q(x)$ for $\nu$-a.e. $x$. -/
theorem ae_lowerConvMultifractalDim_eq_of_pos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ x ∂ν, lowerConvMultifractalDim μ ν m q x = lowerLocalMultifractalDim μ ν q x := by
  have hμ_ae := ae_iff.mpr (hνμ (ae_iff.mp
    (ae_rpow_bounds_conv_vs_ball hm1 hmn.le μ hKμ hs0 hsm hE)))
  filter_upwards [Measure.support_mem_ae (μ := ν), hμ_ae,
    ae_lowerConvMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q] with
    x hxν ⟨hxμ, hxμ_bd⟩ hge
  refine le_antisymm ?_ hge.ge
  rw [lowerConvMultifractalDim_def, lowerLocalMultifractalDim_def,
    Filter.liminf_congr (eventually_localMultifractalRatio_eq_real μ ν hxμ hxν)]
  refine liminf_le_of_eventually_sub_le fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) hq)
  obtain ⟨c, hc, _, _, hbd⟩ := hxμ_bd k
  filter_upwards [hbd, Ioo_mem_nhdsGT zero_lt_one, eventually_lt_of_tendsto_zero
    (tendsto_const_div_log_nhdsGT_zero (-q * Real.log c)) (half_pos hε)] with r hrμ hr01 hrC
  have hlogr : Real.log r < 0 := Real.log_neg hr01.1 hr01.2
  have hν_pos : 0 < ν.real (Metric.closedBall x r) :=
    ENNReal.toReal_pos (support_ball_pos ν hxν hr01.1).ne' (measure_ne_top ν _)
  have hμ_pos : 0 < μ.real (Metric.closedBall x r) :=
    ENNReal.toReal_pos (support_ball_pos μ hxμ hr01.1).ne' (measure_ne_top μ _)
  have h1 := Real.log_le_log hν_pos (measure_closedBall_le_radialConv hm1 hmn.le ν x hr01.1)
  have hrpow : 0 < r ^ (-(1 / (k + 1 : ℝ))) := Real.rpow_pos_of_pos hr01.1 _
  have h2 := Real.log_le_log (radialConv_pos μ m hr01.1 x) hrμ.1
  rw [Real.log_mul (mul_pos hc hrpow).ne' hμ_pos.ne', Real.log_mul hc.ne' hrpow.ne',
    Real.log_rpow hr01.1] at h2
  have hqk : q * (1 / (k + 1 : ℝ)) < ε / 2 :=
    (mul_lt_mul_of_pos_left hk hq).trans_eq (mul_div_cancel₀ _ hq.ne')
  have hbd' : (Real.log (radialConv ν m r x) - q * Real.log (radialConv μ m r x)) / Real.log r -
      (Real.log (ν.real (Metric.closedBall x r)) -
        q * Real.log (μ.real (Metric.closedBall x r))) / Real.log r ≤
      -q * Real.log c / Real.log r + q * (1 / (k + 1 : ℝ)) := by
    rw [div_sub_div_same, div_le_iff_of_neg hlogr, add_mul, div_mul_cancel₀ _ hlogr.ne]
    linarith [mul_le_mul_of_nonneg_left h2 hq.le]
  linarith

/-- **Proposition 4.1 (2)** (`main.tex:1184-1188`): if $q \le 0$ and
$\underline{\alpha}_{\mu,\nu}^q(x) \le m(1 - q)$, then
$\underline{\alpha}_{\mu,\nu}^{q,m}(x) = \underline{\alpha}_{\mu,\nu}^q(x)$ for $\nu$-a.e. $x$. -/
theorem ae_lowerConvMultifractalDim_eq_of_nonpos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) {q : ℝ} (hq : q ≤ 0) :
    ∀ᵐ x ∂ν, lowerLocalMultifractalDim μ ν q x ≤ ((m : ℝ) * (1 - q) : EReal) →
      lowerConvMultifractalDim μ ν m q x = lowerLocalMultifractalDim μ ν q x := by
  filter_upwards [Measure.support_mem_ae (μ := ν),
    ae_lowerConvMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q] with x hxν hge _
  refine le_antisymm ?_ hge.ge
  rw [lowerConvMultifractalDim_def, lowerLocalMultifractalDim_def]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr01
  have hν_pos : 0 < ν.real (Metric.closedBall x r) :=
    ENNReal.toReal_pos (support_ball_pos ν hxν hr01.1).ne' (measure_ne_top ν _)
  have hμ_pos : 0 < μ.real (Metric.closedBall x r) :=
    ENNReal.toReal_pos (support_ball_pos μ (hsupp hxν) hr01.1).ne' (measure_ne_top μ _)
  have h1 := Real.log_le_log hν_pos (measure_closedBall_le_radialConv hm1 hmn.le ν x hr01.1)
  have h2 := Real.log_le_log hμ_pos (measure_closedBall_le_radialConv hm1 hmn.le μ x hr01.1)
  have hlogr := Real.log_neg hr01.1 hr01.2
  rw [convLocalMultifractalRatio_def, localMultifractalRatio_eq_real_of_pos_ne_top q
    (support_ball_pos ν hxν hr01.1) (measure_ne_top ν _) (support_ball_pos μ (hsupp hxν) hr01.1)
    (measure_ne_top μ _), EReal.coe_le_coe_iff, div_le_iff_of_neg hlogr,
    div_mul_cancel₀ _ hlogr.ne]
  linarith [mul_le_mul_of_nonneg_left h2 (neg_nonneg.mpr hq)]

/-- When $q \le 0$, the standing Section 4 hypotheses automatically imply
$\overline{\dim}_\mu^q(\nu) \le m(1 - q)$. -/
theorem upperMultifractalHausdorffDim_le_of_nonpos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) {q : ℝ} (hq : q ≤ 0) :
    upperMultifractalHausdorffDim μ ν q ≤ ((m : ℝ) * (1 - q) : EReal) := by
  have hKν : IsCompact ν.support := hKμ.of_isClosed_subset Measure.isClosed_support hsupp
  rw [upperMultifractalHausdorffDim_eq_essSup]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_lowerConvMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q] with x hx
  exact hx ▸ lowerConvMultifractalDim_le_of_nonpos hm1 hmn.le μ ν hKμ hKν hq x

end Proposition41

/-! ### 4. Proposition 4.2: Projected Local Multifractal Dimensions -/

section Proposition42

private lemma ae_grassmann_ae_rpow_bounds_conv_vs_proj {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) (hνμ : ν ≪ μ) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le, ∀ᵐ x ∂ν,
      ∀ k : ℕ, ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
        (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) ≤
          c₁ * r ^ (-(1 / (k + 1 : ℝ))) * radialConv μ m r x ∧
        radialConv μ m r x ≤ c₂ * r ^ (-(1 / (k + 1 : ℝ))) *
          (projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r) := by
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_grassmann_ae_projectedClosedBall_le_rpow_radialConv
    hm1 hmn.le μ (Nat.one_div_pos_of_nat (n := k)) ν] with P hP_up
  have hlow_all := fun k : ℕ ↦ ae_iff.mpr (hνμ (ae_iff.mp
    (ae_rpow_radialConv_le_measure_projectedClosedBall hm1 hmn.le μ hKμ
      (Nat.one_div_pos_of_nat (n := k)) P)))
  filter_upwards [ae_all_iff.mpr hlow_all, ae_all_iff.mpr hP_up] with x hx_low hx_up k
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  filter_upwards [hx_low k, hx_up k, Ioo_mem_nhdsGT zero_lt_one] with r hr_low hr_up hr01
  refine ⟨by simpa only [one_mul] using hr_up, ?_⟩
  rw [one_mul, Real.rpow_neg hr01.1.le, inv_mul_eq_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hr01.1 _), mul_comm]
  exact hr_low

private lemma projected_ball_pos {n m : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hK : IsCompact μ.support) (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) :
    0 < (projectedMeasure μ P) (Metric.closedBall (orthProjMap P x) r) := by
  have hxP : orthProjMap P x ∈ (projectedMeasure μ P).support := by
    rw [(support_projectedMeasure μ hK P).1]; exact ⟨x, hx, rfl⟩
  exact ((Measure.mem_support_iff_forall (orthProjMap P x)).mp hxP
    (Metric.ball (orthProjMap P x) r) (Metric.ball_mem_nhds _ hr)).trans_le
    (measure_mono Metric.ball_subset_closedBall)

/-- **Proposition 4.2** (`main.tex:1237-1247`): for any $q \in \mathbb{R}$, for
$\gamma_{n,m}$-almost every $V \in G_{n,m}$ and $\nu$-almost every $x$,
$\underline{\alpha}_{\mu_V,\nu_V}^q(\pi_V(x)) = \underline{\alpha}_{\mu,\nu}^{q,m}(x)$ and
$\overline{\alpha}_{\mu_V,\nu_V}^q(\pi_V(x)) = \overline{\alpha}_{\mu,\nu}^{q,m}(x)$. -/
theorem ae_grassmann_ae_localMultifractalDim_projected_eq {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le, ∀ᵐ x ∂ν,
      lowerLocalMultifractalDim (projectedMeasure μ P) (projectedMeasure ν P) q (orthProjMap P x) =
        lowerConvMultifractalDim μ ν m q x ∧
      upperLocalMultifractalDim (projectedMeasure μ P) (projectedMeasure ν P) q (orthProjMap P x) =
        upperConvMultifractalDim μ ν m q x := by
  have hKν : IsCompact ν.support := hKμ.of_isClosed_subset Measure.isClosed_support hsupp
  filter_upwards [ae_grassmann_ae_rpow_bounds_conv_vs_proj hm1 hmn μ ν hKμ hνμ,
    ae_grassmann_ae_rpow_bounds_conv_vs_proj hm1 hmn ν ν hKν
      Measure.AbsolutelyContinuous.rfl] with P hPμ hPν
  have hμ_supp := Filter.Eventually.mono (Measure.support_mem_ae (μ := ν)) fun _ hx ↦ hsupp hx
  filter_upwards [hPμ, hPν, Measure.support_mem_ae (μ := ν), hμ_supp] with
    x hxμ_bd hxν_bd hxν hxμ
  have hpos : ∀ {η : Measure (EuclideanSpace ℝ (Fin n))}, IsProbabilityMeasure η →
      IsCompact η.support → x ∈ η.support → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        0 < (projectedMeasure η P).real (Metric.closedBall (orthProjMap P x) r) ∧
        0 < radialConv η m r x :=
    fun _ hK hx ↦ Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦
      ⟨ENNReal.toReal_pos (projected_ball_pos _ hK P hx hr.1).ne'
          (measure_ne_top (projectedMeasure _ P) _), radialConv_pos _ m hr.1 x⟩
  have hconv_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ), convLocalMultifractalRatio μ ν m q x r =
      (((Real.log (radialConv ν m r x) - q * Real.log (radialConv μ m r x)) / Real.log r : ℝ) :
        EReal) := Filter.Eventually.of_forall fun r ↦ convLocalMultifractalRatio_def μ ν m q x r
  have hproj_eq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      localMultifractalRatio (projectedMeasure μ P) (projectedMeasure ν P) q (orthProjMap P x) r =
      (((Real.log ((projectedMeasure ν P).real (Metric.closedBall (orthProjMap P x) r)) -
          q * Real.log ((projectedMeasure μ P).real (Metric.closedBall (orthProjMap P x) r))) /
          Real.log r : ℝ) : EReal) :=
    Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦
      localMultifractalRatio_eq_real_of_pos_ne_top q (projected_ball_pos ν hKν P hxν hr.1)
        (measure_ne_top (projectedMeasure ν P) _) (projected_ball_pos μ hKμ P hxμ hr.1)
        (measure_ne_top (projectedMeasure μ P) _)
  rw [lowerLocalMultifractalDim_def, lowerConvMultifractalDim_def,
    upperLocalMultifractalDim_def, upperConvMultifractalDim_def]
  exact liminf_limsup_eq_of_rpow_bounds q hproj_eq hconv_eq
    (hpos inferInstance hKν hxν) (hpos inferInstance hKμ hxμ) hxν_bd hxμ_bd

end Proposition42

/-! ### 5. Theorem 4.1 (`main.tex:1253-1281`) and Remark 4.1 (`q = 0`) -/

section Theorem41AndRemark41

private lemma essInf_projectedMeasure {n m : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) {f : grassmannSubspace P → EReal}
    (hf : Measurable f) : essInf f (projectedMeasure ν P) = essInf (f ∘ orthProjMap P) ν := by
  have hπ : Measurable (orthProjMap P) := (orthProjMap P).continuous.measurable
  rw [projectedMeasure_def]
  refine le_antisymm (le_essInf_of_ae_le _ (ae_iff.mpr ?_)) (le_essInf_of_ae_le _ (ae_iff.mpr ?_))
  · have h0 : (ν.map (orthProjMap P)) (f ⁻¹' Set.Ici (essInf f (ν.map (orthProjMap P))))ᶜ = 0 :=
      ae_iff.mp (ae_essInf_le (μ := ν.map (orthProjMap P)) (f := f))
    rwa [Measure.map_apply hπ (hf measurableSet_Ici).compl] at h0
  · change (ν.map (orthProjMap P)) (f ⁻¹' Set.Ici (essInf (f ∘ orthProjMap P) ν))ᶜ = 0
    rw [Measure.map_apply hπ (hf measurableSet_Ici).compl]
    exact ae_iff.mp (ae_essInf_le (μ := ν) (f := f ∘ orthProjMap P))

private lemma essSup_projectedMeasure {n m : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) {f : grassmannSubspace P → EReal}
    (hf : Measurable f) : essSup f (projectedMeasure ν P) = essSup (f ∘ orthProjMap P) ν := by
  have hπ : Measurable (orthProjMap P) := (orthProjMap P).continuous.measurable
  rw [projectedMeasure_def]
  refine le_antisymm (essSup_le_of_ae_le _ (ae_iff.mpr ?_)) (essSup_le_of_ae_le _ (ae_iff.mpr ?_))
  · change (ν.map (orthProjMap P)) (f ⁻¹' Set.Iic (essSup (f ∘ orthProjMap P) ν))ᶜ = 0
    rw [Measure.map_apply hπ (hf measurableSet_Iic).compl]
    exact ae_iff.mp (ae_le_essSup (μ := ν) (f := f ∘ orthProjMap P))
  · have h0 : (ν.map (orthProjMap P)) (f ⁻¹' Set.Iic (essSup f (ν.map (orthProjMap P))))ᶜ = 0 :=
      ae_iff.mp (ae_le_essSup (μ := ν.map (orthProjMap P)) (f := f))
    rwa [Measure.map_apply hπ (hf measurableSet_Iic).compl] at h0

/-- **Theorem 4.1(1) (`main.tex:1255-1259`)**: for $\gamma_{n,m}$-almost every $V \in G_{n,m}$,
$\underline{\mathrm{Dim}}_{\mu_V}^q(\nu_V) = \mathrm{ess\,inf}_\nu \overline{\alpha}_{\mu,\nu}^{q,m}
= \underline{\mathrm{Dim}}_\mu^q(\nu)$ and
$\overline{\mathrm{Dim}}_{\mu_V}^q(\nu_V) = \mathrm{ess\,sup}_\nu \overline{\alpha}_{\mu,\nu}^{q,m}
= \overline{\mathrm{Dim}}_\mu^q(\nu)$. -/
theorem projectionDimensions_packing {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      lowerMultifractalPackingDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        essInf (upperConvMultifractalDim μ ν m q) ν ∧
      upperMultifractalPackingDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        essSup (upperConvMultifractalDim μ ν m q) ν ∧
      lowerMultifractalPackingDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        lowerMultifractalPackingDim μ ν q ∧
      upperMultifractalPackingDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        upperMultifractalPackingDim μ ν q := by
  have h41 := ae_upperConvMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q
  filter_upwards [ae_grassmann_ae_localMultifractalDim_projected_eq hm1 hmn μ ν hKμ hsupp hνμ q]
    with P hP
  have hPu : (upperLocalMultifractalDim (projectedMeasure μ P) (projectedMeasure ν P) q ∘
      orthProjMap P) =ᵐ[ν] upperConvMultifractalDim μ ν m q := hP.mono fun _ h ↦ h.2
  have hm := measurable_upperLocalMultifractalDim (projectedMeasure μ P) (projectedMeasure ν P) q
  have hlow : lowerMultifractalPackingDim (projectedMeasure μ P) (projectedMeasure ν P) q =
      essInf (upperConvMultifractalDim μ ν m q) ν := by
    rw [lowerMultifractalPackingDim_eq_essInf, essInf_projectedMeasure ν P hm]
    exact essInf_congr_ae hPu
  have hhi : upperMultifractalPackingDim (projectedMeasure μ P) (projectedMeasure ν P) q =
      essSup (upperConvMultifractalDim μ ν m q) ν := by
    rw [upperMultifractalPackingDim_eq_essSup, essSup_projectedMeasure ν P hm]
    exact essSup_congr_ae hPu
  exact ⟨hlow, hhi,
    by rw [hlow, lowerMultifractalPackingDim_eq_essInf]; exact essInf_congr_ae h41,
    by rw [hhi, upperMultifractalPackingDim_eq_essSup]; exact essSup_congr_ae h41⟩

private lemma hausdorffDim_projected_eq_of_ae {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ)
    (h41 : ∀ᵐ x ∂ν, lowerConvMultifractalDim μ ν m q x = lowerLocalMultifractalDim μ ν q x) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      lowerMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        lowerMultifractalHausdorffDim μ ν q ∧
      upperMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        upperMultifractalHausdorffDim μ ν q := by
  filter_upwards [ae_grassmann_ae_localMultifractalDim_projected_eq hm1 hmn μ ν hKμ hsupp hνμ q]
    with P hP
  have hPl : (lowerLocalMultifractalDim (projectedMeasure μ P) (projectedMeasure ν P) q ∘
      orthProjMap P) =ᵐ[ν] lowerConvMultifractalDim μ ν m q := hP.mono fun _ h ↦ h.1
  have hm := measurable_lowerLocalMultifractalDim (projectedMeasure μ P) (projectedMeasure ν P) q
  exact ⟨by rw [lowerMultifractalHausdorffDim_eq_essInf, essInf_projectedMeasure ν P hm,
      essInf_congr_ae hPl, lowerMultifractalHausdorffDim_eq_essInf]; exact essInf_congr_ae h41,
    by rw [upperMultifractalHausdorffDim_eq_essSup, essSup_projectedMeasure ν P hm,
      essSup_congr_ae hPl, upperMultifractalHausdorffDim_eq_essSup]; exact essSup_congr_ae h41⟩

/-- **Theorem 4.1(2)** (`main.tex:1261-1277`, unconditional form for all $q \in \mathbb{R}$):
for $\gamma_{n,m}$-almost every $V \in G_{n,m}$,
$\underline{\dim}_{\mu_V}^q(\nu_V) = \underline{\dim}_\mu^q(\nu)$ and
$\overline{\dim}_{\mu_V}^q(\nu_V) = \overline{\dim}_\mu^q(\nu)$. -/
theorem projectionDimensions_hausdorff {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) (q : ℝ) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      lowerMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        lowerMultifractalHausdorffDim μ ν q ∧
      upperMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        upperMultifractalHausdorffDim μ ν q :=
  hausdorffDim_projected_eq_of_ae hm1 hmn μ ν hKμ hsupp hνμ q
    (ae_lowerConvMultifractalDim_eq hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ q)

/-- **Theorem 4.1(2)(a) (`main.tex:1263-1270`)**: for $q > 0$, $\gamma_{n,m}$-almost every
projection preserves both $\underline{\dim}_\mu^q(\nu)$ and $\overline{\dim}_\mu^q(\nu)$. -/
theorem projectionDimensions_hausdorff_pos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) {q : ℝ} (hq : 0 < q) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      lowerMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        lowerMultifractalHausdorffDim μ ν q ∧
      upperMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        upperMultifractalHausdorffDim μ ν q :=
  hausdorffDim_projected_eq_of_ae hm1 hmn μ ν hKμ hsupp hνμ q
    (ae_lowerConvMultifractalDim_eq_of_pos hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ hq)

/-- **Theorem 4.1(2)(b) (`main.tex:1271-1276`)**: for $q \le 0$ and
$\overline{\dim}_\mu^q(\nu) \le m(1 - q)$, $\gamma_{n,m}$-almost every projection preserves both
$\underline{\dim}_\mu^q(\nu)$ and $\overline{\dim}_\mu^q(\nu)$ (and the bound holds
automatically under the standing Ahlfors hypotheses by
`upperMultifractalHausdorffDim_le_of_nonpos`). -/
theorem projectionDimensions_hausdorff_nonpos {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hKμ : IsCompact μ.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, μ.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hsupp : ν.support ⊆ μ.support) (hνμ : ν ≪ μ) {q : ℝ} (hq : q ≤ 0)
    (hdim : upperMultifractalHausdorffDim μ ν q ≤ ((m : ℝ) * (1 - q) : EReal)) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      lowerMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        lowerMultifractalHausdorffDim μ ν q ∧
      upperMultifractalHausdorffDim (projectedMeasure μ P) (projectedMeasure ν P) q =
        upperMultifractalHausdorffDim μ ν q := by
  have hae_le : ∀ᵐ x ∂ν, lowerLocalMultifractalDim μ ν q x ≤ ((m : ℝ) * (1 - q) : EReal) :=
    (upperMultifractalHausdorffDim_eq_essSup μ ν q ▸ hdim |> fun h ↦
      Filter.Eventually.mono ae_le_essSup fun _ hx ↦ hx.trans h)
  exact hausdorffDim_projected_eq_of_ae hm1 hmn μ ν hKμ hsupp hνμ q
    ((ae_lowerConvMultifractalDim_eq_of_nonpos hm1 hmn μ ν hKμ hs0 hsm hE hsupp hνμ hq).and
      hae_le |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2)

private lemma multifractalHausdorffDim_zero_iInf {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) :
    (lowerMultifractalHausdorffDim μ ν 0 = ⨅ (E : Set X) (_ : 0 < ν E), (dimH E : EReal)) ∧
    (upperMultifractalHausdorffDim μ ν 0 = ⨅ (E : Set X) (_ : ν E = 1), (dimH E : EReal)) :=
  ⟨by rw [lowerMultifractalHausdorffDim_def]; exact iInf_congr fun _ ↦ iInf_congr fun hE ↦
      multifractalHausdorffDim_zero_eq_dimH μ
        (Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hE),
   by rw [upperMultifractalHausdorffDim_def]; exact iInf_congr fun _ ↦ iInf_congr fun hE ↦
      multifractalHausdorffDim_zero_eq_dimH μ
        (Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hE)⟩

private lemma multifractalPackingDim_zero_iInf {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ ν : Measure X) :
    (lowerMultifractalPackingDim μ ν 0 =
        ⨅ (E : Set X) (_ : 0 < ν E), (Metric.packingDim E : EReal)) ∧
    (upperMultifractalPackingDim μ ν 0 =
        ⨅ (E : Set X) (_ : ν E = 1), (Metric.packingDim E : EReal)) :=
  ⟨by rw [lowerMultifractalPackingDim_def]; exact iInf_congr fun _ ↦ iInf_congr fun hE ↦
      multifractalPackingDim_zero_eq_packingDim μ
        (Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hE),
   by rw [upperMultifractalPackingDim_def]; exact iInf_congr fun _ ↦ iInf_congr fun hE ↦
      multifractalPackingDim_zero_eq_packingDim μ
        (Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hE)⟩

/-- **Remark 4.1 (`main.tex:1282-1285`, Falconer–O'Neil $q = 0$ specialization, explicit
threshold form)**: when $q = 0$ and $\overline{\dim}(\nu) \le m$, $\gamma_{n,m}$-almost every
projection preserves the classical lower and upper Hausdorff dimensions of $\nu$. -/
theorem falconer_oneil_projection_of_le {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν]
    (hKν : IsCompact ν.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, ν.support ⊆ E ∧ IsAhlforsRegularSet s E)
    (hdim : (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : ν E = 1), (dimH E : EReal)) ≤
      (m : EReal)) :
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      (⨅ (E : Set (grassmannSubspace P)) (_ : 0 < projectedMeasure ν P E), (dimH E : EReal)) =
        (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : 0 < ν E), (dimH E : EReal)) ∧
      (⨅ (E : Set (grassmannSubspace P)) (_ : projectedMeasure ν P E = 1), (dimH E : EReal)) =
        (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : ν E = 1), (dimH E : EReal)) := by
  have hdim' : upperMultifractalHausdorffDim ν ν 0 ≤ ((m : ℝ) * (1 - 0) : EReal) := by
    simpa [(multifractalHausdorffDim_zero_iInf ν ν).2] using hdim
  filter_upwards [projectionDimensions_hausdorff_nonpos hm1 hmn ν ν hKν hs0 hsm hE Subset.rfl
    Measure.AbsolutelyContinuous.rfl (le_refl 0) hdim'] with P hP
  simpa [(multifractalHausdorffDim_zero_iInf (projectedMeasure ν P) (projectedMeasure ν P)).1,
    (multifractalHausdorffDim_zero_iInf (projectedMeasure ν P) (projectedMeasure ν P)).2,
    (multifractalHausdorffDim_zero_iInf ν ν).1, (multifractalHausdorffDim_zero_iInf ν ν).2] using hP

/-- **Remark 4.1 (`main.tex:1282-1285`, Falconer–O'Neil $q = 0$ specialization)**: for a
compactly supported Borel probability measure $\nu$ whose support lies in an $s$-Ahlfors regular
set with $0 \le s \le m < n$, we have $\overline{\dim}(\nu) \le m$, and for $\gamma_{n,m}$-almost
every $V \in G_{n,m}$, both classical Hausdorff dimensions and both classical packing dimensions
are preserved. -/
theorem falconer_oneil_projection {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν]
    (hKν : IsCompact ν.support) {s : ℝ} (hs0 : 0 ≤ s) (hsm : s ≤ m)
    (hE : ∃ E, ν.support ⊆ E ∧ IsAhlforsRegularSet s E) :
    (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : ν E = 1), (dimH E : EReal)) ≤ (m : EReal) ∧
    ∀ᵐ P ∂grassmannianMeasure n m hmn.le,
      (⨅ (E : Set (grassmannSubspace P)) (_ : 0 < projectedMeasure ν P E), (dimH E : EReal)) =
        (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : 0 < ν E), (dimH E : EReal)) ∧
      (⨅ (E : Set (grassmannSubspace P)) (_ : projectedMeasure ν P E = 1), (dimH E : EReal)) =
        (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : ν E = 1), (dimH E : EReal)) ∧
      (⨅ (E : Set (grassmannSubspace P)) (_ : 0 < projectedMeasure ν P E),
          (Metric.packingDim E : EReal)) =
        (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : 0 < ν E), (Metric.packingDim E : EReal)) ∧
      (⨅ (E : Set (grassmannSubspace P)) (_ : projectedMeasure ν P E = 1),
          (Metric.packingDim E : EReal)) =
        (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : ν E = 1), (Metric.packingDim E : EReal)) := by
  have hbound : (⨅ (E : Set (EuclideanSpace ℝ (Fin n))) (_ : ν E = 1), (dimH E : EReal)) ≤
      (m : EReal) := by
    simpa [(multifractalHausdorffDim_zero_iInf ν ν).2] using
      upperMultifractalHausdorffDim_le_of_nonpos hm1 hmn ν ν hKν hs0 hsm hE Subset.rfl
        Measure.AbsolutelyContinuous.rfl (le_refl (0 : ℝ))
  refine ⟨hbound, ?_⟩
  filter_upwards [falconer_oneil_projection_of_le hm1 hmn ν hKν hs0 hsm hE hbound,
    projectionDimensions_packing hm1 hmn ν ν hKν hs0 hsm hE Subset.rfl
      Measure.AbsolutelyContinuous.rfl 0] with P ⟨hH1, hH2⟩ ⟨_, _, hP1, hP2⟩
  simp only [(multifractalPackingDim_zero_iInf (projectedMeasure ν P) (projectedMeasure ν P)).1,
    (multifractalPackingDim_zero_iInf (projectedMeasure ν P) (projectedMeasure ν P)).2,
    (multifractalPackingDim_zero_iInf ν ν).1, (multifractalPackingDim_zero_iInf ν ν).2] at hP1 hP2
  exact ⟨hH1, hH2, hP1, hP2⟩

end Theorem41AndRemark41

/-! ### 6. Joint Non-Vacuity Witness on `ℝ²` (`n = 2`, `m = 1`, `s = 1`) -/

section NonVacuityWitness

private noncomputable abbrev unitSegmentMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  t • EuclideanSpace.single 0 1

/-- Normalized 1-dimensional Lebesgue measure on the unit coordinate segment $[0, 1] \times \{0\}
\subseteq \mathbb{R}^2$. -/
noncomputable def unitSegmentMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ t • EuclideanSpace.single 0 1)

/-- Definitional unfolding of `unitSegmentMeasure`. -/
theorem unitSegmentMeasure_def :
    unitSegmentMeasure =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ t • EuclideanSpace.single 0 1) := by
  rfl

private lemma unitSegmentMap_continuous : Continuous unitSegmentMap :=
  continuous_id.smul continuous_const

instance instIsProbabilityMeasureUnitSegmentMeasure :
    IsProbabilityMeasure unitSegmentMeasure := by
  rw [unitSegmentMeasure_def]
  exact ⟨by rw [Measure.map_apply unitSegmentMap_continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private lemma unitSegmentMeasure_support_image :
    unitSegmentMeasure.support ⊆ unitSegmentMap '' Set.Icc (0 : ℝ) 1 := by
  have hK : IsCompact (unitSegmentMap '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image unitSegmentMap_continuous
  refine Measure.support_subset_of_isClosed hK.isClosed ?_
  rw [mem_ae_iff, unitSegmentMeasure_def,
    Measure.map_apply unitSegmentMap_continuous.measurable hK.isClosed.measurableSet.compl,
    Measure.restrict_apply (hK.isClosed.measurableSet.compl.preimage
      unitSegmentMap_continuous.measurable), Set.preimage_compl,
    Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_compl_left_iff_subset.mpr
      (Set.subset_preimage_image _ _)), measure_empty]

private lemma isCompact_support_unitSegmentMeasure : IsCompact unitSegmentMeasure.support :=
  (isCompact_Icc.image unitSegmentMap_continuous).of_isClosed_subset Measure.isClosed_support
    unitSegmentMeasure_support_image

private lemma unitSegmentMeasure_closedBall_le (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    unitSegmentMeasure (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  have hsub : unitSegmentMap ⁻¹' Metric.closedBall x r ⊆ Set.Icc (x.ofLp 0 - r) (x.ofLp 0 + r) := by
    intro t ht
    have h1 : |t - x.ofLp 0| ≤ r := by
      have h := PiLp.norm_apply_le (unitSegmentMap t - x) 0
      simpa [unitSegmentMap, dist_eq_norm] using h.trans (Metric.mem_closedBall.mp ht)
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  rw [unitSegmentMeasure_def, Measure.map_apply unitSegmentMap_continuous.measurable
    measurableSet_closedBall, Measure.restrict_apply
    (measurableSet_closedBall.preimage unitSegmentMap_continuous.measurable)]
  exact (measure_mono (inter_subset_left.trans hsub)).trans_eq
    (by rw [Real.volume_Icc, show x.ofLp 0 + r - (x.ofLp 0 - r) = 2 * r by ring])

private lemma one_le_lowerMultifractalHausdorffDim_unitSegmentMeasure :
    (1 : EReal) ≤ lowerMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure 0 := by
  rw [lowerMultifractalHausdorffDim_eq_essInf]
  refine le_essInf_of_ae_le _ ?_
  filter_upwards [Measure.support_mem_ae (μ := unitSegmentMeasure)] with x hx
  rw [lowerLocalMultifractalDim_def]
  refine ereal_le_of_forall_coe_lt fun t ht ↦ ?_
  have hlog := eventually_lt_of_tendsto_zero
    (by simpa using (tendsto_const_div_log_nhdsGT_zero (Real.log 2)).neg)
    (sub_pos.mpr (EReal.coe_lt_coe_iff.mp ht))
  refine Filter.le_liminf_of_le (h := ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog] with r hr hr_log
  have hpos := support_ball_pos unitSegmentMeasure hx hr.1
  have htop := measure_ne_top unitSegmentMeasure (Metric.closedBall x r)
  rw [localMultifractalRatio_zero_of_pos_ne_top unitSegmentMeasure hpos htop, EReal.coe_le_coe_iff]
  have hle : unitSegmentMeasure.real (Metric.closedBall x r) ≤ 2 * r := by
    rw [Measure.real]
    exact (ENNReal.le_ofReal_iff_toReal_le htop (by linarith [hr.1])).mp
      (unitSegmentMeasure_closedBall_le x r)
  have hlog_le : Real.log (unitSegmentMeasure.real (Metric.closedBall x r)) ≤
      Real.log 2 + Real.log r := by
    have hl := Real.log_le_log (ENNReal.toReal_pos hpos.ne' htop) hle
    rwa [Real.log_mul two_ne_zero hr.1.ne'] at hl
  have hlogr : Real.log r < 0 := Real.log_neg hr.1 hr.2
  have hrat : 1 + Real.log 2 / Real.log r ≤
      Real.log (unitSegmentMeasure.real (Metric.closedBall x r)) / Real.log r := by
    rw [le_div_iff_of_neg hlogr, add_mul, one_mul, div_mul_cancel₀ _ hlogr.ne, add_comm]
    exact hlog_le
  linarith

/-- **Joint non-vacuity witness**: on $\mathbb{R}^2$ ($n = 2$, $m = 1$, $s = 1$),
`μ = ν = unitSegmentMeasure` satisfies every standing hypothesis of Section 4 simultaneously,
achieves $\underline{\dim}_\mu^0(\mu) = \overline{\dim}_\mu^0(\mu) = 1$, and satisfies
Theorem 4.1(1), Theorem 4.1(2)(a) (for all $q > 0$), and Theorem 4.1(2)(b) (for all $q \le 0$). -/
theorem section4_joint_nonvacuity_witness :
    IsProbabilityMeasure unitSegmentMeasure ∧
    IsCompact unitSegmentMeasure.support ∧
    (∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      unitSegmentMeasure.support ⊆ E ∧ IsAhlforsRegularSet 1 E) ∧
    lowerMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure 0 = (1 : EReal) ∧
    upperMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure 0 = (1 : EReal) ∧
    (∀ q : ℝ, ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
      lowerMultifractalPackingDim (projectedMeasure unitSegmentMeasure P)
          (projectedMeasure unitSegmentMeasure P) q =
        lowerMultifractalPackingDim unitSegmentMeasure unitSegmentMeasure q ∧
      upperMultifractalPackingDim (projectedMeasure unitSegmentMeasure P)
          (projectedMeasure unitSegmentMeasure P) q =
        upperMultifractalPackingDim unitSegmentMeasure unitSegmentMeasure q) ∧
    (∀ q : ℝ, 0 < q → ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
      lowerMultifractalHausdorffDim (projectedMeasure unitSegmentMeasure P)
          (projectedMeasure unitSegmentMeasure P) q =
        lowerMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure q ∧
      upperMultifractalHausdorffDim (projectedMeasure unitSegmentMeasure P)
          (projectedMeasure unitSegmentMeasure P) q =
        upperMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure q) ∧
    (∀ q : ℝ, q ≤ 0 →
      upperMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure q ≤
        ((1 : ℝ) * (1 - q) : EReal) ∧
      ∀ᵐ P ∂grassmannianMeasure 2 1 (by decide),
        lowerMultifractalHausdorffDim (projectedMeasure unitSegmentMeasure P)
            (projectedMeasure unitSegmentMeasure P) q =
          lowerMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure q ∧
        upperMultifractalHausdorffDim (projectedMeasure unitSegmentMeasure P)
            (projectedMeasure unitSegmentMeasure P) q =
          upperMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure q) := by
  have hE_sub : unitSegmentMeasure.support ⊆ {x : EuclideanSpace ℝ (Fin 2) |
      x.ofLp ⟨0, by omega⟩ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin 2, i.1 ≠ 0 → x.ofLp i = 0} := by
    refine unitSegmentMeasure_support_image.trans ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨by simpa using ht, fun i hi ↦ ?_⟩
    simp [unitSegmentMap, PiLp.smul_apply, show i ≠ 0 from fun h ↦ hi (by simp [h])]
  have hE : ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      unitSegmentMeasure.support ⊆ E ∧ IsAhlforsRegularSet 1 E :=
    ⟨_, hE_sub, isAhlforsRegularSet_unitSegment (n := 2) (by omega)⟩
  have hsm : (1 : ℝ) ≤ (1 : ℕ) := by norm_num
  have hnonpos : ∀ q : ℝ, q ≤ 0 →
      upperMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure q ≤
        ((1 : ℝ) * (1 - q) : EReal) := fun q hq ↦ by
    simpa using upperMultifractalHausdorffDim_le_of_nonpos (m := 1) (n := 2) le_rfl (by decide)
      unitSegmentMeasure unitSegmentMeasure isCompact_support_unitSegmentMeasure zero_le_one
      hsm hE Subset.rfl Measure.AbsolutelyContinuous.rfl hq
  have hhi0 : upperMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure 0 ≤ (1 : EReal) :=
    by simpa using hnonpos 0 (le_refl 0)
  have hlow0 :
      lowerMultifractalHausdorffDim unitSegmentMeasure unitSegmentMeasure 0 = (1 : EReal) :=
    le_antisymm
      ((lowerMultifractalHausdorffDim_le_upper unitSegmentMeasure unitSegmentMeasure 0).trans hhi0)
      one_le_lowerMultifractalHausdorffDim_unitSegmentMeasure
  refine ⟨inferInstance, isCompact_support_unitSegmentMeasure, hE, hlow0,
    le_antisymm hhi0 (hlow0 ▸ lowerMultifractalHausdorffDim_le_upper _ _ 0),
    fun q ↦ (projectionDimensions_packing (m := 1) (n := 2) le_rfl (by decide)
      unitSegmentMeasure unitSegmentMeasure isCompact_support_unitSegmentMeasure zero_le_one
      hsm hE Subset.rfl Measure.AbsolutelyContinuous.rfl q).mono fun _ h ↦ ⟨h.2.2.1, h.2.2.2⟩,
    fun q hq ↦ projectionDimensions_hausdorff_pos (m := 1) (n := 2) le_rfl (by decide)
      unitSegmentMeasure unitSegmentMeasure isCompact_support_unitSegmentMeasure zero_le_one
      hsm hE Subset.rfl Measure.AbsolutelyContinuous.rfl hq,
    fun q hq ↦ ⟨hnonpos q hq, projectionDimensions_hausdorff_nonpos (m := 1) (n := 2) le_rfl
      (by decide) unitSegmentMeasure unitSegmentMeasure isCompact_support_unitSegmentMeasure
      zero_le_one hsm hE Subset.rfl Measure.AbsolutelyContinuous.rfl hq
      (by simpa using hnonpos q hq)⟩⟩

end NonVacuityWitness

end Papers.arxiv_1806_04636

end
