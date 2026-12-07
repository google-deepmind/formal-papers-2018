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

public import Papers.arxiv_1812_04925.RieszShiftKernel

/-!
# Bohr–Cahen Formula for Uniform Convergence of Riesz Means ($0 < k \le 1$)

Formalization of Lemma 3.8 (Eq. (15) and non-negative equality, `main.tex:425–508`) of Ingo
Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v2`):

* **First half (Eq. (15))**: `abscissaRieszUnif_le_limsup`, proving
  $$\sigma_u^k(D) \le \limsup_{x \to \infty} \frac{\log \|R_x^k(D)\|_\infty}{x}$$
  for all $0 < k \le 1$ via Phragmén–Lindelöf vertical-line interpolation, Riesz shift
  integration by parts, and splitting the oscillatory tail into $[0, m]$, $[m, x_1]$, and
  $[x_1, x_2]$.
* **Second half (Lemma 3.8, equality for $\sigma_u^k(D) \ge 0$)**:
  `abscissaRieszUnif_eq_limsup_of_nonneg`, proving equality
  $$\sigma_u^k(D) = \limsup_{x \to \infty} \frac{\log \|R_x^k(D)\|_\infty}{x}$$
  whenever $0 < k \le 1$ and $\sigma_u^k(D) \ge 0$.

## Main declarations

- `abscissaRieszUnif_le_limsup`
- `abscissaRieszUnif_eq_limsup_of_nonneg`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 3, Lemma 3.8 (Eqs. (15)–(16), lines 425–508).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

private lemma norm_rieszMean_le_trunc_sum {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k X y : ℝ} (hk : 0 ≤ k) (hyX : y ≤ X) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖rieszMean lam a k y s‖ ≤
      ∑ n ∈ (Finset.range (rieszIndexBound lam X)).filter (fun n ↦ lam n < X), ‖a n‖ := by
  by_cases hyp : y ≤ 0
  · simp only [rieszMean_of_nonpos _ _ _ hyp, norm_zero]; positivity
  · push Not at hyp
    rw [rieszMean_of_pos _ _ _ hyp]
    refine (norm_sum_le _ _).trans ?_
    have hsub : (Finset.range (rieszIndexBound lam y)).filter (fun n ↦ lam n < y) ⊆
        (Finset.range (rieszIndexBound lam X)).filter (fun n ↦ lam n < X) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨rieszIndexBound_spec hlam X (hn.2.trans_le hyX), hn.2.trans_le hyX⟩
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
    have hlt : lam n < y := (Finset.mem_filter.mp hn).2
    have h01 : 0 ≤ 1 - lam n / y := sub_nonneg.mpr ((div_le_one hyp).mpr hlt.le)
    have hle1 : 1 - lam n / y ≤ 1 := by
      have : 0 ≤ lam n / y := div_nonneg (hlam.nonneg n) hyp.le; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h01 _),
      norm_dirichletTerm]
    calc (1 - lam n / y) ^ k * (‖a n‖ * Real.exp (-lam n * s.re))
        ≤ 1 * (‖a n‖ * 1) := mul_le_mul (Real.rpow_le_one h01 hle1 hk)
          (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [hlam.nonneg n]))
            (norm_nonneg _)) (by positivity) zero_le_one
      _ = ‖a n‖ := by ring

private lemma norm_rieszSum_one_le_of_rieszMean_le {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (x₀ τ : ℝ) {f : ℝ → ℝ}
    (hf_mono : ∀ ⦃y t : ℝ⦄, 0 < y → y ≤ t → f y ≤ f t)
    (hf_bnd : ∀ y : ℝ, 0 < y → ‖rieszMean lam a k y ((x₀ : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ f y)
    {t : ℝ} (ht : 0 < t) :
    ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((x₀ : ℂ) + (τ : ℝ) * Complex.I)) 1 t‖ ≤
      (if k = 1 then 1 else (Real.Gamma (k + 1) * Real.Gamma (1 - k) * (1 - k))⁻¹) * t * f t := by
  let z : ℂ := (x₀ : ℂ) + (τ : ℝ) * Complex.I
  rcases eq_or_lt_of_le hk1 with rfl | hk_lt
  · simp only [↓reduceIte, one_mul]
    have hA1 : rieszSum lam (fun n ↦ dirichletTerm lam a n z) 1 t =
        (t : ℂ) * rieszMean lam a 1 t z := by
      rw [rieszMean_eq_div_rpow a 1 ht]
      have : (t : ℂ) * (((t ^ (-1 : ℝ) : ℝ) : ℂ)) = 1 := by
        rw [Real.rpow_neg_one, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one]
      calc _ = ((t : ℂ) * (((t ^ (-1 : ℝ) : ℝ) : ℂ))) * _ := by rw [this, one_mul]
        _ = (t : ℂ) * ((((t ^ (-1 : ℝ) : ℝ) : ℂ)) * _) := by ring
    rw [hA1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hf_bnd t ht) ht.le
  · simp only [hk_lt.ne, ↓reduceIte]
    have hbeta := rieszSum_one_eq_beta_integral hlam (fun n ↦ dirichletTerm lam a n z) hk0 hk_lt
      ht.le
    have h1k : 0 < 1 - k := sub_pos.mpr hk_lt
    have hgam_pos : 0 < Real.Gamma (k + 1) * Real.Gamma (1 - k) :=
      mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos h1k)
    have hA1_eq : rieszSum lam (fun n ↦ dirichletTerm lam a n z) 1 t =
        (((Real.Gamma (k + 1) * Real.Gamma (1 - k))⁻¹ : ℝ) : ℂ) *
          ∫ y in (0 : ℝ)..t, rieszSum lam (fun n ↦ dirichletTerm lam a n z) k y *
            (((t - y) ^ (-k) : ℝ) : ℂ) := by
      rw [← hbeta, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hgam_pos.ne',
        Complex.ofReal_one, one_mul]
    have hft_nn : 0 ≤ f t := (norm_nonneg _).trans (hf_bnd t ht)
    have hdom : IntervalIntegrable (fun y : ℝ ↦ (t ^ k * f t) * (t - y) ^ (-k)) volume 0 t :=
      (intervalIntegrable_sub_rpow_of_le (x := t)
        (by linarith : (-1 : ℝ) < -k) le_rfl ht.le le_rfl).const_mul _
    have hbound_ae : ∀ᵐ y ∂volume.restrict (uIoc (0 : ℝ) t),
        ‖rieszSum lam (fun n ↦ dirichletTerm lam a n z) k y * (((t - y) ^ (-k) : ℝ) : ℂ)‖ ≤
          (t ^ k * f t) * (t - y) ^ (-k) := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [uIoc_of_le ht.le] at hy
      have hy0 : 0 < y := hy.1
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)]
      have hAk : rieszSum lam (fun n ↦ dirichletTerm lam a n z) k y =
          ((y ^ k : ℝ) : ℂ) * rieszMean lam a k y z := by
        rw [rieszMean_eq_div_rpow a k hy0, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (sub_nonneg.mpr hy.2) _)
      rw [hAk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
      exact mul_le_mul (Real.rpow_le_rpow hy0.le hy.2 hk0.le)
        ((hf_bnd y hy0).trans (hf_mono hy0 hy.2)) (norm_nonneg _) (Real.rpow_nonneg ht.le _)
    have hbound_ioc : ∀ᵐ y : ℝ, y ∈ Ioc (0 : ℝ) t →
        ‖rieszSum lam (fun n ↦ dirichletTerm lam a n z) k y * (((t - y) ^ (-k) : ℝ) : ℂ)‖ ≤
          (t ^ k * f t) * (t - y) ^ (-k) := by
      have h1 := (ae_restrict_iff' measurableSet_uIoc).mp hbound_ae
      rwa [uIoc_of_le ht.le] at h1
    have hint_eval : (∫ y in (0 : ℝ)..t, (t - y) ^ (-k)) = t ^ (1 - k) / (1 - k) := by
      rw [integral_sub_rpow_eq (by linarith : (-1 : ℝ) < -k) le_rfl ht.le le_rfl,
        show -k + 1 = 1 - k by ring]
      simp [Real.zero_rpow h1k.ne']
    have htk : t ^ k * t ^ (1 - k) = t := by
      rw [← Real.rpow_add ht, show k + (1 - k) = 1 by ring, Real.rpow_one]
    rw [hA1_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hgam_pos.le)]
    calc (Real.Gamma (k + 1) * Real.Gamma (1 - k))⁻¹ *
          ‖∫ y in (0 : ℝ)..t, rieszSum lam (fun n ↦ dirichletTerm lam a n z) k y *
            (((t - y) ^ (-k) : ℝ) : ℂ)‖
        ≤ (Real.Gamma (k + 1) * Real.Gamma (1 - k))⁻¹ * ((t ^ k * f t) * (t ^ (1 - k) / (1 - k))) :=
          mul_le_mul_of_nonneg_left
            ((intervalIntegral.norm_integral_le_of_norm_le ht.le hbound_ioc hdom).trans_eq
              (by rw [intervalIntegral.integral_const_mul, hint_eval]))
            (inv_nonneg.mpr hgam_pos.le)
      _ = (Real.Gamma (k + 1) * Real.Gamma (1 - k) * (1 - k))⁻¹ *
            (t ^ k * t ^ (1 - k)) * f t := by rw [mul_inv, mul_inv]; ring
      _ = _ := by rw [htk]

lemma limsup_rieszGrowthTerm_le_of_bound {lam : ℕ → ℝ} {a : ℕ → ℂ} {k X₀ C u p : ℝ}
    (hC : 0 < C) (hp : 0 ≤ p)
    (hbnd : ∀ x : ℝ, X₀ ≤ x → rieszMeanSupNorm lam a k x ≤ C * Real.exp (u * x) * (1 + x) ^ p) :
    limsup (rieszGrowthTerm lam a k) atTop ≤ (u : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd hr (by simp)
  | top => exact le_top
  | coe r₀ =>
  have hru : 0 < r₀ - u := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
  have hru2 : 0 < (r₀ - u) / 2 := half_pos hru
  refine limsup_le_of_le (hf := ⟨⊥, fun _ _ ↦ bot_le⟩) ?_
  filter_upwards [eventually_ge_atTop
    (max (max X₀ 1) (max (Real.exp (Real.log (max C 1) / ((r₀ - u) / 2)))
      ((4 * p / (r₀ - u)) ^ 2)))] with x hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := by linarith
  by_cases hsup0 : rieszMeanSupNorm lam a k x ≤ 0
  · simp [rieszGrowthTerm_def, hsup0]
  · push Not at hsup0
    have hterm : rieszGrowthTerm lam a k x =
        ((Real.log (rieszMeanSupNorm lam a k x) / x : ℝ) : EReal) := by
      simp [rieszGrowthTerm_def, not_le.mpr hsup0, not_le.mpr hx0]
    rw [hterm, EReal.coe_le_coe_iff, div_le_iff₀ hx0]
    have hlog_le := Real.log_le_log hsup0
      (hbnd x ((le_max_left _ _).trans ((le_max_left _ _).trans hx)))
    have h1 : 0 < C * Real.exp (u * x) := by positivity
    have h2 : 0 < (1 + x) ^ p := by positivity
    rw [Real.log_mul h1.ne' h2.ne', Real.log_mul hC.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_rpow (by positivity : 0 < 1 + x)] at hlog_le
    have h1x_sq : 1 + x ≤ (1 + Real.sqrt x) ^ 2 := by
      nlinarith [Real.sqrt_nonneg x, Real.sq_sqrt hx0.le]
    have hlog1x : Real.log (1 + x) ≤ 2 * Real.sqrt x := by
      calc Real.log (1 + x) ≤ Real.log ((1 + Real.sqrt x) ^ 2) :=
            Real.log_le_log (by linarith) h1x_sq
        _ = 2 * Real.log (1 + Real.sqrt x) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt x := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) zero_le_two
    have hC_bound : Real.log C ≤ ((r₀ - u) / 2) * x := by
      have hg := Real.log_le_log (by positivity)
        ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
      rw [Real.log_exp] at hg
      have hlogx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      calc Real.log C ≤ Real.log (max C 1) := Real.log_le_log hC (le_max_left _ _)
        _ ≤ Real.log x * ((r₀ - u) / 2) := (div_le_iff₀ hru2).mp hg
        _ ≤ x * ((r₀ - u) / 2) := mul_le_mul_of_nonneg_right hlogx hru2.le
        _ = ((r₀ - u) / 2) * x := by ring
    have hp_bound : p * Real.log (1 + x) ≤ ((r₀ - u) / 2) * x := by
      have hsq := ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
      have hsqrt_ge : 4 * p / (r₀ - u) ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * p / (r₀ - u))]
        exact Real.sqrt_le_sqrt hsq
      have h4p : 4 * p ≤ (r₀ - u) * Real.sqrt x :=
        ((div_le_iff₀ hru).mp hsqrt_ge).trans_eq (mul_comm _ _)
      have h4p_sq : 4 * p * Real.sqrt x ≤ (r₀ - u) * x := by
        calc 4 * p * Real.sqrt x ≤ ((r₀ - u) * Real.sqrt x) * Real.sqrt x :=
              mul_le_mul_of_nonneg_right h4p (Real.sqrt_nonneg x)
          _ = (r₀ - u) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = (r₀ - u) * x := by rw [Real.mul_self_sqrt hx0.le]
      calc p * Real.log (1 + x) ≤ p * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog1x hp
        _ = (4 * p * Real.sqrt x) / 2 := by ring
        _ ≤ ((r₀ - u) * x) / 2 := div_le_div_of_nonneg_right h4p_sq zero_le_two
        _ = ((r₀ - u) / 2) * x := by ring
    have hux : u * x + ((r₀ - u) / 2 * x + (r₀ - u) / 2 * x) = r₀ * x := by ring
    linarith

private lemma rieszMean_verticalLine_cauchy {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k L₀ ε u C C₄ : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hε : 0 < ε) (hL_nn : 0 ≤ L₀ + 2 * ε)
    (hu_pos : 0 < u) (hu_eq : u = L₀ + 3 * ε) (hC_pos : 0 < C) (hC₄_pos : 0 < C₄)
    (hsup_bound : ∀ x : ℝ, 0 ≤ x → rieszMeanSupNorm lam a k x ≤ C * Real.exp ((L₀ + ε) * x))
    (hA1_bound : ∀ t τ : ℝ, 0 < t →
      ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t‖ ≤
        C₄ * Real.exp ((L₀ + 2 * ε) * t)) :
    ∀ δ > 0, ∃ X_c ≥ 1, ∀ x₁ x₂ : ℝ, X_c ≤ x₁ → X_c ≤ x₂ →
      ∀ τ : ℝ, ‖rieszMean lam a k x₁ ((u : ℂ) + (τ : ℝ) * Complex.I) -
        rieszMean lam a k x₂ ((u : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ δ := by
  let g1Term : ℝ → ℝ → ℂ := fun x τ ↦
    (((x ^ (-k) : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..x,
      rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t *
        ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ)
  let remTerm : ℝ → ℝ → ℂ := fun x τ ↦
    rieszMean lam a k x ((u : ℂ) + (τ : ℝ) * Complex.I) - g1Term x τ
  have h_rem_tendsto : ∀ δ > 0, ∃ X_rem ≥ 1, ∀ x ≥ X_rem, ∀ τ : ℝ, ‖remTerm x τ‖ ≤ δ := by
    intro δ hδ
    set A_k : ℝ := C₄ * (2 * k * u + k * (1 - k) * u) with hA_k_def
    have hA_k_pos : 0 < A_k := by
      rw [hA_k_def]; have : 0 ≤ 1 - k := sub_nonneg.mpr hk1; positivity
    have h1k_nn : 0 ≤ 1 - k := sub_nonneg.mpr hk1
    set K_rem : ℝ := C * (2 * ε⁻¹) + A_k * (2 ^ (1 - k) * ε⁻¹ + 2 ^ (-k) * k⁻¹ * (2 * ε⁻¹)) with
      hK_rem_def
    have hK_rem : 0 < K_rem := by rw [hK_rem_def]; positivity
    refine ⟨max 1 (K_rem / δ), le_max_left _ _, fun x hx τ ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
    have hx2_pos : 0 < x / 2 := half_pos hx_pos
    have hshift := rieszMean_shift_eq hlam a hk0 hx_pos (u : ℂ) ((τ : ℝ) * Complex.I)
    have hibp := rieszMean_shift_ibp hlam a hk0 hk1 hx_pos u ((τ : ℝ) * Complex.I)
    let g23 : ℝ → ℂ := fun t ↦
      (((2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) +
        k * (k - 1) * (Real.exp (-u * t) - Real.exp (-u * x)) * (x - t) ^ (k - 2) : ℝ) : ℂ))
    have hg23_norm : ∀ t : ℝ, 0 < t → t < x →
        ‖g23 t‖ ≤ (2 * k * u + k * (1 - k) * u) * Real.exp (-u * t) * (x - t) ^ (k - 1) := by
      intro t ht0 htx_lt
      have htx : 0 < x - t := sub_pos.mpr htx_lt
      dsimp [g23]
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos hk0, abs_of_pos hu_pos,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos htx _),
        abs_mul, abs_mul, abs_mul,
        abs_of_pos hk0, abs_of_nonpos (sub_nonpos.mpr hk1), neg_sub,
        abs_of_pos (Real.rpow_pos_of_pos htx _)]
      have hexp_d := abs_exp_neg_mul_sub_le hu_pos htx_lt.le
      calc 2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) +
            k * (1 - k) * |Real.exp (-u * t) - Real.exp (-u * x)| * (x - t) ^ (k - 2)
          ≤ 2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) +
              k * (1 - k) * (u * (x - t) * Real.exp (-u * t)) * (x - t) ^ (k - 2) := by gcongr
        _ = 2 * k * u * Real.exp (-u * t) * (x - t) ^ (k - 1) +
              k * (1 - k) * u * Real.exp (-u * t) * ((x - t) * (x - t) ^ (k - 2)) := by ring
        _ = _ := by rw [self_mul_rpow_sub_two htx]; ring
    have hint_g1 : IntervalIntegrable (fun t : ℝ ↦
        rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t *
          ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ)) volume 0 x := by
      refine (intervalIntegrable_const (c := C₄ * Real.exp ((L₀ + 2 * ε) * x) *
        (u ^ 2 * Real.exp (|u| * x) * x ^ k))).mono_fun'
        ((aestronglyMeasurable_rieszSum hlam
          (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1).restrict.mul (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hx_pos.le] at ht
      have htx_nn : 0 ≤ x - t := sub_nonneg.mpr ht.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul ((hA1_bound t τ ht.1).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hC₄_pos.le)) ?_ (by positivity) (by positivity)
      have hexp_le : Real.exp (-u * t) ≤ Real.exp (|u| * x) :=
        Real.exp_le_exp.mpr (by
          have h1 : -u * t ≤ 0 := by nlinarith [hu_pos.le, ht.1.le]
          have h2 : 0 ≤ |u| * x := by positivity
          linarith)
      have hrpow_le : (x - t) ^ k ≤ x ^ k :=
        Real.rpow_le_rpow htx_nn (by linarith [ht.1]) hk0.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg u)) hrpow_le
        (Real.rpow_nonneg htx_nn _) (by positivity)
    have hsub1 := intervalIntegrable_sub_rpow_of_le (x := x) (by linarith : (-1 : ℝ) < k - 1)
      le_rfl hx2_pos.le (by linarith)
    have hsub2 := intervalIntegrable_sub_rpow_of_le (x := x) (by linarith : (-1 : ℝ) < k - 1)
      hx2_pos.le (half_le_self hx_pos.le) le_rfl
    have hdom1_0 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-ε * t) * (x - t) ^ (k - 1))
        volume 0 (x / 2) :=
      hsub1.continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have hdom2_0 : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-ε * t) * (x - t) ^ (k - 1))
        volume (x / 2) x :=
      hsub2.continuousOn_mul (Continuous.continuousOn (by fun_prop))
    have hdom1 : IntervalIntegrable (fun t : ℝ ↦ A_k * (Real.exp (-ε * t) * (x - t) ^ (k - 1)))
        volume 0 (x / 2) := hdom1_0.const_mul A_k
    have hdom2 : IntervalIntegrable (fun t : ℝ ↦ A_k * (Real.exp (-ε * t) * (x - t) ^ (k - 1)))
        volume (x / 2) x := hdom2_0.const_mul A_k
    have hdom_g23 := hdom1.trans hdom2
    have hbound_g23 : ∀ᵐ t ∂volume.restrict (uIoc (0 : ℝ) x),
        ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t‖ ≤
          A_k * (Real.exp (-ε * t) * (x - t) ^ (k - 1)) := by
      have hmeas_eq : volume.restrict (uIoc (0 : ℝ) x) = volume.restrict (Ioo (0 : ℝ) x) := by
        rw [uIoc_of_le hx_pos.le]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
      rw [norm_mul]
      calc ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t‖ * ‖g23 t‖
          ≤ (C₄ * Real.exp ((L₀ + 2 * ε) * t)) *
              ((2 * k * u + k * (1 - k) * u) * Real.exp (-u * t) * (x - t) ^ (k - 1)) :=
            mul_le_mul (hA1_bound t τ ht.1) (hg23_norm t ht.1 ht.2) (norm_nonneg _) (by positivity)
        _ = A_k * ((Real.exp ((L₀ + 2 * ε) * t) * Real.exp (-u * t)) * (x - t) ^ (k - 1)) := by
            rw [hA_k_def]; ring
        _ = A_k * (Real.exp (-ε * t) * (x - t) ^ (k - 1)) := by
            rw [← Real.exp_add, hu_eq]; congr 3; ring
    have hmeas_g23 : AEStronglyMeasurable
        (fun t : ℝ ↦ rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t)
        (volume.restrict (uIoc (0 : ℝ) x)) := by
      have hmeas_eq : volume.restrict (uIoc (0 : ℝ) x) = volume.restrict (Ioo (0 : ℝ) x) := by
        rw [uIoc_of_le hx_pos.le]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hmeas_eq]
      refine ((aestronglyMeasurable_rieszSum hlam
        (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1).restrict).mul
        (ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) isOpen_Ioo.measurableSet)
      have htx : 0 < x - t := sub_pos.mpr ht.2
      exact (Complex.continuous_ofReal.continuousAt.comp
        (((by fun_prop : Continuous fun v : ℝ ↦ 2 * k * u * Real.exp (-u * v)).continuousAt.mul
          ((continuousAt_id.const_sub x).rpow_const (Or.inl htx.ne'))).add
          ((by fun_prop : Continuous fun v : ℝ ↦
            k * (k - 1) * (Real.exp (-u * v) - Real.exp (-u * x))).continuousAt.mul
            ((continuousAt_id.const_sub x).rpow_const (Or.inl htx.ne'))))).continuousWithinAt
    have hint_g23 := hdom_g23.mono_fun' hmeas_g23 hbound_g23
    have hrem_eq : remTerm x τ =
        Complex.exp (-(u : ℂ) * (x : ℂ)) * rieszMean lam a k x ((τ : ℝ) * Complex.I) +
          (((x ^ (-k) : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..x,
            rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t := by
      have heq_f : (fun t : ℝ ↦
          rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t *
            rieszShiftKernel2 u k x t) = fun t : ℝ ↦
            rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t *
              ((u ^ 2 * Real.exp (-u * t) * (x - t) ^ k : ℝ) : ℂ) +
            rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t := by
        ext t; simp only [rieszShiftKernel2_def, g23]; push_cast; ring
      have h_term0 : -(((x ^ (-k) : ℝ) : ℂ) * ∫ t in (0 : ℝ)..x,
          rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 0 t *
            rieszShiftKernel1 (u : ℂ) k x t) =
          (((x ^ (-k) : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..x,
            rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t *
              rieszShiftKernel2 u k x t := by
        rw [neg_mul_eq_mul_neg, hibp]
      dsimp [remTerm, g1Term]
      rw [hshift, sub_eq_add_neg, sub_eq_add_neg, h_term0, heq_f,
        intervalIntegral.integral_add hint_g1 hint_g23]
      ring
    have h_part1 : (∫ t in (0 : ℝ)..(x / 2), Real.exp (-ε * t) * (x - t) ^ (k - 1)) ≤
        (x / 2) ^ (k - 1) * ε⁻¹ := by
      calc _ ≤ ∫ t in (0 : ℝ)..(x / 2), (x / 2) ^ (k - 1) * Real.exp (-ε * t) := by
            refine intervalIntegral.integral_mono_on hx2_pos.le hdom1_0
              ((by fun_prop : Continuous fun t : ℝ ↦
                (x / 2) ^ (k - 1) * Real.exp (-ε * t)).intervalIntegrable 0 (x / 2)) fun t ht ↦ ?_
            have ht2 : t ≤ x / 2 := ht.2
            have hrp := Real.rpow_le_rpow_of_nonpos hx2_pos (show x / 2 ≤ x - t by linarith)
              (sub_nonpos.mpr hk1)
            exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le)
        _ = (x / 2) ^ (k - 1) * ((Real.exp (-ε * (x / 2)) - Real.exp (-ε * 0)) / (-ε)) := by
            rw [intervalIntegral.integral_const_mul,
              integral_real_exp_mul_sub (by linarith : -ε ≠ 0)]
        _ ≤ (x / 2) ^ (k - 1) * ε⁻¹ := by
            have hval : (Real.exp (-ε * (x / 2)) - Real.exp (-ε * 0)) / (-ε) =
                (1 - Real.exp (-ε * (x / 2))) * ε⁻¹ := by
              simp only [mul_zero, Real.exp_zero]; field_simp [hε.ne']; ring
            rw [hval]
            exact mul_le_mul_of_nonneg_left
              (by have := Real.exp_pos (-ε * (x / 2)); nlinarith [inv_nonneg.mpr hε.le])
              (Real.rpow_nonneg hx2_pos.le _)
    have h_part2 : (∫ t in (x / 2)..x, Real.exp (-ε * t) * (x - t) ^ (k - 1)) ≤
        Real.exp (-ε * (x / 2)) * ((x / 2) ^ k / k) := by
      have hsub_int := integral_sub_rpow_eq (x := x) (by linarith : (-1 : ℝ) < k - 1)
        hx2_pos.le (half_le_self hx_pos.le) le_rfl
      calc _ ≤ ∫ t in (x / 2)..x, Real.exp (-ε * (x / 2)) * (x - t) ^ (k - 1) := by
            refine intervalIntegral.integral_mono_on (half_le_self hx_pos.le) hdom2_0
              (hsub2.const_mul _) fun t ht ↦ ?_
            have ht1 : x / 2 ≤ t := ht.1
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht1 (neg_nonpos.mpr hε.le)))
              (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
        _ = Real.exp (-ε * (x / 2)) * ((x / 2) ^ k / k) := by
            rw [intervalIntegral.integral_const_mul, hsub_int]
            have hsub_half : x - x / 2 = x / 2 := by ring
            simp [Real.zero_rpow hk0.ne', hsub_half]
    have hxk_p1 : x ^ (-k) * (x / 2) ^ (k - 1) = 2 ^ (1 - k) * x⁻¹ := by
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by positivity), ← mul_assoc,
        ← Real.rpow_add hx_pos (-k) (k - 1), Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, ← Real.rpow_neg_one,
        show -k + (k - 1) = -1 by ring, show -(k - 1) = 1 - k by ring, mul_comm]
    have hxk_p2 : x ^ (-k) * (x / 2) ^ k = 2 ^ (-k) := by
      rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by positivity), ← mul_assoc,
        ← Real.rpow_add hx_pos (-k) k, neg_add_cancel, Real.rpow_zero, one_mul,
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    have h_exphalf : Real.exp (-ε * (x / 2)) ≤ 2 * ε⁻¹ * x⁻¹ := by
      have h1 := Real.add_one_le_exp (ε * (x / 2))
      have h2 := inv_anti₀ (by positivity : 0 < ε * (x / 2))
        (by linarith : ε * (x / 2) ≤ Real.exp (ε * (x / 2)))
      rw [← Real.exp_neg] at h2
      have he1 : -(ε * (x / 2)) = -ε * (x / 2) := by ring
      have he2 : (ε * (x / 2))⁻¹ = 2 * ε⁻¹ * x⁻¹ := by field_simp [hε.ne', hx_pos.ne']
      rwa [he1, he2] at h2
    have h_exp2x : Real.exp (-2 * ε * x) ≤ 2 * ε⁻¹ * x⁻¹ :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans h_exphalf
    have hterm1 : ‖Complex.exp (-(u : ℂ) * (x : ℂ)) * rieszMean lam a k x ((τ : ℝ) * Complex.I)‖ ≤
        C * (2 * ε⁻¹ * x⁻¹) := by
      rw [norm_mul, Complex.norm_exp, show (-(u : ℂ) * (x : ℂ)).re = -u * x by simp]
      calc Real.exp (-u * x) * ‖rieszMean lam a k x ((τ : ℝ) * Complex.I)‖
          ≤ Real.exp (-u * x) * (C * Real.exp ((L₀ + ε) * x)) :=
            mul_le_mul_of_nonneg_left ((norm_rieszMean_verticalLine_zero_le_supNorm hlam a
              hk0.le x τ).trans (hsup_bound x hx_pos.le)) (Real.exp_pos _).le
        _ = C * (Real.exp (-u * x) * Real.exp ((L₀ + ε) * x)) := by ring
        _ = C * Real.exp (-2 * ε * x) := by rw [← Real.exp_add, hu_eq]; congr 2; ring
        _ ≤ C * (2 * ε⁻¹ * x⁻¹) := mul_le_mul_of_nonneg_left h_exp2x hC_pos.le
    have hterm2 : ‖(((x ^ (-k) : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..x,
        rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t‖ ≤
        A_k * (2 ^ (1 - k) * ε⁻¹ + 2 ^ (-k) * k⁻¹ * (2 * ε⁻¹)) * x⁻¹ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      have hbound_g23_ioc : ∀ᵐ t : ℝ, t ∈ Set.Ioc (0 : ℝ) x →
          ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t‖ ≤
            A_k * (Real.exp (-ε * t) * (x - t) ^ (k - 1)) := by
        have h1 := (ae_restrict_iff' measurableSet_uIoc).mp hbound_g23
        rwa [uIoc_of_le hx_pos.le] at h1
      have hint_b : ‖∫ t in (0 : ℝ)..x,
          rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t * g23 t‖ ≤
          A_k * ((x / 2) ^ (k - 1) * ε⁻¹ + Real.exp (-ε * (x / 2)) * ((x / 2) ^ k / k)) :=
        (intervalIntegral.norm_integral_le_of_norm_le hx_pos.le hbound_g23_ioc hdom_g23).trans
          (by rw [intervalIntegral.integral_const_mul,
                ← intervalIntegral.integral_add_adjacent_intervals hdom1_0 hdom2_0]
              exact mul_le_mul_of_nonneg_left (add_le_add h_part1 h_part2) hA_k_pos.le)
      calc x ^ (-k) * ‖∫ t in (0 : ℝ)..x, _‖
          ≤ x ^ (-k) * (A_k * ((x / 2) ^ (k - 1) * ε⁻¹ + Real.exp (-ε * (x / 2)) * ((x / 2) ^ k /
            k))) :=
            mul_le_mul_of_nonneg_left hint_b (Real.rpow_nonneg hx_pos.le _)
        _ = A_k * ((x ^ (-k) * (x / 2) ^ (k - 1)) * ε⁻¹ +
              (x ^ (-k) * (x / 2) ^ k) * k⁻¹ * Real.exp (-ε * (x / 2))) := by ring
        _ ≤ A_k * ((2 ^ (1 - k) * x⁻¹) * ε⁻¹ + 2 ^ (-k) * k⁻¹ * (2 * ε⁻¹ * x⁻¹)) := by
            rw [hxk_p1, hxk_p2]; gcongr
        _ = _ := by ring
    rw [hrem_eq]
    refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans ?_)
    calc _ = K_rem * x⁻¹ := by rw [hK_rem_def]; ring
      _ ≤ δ := by
          rw [← div_eq_mul_inv, div_le_iff₀ hx_pos]
          exact ((div_le_iff₀ hδ).mp ((le_max_right _ _).trans hx)).trans_eq (mul_comm _ _)
  intro δ hδ
  obtain ⟨X_rem, hXrem1, hrem⟩ := h_rem_tendsto (δ / 3) (by positivity)
  set B_g1 : ℝ := C₄ * u ^ 2 * ε⁻¹ with hB_g1_def
  have hBg1 : 0 < B_g1 := by rw [hB_g1_def]; positivity
  set m : ℝ := max 1 (ε⁻¹ * (B_g1 / (δ / 9))) with hm_def
  have hm_pos : 0 < m := by rw [hm_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set η : ℝ := min (δ / (9 * B_g1)) (1 / 2) with hη_def
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min (by positivity) (by norm_num)
  have hη_half : η ≤ 1 / 2 := by rw [hη_def]; exact min_le_right _ _
  set r_in : ℝ := (1 - η) ^ k⁻¹ with hr_in_def
  have hr_nn : 0 ≤ r_in := by rw [hr_in_def]; exact Real.rpow_nonneg (by linarith) _
  have hr_lt1 : r_in < 1 := by
    rw [hr_in_def]; exact Real.rpow_lt_one (by linarith) (by linarith) (inv_pos.mpr hk0)
  set X_inner : ℝ := m / (1 - r_in) with hX_inner_def
  have hX_inner_ge_m : m ≤ X_inner := by
    rw [hX_inner_def, le_div_iff₀ (sub_pos.mpr hr_lt1)]; nlinarith [hm_pos, hr_nn]
  refine ⟨max X_rem X_inner, le_trans hXrem1 (le_max_left _ _), fun y₁ y₂ hy₁ hy₂ τ ↦ ?_⟩
  suffices h_ord : ∀ x₁ x₂ : ℝ, max X_rem X_inner ≤ x₁ → max X_rem X_inner ≤ x₂ → x₁ ≤ x₂ →
      ‖rieszMean lam a k x₁ ((u : ℂ) + (τ : ℝ) * Complex.I) -
        rieszMean lam a k x₂ ((u : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ δ from by
    rcases le_total y₁ y₂ with h12 | h21
    · exact h_ord y₁ y₂ hy₁ hy₂ h12
    · rw [norm_sub_rev]; exact h_ord y₂ y₁ hy₂ hy₁ h21
  intro x₁ x₂ hx₁ hx₂ hle12
  have hm_le : m ≤ x₁ := hX_inner_ge_m.trans ((le_max_right _ _).trans hx₁)
  have hx1_pos : 0 < x₁ := lt_of_lt_of_le hm_pos hm_le
  have hx2_pos : 0 < x₂ := lt_of_lt_of_le hx1_pos hle12
  let f_base : ℝ → ℂ := fun t ↦
    rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t *
      ((u ^ 2 * Real.exp (-u * t) : ℝ) : ℂ)
  have hf_base_le : ∀ t : ℝ, 0 < t → ‖f_base t‖ ≤ C₄ * u ^ 2 * Real.exp (-ε * t) := by
    intro t ht
    dsimp [f_base]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t‖ *
          (u ^ 2 * Real.exp (-u * t))
        ≤ (C₄ * Real.exp ((L₀ + 2 * ε) * t)) * (u ^ 2 * Real.exp (-u * t)) :=
          mul_le_mul_of_nonneg_right (hA1_bound t τ ht) (by positivity)
      _ = C₄ * u ^ 2 * (Real.exp ((L₀ + 2 * ε) * t) * Real.exp (-u * t)) := by ring
      _ = C₄ * u ^ 2 * Real.exp (-ε * t) := by rw [← Real.exp_add, hu_eq]; congr 2; ring
  have hint_g1_on : ∀ {a_pt b_pt x : ℝ}, 0 ≤ a_pt → a_pt ≤ b_pt → b_pt ≤ x → 0 < x →
      IntervalIntegrable (fun t : ℝ ↦ f_base t * (((1 - t / x) ^ k : ℝ) : ℂ)) volume a_pt b_pt := by
    intro a_pt b_pt x ha hab hbx hx
    dsimp [f_base]
    refine (intervalIntegrable_const (c := C₄ * Real.exp ((L₀ + 2 * ε) * x) *
      (u ^ 2 * Real.exp (|u| * x)))).mono_fun'
      (((aestronglyMeasurable_rieszSum hlam
        (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1).restrict.mul
        (by fun_prop)).mul
        ((by fun_prop : Continuous fun t : ℝ ↦
          (((1 - t / x) ^ k : ℝ) : ℂ)).aestronglyMeasurable.restrict)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
    have h01 : 0 ≤ 1 - t / x := sub_nonneg.mpr ((div_le_one hx).mpr (ht.2.trans hbx))
    have hle1 : 1 - t / x ≤ 1 := by have : 0 ≤ t / x := div_nonneg ht0.le hx.le; linarith
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.rpow_nonneg h01 _)]
    have hexp_le : Real.exp (-u * t) ≤ Real.exp (|u| * x) :=
      Real.exp_le_exp.mpr (by
        have h1 : -u * t ≤ 0 := by nlinarith [hu_pos.le, ht0.le]
        have h2 : 0 ≤ |u| * x := by positivity
        linarith)
    calc ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t‖ *
          (u ^ 2 * Real.exp (-u * t)) * (1 - t / x) ^ k
        ≤ (C₄ * Real.exp ((L₀ + 2 * ε) * x)) * (u ^ 2 * Real.exp (|u| * x)) * 1 :=
          mul_le_mul (mul_le_mul ((hA1_bound t τ ht0).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [ht.2.trans hbx])) hC₄_pos.le))
            (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg u)) (by positivity) (by positivity))
            (Real.rpow_le_one h01 hle1 hk0.le) (by positivity) (by positivity)
      _ = _ := by ring
  have h_rew : ∀ x : ℝ, 0 < x →
      g1Term x τ = ∫ t in (0 : ℝ)..x, f_base t * (((1 - t / x) ^ k : ℝ) : ℂ) := by
    intro x hx
    dsimp [g1Term, f_base]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx.le] at ht
    have h1 : 1 - t / x = (x - t) * x⁻¹ := by field_simp [hx.ne']
    rw [h1, Real.mul_rpow (sub_nonneg.mpr ht.2) (inv_nonneg.mpr hx.le),
      Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
    push_cast; ring
  have h_exp_on : ∀ a_pt b_pt : ℝ, a_pt ≤ b_pt →
      (∫ t in a_pt..b_pt, C₄ * u ^ 2 * Real.exp (-ε * t)) ≤ B_g1 * Real.exp (-ε * a_pt) := by
    intro a_pt b_pt hab
    rw [intervalIntegral.integral_const_mul, integral_real_exp_mul_sub (by linarith : -ε ≠ 0)]
    have hval : (Real.exp (-ε * b_pt) - Real.exp (-ε * a_pt)) / (-ε) =
        (Real.exp (-ε * a_pt) - Real.exp (-ε * b_pt)) * ε⁻¹ := by field_simp [hε.ne']; ring
    rw [hval]
    calc C₄ * u ^ 2 * ((Real.exp (-ε * a_pt) - Real.exp (-ε * b_pt)) * ε⁻¹)
        ≤ C₄ * u ^ 2 * (Real.exp (-ε * a_pt) * ε⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (by linarith [Real.exp_pos (-ε * b_pt)]) (inv_nonneg.mpr hε.le)) (by positivity)
      _ = B_g1 * Real.exp (-ε * a_pt) := by rw [hB_g1_def]; ring
  have h_m_tail : B_g1 * Real.exp (-ε * m) ≤ δ / 9 := by
    have hexp_m : Real.exp (-ε * m) ≤ ε⁻¹ * m⁻¹ := by
      have h1 := Real.add_one_le_exp (ε * m)
      have h2 := inv_anti₀ (by positivity : 0 < ε * m) (by linarith : ε * m ≤ _)
      calc Real.exp (-ε * m) = (Real.exp (ε * m))⁻¹ := by
            rw [show -ε * m = -(ε * m) by ring, Real.exp_neg]
        _ ≤ (ε * m)⁻¹ := h2
        _ = ε⁻¹ * m⁻¹ := mul_inv ε m
    have hmul1 : B_g1 * ε⁻¹ ≤ m * (δ / 9) := by
      have hdiv : (B_g1 * ε⁻¹) / (δ / 9) ≤ m := by
        rw [hm_def]
        exact (show (B_g1 * ε⁻¹) / (δ / 9) = ε⁻¹ * (B_g1 / (δ / 9)) by ring).trans_le
          (le_max_right _ _)
      exact (div_le_iff₀ (by positivity : 0 < δ / 9)).mp hdiv
    calc B_g1 * Real.exp (-ε * m) ≤ B_g1 * (ε⁻¹ * m⁻¹) :=
          mul_le_mul_of_nonneg_left hexp_m hBg1.le
      _ = (B_g1 * ε⁻¹) * m⁻¹ := by ring
      _ ≤ (m * (δ / 9)) * m⁻¹ := mul_le_mul_of_nonneg_right hmul1 (inv_nonneg.mpr hm_pos.le)
      _ = δ / 9 := by rw [mul_comm m (δ / 9), mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]
  have hk_diff_le : ∀ t : ℝ, 0 < t → t ≤ x₁ →
      ‖(((1 - t / x₂) ^ k : ℝ) : ℂ) - (((1 - t / x₁) ^ k : ℝ) : ℂ)‖ ≤ 1 := by
    intro t ht0 htx1
    have h01 : 0 ≤ 1 - t / x₁ := sub_nonneg.mpr ((div_le_one hx1_pos).mpr htx1)
    have h02 : 0 ≤ 1 - t / x₂ := sub_nonneg.mpr ((div_le_one hx2_pos).mpr (htx1.trans hle12))
    have hle12_t : 1 - t / x₁ ≤ 1 - t / x₂ :=
      sub_le_sub_left (div_le_div_of_nonneg_left ht0.le hx1_pos hle12) 1
    have hle2_1 : 1 - t / x₂ ≤ 1 := by
      have : 0 ≤ t / x₂ := div_nonneg ht0.le hx2_pos.le; linarith
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow h01 hle12_t hk0.le))]
    have h1 := Real.rpow_le_one h02 hle2_1 hk0.le
    have h2 := Real.rpow_nonneg h01 k
    exact (sub_le_self _ h2).trans h1
  have h_g1_diff : ‖g1Term x₂ τ - g1Term x₁ τ‖ ≤ δ / 3 := by
    have hint_1 := hint_g1_on le_rfl hx1_pos.le le_rfl hx1_pos
    have hint_2a := hint_g1_on le_rfl hx1_pos.le hle12 hx2_pos
    have hint_2b := hint_g1_on hx1_pos.le hle12 le_rfl hx2_pos
    have hint_d1 := (hint_g1_on le_rfl hm_pos.le (hm_le.trans hle12) hx2_pos).sub
      (hint_g1_on le_rfl hm_pos.le hm_le hx1_pos)
    have hint_d2 := (hint_g1_on hm_pos.le hm_le hle12 hx2_pos).sub
      (hint_g1_on hm_pos.le hm_le le_rfl hx1_pos)
    have h_in1 : ‖∫ t in (0 : ℝ)..m, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
        f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))‖ ≤ δ / 9 := by
      have hle_ae : ∀ᵐ t, t ∈ Set.Ioc (0 : ℝ) m →
          ‖f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ)‖ ≤ η * (C₄ * u ^ 2 * Real.exp (-ε * t)) := by
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have htx1 : t ≤ x₁ := ht.2.trans hm_le
        have h01 : 0 ≤ 1 - t / x₁ := sub_nonneg.mpr ((div_le_one hx1_pos).mpr htx1)
        have h02 : 0 ≤ 1 - t / x₂ := sub_nonneg.mpr ((div_le_one hx2_pos).mpr (htx1.trans hle12))
        have hle12_t : 1 - t / x₁ ≤ 1 - t / x₂ :=
          sub_le_sub_left (div_le_div_of_nonneg_left ht.1.le hx1_pos hle12) 1
        have hr_le : r_in ≤ 1 - t / x₁ := by
          have h1r : 0 < 1 - r_in := sub_pos.mpr hr_lt1
          have hmx : m / x₁ ≤ 1 - r_in := by
            rw [div_le_iff₀ hx1_pos]
            have hxi : m / (1 - r_in) ≤ x₁ := by
              rw [← hX_inner_def]; exact (le_max_right _ _).trans hx₁
            calc m = (m / (1 - r_in)) * (1 - r_in) := (div_mul_cancel₀ m h1r.ne').symm
              _ ≤ x₁ * (1 - r_in) := mul_le_mul_of_nonneg_right hxi h1r.le
              _ = (1 - r_in) * x₁ := mul_comm _ _
          have htx_le : t / x₁ ≤ m / x₁ := div_le_div_of_nonneg_right ht.2 hx1_pos.le
          calc r_in = 1 - (1 - r_in) := by ring
            _ ≤ 1 - m / x₁ := sub_le_sub_left hmx 1
            _ ≤ 1 - t / x₁ := sub_le_sub_left htx_le 1
        have hrpow_d : ‖(((1 - t / x₂) ^ k : ℝ) : ℂ) - (((1 - t / x₁) ^ k : ℝ) : ℂ)‖ ≤ η := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow h01 hle12_t hk0.le))]
          have h1 : (1 - t / x₂) ^ k ≤ 1 := Real.rpow_le_one h02
            (sub_le_self 1 (div_nonneg ht.1.le hx2_pos.le)) hk0.le
          have hrk : r_in ^ k = 1 - η := by
            rw [hr_in_def, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hk0.ne', Real.rpow_one]
          have h2 : 1 - η ≤ (1 - t / x₁) ^ k :=
            hrk ▸ Real.rpow_le_rpow (by positivity) hr_le hk0.le
          calc (1 - t / x₂) ^ k - (1 - t / x₁) ^ k ≤ 1 - (1 - η) := sub_le_sub h1 h2
            _ = η := by ring
        rw [← mul_sub, norm_mul]
        calc ‖f_base t‖ * ‖_‖ ≤ (C₄ * u ^ 2 * Real.exp (-ε * t)) * η :=
              mul_le_mul (hf_base_le t ht.1) hrpow_d (norm_nonneg _) (by positivity)
          _ = η * (C₄ * u ^ 2 * Real.exp (-ε * t)) := by ring
      calc _ ≤ ∫ t in (0 : ℝ)..m, η * (C₄ * u ^ 2 * Real.exp (-ε * t)) :=
            intervalIntegral.norm_integral_le_of_norm_le hm_pos.le hle_ae
              ((by fun_prop : Continuous fun t : ℝ ↦
                η * (C₄ * u ^ 2 * Real.exp (-ε * t))).intervalIntegrable 0 m)
        _ = η * ∫ t in (0 : ℝ)..m, C₄ * u ^ 2 * Real.exp (-ε * t) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ η * (B_g1 * Real.exp (-ε * 0)) :=
            mul_le_mul_of_nonneg_left (h_exp_on 0 m hm_pos.le) hη_pos.le
        _ ≤ (δ / (9 * B_g1)) * B_g1 := by
            simp only [mul_zero, Real.exp_zero, mul_one]
            rw [hη_def]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) hBg1.le
        _ = δ / 9 := by field_simp [hBg1.ne']
    have h_in2 : ‖∫ t in m..x₁, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
        f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))‖ ≤ δ / 9 := by
      have hle_ae : ∀ᵐ t, t ∈ Set.Ioc m x₁ →
          ‖f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ)‖ ≤ C₄ * u ^ 2 * Real.exp (-ε * t) := by
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have ht0 : 0 < t := lt_trans hm_pos ht.1
        rw [← mul_sub, norm_mul]
        calc ‖f_base t‖ * ‖_‖ ≤ (C₄ * u ^ 2 * Real.exp (-ε * t)) * 1 :=
              mul_le_mul (hf_base_le t ht0) (hk_diff_le t ht0 ht.2) (norm_nonneg _) (by positivity)
          _ = C₄ * u ^ 2 * Real.exp (-ε * t) := mul_one _
      calc _ ≤ ∫ t in m..x₁, C₄ * u ^ 2 * Real.exp (-ε * t) :=
            intervalIntegral.norm_integral_le_of_norm_le hm_le hle_ae
              ((by fun_prop : Continuous fun t : ℝ ↦
                C₄ * u ^ 2 * Real.exp (-ε * t)).intervalIntegrable m x₁)
        _ ≤ B_g1 * Real.exp (-ε * m) := h_exp_on m x₁ hm_le
        _ ≤ δ / 9 := h_m_tail
    have h_tail : ‖∫ t in x₁..x₂, f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ)‖ ≤ δ / 9 := by
      have hle_ae : ∀ᵐ t, t ∈ Set.Ioc x₁ x₂ →
          ‖f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ)‖ ≤ C₄ * u ^ 2 * Real.exp (-ε * t) := by
        refine Filter.Eventually.of_forall fun t ht ↦ ?_
        have ht0 : 0 < t := lt_trans hx1_pos ht.1
        have h01 : 0 ≤ 1 - t / x₂ := sub_nonneg.mpr ((div_le_one hx2_pos).mpr ht.2)
        have hle1 : 1 - t / x₂ ≤ 1 := by have : 0 ≤ t / x₂ := div_nonneg ht0.le hx2_pos.le; linarith
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h01 _)]
        calc ‖f_base t‖ * (1 - t / x₂) ^ k ≤ (C₄ * u ^ 2 * Real.exp (-ε * t)) * 1 :=
              mul_le_mul (hf_base_le t ht0) (Real.rpow_le_one h01 hle1 hk0.le) (by positivity)
                (by positivity)
          _ = C₄ * u ^ 2 * Real.exp (-ε * t) := mul_one _
      calc _ ≤ ∫ t in x₁..x₂, C₄ * u ^ 2 * Real.exp (-ε * t) :=
            intervalIntegral.norm_integral_le_of_norm_le hle12 hle_ae
              ((by fun_prop : Continuous fun t : ℝ ↦
                C₄ * u ^ 2 * Real.exp (-ε * t)).intervalIntegrable x₁ x₂)
        _ ≤ B_g1 * Real.exp (-ε * x₁) := h_exp_on x₁ x₂ hle12
        _ ≤ B_g1 * Real.exp (-ε * m) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm_le (neg_nonpos.mpr hε.le)))
              hBg1.le
        _ ≤ δ / 9 := h_m_tail
    rw [h_rew x₂ hx2_pos, h_rew x₁ hx1_pos,
      ← intervalIntegral.integral_add_adjacent_intervals hint_2a hint_2b,
      add_sub_right_comm, ← intervalIntegral.integral_sub hint_2a hint_1,
      ← intervalIntegral.integral_add_adjacent_intervals hint_d1 hint_d2]
    calc ‖(∫ t in (0 : ℝ)..m, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))) +
          (∫ t in m..x₁, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))) +
          ∫ t in x₁..x₂, f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ)‖
        ≤ ‖(∫ t in (0 : ℝ)..m, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))) +
          ∫ t in m..x₁, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))‖ +
          ‖∫ t in x₁..x₂, f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ (‖∫ t in (0 : ℝ)..m, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))‖ +
          ‖∫ t in m..x₁, (f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ) -
            f_base t * (((1 - t / x₁) ^ k : ℝ) : ℂ))‖) +
          ‖∫ t in x₁..x₂, f_base t * (((1 - t / x₂) ^ k : ℝ) : ℂ)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (δ / 9 + δ / 9) + δ / 9 := add_le_add (add_le_add h_in1 h_in2) h_tail
      _ = δ / 3 := by ring
  have h1 := hrem x₁ ((le_max_left _ _).trans hx₁) τ
  have h2 := hrem x₂ ((le_max_left _ _).trans hx₂) τ
  have heq_rem : rieszMean lam a k x₁ ((u : ℂ) + (τ : ℝ) * Complex.I) -
      rieszMean lam a k x₂ ((u : ℂ) + (τ : ℝ) * Complex.I) =
      remTerm x₁ τ - (g1Term x₂ τ - g1Term x₁ τ) - remTerm x₂ τ := by
    simp only [remTerm]; ring
  calc ‖rieszMean lam a k x₁ ((u : ℂ) + (τ : ℝ) * Complex.I) -
        rieszMean lam a k x₂ ((u : ℂ) + (τ : ℝ) * Complex.I)‖
      = ‖remTerm x₁ τ - (g1Term x₂ τ - g1Term x₁ τ) - remTerm x₂ τ‖ := by rw [heq_rem]
    _ ≤ ‖remTerm x₁ τ - (g1Term x₂ τ - g1Term x₁ τ)‖ + ‖remTerm x₂ τ‖ := norm_sub_le _ _
    _ ≤ (‖remTerm x₁ τ‖ + ‖g1Term x₂ τ - g1Term x₁ τ‖) + ‖remTerm x₂ τ‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (δ / 3 + δ / 3) + δ / 3 := add_le_add (add_le_add h1 h_g1_diff) h2
    _ = δ := by ring

/-- First half of Bohr–Cahen formula (Lemma 3.8, Eq. (15), `main.tex:428`):
for $0 < k \le 1$, $\sigma_u^k(D) \le \limsup_{x \to \infty} \frac{\log \|R_x^k(D)\|_\infty}{x}$. -/
theorem abscissaRieszUnif_le_limsup {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    abscissaRieszUnif lam a k ≤ limsup (rieszGrowthTerm lam a k) atTop := by
  by_cases ha_zero : ∀ n, a n = 0
  · have h_bot : abscissaRieszUnif lam a k = ⊥ := by
      rw [eq_bot_iff]
      refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
      obtain ⟨r, _, hrc⟩ := EReal.exists_between_coe_real hc
      have hmem : (r : EReal) ∈ {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧
          ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun y s ↦ rieszMean lam a k y s) g atTop
            (shiftedRightHalfPlane σ)} := by
        refine ⟨r, rfl, fun _ ↦ 0, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
        refine Filter.Eventually.of_forall fun y s _ ↦ ?_
        have hry : rieszMean lam a k y s = 0 := by
          by_cases hy : y ≤ 0
          · simp [hy]
          · rw [rieszMean_of_pos _ _ _ (not_le.mp hy)]
            exact Finset.sum_eq_zero fun n _ ↦ by simp [dirichletTerm_def, ha_zero n]
        simp [hry, hε]
      exact (sInf_le hmem).trans hrc.le
    rw [h_bot]; exact bot_le
  · push Not at ha_zero
    obtain ⟨n₀, ha₀⟩ := ha_zero
    obtain ⟨c₀, hc₀, hlow⟩ := exists_pos_lower_bound_rieszMeanSupNorm hlam ha₀ hk0.le
    have hL_nonneg : (0 : EReal) ≤ limsup (rieszGrowthTerm lam a k) atTop := by
      refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
      obtain ⟨r, hyr, hr0⟩ := EReal.exists_between_coe_real hy
      have hr_neg : r < 0 := EReal.coe_lt_coe_iff.mp hr0
      refine hyr.le.trans (le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
        ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩)
      filter_upwards [eventually_ge_atTop (max (lam n₀ + 1) (max 1 (Real.log c₀ / r)))] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one
        ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
      have hsup := hlow x ((le_max_left _ _).trans hx)
      have hsup_pos := lt_of_lt_of_le hc₀ hsup
      simp only [rieszGrowthTerm_def, not_le.mpr hsup_pos, not_le.mpr hx0, false_or, ↓reduceIte,
        EReal.coe_le_coe_iff]
      have hx_ge : Real.log c₀ / r ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
      exact ((le_div_iff₀ hx0).mpr (by linarith [(div_le_iff_of_neg hr_neg).mp hx_ge])).trans
        (div_le_div_of_nonneg_right (Real.log_le_log hc₀ hsup) hx0.le)
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    induction r using EReal.rec with
    | bot => exact absurd (lt_of_le_of_lt hL_nonneg hr) (by simp)
    | top => exact le_top
    | coe r₀ =>
    have hL_ne_top : limsup (rieszGrowthTerm lam a k) atTop ≠ ⊤ :=
      ne_of_lt (lt_of_lt_of_le hr le_top)
    obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℝ, limsup (rieszGrowthTerm lam a k) atTop = (L₀ : EReal) := by
      induction hL : limsup (rieszGrowthTerm lam a k) atTop using EReal.rec with
      | bot => rw [hL] at hL_nonneg; exact absurd hL_nonneg (by simp)
      | top => exact absurd hL hL_ne_top
      | coe L₀ => exact ⟨L₀, rfl⟩
    have hL₀_nonneg : 0 ≤ L₀ := EReal.coe_le_coe_iff.mp (hL₀ ▸ hL_nonneg)
    have hL₀_lt_r : L₀ < r₀ := EReal.coe_lt_coe_iff.mp (by rw [← hL₀]; exact hr)
    let ε : ℝ := (r₀ - L₀) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    let u : ℝ := L₀ + 3 * ε
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_lt_r : u < r₀ := by dsimp [u, ε]; linarith
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (by rw [hL₀, EReal.coe_lt_coe_iff]; linarith :
        limsup (rieszGrowthTerm lam a k) atTop < ((L₀ + ε : ℝ) : EReal)))
    let X₁ : ℝ := max X₀ 1
    have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right X₀ 1)
    let B_init : ℝ := ∑ n ∈ (Finset.range (rieszIndexBound lam X₁)).filter (fun n ↦ lam n < X₁),
      ‖a n‖
    let C : ℝ := max (B_init * Real.exp (|L₀ + ε| * X₁)) 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hsup_bound : ∀ x : ℝ, 0 ≤ x →
        rieszMeanSupNorm lam a k x ≤ C * Real.exp ((L₀ + ε) * x) := by
      intro x hx0
      by_cases hx1 : X₁ ≤ x
      · have hlt := hX₀ x ((le_max_left _ _).trans hx1)
        have hx_pos : 0 < x := lt_of_lt_of_le hX₁_pos hx1
        by_cases hsup0 : rieszMeanSupNorm lam a k x ≤ 0
        · exact hsup0.trans (by positivity)
        · push Not at hsup0
          simp only [rieszGrowthTerm_def, not_le.mpr hsup0, not_le.mpr hx_pos, or_self, ↓reduceIte,
            EReal.coe_lt_coe_iff] at hlt
          have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hx_pos).mp hlt.le)
          rw [Real.exp_log hsup0] at hexp
          calc rieszMeanSupNorm lam a k x
              ≤ 1 * Real.exp ((L₀ + ε) * x) := by simpa using hexp
            _ ≤ C * Real.exp ((L₀ + ε) * x) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      · push Not at hx1
        have hle_init : rieszMeanSupNorm lam a k x ≤ B_init :=
          rieszMeanSupNorm_le_of_forall a k x (by positivity) fun s hs ↦
            norm_rieszMean_le_trunc_sum hlam a hk0.le hx1.le (le_of_lt hs)
        have hexp1 : 1 ≤ Real.exp (|L₀ + ε| * X₁) * Real.exp ((L₀ + ε) * x) := by
          rw [← Real.exp_add]
          refine Real.one_le_exp ?_
          have h1 : -(L₀ + ε) * x ≤ |L₀ + ε| * X₁ :=
            (le_abs_self _).trans (by rw [abs_mul, abs_neg, abs_of_nonneg hx0]; gcongr)
          linarith
        calc rieszMeanSupNorm lam a k x
            ≤ B_init * 1 := by ring_nf; exact hle_init
          _ ≤ B_init * (Real.exp (|L₀ + ε| * X₁) * Real.exp ((L₀ + ε) * x)) :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = (B_init * Real.exp (|L₀ + ε| * X₁)) * Real.exp ((L₀ + ε) * x) := by ring
          _ ≤ C * Real.exp ((L₀ + ε) * x) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    let Ck : ℝ := if k = 1 then 1 else (Real.Gamma (k + 1) * Real.Gamma (1 - k) * (1 - k))⁻¹
    have hCk_pos : 0 < Ck := by
      dsimp [Ck]; split_ifs with hk_eq
      · exact zero_lt_one
      · have : 0 < 1 - k := sub_pos.mpr (lt_of_le_of_ne hk1 hk_eq)
        have := Real.Gamma_pos_of_pos (by linarith : 0 < k + 1)
        have := Real.Gamma_pos_of_pos this
        positivity
    let C₄ : ℝ := Ck * C * ε⁻¹
    have hC₄_pos : 0 < C₄ := by positivity
    have hA1_bound : ∀ t τ : ℝ, 0 < t →
        ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t‖ ≤
          C₄ * Real.exp ((L₀ + 2 * ε) * t) := by
      intro t τ ht
      have hA1 := norm_rieszSum_one_le_of_rieszMean_le hlam a hk0 hk1 0 τ
        (f := fun y ↦ C * Real.exp ((L₀ + ε) * y))
        (fun y₁ y₂ _ hy12 ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          hC_pos.le)
        (fun y hy ↦ by
          simpa using (norm_rieszMean_verticalLine_zero_le_supNorm hlam a hk0.le y τ).trans
            (hsup_bound y hy.le)) ht
      have ht_exp : t ≤ ε⁻¹ * Real.exp (ε * t) := by
        have h1 := Real.add_one_le_exp (ε * t)
        calc t = ε⁻¹ * (ε * t) := by field_simp [hε.ne']
          _ ≤ ε⁻¹ * Real.exp (ε * t) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hε.le)
      calc ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((τ : ℝ) * Complex.I)) 1 t‖
          ≤ Ck * t * (C * Real.exp ((L₀ + ε) * t)) := by simpa [Ck] using hA1
        _ ≤ Ck * (ε⁻¹ * Real.exp (ε * t)) * (C * Real.exp ((L₀ + ε) * t)) := by gcongr
        _ = C₄ * (Real.exp (ε * t) * Real.exp ((L₀ + ε) * t)) := by dsimp [C₄]; ring
        _ = C₄ * Real.exp ((L₀ + 2 * ε) * t) := by rw [← Real.exp_add]; congr 2; ring
    have h_cauchy_line := rieszMean_verticalLine_cauchy hlam a hk0 hk1 hε (by linarith) hu_pos rfl
      hC_pos hC₄_pos hsup_bound hA1_bound
    have hunif_u : ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun y s ↦ rieszMean lam a k y s) g atTop
        (shiftedRightHalfPlane u) := by
      let g : ℂ → ℂ := fun z ↦ limUnder atTop (fun n : ℕ ↦ rieszMean lam a k (n : ℝ) z)
      have hcauchy_half : ∀ δ > 0, ∃ X_c ≥ 1, ∀ x₁ x₂ : ℝ, X_c ≤ x₁ → X_c ≤ x₂ →
          ∀ z ∈ shiftedRightHalfPlane u, ‖rieszMean lam a k x₁ z - rieszMean lam a k x₂ z‖ ≤ δ := by
        intro δ hδ
        obtain ⟨X_c, hXc1, hline⟩ := h_cauchy_line δ hδ
        exact ⟨X_c, hXc1, fun x₁ x₂ hx₁ hx₂ z hz ↦ norm_rieszMean_diff_le_of_verticalLine hlam a
          hk0.le x₁ x₂ u δ hδ.le (hline x₁ x₂ hx₁ hx₂) (le_of_lt hz)⟩
      have hconv_pt : ∀ z ∈ shiftedRightHalfPlane u,
          Tendsto (fun n : ℕ ↦ rieszMean lam a k (n : ℝ) z) atTop (𝓝 (g z)) := by
        intro z hz
        refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun
          δ hδ ↦ ?_))
        obtain ⟨X_c, _, hhalf⟩ := hcauchy_half (δ / 2) (half_pos hδ)
        refine ⟨⌈X_c⌉₊, fun m hm n hn ↦ ?_⟩
        rw [dist_eq_norm]
        exact (hhalf m n ((Nat.le_ceil X_c).trans (Nat.cast_le.mpr hm))
          ((Nat.le_ceil X_c).trans (Nat.cast_le.mpr hn)) z hz).trans_lt (by linarith)
      refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_⟩
      obtain ⟨X_c, _, hhalf⟩ := hcauchy_half (δ / 2) (half_pos hδ)
      filter_upwards [eventually_ge_atTop X_c] with y hy z hz
      rw [dist_eq_norm]
      have hlim : Tendsto (fun n : ℕ ↦ ‖g z - rieszMean lam a k (n : ℝ) z‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := g z)).sub (hconv_pt z hz)).norm
      have htri : ∀ᶠ n : ℕ in atTop,
          ‖g z - rieszMean lam a k y z‖ ≤ ‖g z - rieszMean lam a k (n : ℝ) z‖ + δ / 2 := by
        filter_upwards [eventually_ge_atTop ⌈X_c⌉₊] with n hn
        calc ‖g z - rieszMean lam a k y z‖
            ≤ ‖g z - rieszMean lam a k (n : ℝ) z‖ + ‖rieszMean lam a k (n : ℝ) z - rieszMean lam a
              k y z‖ := by
              simpa using norm_add_le (g z - rieszMean lam a k (n : ℝ) z)
                (rieszMean lam a k (n : ℝ) z - rieszMean lam a k y z)
          _ ≤ _ := add_le_add le_rfl
              (hhalf n y ((Nat.le_ceil X_c).trans (Nat.cast_le.mpr hn)) hy z hz)
      have hle_half : ‖g z - rieszMean lam a k y z‖ ≤ δ / 2 := by
        simpa using ge_of_tendsto (hlim.add tendsto_const_nhds) htri
      linarith
    have hmem : (u : EReal) ∈ {x : EReal | ∃ σ : ℝ, x = (σ : EReal) ∧
        ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun y s ↦ rieszMean lam a k y s) g atTop
          (shiftedRightHalfPlane σ)} := ⟨u, rfl, hunif_u⟩
    exact (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr hu_lt_r.le)

/-- Second half of Bohr–Cahen formula (Lemma 3.8, `main.tex:482–507`):
when $0 < k \le 1$ and $\sigma_u^k(D) \ge 0$,
$\sigma_u^k(D) = \limsup_{x \to \infty} \frac{\log \|R_x^k(D)\|_\infty}{x}$. -/
theorem abscissaRieszUnif_eq_limsup_of_nonneg {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (hnonneg : (0 : EReal) ≤ abscissaRieszUnif lam a k) :
    abscissaRieszUnif lam a k = limsup (rieszGrowthTerm lam a k) atTop := by
  refine le_antisymm (abscissaRieszUnif_le_limsup hlam a hk0 hk1) ?_
  by_cases htop : abscissaRieszUnif lam a k = ⊤
  · rw [htop]; exact le_top
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, abscissaRieszUnif lam a k = (σ₀ : EReal) := by
    induction h : abscissaRieszUnif lam a k using EReal.rec with
    | bot => rw [h] at hnonneg; exact absurd hnonneg (by simp)
    | top => exact absurd h htop
    | coe σ₀ => exact ⟨σ₀, rfl⟩
  have hσ₀_nonneg : 0 ≤ σ₀ := EReal.coe_le_coe_iff.mp (hσ₀ ▸ hnonneg)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd (lt_of_le_of_lt hnonneg hr) (by simp)
  | top => exact le_top
  | coe r₀ =>
  have hσ₀_lt_r : σ₀ < r₀ := EReal.coe_lt_coe_iff.mp (by rw [← hσ₀]; exact hr)
  let ε : ℝ := (r₀ - σ₀) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let u : ℝ := σ₀ + ε
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hu_lt_r : u < r₀ := by dsimp [u, ε]; linarith
  obtain ⟨z, ⟨σ, rfl, g, hunif_σ⟩, hzu⟩ := sInf_lt_iff.mp
    (by change abscissaRieszUnif lam a k < (u : EReal)
        rw [hσ₀]; exact EReal.coe_lt_coe_iff.mpr (by linarith : σ₀ < u))
  have hunif_u : TendstoUniformlyOn (fun y s ↦ rieszMean lam a k y s) g atTop
      (shiftedRightHalfPlane u) :=
    hunif_σ.mono fun s hs ↦ lt_trans (EReal.coe_lt_coe_iff.mp hzu) hs
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_u 1 zero_lt_one)
  let Y₁ : ℝ := max Y₀ 1
  let B_init : ℝ := ∑ n ∈ (Finset.range (rieszIndexBound lam Y₁)).filter (fun n ↦ lam n < Y₁), ‖a n‖
  let C₆ : ℝ := B_init + 2
  have hC₆_pos : 0 < C₆ := by
    have : 0 ≤ B_init := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C₆]; linarith
  have h_unif_bdd : ∀ y : ℝ, ∀ s ∈ shiftedRightHalfPlane u, ‖rieszMean lam a k y s‖ ≤ C₆ := by
    intro y s hs
    have hs0 : 0 ≤ s.re := (lt_trans hu_pos hs).le
    by_cases hy1 : Y₁ ≤ y
    · have hd_y : ‖rieszMean lam a k y s - g s‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]; exact hY₀ y ((le_max_left _ _).trans hy1) s hs
      have hd_y1 : ‖g s - rieszMean lam a k Y₁ s‖ < 1 := by
        rw [← dist_eq_norm]; exact hY₀ Y₁ (le_max_left _ _) s hs
      have h1 : ‖g s‖ ≤ ‖g s - rieszMean lam a k Y₁ s‖ + ‖rieszMean lam a k Y₁ s‖ := by
        simpa using norm_add_le (g s - rieszMean lam a k Y₁ s) (rieszMean lam a k Y₁ s)
      have h2 : ‖rieszMean lam a k y s‖ ≤ ‖rieszMean lam a k y s - g s‖ + ‖g s‖ := by
        simpa using norm_add_le (rieszMean lam a k y s - g s) (g s)
      have := norm_rieszMean_le_trunc_sum hlam a hk0.le (le_rfl : Y₁ ≤ Y₁) hs0
      dsimp [C₆, B_init]; linarith
    · exact (norm_rieszMean_le_trunc_sum hlam a hk0.le (le_of_not_ge hy1) hs0).trans
        (by dsimp [C₆, B_init]; linarith)
  have h_line_u : ∀ y : ℝ, ∀ τ : ℝ, ‖rieszMean lam a k y ((u : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ C₆ := by
    intro y τ
    let z_seq : ℕ → ℂ := fun n ↦ ((u + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) + (τ : ℝ) * Complex.I
    have hlim : Tendsto z_seq atTop (𝓝 ((u : ℂ) + (τ : ℝ) * Complex.I)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((u + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
          (𝓝 (((u + 0 : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_const_nhds (x := u)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [add_zero] at h0; exact h0.add tendsto_const_nhds
    refine le_of_tendsto ((differentiable_rieszMean lam a k
      y).continuous.norm.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n ↦ h_unif_bdd y (z_seq n) ?_)
    have hre : (z_seq n).re = u + 1 / ((n : ℝ) + 1) := by dsimp [z_seq]; simp
    rw [mem_shiftedRightHalfPlane, hre]
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from
      one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  let Ck : ℝ := if k = 1 then 1 else (Real.Gamma (k + 1) * Real.Gamma (1 - k) * (1 - k))⁻¹
  have hCk_pos : 0 < Ck := by
    dsimp [Ck]; split_ifs with hk_eq
    · exact zero_lt_one
    · have := Real.Gamma_pos_of_pos (by linarith : 0 < k + 1)
      have := Real.Gamma_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne hk1 hk_eq))
      have : 0 < 1 - k := sub_pos.mpr (lt_of_le_of_ne hk1 hk_eq)
      positivity
  let C₇ : ℝ := C₆ * (1 + Ck * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)))
  have hC₇_pos : 0 < C₇ := by have : 0 ≤ 1 - k := sub_nonneg.mpr hk1; positivity
  refine (limsup_rieszGrowthTerm_le_of_bound (X₀ := 1) (u := u) (p := 2) hC₇_pos zero_le_two
    fun x hx1 ↦ ?_).trans (EReal.coe_le_coe_iff.mpr hu_lt_r.le)
  have hx_pos : 0 < x := by linarith
  refine rieszMeanSupNorm_le_of_forall a k x (by positivity) fun z hz ↦ ?_
  refine norm_rieszMean_le_of_verticalLine hlam a hk0.le x 0
    (C₇ * Real.exp (u * x) * (1 + x) ^ 2) (by positivity) (fun τ ↦ ?_) (le_of_lt hz)
  simp only [Complex.ofReal_zero, zero_add]
  have hshift := rieszMean_shift_eq hlam a hk0 hx_pos (-(u : ℂ)) ((u : ℂ) + (τ : ℝ) * Complex.I)
  have hibp := rieszMean_shift_ibp hlam a hk0 hk1 hx_pos (-u) ((u : ℂ) + (τ : ℝ) * Complex.I)
  have hsum_s : -(u : ℂ) + ((u : ℂ) + (τ : ℝ) * Complex.I) = (τ : ℝ) * Complex.I := by ring
  have hcast_u : ((-(u : ℝ) : ℝ) : ℂ) = -(u : ℂ) := by push_cast; ring
  rw [hsum_s] at hshift; rw [hcast_u] at hibp
  have h_eq : rieszMean lam a k x ((τ : ℝ) * Complex.I) =
      Complex.exp ((u : ℂ) * (x : ℂ)) * rieszMean lam a k x ((u : ℂ) + (τ : ℝ) * Complex.I) +
        (((x ^ (-k) : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..x,
          rieszSum lam (fun n ↦ dirichletTerm lam a n ((u : ℂ) + (τ : ℝ) * Complex.I)) 1 t *
            rieszShiftKernel2 (-u) k x t := by
    rw [hshift, sub_eq_add_neg, ← mul_neg, hibp]; simp
  rw [h_eq]
  have hterm1 : ‖Complex.exp ((u : ℂ) * (x : ℂ)) *
      rieszMean lam a k x ((u : ℂ) + (τ : ℝ) * Complex.I)‖ ≤ C₆ * Real.exp (u * x) := by
    rw [norm_mul, Complex.norm_exp]; simp only [Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im,
      mul_zero, sub_zero]; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h_line_u x τ) (Real.exp_pos _).le
  have hA1_u : ∀ t : ℝ, 0 < t →
      ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((u : ℂ) + (τ : ℝ) * Complex.I)) 1 t‖ ≤
        Ck * t * C₆ := fun t ht ↦
    norm_rieszSum_one_le_of_rieszMean_le hlam a hk0 hk1 u τ (fun _ _ _ _ ↦ le_rfl)
      (fun y _ ↦ h_line_u y τ) ht
  have h1k_nn : 0 ≤ 1 - k := sub_nonneg.mpr hk1
  have hdom : IntervalIntegrable (fun t : ℝ ↦ Ck * C₆ * x * Real.exp (u * x) *
      (u ^ 2 * (x - t) ^ k + (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1))) volume 0 x :=
    (((by fun_prop : Continuous fun t : ℝ ↦ u ^ 2 * (x - t) ^ k).intervalIntegrable 0 x).add
      ((intervalIntegrable_sub_rpow_of_le (x := x) (by linarith : (-1 : ℝ) < k - 1)
        le_rfl hx_pos.le le_rfl).const_mul _)).const_mul _
  have hbound_ae : ∀ᵐ t, t ∈ Set.Ioc (0 : ℝ) x →
      ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((u : ℂ) + (τ : ℝ) * Complex.I)) 1 t *
        rieszShiftKernel2 (-u) k x t‖ ≤ Ck * C₆ * x * Real.exp (u * x) *
          (u ^ 2 * (x - t) ^ k + (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1)) := by
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt_x
    · by_cases hk_eq1 : k = 1
      · subst hk_eq1
        simp only [rieszShiftKernel2_def]
        simp only [sub_self, Real.rpow_zero, mul_one, mul_zero, add_zero, zero_mul,
          Real.zero_rpow one_ne_zero, zero_add]
        rw [norm_mul, Complex.ofReal_zero, zero_add, add_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_mul, abs_of_pos two_pos, abs_neg, abs_of_pos hu_pos,
          abs_of_pos (Real.exp_pos _)]
        have hA1x := hA1_u t hx_pos
        dsimp [Ck] at hA1x
        simp only [↓reduceIte] at hA1x
        have hCk1 : Ck = 1 := by simp [Ck]
        rw [hCk1]
        have he2 : - -u * t = u * t := by ring
        rw [he2]
        calc ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((u : ℂ) + (τ : ℝ) * Complex.I)) 1 t‖ *
              (2 * u * Real.exp (u * t))
            ≤ (1 * t * C₆) * (2 * u * Real.exp (u * t)) :=
              mul_le_mul_of_nonneg_right hA1x (by positivity)
          _ = 1 * C₆ * t * Real.exp (u * t) * (2 * u) := by ring
      · simp only [rieszShiftKernel2_def]
        simp [Real.zero_rpow hk0.ne', Real.zero_rpow (sub_ne_zero.mpr hk_eq1)]
    · have htx : 0 < x - t := sub_pos.mpr hlt_x
      have hker_norm : ‖rieszShiftKernel2 (-u) k x t‖ ≤ Real.exp (u * x) *
          (u ^ 2 * (x - t) ^ k + (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1)) := by
        simp only [rieszShiftKernel2_def]
        rw [← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
        have he1 : - -u * t = u * t := by ring
        have he2 : - -u * x = u * x := by ring
        have hexp_t : Real.exp (u * t) ≤ Real.exp (u * x) := Real.exp_le_exp.mpr (by nlinarith
          [ht.2])
        have hexp_d : |Real.exp (u * t) - Real.exp (u * x)| ≤ u * (x - t) * Real.exp (u * x) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hexp_t), neg_sub]
          have h := abs_exp_neg_mul_sub_le hu_pos (by linarith [ht.2] : -x ≤ -t)
          have h1 : -u * -x = u * x := by ring
          have h2 : -u * -t = u * t := by ring
          have h3 : -t - -x = x - t := by ring
          rw [h1, h2, h3, abs_of_nonneg (sub_nonneg.mpr hexp_t)] at h
          exact h.trans (by gcongr)
        refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
        rw [he1, he2, neg_sq]
        simp only [abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.rpow_pos_of_pos htx _), abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_neg, abs_of_pos hu_pos,
          abs_of_pos hk0, abs_of_nonpos (sub_nonpos.mpr hk1), neg_sub]
        calc u ^ 2 * Real.exp (u * t) * (x - t) ^ k +
              2 * k * u * Real.exp (u * t) * (x - t) ^ (k - 1) +
              k * (1 - k) * |Real.exp (u * t) - Real.exp (u * x)| * (x - t) ^ (k - 2)
            ≤ u ^ 2 * Real.exp (u * x) * (x - t) ^ k +
                2 * k * u * Real.exp (u * x) * (x - t) ^ (k - 1) +
                k * (1 - k) * (u * (x - t) * Real.exp (u * x)) * (x - t) ^ (k - 2) := by gcongr
          _ = Real.exp (u * x) * (u ^ 2 * (x - t) ^ k + 2 * k * u * (x - t) ^ (k - 1) +
                k * (1 - k) * u * ((x - t) * (x - t) ^ (k - 2))) := by ring
          _ = Real.exp (u * x) *
                (u ^ 2 * (x - t) ^ k + (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1)) := by
              rw [self_mul_rpow_sub_two htx]; ring
      rw [norm_mul]
      calc ‖rieszSum lam (fun n ↦ dirichletTerm lam a n ((u : ℂ) + (τ : ℝ) * Complex.I)) 1 t‖ *
            ‖rieszShiftKernel2 (-u) k x t‖
          ≤ (Ck * x * C₆) * (Real.exp (u * x) *
              (u ^ 2 * (x - t) ^ k + (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1))) :=
            mul_le_mul ((hA1_u t ht.1).trans (by gcongr)) hker_norm
              (norm_nonneg _) (by positivity)
        _ = Ck * C₆ * x * Real.exp (u * x) *
              (u ^ 2 * (x - t) ^ k + (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1)) := by ring
  have hint_eval : (∫ t in (0 : ℝ)..x, u ^ 2 * (x - t) ^ k +
      (2 * k * u + k * (1 - k) * u) * (x - t) ^ (k - 1)) =
      u ^ 2 * (x ^ (k + 1) / (k + 1)) + (2 * k * u + k * (1 - k) * u) * (x ^ k / k) := by
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ ↦ u ^ 2 * (x - t) ^ k).intervalIntegrable 0 x)
        ((intervalIntegrable_sub_rpow_of_le (x := x) (by linarith : (-1 : ℝ) < k - 1)
          le_rfl hx_pos.le le_rfl).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sub_rpow_eq (by linarith : (-1 : ℝ) < k) le_rfl hx_pos.le le_rfl,
      integral_sub_rpow_eq (by linarith : (-1 : ℝ) < k - 1) le_rfl hx_pos.le le_rfl]
    simp [Real.zero_rpow (by linarith : k + 1 ≠ 0), Real.zero_rpow hk0.ne']
  have hxk1 : x ^ (-k) * x ^ (k + 1) = x := by
    rw [← Real.rpow_add hx_pos (-k) (k + 1)]
    have h1 : -k + (k + 1) = 1 := by ring
    rw [h1, Real.rpow_one]
  have hxk0 : x ^ (-k) * x ^ k = 1 := by
    rw [← Real.rpow_add hx_pos (-k) k, neg_add_cancel, Real.rpow_zero]
  have hterm2 : ‖(((x ^ (-k) : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..x,
      rieszSum lam (fun n ↦ dirichletTerm lam a n ((u : ℂ) + (τ : ℝ) * Complex.I)) 1 t *
        rieszShiftKernel2 (-u) k x t‖ ≤
      Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) * (1 + x) ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc x ^ (-k) * ‖∫ t in (0 : ℝ)..x, _‖
        ≤ x ^ (-k) * (Ck * C₆ * x * Real.exp (u * x) *
            (u ^ 2 * (x ^ (k + 1) / (k + 1)) + (2 * k * u + k * (1 - k) * u) * (x ^ k / k))) :=
          mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_of_norm_le hx_pos.le
            hbound_ae hdom).trans_eq (by rw [intervalIntegral.integral_const_mul, hint_eval]))
            (Real.rpow_nonneg hx_pos.le _)
      _ = Ck * C₆ * Real.exp (u * x) *
            (u ^ 2 / (k + 1) * (x * (x ^ (-k) * x ^ (k + 1))) +
              (2 * k * u + k * (1 - k) * u) / k * (x * (x ^ (-k) * x ^ k))) := by ring
      _ = Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) * x ^ 2 + (2 * u + (1 - k) * u) * x) := by
          rw [hxk1, hxk0, (show (2 * k * u + k * (1 - k) * u) / k = 2 * u + (1 - k) * u by
            field_simp [hk0.ne'])]; ring
      _ ≤ Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) * (1 + x) ^ 2 := by
          have ha1 : 0 ≤ u ^ 2 / (k + 1) := by positivity
          have ha2 : 0 ≤ 2 * u + (1 - k) * u := by positivity
          have : u ^ 2 / (k + 1) * x ^ 2 + (2 * u + (1 - k) * u) * x ≤
              (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) * (1 + x) ^ 2 := by nlinarith
          nlinarith [mul_pos (mul_pos hCk_pos hC₆_pos) (Real.exp_pos (u * x))]
  have hxsq : (1 : ℝ) ≤ (1 + x) ^ 2 := by nlinarith
  have hterm1' : C₆ * Real.exp (u * x) ≤ C₆ * Real.exp (u * x) * (1 + x) ^ 2 := by
    nlinarith [mul_pos hC₆_pos (Real.exp_pos (u * x))]
  have hcoeff_eq : C₆ * Real.exp (u * x) +
      Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) =
      C₇ * Real.exp (u * x) := by dsimp [C₇]; ring
  have hsum_le : C₆ * Real.exp (u * x) +
      Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) * (1 + x) ^ 2 ≤
      C₇ * Real.exp (u * x) * (1 + x) ^ (2 : ℝ) := by
    calc C₆ * Real.exp (u * x) +
          Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) * (1 + x) ^ 2
        ≤ C₆ * Real.exp (u * x) * (1 + x) ^ 2 +
            Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u)) * (1 + x) ^ 2 :=
          add_le_add hterm1' le_rfl
      _ = (C₆ * Real.exp (u * x) +
            Ck * C₆ * Real.exp (u * x) * (u ^ 2 / (k + 1) + (2 * u + (1 - k) * u))) * (1 + x) ^ 2 :=
          by ring
      _ = C₇ * Real.exp (u * x) * (1 + x) ^ (2 : ℝ) := by rw [hcoeff_eq, Real.rpow_two]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans hsum_le)

end Papers.arxiv_1812_04925
