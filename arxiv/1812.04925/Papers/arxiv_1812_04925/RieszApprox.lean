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

public import Papers.arxiv_1812_04925.PerronFormula
public import Papers.arxiv_1812_04925.RieszBohrCahen
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Uniform Approximation by Typical Riesz Means

Formalization of Proposition 3.4 (Eq. (10), `main.tex:339–348, 512–530`) of Ingo Schoolmann,
*On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v1`):

* **Exact majorant integral**: `integral_one_div_max_rpow_eq`, evaluating
  $\int_{-\infty}^\infty (\max(\varepsilon, |y|))^{-(1 + k)}\,dy = 2\frac{k +
    1}{k}\varepsilon^{-k}$.
* **Repaired uniform norm bound (Eq. (10))**: `rieszMeanSupNorm_le`, proving
  $$\|R_x^k(D)\|_\infty \le \frac{e(k + 1)}{\pi} \frac{\Gamma(k + 1)}{k} \|D\|_\infty$$
  for all $D \in \mathcal{D}_\infty^{ext}(\lambda)$, $k > 0$, and $x \ge 0$ (correcting the
  missing factor $k + 1$ in `main.tex:346`; see `README.md` `## Formalization Notes`).
* **Uniform Riesz mean approximation (Proposition 3.4)**: `rieszMean_tendstoUniformlyOn`, proving
  that for every $D \in \mathcal{D}_\infty^{ext}(\lambda)$, $k > 0$, and $\varepsilon > 0$, the
  typical Riesz means $R_x^k(D)$ converge uniformly to $D.\mathrm{extFun}$ on
  $[\mathrm{Re} > \varepsilon]$ as $x \to \infty$.

## Main declarations

- `integral_one_div_max_rpow_eq`
- `rieszMeanSupNorm_le`
- `rieszMean_tendstoUniformlyOn`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Section 3, Proposition 3.4 (Eq. (10), lines 339–348 and
  512–530).

## Formalization notes

- Proposition 3.4 / Eq. (10) (`main.tex:346`): states $\|R_x^k(D)\|_\infty \le \frac{e}{\pi}
  \frac{\Gamma(k+1)}{k}
  \|D\|_\infty$, omitting the factor $(k + 1)$ coming from $\int_{-\infty}^\infty
  (\max(x^{-1}, |y|))^{-(1+k)}\,dy = 2\frac{k+1}{k} x^k$ (the interval $[-x^{-1}, x^{-1}]$
  contributes $2 x^k$ while $|y| > x^{-1}$ contributes $\frac{2}{k} x^k$). At $k = 1$ and
  $D(s) = 1$ ($\lambda_n = n$, $a_0 = 1$, $a_{n \ge 1} = 0$), the left-hand side equals $1$
  while $\frac{e}{\pi} < 1$. `rieszMeanSupNorm_le` formalizes the sharp bound with the factor
  $(k + 1)$.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

private lemma rieszSum_zero_dirichletTerm_eq_partialSum {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) (z : ℂ) {t : ℝ} (ht : ∃ n, lam n < t) :
    ∃ N : ℕ, lam N < t ∧ (∀ m, N < m → t ≤ lam m) ∧
      rieszSum lam (fun n ↦ dirichletTerm lam a n z) 0 t = partialSum lam a N z := by
  obtain ⟨n₀, hn₀⟩ := ht
  let M : ℕ := rieszIndexBound lam t
  obtain ⟨N, hM_eq⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (Nat.zero_lt_of_lt (rieszIndexBound_spec hlam t hn₀)))
  have hM_spec : ∀ m, M ≤ m → t ≤ lam m := by
    refine Nat.sInf_mem (s := {K : ℕ | ∀ m : ℕ, K ≤ m → t ≤ lam m}) ?_
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp hlam.tendsto_atTop t).exists_forall_of_atTop
    exact ⟨K, hK⟩
  have hM_succ : M = N + 1 := hM_eq
  have hlt_N : lam N < t := by
    by_contra hge; push Not at hge
    have hle_N : M ≤ N := Nat.sInf_le fun m hm ↦ hge.trans (hlam.strictMono.monotone hm)
    omega
  refine ⟨N, hlt_N, fun m hm ↦ hM_spec m (by omega), ?_⟩
  rw [rieszSum_zero_eq_sum_of_le hlam _ t (fun m hm ↦ hM_spec m (hM_succ ▸ hm)), partialSum_def]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext m; simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hlam.strictMono.monotone (by omega : m ≤ N)).trans_lt hlt_N⟩⟩

private lemma intervalIntegrable_and_norm_sub_rpow_mul_rieszSum_zero {lam : ℕ → ℝ}
    (hlam : IsFrequency lam) (g : ℕ → ℂ) (c : ℂ) {k x a b B : ℝ} (hk : 0 < k)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ x)
    (hbnd : ∀ t ∈ Ioc a b, ‖rieszSum lam g 0 t - c‖ ≤ B) :
    IntervalIntegrable (fun t : ℝ ↦ (((x - t) ^ (k - 1) : ℝ) : ℂ) * (rieszSum lam g 0 t - c))
      volume a b ∧
    ‖∫ t in a..b, (((x - t) ^ (k - 1) : ℝ) : ℂ) * (rieszSum lam g 0 t - c)‖ ≤
      B * (((x - a) ^ k - (x - b) ^ k) / k) := by
  have hsub := intervalIntegrable_sub_rpow_of_le (x := x) (by linarith : (-1 : ℝ) < k - 1) ha hab hb
  have hbound_ae : ∀ᵐ t ∂volume.restrict (uIoc a b),
      ‖(((x - t) ^ (k - 1) : ℝ) : ℂ) * (rieszSum lam g 0 t - c)‖ ≤ B * (x - t) ^ (k - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le hab] at ht
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hb)) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hbnd t ht)
      (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hb)) _)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (((x - t) ^ (k - 1) : ℝ) : ℂ) * (rieszSum lam g 0 t - c)) volume a b := by
    refine (hsub.const_mul B).mono_fun' ?_ hbound_ae
    have hmeas_eq : volume.restrict (uIoc a b) = volume.restrict (Ioo a b) := by
      rw [uIoc_of_le hab]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rw [hmeas_eq]
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) isOpen_Ioo.measurableSet |>.mul
      ((aestronglyMeasurable_rieszSum hlam g 0).restrict.sub aestronglyMeasurable_const)
    exact (Complex.continuous_ofReal.continuousAt.comp ((continuousAt_id.const_sub x).rpow_const
      (Or.inl (sub_pos.mpr (ht.2.trans_le hb)).ne'))).continuousWithinAt
  have hbound_ioc : ∀ᵐ t : ℝ, t ∈ Ioc a b →
      ‖(((x - t) ^ (k - 1) : ℝ) : ℂ) * (rieszSum lam g 0 t - c)‖ ≤ B * (x - t) ^ (k - 1) := by
    have h1 := (ae_restrict_iff' measurableSet_uIoc).mp hbound_ae
    rwa [uIoc_of_le hab] at h1
  refine ⟨hint, ?_⟩
  calc _ ≤ ∫ t in a..b, B * (x - t) ^ (k - 1) :=
        intervalIntegral.norm_integral_le_of_norm_le hab hbound_ioc (hsub.const_mul B)
    _ = B * (((x - a) ^ k - (x - b) ^ k) / k) := by
        rw [intervalIntegral.integral_const_mul,
          integral_sub_rpow_eq (by linarith : (-1 : ℝ) < k - 1) ha hab hb]
        ring_nf

/-- Exact value of the majorant integral $\int_{-\infty}^\infty (\max(\varepsilon, |y|))^{-(1 +
  k)}\,dy
= 2 \frac{k + 1}{k} \varepsilon^{-k}$ for $\varepsilon, k > 0$. -/
lemma integral_one_div_max_rpow_eq {ε k : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    (∫ y : ℝ, ((max ε |y|) ^ (1 + k))⁻¹) = 2 * ((k + 1) / k) * ε ^ (-k) := by
  have hint_all := integrable_one_div_max_rpow hε hk
  have h_even : (∫ y : ℝ, ((max ε |y|) ^ (1 + k))⁻¹) =
      2 * ∫ y in Ioi (0 : ℝ), ((max ε |y|) ^ (1 + k))⁻¹ := by
    rw [← integral_add_compl measurableSet_Iic hint_all, compl_Iic,
      MeasureTheory.integral_Iic_eq_integral_Iio]
    · have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ ((max ε |y|) ^ (1 + k))⁻¹) (Ioi (0 : ℝ))
      have h_pre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext y; simp
      rw [h_pre] at hmp
      have hi : (∫ y in Iio (0 : ℝ), ((max ε |y|) ^ (1 + k))⁻¹) =
          ∫ y in Ioi (0 : ℝ), ((max ε |y|) ^ (1 + k))⁻¹ :=
        (setIntegral_congr_fun measurableSet_Iio fun y _ ↦ by simp).trans hmp
      linarith
  have h_split : (∫ y in Ioi (0 : ℝ), ((max ε |y|) ^ (1 + k))⁻¹) =
      (∫ y in Ioc (0 : ℝ) ε, ((max ε |y|) ^ (1 + k))⁻¹) +
        ∫ y in Ioi ε, ((max ε |y|) ^ (1 + k))⁻¹ := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn]
  have h_part1 : (∫ y in Ioc (0 : ℝ) ε, ((max ε |y|) ^ (1 + k))⁻¹) = ε ^ (-k) := by
    have hcongr : (∫ y in Ioc (0 : ℝ) ε, ((max ε |y|) ^ (1 + k))⁻¹) =
        ∫ _ in Ioc (0 : ℝ) ε, (ε ^ (1 + k))⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by rw [abs_of_pos hy.1, max_eq_left hy.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hε.le, sub_zero]
    calc ε * (ε ^ (1 + k))⁻¹ = ε ^ (1 : ℝ) * ε ^ (-(1 + k)) := by
          rw [Real.rpow_one, Real.rpow_neg hε.le]
      _ = ε ^ (1 + -(1 + k)) := (Real.rpow_add hε 1 (-(1 + k))).symm
      _ = ε ^ (-k) := by ring_nf
  have h_part2 : (∫ y in Ioi ε, ((max ε |y|) ^ (1 + k))⁻¹) = ε ^ (-k) / k := by
    have hcongr : (∫ y in Ioi ε, ((max ε |y|) ^ (1 + k))⁻¹) = ∫ y in Ioi ε, y ^ (-(1 + k)) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
        have hy0 := lt_trans hε hy
        rw [abs_of_pos hy0, max_eq_right hy.le, Real.rpow_neg hy0.le]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith : -(1 + k) < -1) hε]
    have h1 : -(1 + k) + 1 = -k := by ring
    rw [h1]; field_simp [hk.ne']
  rw [h_even, h_split, h_part1, h_part2]
  field_simp [hk.ne']

/-- Repaired uniform norm bound (Proposition 3.4, Eq. (10), `main.tex:346`):
for $D \in \mathcal{D}_\infty^{ext}(\lambda)$, $k > 0$, and $x \ge 0$,
$\|R_x^k(D)\|_\infty \le \frac{e(k + 1)}{\pi} \frac{\Gamma(k + 1)}{k} \|D\|_\infty$. -/
theorem rieszMeanSupNorm_le {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {k : ℝ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    rieszMeanSupNorm lam D.1 k x ≤
      (Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm := by
  have hgam_pos : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hD_nonneg : 0 ≤ D.norm := D.norm_nonneg
  refine rieszMeanSupNorm_le_of_forall D.1 k x (by positivity) fun s₀ hs₀ ↦ ?_
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [rieszMean_of_nonpos _ _ _ le_rfl, norm_zero]; positivity
  · let b : ℕ → ℂ := fun n ↦ dirichletTerm lam D.1 n s₀
    let f₀ : ℂ → ℂ := fun s ↦ D.extFun (s + s₀)
    have hs₀_pos : 0 < s₀.re := hs₀
    have hf₀_ext : HasBoundedHolomorphicExtOn lam b 0 f₀ := by
      obtain ⟨⟨hd_ext, M_ext, hM0, hM_ext⟩, σ_ext, hσ_ext0, hsum_ext⟩ :=
        D.hasBoundedHolomorphicExtOn_extFun
      refine ⟨⟨fun s hs ↦ (hd_ext (s + s₀) (by simp; linarith [show 0 < s.re from hs])).comp s
          (differentiableAt_id.add_const s₀).differentiableWithinAt
          (fun w hw ↦ by simp; linarith [show 0 < w.re from hw]),
        M_ext, hM0, fun s hs ↦ hM_ext (s + s₀) (by simp; linarith [show 0 < s.re from hs])⟩,
        σ_ext, hσ_ext0, fun s hs ↦ ?_⟩
      have heq_ps : ∀ N : ℕ, partialSum lam b N s = partialSum lam D.1 N (s + s₀) := fun N ↦ by
        simp only [partialSum_def, dirichletTerm_def, b]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
      simp_rw [heq_ps]
      exact hsum_ext (s + s₀) (by simp; linarith [show σ_ext < s.re from hs])
    have hb_in : InDInftyExt lam b := by
      obtain ⟨_, σ_ext, _, hsum_ext⟩ := id hf₀_ext
      exact ⟨⟨((σ_ext + 1 : ℝ) : ℂ), f₀ _, hsum_ext _ (by simp)⟩, f₀, hf₀_ext⟩
    let D_shift : DInftyExt lam := ⟨b, hb_in⟩
    have hD_shift_eq : EqOn D_shift.extFun f₀ rightHalfPlane :=
      (DInftyExt.eqOn_extFun D_shift hf₀_ext).symm
    have hmean_eq : rieszMean lam D.1 k x s₀ = rieszMean lam D_shift.1 k x 0 := by
      rw [rieszMean_of_pos _ _ _ hx_pos, rieszMean_of_pos _ _ _ hx_pos]
      exact Finset.sum_congr rfl fun n _ ↦ by simp [D_shift, b, dirichletTerm_def]
    rw [hmean_eq, perron_riesz_formula hlam D_shift (inv_pos.mpr hx_pos) hk hx_pos,
      verticalLineIntegral_def]
    have h_vli_le :
        ‖(1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, D_shift.extFun (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((x : ℂ) * (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
            (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))‖ ≤
          (1 / (2 * Real.pi)) * (D.norm * Real.exp 1 *
            ∫ y : ℝ, ((max (x⁻¹) |y|) ^ (1 + k))⁻¹) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hint_max := (integrable_one_div_max_rpow (inv_pos.mpr hx_pos) hk).const_mul
        (D.norm * Real.exp 1)
      have hbound_ae : ∀ᵐ y : ℝ,
          ‖D_shift.extFun (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            Complex.exp ((x : ℂ) * (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
            (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I) ^ (1 + (k : ℂ))‖ ≤
            (D.norm * Real.exp 1) * ((max (x⁻¹) |y|) ^ (1 + k))⁻¹ := by
        filter_upwards with y
        have hmem_y : ((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ rightHalfPlane := by
          simp [inv_pos.mpr hx_pos]
        have hmem_shift : (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I) + s₀ ∈ rightHalfPlane := by
          change 0 < ((((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I) + s₀).re
          simp; linarith [inv_pos.mpr hx_pos]
        rw [hD_shift_eq hmem_y, norm_div, norm_mul, Complex.norm_exp]
        have hre : ((x : ℂ) * (((x⁻¹ : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re = 1 := by
          simp [mul_inv_cancel₀ hx_pos.ne']
        rw [hre, div_eq_mul_inv]
        have hm_pos : 0 < max (x⁻¹) |y| := lt_of_lt_of_le (inv_pos.mpr hx_pos) (le_max_left _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (D.norm_extFun_apply_le hmem_shift)
            (Real.exp_pos 1).le)
          (inv_anti₀ (Real.rpow_pos_of_pos hm_pos _)
            (norm_cpow_vertical_line_ge (y := y) (inv_pos.mpr hx_pos) hk.le))
          (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      exact (norm_integral_le_of_norm_le hint_max hbound_ae).trans_eq (integral_const_mul _ _)
    have hgam_norm : ‖Complex.Gamma ((k : ℂ) + 1) / ((x ^ k : ℝ) : ℂ)‖ =
        Real.Gamma (k + 1) * x ^ (-k) := by
      have hk1 : (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_div, hk1, Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hgam_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
        div_eq_mul_inv, Real.rpow_neg hx_pos.le]
    have hint_val := integral_one_div_max_rpow_eq (inv_pos.mpr hx_pos) hk
    rw [Real.inv_rpow hx_pos.le, Real.rpow_neg hx_pos.le, inv_inv] at hint_val
    have hxk_cancel : x ^ (-k) * x ^ k = 1 := by
      rw [← Real.rpow_add hx_pos (-k) k, neg_add_cancel, Real.rpow_zero]
    rw [norm_mul, hgam_norm]
    calc Real.Gamma (k + 1) * x ^ (-k) * _
        ≤ (Real.Gamma (k + 1) * x ^ (-k)) *
            ((1 / (2 * Real.pi)) * (D.norm * Real.exp 1 *
              ∫ y : ℝ, ((max (x⁻¹) |y|) ^ (1 + k))⁻¹)) :=
          mul_le_mul_of_nonneg_left h_vli_le (by positivity)
      _ = (Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm *
            (x ^ (-k) * x ^ k) := by rw [hint_val]; field_simp [Real.pi_pos.ne', hk.ne']
      _ = (Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm := by
          rw [hxk_cancel, mul_one]

/-- **Uniform Riesz mean approximation** (Proposition 3.4, `main.tex:339–348`, `512–530`):
for $D \in \mathcal{D}_\infty^{ext}(\lambda)$, every $k > 0$, and every $\varepsilon > 0$, the
  typical
Riesz means $R_x^k(D)$ converge uniformly to $D.\mathrm{extFun}$ on $[\mathrm{Re} > \varepsilon]$
as $x \to \infty$. -/
theorem rieszMean_tendstoUniformlyOn {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam)
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    TendstoUniformlyOn (fun x s ↦ rieszMean lam D.1 k x s) D.extFun atTop
      (shiftedRightHalfPlane ε) := by
  have h_case_le1 : ∀ {k₁ : ℝ}, 0 < k₁ → k₁ ≤ 1 → ∀ {ε₁ : ℝ}, 0 < ε₁ →
      TendstoUniformlyOn (fun x s ↦ rieszMean lam D.1 k₁ x s) D.extFun atTop
        (shiftedRightHalfPlane ε₁) := by
    intro k₁ hk₁0 hk₁1 ε₁ hε₁
    let M₁ : ℝ := (Real.exp 1 * (k₁ + 1) / Real.pi) * (Real.Gamma (k₁ + 1) / k₁) * D.norm
    have hM₁_pos : 0 < M₁ + 1 := by
      have := Real.Gamma_pos_of_pos (by linarith : 0 < k₁ + 1)
      have := D.norm_nonneg
      positivity
    have hlim_le : limsup (rieszGrowthTerm lam D.1 k₁) atTop ≤ 0 :=
      limsup_rieszGrowthTerm_le_of_bound (X₀ := 0) (u := 0) (p := 0) hM₁_pos le_rfl fun x hx ↦ by
        simpa using (rieszMeanSupNorm_le hlam D hk₁0 hx).trans (by linarith)
    have habsc_lt : abscissaRieszUnif lam D.1 k₁ < ((ε₁ / 2 : ℝ) : EReal) :=
      lt_of_le_of_lt ((abscissaRieszUnif_le_limsup hlam D.1 hk₁0 hk₁1).trans hlim_le)
        (EReal.coe_lt_coe_iff.mpr (half_pos hε₁))
    obtain ⟨_, ⟨σ, rfl, h, hunif_σ⟩, hz_lt⟩ := sInf_lt_iff.mp habsc_lt
    have hunif_half : TendstoUniformlyOn (fun x s ↦ rieszMean lam D.1 k₁ x s) h atTop
        (shiftedRightHalfPlane (ε₁ / 2)) :=
      hunif_σ.mono fun s hs ↦ lt_trans (EReal.coe_lt_coe_iff.mp hz_lt) hs
    obtain ⟨_, σ_ext, _, hsum_ext⟩ := D.hasBoundedHolomorphicExtOn_extFun
    let σ₁ : ℝ := max σ_ext (ε₁ / 2) + 1
    have h_pt_eq : ∀ z ∈ shiftedRightHalfPlane σ₁, h z = D.extFun z := by
      intro z hz
      have hz_ext : z ∈ shiftedRightHalfPlane σ_ext := by
        rw [mem_shiftedRightHalfPlane]; linarith [show σ₁ < z.re from hz, le_max_left σ_ext (ε₁ /
          2)]
      have hz_half : z ∈ shiftedRightHalfPlane (ε₁ / 2) := by
        rw [mem_shiftedRightHalfPlane]; linarith [show σ₁ < z.re from hz, le_max_right σ_ext (ε₁ /
          2)]
      have hps_lim := hsum_ext z hz_ext
      have hA0_lim : Tendsto (fun t : ℝ ↦ rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t)
          atTop (𝓝 (D.extFun z)) := by
        rw [Metric.tendsto_atTop] at hps_lim ⊢
        intro δ hδ
        obtain ⟨N₀, hN₀⟩ := hps_lim δ hδ
        refine ⟨lam N₀ + 1, fun t ht ↦ ?_⟩
        obtain ⟨N, _, hN_ub, hA0_eq⟩ := rieszSum_zero_dirichletTerm_eq_partialSum hlam D.1 z
          ⟨N₀, by linarith⟩
        rw [hA0_eq]; refine hN₀ N ?_
        by_contra hlt; push Not at hlt; linarith [hN_ub N₀ hlt]
      have hmean_lim : Tendsto (fun x : ℝ ↦ rieszMean lam D.1 k₁ x z) atTop (𝓝 (D.extFun z)) := by
        rw [Metric.tendsto_atTop] at hA0_lim ⊢
        intro δ hδ
        obtain ⟨T₀, hT₀⟩ := hA0_lim (δ / 2) (half_pos hδ)
        let T₁ : ℝ := max T₀ 1
        have hT₁_pos : 0 < T₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        obtain ⟨C_ps, hCps0, hCps⟩ := partialSum_bdd_of_convergesAt ⟨D.extFun z, hps_lim⟩
        let B₁ : ℝ := max (C_ps + ‖D.extFun z‖) 1
        have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hB₁ : ∀ t : ℝ, 0 ≤ t →
            ‖rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t - D.extFun z‖ ≤ B₁ := by
          intro t _
          refine (norm_sub_le _ _).trans ((add_le_add ?_ le_rfl).trans (le_max_left _ _))
          by_cases h0 : ∀ n, ¬ lam n < t
          · rw [rieszSum_def]
            have : (Finset.range (rieszIndexBound lam t)).filter (fun n ↦ lam n < t) = ∅ := by
              ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              exact fun _ ↦ h0 n
            rw [this, Finset.sum_empty, norm_zero]; exact hCps0
          · push Not at h0
            obtain ⟨N, _, _, hA0_eq⟩ := rieszSum_zero_dirichletTerm_eq_partialSum hlam D.1 z h0
            rw [hA0_eq]; exact hCps N
        let η : ℝ := min (δ / (2 * B₁)) (1 / 2)
        have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
        have hη_half : η ≤ 1 / 2 := min_le_right _ _
        let r_x : ℝ := (1 - η) ^ k₁⁻¹
        have hr_lt1 : r_x < 1 := Real.rpow_lt_one (by linarith) (by linarith) (inv_pos.mpr hk₁0)
        refine ⟨max T₁ (T₁ / (1 - r_x)) + 1, fun x hx ↦ ?_⟩
        have hx_ge_T1 : T₁ ≤ x := by linarith [le_max_left T₁ (T₁ / (1 - r_x))]
        have hx_gt_ratio : T₁ / (1 - r_x) < x := by linarith [le_max_right T₁ (T₁ / (1 - r_x))]
        have hx_pos : 0 < x := lt_of_lt_of_le hT₁_pos hx_ge_T1
        rw [dist_eq_norm, rieszMean_eq_div_rpow D.1 k₁ hx_pos z,
          rieszSum_eq_integral_rieszSum_zero hlam _ hk₁0 hx_pos.le]
        have h_one_id : ((x ^ (-k₁) : ℝ) : ℂ) * ((k₁ : ℂ) *
            ∫ t in (0 : ℝ)..x, (((x - t) ^ (k₁ - 1) : ℝ) : ℂ)) = 1 := by
          rw [intervalIntegral.integral_ofReal,
            integral_sub_rpow_eq (by linarith : (-1 : ℝ) < k₁ - 1) le_rfl hx_pos.le le_rfl]
          simp only [sub_self, Real.zero_rpow hk₁0.ne', sub_zero, sub_add_cancel,
            Complex.ofReal_div]
          calc ((x ^ (-k₁) : ℝ) : ℂ) * ((k₁ : ℂ) * (((x ^ k₁ : ℝ) : ℂ) / (k₁ : ℂ)))
              = (((x ^ (-k₁) : ℝ) : ℂ) * ((x ^ k₁ : ℝ) : ℂ)) * ((k₁ : ℂ) / (k₁ : ℂ)) := by ring
            _ = 1 := by
              rw [← Complex.ofReal_mul, ← Real.rpow_add hx_pos (-k₁) k₁, neg_add_cancel,
                Real.rpow_zero, Complex.ofReal_one, div_self (Complex.ofReal_ne_zero.mpr hk₁0.ne'),
                mul_one]
        have h0 := (intervalIntegrable_and_norm_sub_rpow_mul_rieszSum_zero hlam
          (fun n ↦ dirichletTerm lam D.1 n z) 0 (B := B₁ + ‖D.extFun z‖) hk₁0 le_rfl hx_pos.le
            le_rfl
          fun t ht ↦ by
            rw [sub_zero]
            have htri := norm_sub_le
              (rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t - D.extFun z) (-D.extFun z)
            simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
            linarith [hB₁ t ht.1.le]).1
        obtain ⟨ha, hna⟩ := intervalIntegrable_and_norm_sub_rpow_mul_rieszSum_zero hlam
          (fun n ↦ dirichletTerm lam D.1 n z) (D.extFun z) hk₁0 le_rfl hT₁_pos.le hx_ge_T1
          fun t ht ↦ hB₁ t ht.1.le
        obtain ⟨hb, hnb⟩ := intervalIntegrable_and_norm_sub_rpow_mul_rieszSum_zero hlam
          (fun n ↦ dirichletTerm lam D.1 n z) (D.extFun z) hk₁0 hT₁_pos.le hx_ge_T1 le_rfl
          fun t ht ↦
            (dist_eq_norm (rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t)
              (D.extFun z) ▸ hT₀ t ((le_max_left T₀ 1).trans ht.1.le)).le
        have hdiff_eq : ((x ^ (-k₁) : ℝ) : ℂ) * ((k₁ : ℂ) * ∫ t in (0 : ℝ)..x,
              (((x - t) ^ (k₁ - 1) : ℝ) : ℂ) *
                rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t) - D.extFun z =
            ((x ^ (-k₁) : ℝ) : ℂ) * ((k₁ : ℂ) * ∫ t in (0 : ℝ)..x,
              (((x - t) ^ (k₁ - 1) : ℝ) : ℂ) *
                (rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t - D.extFun z)) := by
          have h2 : IntervalIntegrable (fun t : ℝ ↦
              (((x - t) ^ (k₁ - 1) : ℝ) : ℂ) * D.extFun z) volume 0 x :=
            (intervalIntegrable_ofReal_sub_rpow (by linarith : (-1 : ℝ) < k₁ - 1)
              le_rfl hx_pos.le le_rfl).mul_const _
          have hsub_fn : (fun t : ℝ ↦ (((x - t) ^ (k₁ - 1) : ℝ) : ℂ) *
              (rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t - D.extFun z)) =
              fun t : ℝ ↦ (((x - t) ^ (k₁ - 1) : ℝ) : ℂ) *
                rieszSum lam (fun n ↦ dirichletTerm lam D.1 n z) 0 t -
                (((x - t) ^ (k₁ - 1) : ℝ) : ℂ) * D.extFun z := by ext t; ring
          rw [hsub_fn, intervalIntegral.integral_sub (by simpa using h0) h2,
            intervalIntegral.integral_mul_const, mul_sub, mul_sub]
          congr 1
          calc D.extFun z = 1 * D.extFun z := (one_mul _).symm
            _ = _ := by rw [← h_one_id]; ring
        rw [hdiff_eq, ← intervalIntegral.integral_add_adjacent_intervals ha hb,
          norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _), Real.norm_of_nonneg hk₁0.le]
        have hxk1 : x ^ (-k₁) * x ^ k₁ = 1 := by
          rw [← Real.rpow_add hx_pos (-k₁) k₁, neg_add_cancel, Real.rpow_zero]
        have hxk2 : x ^ (-k₁) * (x - T₁) ^ k₁ = (1 - T₁ / x) ^ k₁ := by
          have h1 : 1 - T₁ / x = x⁻¹ * (x - T₁) := by field_simp [hx_pos.ne']
          rw [h1, Real.mul_rpow (inv_nonneg.mpr hx_pos.le) (sub_nonneg.mpr hx_ge_T1),
            Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le]
        have hrk_lt : 1 - η < (1 - T₁ / x) ^ k₁ := by
          have h1r : 0 < 1 - r_x := sub_pos.mpr hr_lt1
          have hTx : T₁ / x < 1 - r_x := by
            rw [div_lt_iff₀ hx_pos]; nlinarith [(div_lt_iff₀ h1r).mp hx_gt_ratio]
          have hrk : r_x ^ k₁ = 1 - η := by
            dsimp [r_x]; rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hk₁0.ne', Real.rpow_one]
          rw [← hrk]; exact Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) (by linarith) hk₁0
        have ha_lt : x ^ (-k₁) * (k₁ * (B₁ * (((x - 0) ^ k₁ - (x - T₁) ^ k₁) / k₁))) < δ / 2 := by
          rw [sub_zero]
          calc _ = B₁ * (x ^ (-k₁) * x ^ k₁ - x ^ (-k₁) * (x - T₁) ^ k₁) := by field_simp [hk₁0.ne']
            _ = B₁ * (1 - (1 - T₁ / x) ^ k₁) := by rw [hxk1, hxk2]
            _ < B₁ * η := by nlinarith
            _ ≤ B₁ * (δ / (2 * B₁)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hB₁_pos.le
            _ = δ / 2 := by field_simp [hB₁_pos.ne']
        have hb_le :
            x ^ (-k₁) * (k₁ * ((δ / 2) * (((x - T₁) ^ k₁ - (x - x) ^ k₁) / k₁))) ≤ δ / 2 := by
          simp only [sub_self, Real.zero_rpow hk₁0.ne', sub_zero]
          have hle_xk : (x - T₁) ^ k₁ ≤ x ^ k₁ :=
            Real.rpow_le_rpow (sub_nonneg.mpr hx_ge_T1) (by linarith) hk₁0.le
          calc _ = (δ / 2) * (x ^ (-k₁) * (x - T₁) ^ k₁) := by field_simp [hk₁0.ne']
            _ ≤ (δ / 2) * (x ^ (-k₁) * x ^ k₁) := by gcongr
            _ = δ / 2 := by rw [hxk1, mul_one]
        calc x ^ (-k₁) * (k₁ * ‖_ + _‖)
            ≤ x ^ (-k₁) * (k₁ * (B₁ * (((x - 0) ^ k₁ - (x - T₁) ^ k₁) / k₁) +
                (δ / 2) * (((x - T₁) ^ k₁ - (x - x) ^ k₁) / k₁))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((norm_add_le _ _).trans (add_le_add hna hnb)) hk₁0.le)
                (Real.rpow_nonneg hx_pos.le _)
          _ = x ^ (-k₁) * (k₁ * (B₁ * (((x - 0) ^ k₁ - (x - T₁) ^ k₁) / k₁))) +
                x ^ (-k₁) * (k₁ * ((δ / 2) * (((x - T₁) ^ k₁ - (x - x) ^ k₁) / k₁))) := by ring
          _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le ha_lt hb_le
          _ = δ := add_halves δ
      exact tendsto_nhds_unique (hunif_half.tendstoLocallyUniformlyOn.tendsto_at hz_half) hmean_lim
    have h_eqon : EqOn h D.extFun (shiftedRightHalfPlane (ε₁ / 2)) := by
      let z₀ : ℂ := ((σ₁ + 1 : ℝ) : ℂ)
      have hnhds : shiftedRightHalfPlane σ₁ ∈ 𝓝 z₀ :=
        (isOpen_shiftedRightHalfPlane σ₁).mem_nhds (by simp [z₀])
      have hfreq : ∃ᶠ z in 𝓝[≠] z₀, h z = D.extFun z :=
        (Filter.Eventually.frequently (nhdsWithin_le_nhds hnhds)).mono fun z hz ↦ h_pt_eq z hz
      exact ((TendstoLocallyUniformlyOn.differentiableOn hunif_half.tendstoLocallyUniformlyOn
        (Eventually.of_forall fun x ↦ (differentiable_rieszMean lam D.1 k₁ x).differentiableOn)
        (isOpen_shiftedRightHalfPlane (ε₁ / 2))).analyticOnNhd
          (isOpen_shiftedRightHalfPlane (ε₁ / 2))).eqOn_of_preconnected_of_frequently_eq
        ((D.isBoundedHolomorphicOn_extFun.1.mono fun s hs ↦
          lt_trans (half_pos hε₁) hs).analyticOnNhd (isOpen_shiftedRightHalfPlane (ε₁ / 2)))
        (isPreconnected_shiftedRightHalfPlane (ε₁ / 2))
        (by rw [mem_shiftedRightHalfPlane]; simp only [z₀, σ₁, Complex.ofReal_re]
            linarith [le_max_right σ_ext (ε₁ / 2)])
        hfreq
    exact (hunif_half.congr_right fun s hs ↦ h_eqon hs).mono fun s hs ↦ by
      rw [mem_shiftedRightHalfPlane] at hs ⊢; linarith [half_pos hε₁]
  rcases le_or_gt k 1 with hk1 | hk_gt1
  · exact h_case_le1 hk hk1 hε
  · let l : ℕ := ⌈k⌉₊ - 1
    have hceil_ge2 : 2 ≤ ⌈k⌉₊ := by
      by_contra hlt; push Not at hlt
      have h1 : (⌈k⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      linarith [Nat.le_ceil k]
    have hl_ge1 : 1 ≤ l := by omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hl_ge1
    let k' : ℝ := k - (l : ℝ)
    have hcast_l : (l : ℝ) = (⌈k⌉₊ : ℝ) - 1 := by
      dsimp [l]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hk'_pos : 0 < k' := by dsimp [k']; linarith [Nat.ceil_lt_add_one hk.le]
    have hk'_le1 : k' ≤ 1 := by dsimp [k']; linarith [Nat.le_ceil k]
    have hk_eq_add : k' + (l : ℝ) = k := by dsimp [k']; ring
    have hunif_k' := h_case_le1 hk'_pos hk'_le1 hε
    let C_beta : ℝ := Real.Gamma (k + 1) / (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ))
    have hgam_k : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hgam_k' : 0 < Real.Gamma (k' + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hgam_l : 0 < Real.Gamma (l : ℝ) := Real.Gamma_pos_of_pos hl_pos
    have hC_pos : 0 < C_beta := by positivity
    let M_k' : ℝ := (Real.exp 1 * (k' + 1) / Real.pi) * (Real.Gamma (k' + 1) / k') * D.norm
    have hMk'_nonneg : 0 ≤ M_k' := by have := D.norm_nonneg; positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif_k' ⊢
    intro δ hδ
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hunif_k' (δ / 2) (half_pos hδ))
    let X₁ : ℝ := max X₀ 1
    have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let K_init : ℝ := C_beta * (M_k' + D.norm) * X₁ ^ (k' + 1)
    refine eventually_atTop.mpr
      ⟨max (X₁ + 1) ((K_init / (δ / 2)) ^ (k' + 1)⁻¹ + 1), fun x hx s hs ↦ ?_⟩
    have hx_gt_X1 : X₁ < x := by linarith [le_max_left (X₁ + 1) ((K_init / (δ / 2)) ^ (k' + 1)⁻¹ +
      1)]
    have hx_pos : 0 < x := lt_trans hX₁_pos hx_gt_X1
    have hs0 : s ∈ rightHalfPlane := lt_trans hε hs
    rw [dist_eq_norm, norm_sub_rev]
    have h_beta_id := beta_integral_rpow_identity hk'_pos hl_pos hx_pos
    rw [hk_eq_add] at h_beta_id
    have hxk : x ^ (-k) * x ^ k = 1 := by
      rw [← Real.rpow_add hx_pos (-k) k, neg_add_cancel, Real.rpow_zero]
    have hC_prod : C_beta * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1)) = 1 :=
      by
      dsimp [C_beta]; field_simp [hgam_k.ne', hgam_k'.ne', hgam_l.ne']
    have h_one_id : ((C_beta : ℝ) : ℂ) * ((x ^ (-k) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..x, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) = 1 := by
      rw [intervalIntegral.integral_ofReal, h_beta_id, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hval : C_beta * x ^ (-k) *
          (x ^ k * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1))) = 1 := by
        calc _ = (C_beta * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1))) *
              (x ^ (-k) * x ^ k) := by ring
          _ = 1 := by rw [hC_prod, hxk, mul_one]
      rw [hval, Complex.ofReal_one]
    have h_ker_real_int : IntervalIntegrable
        (fun t : ℝ ↦ t ^ k' * (x - t) ^ ((l : ℝ) - 1)) volume 0 x :=
      (intervalIntegrable_sub_rpow_of_le (x := x) (by linarith : (-1 : ℝ) < (l : ℝ) - 1)
        le_rfl hx_pos.le le_rfl).continuousOn_mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr hk'_pos.le).continuousOn)
    have hker_int : IntervalIntegrable
        (fun t : ℝ ↦ (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ))) volume 0 x := by
      have h' : IntervalIntegrable
          (fun t : ℝ ↦ (t ^ k' * (x - t) ^ ((l : ℝ) - 1)) • (1 : ℂ)) volume 0 x :=
        ⟨h_ker_real_int.1.smul_const (1 : ℂ), h_ker_real_int.2.smul_const (1 : ℂ)⟩
      exact h'.congr fun _ _ ↦ by simp [Complex.real_smul]
    have hmeas_mean : AEStronglyMeasurable (fun t : ℝ ↦ rieszMean lam D.1 k' t s)
        (volume.restrict (uIoc (0 : ℝ) x)) := by
      have hmeas_eq : volume.restrict (uIoc (0 : ℝ) x) = volume.restrict (Ioo (0 : ℝ) x) := by
        rw [uIoc_of_le hx_pos.le]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hmeas_eq]
      refine AEStronglyMeasurable.congr ?_ ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ (rieszMean_eq_div_rpow D.1 k' ht.1 s).symm))
      refine (ContinuousOn.aestronglyMeasurable (fun t (ht : t ∈ Ioo (0 : ℝ) x) ↦
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_id.rpow_const (Or.inl ht.1.ne'))).continuousWithinAt)
        isOpen_Ioo.measurableSet).mul
        (aestronglyMeasurable_rieszSum hlam (fun n ↦ dirichletTerm lam D.1 n s) k').restrict
    have hmean_le_Mk' : ∀ t : ℝ, 0 ≤ t → ‖rieszMean lam D.1 k' t s‖ ≤ M_k' := fun t ht0 ↦
      (norm_rieszMean_apply_le_supNorm hlam D.1 hk'_pos.le t hs0).trans
        (rieszMeanSupNorm_le hlam D hk'_pos ht0)
    have hint1 : IntervalIntegrable (fun t : ℝ ↦
        (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) * rieszMean lam D.1 k' t s) volume 0 x := by
      refine (hker_int.norm.const_mul M_k').mono_fun'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (by rw [uIoc_of_le hx_pos.le]; exact h_ker_real_int.1.1)).mul hmeas_mean) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hx_pos.le] at ht; rw [norm_mul, mul_comm M_k']
      exact mul_le_mul_of_nonneg_left (hmean_le_Mk' t ht.1.le) (norm_nonneg _)
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦
        (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
          (rieszMean lam D.1 k' t s - D.extFun s)) volume 0 x :=
      (hint1.sub (hker_int.mul_const _)).congr fun _ _ ↦ by ring
    have h_conv := rieszSum_beta_conv hlam (fun n ↦ dirichletTerm lam D.1 n s) hk'_pos hl_pos
      hx_pos.le
    rw [hk_eq_add] at h_conv
    have h_diff_eq : rieszMean lam D.1 k x s - D.extFun s =
        ((C_beta : ℝ) : ℂ) * ((x ^ (-k) : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..x, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
            (rieszMean lam D.1 k' t s - D.extFun s) := by
      have h1 := congr_arg (fun z : ℂ ↦ ((C_beta : ℝ) : ℂ) * z) h_conv
      have hC_inv : ((C_beta : ℝ) : ℂ) *
          (((Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, hC_prod, Complex.ofReal_one]
      rw [← mul_assoc, hC_inv, one_mul] at h1
      have hcongr : (∫ t in (0 : ℝ)..x,
          rieszSum lam (fun n ↦ dirichletTerm lam D.1 n s) k' t *
            (((x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) =
          ∫ t in (0 : ℝ)..x,
            (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) * rieszMean lam D.1 k' t s := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hx_pos.le] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [rieszSum_of_nonpos hlam _ _ le_rfl]
        · rw [rieszMean_eq_div_rpow D.1 k' ht_pos s]
          have htk : (((t ^ k' : ℝ) : ℂ)) * (((t ^ (-k') : ℝ) : ℂ)) = 1 := by
            rw [← Complex.ofReal_mul, ← Real.rpow_add ht_pos k' (-k'), add_neg_cancel,
              Real.rpow_zero, Complex.ofReal_one]
          push_cast; calc _ = ((((t ^ k' : ℝ) : ℂ)) * (((t ^ (-k') : ℝ) : ℂ))) * _ := by rw [htk,
            one_mul]
            _ = _ := by ring
      rw [rieszMean_eq_div_rpow D.1 k hx_pos s, h1, hcongr]
      have hsub_fn : (fun t : ℝ ↦ (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
          (rieszMean lam D.1 k' t s - D.extFun s)) = fun t : ℝ ↦
          (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) * rieszMean lam D.1 k' t s -
            (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) * D.extFun s := by ext t; ring
      rw [hsub_fn, intervalIntegral.integral_sub hint1 (hker_int.mul_const _),
        intervalIntegral.integral_mul_const, mul_sub]
      calc ((x ^ (-k) : ℝ) : ℂ) * (((C_beta : ℝ) : ℂ) *
              ∫ t in (0 : ℝ)..x, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
                rieszMean lam D.1 k' t s) - D.extFun s
          = ((C_beta : ℝ) : ℂ) * ((x ^ (-k) : ℝ) : ℂ) *
              (∫ t in (0 : ℝ)..x, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
                rieszMean lam D.1 k' t s) -
            (((C_beta : ℝ) : ℂ) * ((x ^ (-k) : ℝ) : ℂ) *
              ∫ t in (0 : ℝ)..x, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ))) * D.extFun s := by
            rw [h_one_id, one_mul]; ring
        _ = _ := by ring
    have h_unif_diff : ∀ t : ℝ, 0 ≤ t → ‖rieszMean lam D.1 k' t s - D.extFun s‖ ≤ M_k' + D.norm :=
      fun t ht0 ↦ (norm_sub_le _ _).trans (add_le_add (hmean_le_Mk' t ht0) (D.norm_extFun_apply_le
        hs0))
    have hint_part1 : ‖∫ t in (0 : ℝ)..X₁, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
        (rieszMean lam D.1 k' t s - D.extFun s)‖ ≤
        (M_k' + D.norm) * X₁ ^ (k' + 1) * x ^ ((l : ℝ) - 1) := by
      have hl1_nonneg : 0 ≤ (l : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge1
        linarith
      calc _ ≤ ∫ _ in (0 : ℝ)..X₁, (M_k' + D.norm) * X₁ ^ k' * x ^ ((l : ℝ) - 1) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hX₁_pos.le ?_
              intervalIntegrable_const
            filter_upwards with t ht
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
                (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hx_gt_X1.le)) _))]
            calc _ ≤ (X₁ ^ k' * x ^ ((l : ℝ) - 1)) * (M_k' + D.norm) :=
                  mul_le_mul (mul_le_mul (Real.rpow_le_rpow ht.1.le ht.2 hk'_pos.le)
                    (Real.rpow_le_rpow (sub_nonneg.mpr (ht.2.trans hx_gt_X1.le))
                      (by linarith [ht.1]) hl1_nonneg)
                    (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hx_gt_X1.le)) _)
                    (Real.rpow_nonneg hX₁_pos.le _)) (h_unif_diff t ht.1.le)
                    (norm_nonneg _) (by positivity)
              _ = _ := by ring
        _ = (M_k' + D.norm) * (X₁ ^ k' * X₁) * x ^ ((l : ℝ) - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        _ = (M_k' + D.norm) * X₁ ^ (k' + 1) * x ^ ((l : ℝ) - 1) := by
            rw [Real.rpow_add hX₁_pos k' 1, Real.rpow_one]
    have hint_part2 : ‖∫ t in X₁..x, (((t ^ k' * (x - t) ^ ((l : ℝ) - 1) : ℝ) : ℂ)) *
        (rieszMean lam D.1 k' t s - D.extFun s)‖ ≤
        (δ / 2) * (x ^ k * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1))) := by
      have hsub1 := h_ker_real_int.mono_set (by
        rw [uIcc_of_le hX₁_pos.le, uIcc_of_le hx_pos.le]; exact Icc_subset_Icc le_rfl hx_gt_X1.le)
      have hsub2 := h_ker_real_int.mono_set (by
        rw [uIcc_of_le hx_gt_X1.le, uIcc_of_le hx_pos.le]; exact Icc_subset_Icc hX₁_pos.le le_rfl)
      have hnonneg1 : 0 ≤ ∫ t in (0 : ℝ)..X₁, t ^ k' * (x - t) ^ ((l : ℝ) - 1) :=
        intervalIntegral.integral_nonneg hX₁_pos.le fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1 _)
          (Real.rpow_nonneg (sub_nonneg.mpr (ht.2.trans hx_gt_X1.le)) _)
      calc _ ≤ ∫ t in X₁..x, (δ / 2) * (t ^ k' * (x - t) ^ ((l : ℝ) - 1)) := by
            refine intervalIntegral.norm_integral_le_of_norm_le hx_gt_X1.le ?_ (hsub2.const_mul _)
            filter_upwards with t ht
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hX₁_pos.le.trans ht.1.le) _)
                (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)), mul_comm (δ / 2)]
            have hd_t : ‖rieszMean lam D.1 k' t s - D.extFun s‖ ≤ δ / 2 := by
              have := hX₀ t ((le_max_left X₀ 1).trans ht.1.le) s hs
              rw [dist_eq_norm, norm_sub_rev] at this; exact this.le
            exact mul_le_mul_of_nonneg_left hd_t (mul_nonneg
              (Real.rpow_nonneg (hX₁_pos.le.trans ht.1.le) _) (Real.rpow_nonneg (sub_nonneg.mpr
                ht.2) _))
        _ = (δ / 2) * ∫ t in X₁..x, t ^ k' * (x - t) ^ ((l : ℝ) - 1) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (δ / 2) * ∫ t in (0 : ℝ)..x, t ^ k' * (x - t) ^ ((l : ℝ) - 1) := by
            rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]; gcongr; linarith
        _ = _ := by rw [h_beta_id]
    have hint_diff1 := hint_diff.mono_set (by
      rw [uIcc_of_le hX₁_pos.le, uIcc_of_le hx_pos.le]; exact Icc_subset_Icc le_rfl hx_gt_X1.le)
    have hint_diff2 := hint_diff.mono_set (by
      rw [uIcc_of_le hx_gt_X1.le, uIcc_of_le hx_pos.le]; exact Icc_subset_Icc hX₁_pos.le le_rfl)
    rw [h_diff_eq, ← intervalIntegral.integral_add_adjacent_intervals hint_diff1 hint_diff2,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hC_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have h_t1 : C_beta * x ^ (-k) * ((M_k' + D.norm) * X₁ ^ (k' + 1) * x ^ ((l : ℝ) - 1)) < δ / 2
      := by
      have hexp_eq : x ^ (-k) * x ^ ((l : ℝ) - 1) = x ^ (-(k' + 1)) := by
        rw [← Real.rpow_add hx_pos (-k) ((l : ℝ) - 1)]; congr 1; dsimp [k']; ring
      have hK_nonneg : 0 ≤ K_init :=
        mul_nonneg (mul_nonneg hC_pos.le (add_nonneg hMk'_nonneg D.norm_nonneg))
          (Real.rpow_nonneg hX₁_pos.le _)
      have hx_pow : K_init / (δ / 2) < x ^ (k' + 1) := by
        have hx_gt : (K_init / (δ / 2)) ^ (k' + 1)⁻¹ < x := by
          linarith [le_max_right (X₁ + 1) ((K_init / (δ / 2)) ^ (k' + 1)⁻¹ + 1)]
        have hbase_nn : 0 ≤ K_init / (δ / 2) := div_nonneg hK_nonneg (half_pos hδ).le
        have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hx_gt (add_pos hk'_pos
          zero_lt_one)
        rwa [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ (add_pos hk'_pos zero_lt_one).ne',
          Real.rpow_one] at hrp
      calc _ = K_init * (x ^ (-k) * x ^ ((l : ℝ) - 1)) := by dsimp [K_init]; ring
        _ = K_init / x ^ (k' + 1) := by rw [hexp_eq, Real.rpow_neg hx_pos.le, div_eq_mul_inv]
        _ < δ / 2 := by
            rw [div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos _)]
            linarith [(div_lt_iff₀ (half_pos hδ)).mp hx_pow]
    have h_t2 : C_beta * x ^ (-k) *
        ((δ / 2) * (x ^ k * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1)))) =
        δ / 2 := by
      calc _ = (δ / 2) * (x ^ (-k) * x ^ k) *
            (C_beta * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1))) := by ring
        _ = δ / 2 := by rw [hxk, hC_prod]; ring
    calc C_beta * x ^ (-k) * ‖_ + _‖
        ≤ C_beta * x ^ (-k) * ((M_k' + D.norm) * X₁ ^ (k' + 1) * x ^ ((l : ℝ) - 1) +
            (δ / 2) * (x ^ k * (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1)))) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hint_part1 hint_part2))
            (mul_pos hC_pos (Real.rpow_pos_of_pos hx_pos _)).le
      _ = C_beta * x ^ (-k) * ((M_k' + D.norm) * X₁ ^ (k' + 1) * x ^ ((l : ℝ) - 1)) +
            C_beta * x ^ (-k) * ((δ / 2) * (x ^ k *
              (Real.Gamma (k' + 1) * Real.Gamma (l : ℝ) / Real.Gamma (k + 1)))) := by ring
      _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le h_t1 h_t2.le
      _ = δ := add_halves δ

end Papers.arxiv_1812_04925
