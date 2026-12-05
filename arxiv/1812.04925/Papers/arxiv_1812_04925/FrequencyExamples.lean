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

public import Papers.arxiv_1812_04925.LinearIndependentFreq

import Mathlib.Analysis.PSeries

/-!
# Bohr's Exponent, Gap Conditions, and Separating Frequency Examples

Formalization of the geometric properties of Bohr's exponent $L(\lambda)$ (Eq. (25),
`main.tex:569–580`), Remark 4.1 separating $(BC)$, $(LC)$, and `$L(\lambda) < \infty$`
(`main.tex:581–597, 752`), the implication `Eq. (26) ⇒ (LC)` (`main.tex:643`), and the
separating frequencies $\lambda_n = \sqrt{\log(n+1)}$, $\lambda_n = \log(n+1)$, and
$\mathbb{Q}$-linearly independent $\lambda$ with $L(\lambda) = \infty$ (`main.tex:591, 643, 752`)
of Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series* (`arXiv:1812.04925v1`).

## Main declarations

- `bohrExponent_nonneg`, `summable_exp_neg_mul_of_bohrExponent_lt`,
  `abscissaAbsConv_le_bohrExponent_of_bdd_coeff`, `abscissaConv_one_eq_bohrExponent`,
  `abscissaAbsConv_one_eq_bohrExponent`, `abscissaAbsConv_le_of_convergesAt`
- `satisfiesLandauCondition_of_satisfiesPolyGapCondition`
- `lamLCNotBC`, `isFrequency_lamLCNotBC`, `bohrExponent_lamLCNotBC`,
  `satisfiesLandauCondition_lamLCNotBC`, `not_satisfiesBohrCondition_lamLCNotBC`
- `lamFinNotLC`, `isFrequency_lamFinNotLC`, `bohrExponent_lamFinNotLC`,
  `not_satisfiesLandauCondition_lamFinNotLC`, `not_satisfiesBohrCondition_lamFinNotLC`
- `lamSqrtLog`, `isFrequency_lamSqrtLog`, `satisfiesPolyGapCondition_lamSqrtLog`,
  `satisfiesLandauCondition_lamSqrtLog`, `bohrExponent_lamSqrtLog`,
  `not_satisfiesBohrCondition_lamSqrtLog`
- `bohrExponent_lamLog`, `satisfiesBohrCondition_lamLog`,
  `hasBohrProperty_lamLog`, `norm_partialSumOp_lamLog_le`,
  `exists_linearIndependent_bohrExponent_eq_top`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v1`), Section 1 (Bohr's theorem, qualitative and quantitative
  versions / Eq. (1), lines 119–126), Section 4 (Eq. (25), lines 569–580; Remark 4.1, lines
  581–597; Eq. (26), lines 640–643), and Section 5 (Theorem 5.1 non-necessity examples,
  line 752).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology

private lemma bohrExponent_eq (lam : ℕ → ℝ) :
    bohrExponent lam = limsup (bohrExponentTerm lam) atTop := rfl

private lemma bohrExponentTerm_eq (lam : ℕ → ℝ) (N : ℕ) :
    bohrExponentTerm lam N =
      if lam N ≤ 0 then ⊥ else ((Real.log ((N : ℝ) + 1) / lam N : ℝ) : EReal) := rfl

private lemma abscissaConv_le_abscissaAbsConv_of_freq {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) : abscissaConv lam a ≤ abscissaAbsConv lam a :=
  (abscissaConv_le_abscissaBounded lam a).trans
    ((abscissaBounded_le_abscissaUnifConv hlam a).trans
      (abscissaUnifConv_le_abscissaAbsConv hlam a))

/-! ### Properties of Bohr's exponent $L(\lambda)$ (`main.tex:569–580`) -/

/-- Bohr's frequency exponent $L(\lambda) = \limsup_{N \to \infty} \frac{\log(N+1)}{\lambda_N}$
is always nonnegative (`0 ≤ bohrExponent lam`). -/
theorem bohrExponent_nonneg {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    0 ≤ bohrExponent lam := by
  rw [bohrExponent_eq]
  refine le_limsup_of_frequently_le' (Filter.Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hlam_pos : 0 < lam n := hlam.pos_of_pos hn
  rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos)]
  exact EReal.coe_nonneg.mpr (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n))
    hlam_pos.le)

/-- For every $\sigma \in \mathbb{R}$ with $L(\lambda) < \sigma$, the exponential series
$\sum_{n=0}^\infty e^{-\sigma \lambda_n}$ is summable (`main.tex:576`). -/
theorem summable_exp_neg_mul_of_bohrExponent_lt {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {σ : ℝ} (hσ : bohrExponent lam < (σ : EReal)) :
    Summable (fun n : ℕ ↦ Real.exp (-σ * lam n)) := by
  have hσ_pos : 0 < σ := EReal.coe_pos.mp ((bohrExponent_nonneg hlam).trans_lt hσ)
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hσ
  have hr_pos : 0 < r := EReal.coe_pos.mp ((bohrExponent_nonneg hlam).trans_lt hr_gt)
  rw [bohrExponent_eq] at hr_gt
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (eventually_lt_of_limsup_lt hr_gt)
  let K : ℕ := max N₀ 1
  have h_le : ∀ n ≥ K, Real.exp (-σ * lam n) ≤ ((n : ℝ) + 1) ^ (-(σ / r)) := by
    intro n hn
    have hlam_pos : 0 < lam n := hlam.pos_of_pos ((le_max_right N₀ 1).trans hn)
    have hterm := hN₀ n ((le_max_left N₀ 1).trans hn)
    rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos)] at hterm
    have hlog : Real.log ((n : ℝ) + 1) / lam n < r := EReal.coe_lt_coe_iff.mp hterm
    have hmul : Real.log ((n : ℝ) + 1) / r < lam n := (div_lt_iff₀ hr_pos).mpr
      (((div_lt_iff₀ hlam_pos).mp hlog).trans_eq (mul_comm _ _))
    calc Real.exp (-σ * lam n) ≤ Real.exp (-σ * (Real.log ((n : ℝ) + 1) / r)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmul.le (by linarith))
      _ = Real.exp ((-(σ / r)) * Real.log ((n : ℝ) + 1)) := by ring_nf
      _ = ((n : ℝ) + 1) ^ (-(σ / r)) := by
          rw [mul_comm, Real.rpow_def_of_pos (by positivity)]
  have hp_gt : 1 < σ / r := (one_lt_div hr_pos).mpr (EReal.coe_lt_coe_iff.mp hr_lt)
  have hsum_p : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(σ / r))) := by
    have hp := Real.summable_nat_rpow_inv.mpr hp_gt
    have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (σ / r))⁻¹) :=
      hp.comp_injective Nat.succ_injective
    refine h1.congr fun n ↦ ?_
    rw [← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]
  refine (summable_nat_add_iff K).mp ?_
  exact Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _)
    (fun k ↦ h_le (k + K) (Nat.le_add_left K k))
    ((summable_nat_add_iff K).mpr hsum_p)

/-- For any $\lambda$-Dirichlet series $D = \sum a_n e^{-\lambda_n s}$ with uniformly bounded
coefficients, $\sigma_a(D) \le L(\lambda)$ (`main.tex:576, 714`). -/
theorem abscissaAbsConv_le_bohrExponent_of_bdd_coeff {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {C : ℝ} (hC : ∀ n : ℕ, ‖a n‖ ≤ C) :
    abscissaAbsConv lam a ≤ bohrExponent lam := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := EReal.exists_between_coe_real hr
  have hsum_exp : Summable (fun n : ℕ ↦ Real.exp (-σ * lam n)) :=
    summable_exp_neg_mul_of_bohrExponent_lt hlam hσ_gt
  have hC0 : 0 ≤ C := (norm_nonneg (a 0)).trans (hC 0)
  have habs : AbsConvergesOnRightHalfPlane lam a σ := fun z hz ↦ by
    have hz_gt : σ < z.re := mem_shiftedRightHalfPlane.mp hz
    refine (hsum_exp.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [norm_dirichletTerm]
    calc ‖a n‖ * Real.exp (-lam n * z.re)
        ≤ C * Real.exp (-lam n * z.re) := mul_le_mul_of_nonneg_right (hC n) (Real.exp_nonneg _)
      _ ≤ C * Real.exp (-σ * lam n) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg n])) hC0
  exact (sInf_le (s := {x : EReal | ∃ σ' : ℝ, x = (σ' : EReal) ∧
    AbsConvergesOnRightHalfPlane lam a σ'}) ⟨σ, rfl, habs⟩).trans hσ_lt.le

/-- **Bohr's geometric formula for $L(\lambda)$ (`main.tex:577`)**:
$L(\lambda) = \sigma_c\left(\sum_{n=0}^\infty e^{-\lambda_n s}\right)$. -/
theorem abscissaConv_one_eq_bohrExponent {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    abscissaConv lam (fun _ ↦ (1 : ℂ)) = bohrExponent lam := by
  refine le_antisymm
    ((abscissaConv_le_abscissaAbsConv_of_freq hlam _).trans
      (abscissaAbsConv_le_bohrExponent_of_bdd_coeff hlam _ (C := 1) fun _ ↦ by simp)) ?_
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  obtain ⟨σ, hσ_gt, hσ_lt⟩ := EReal.exists_between_coe_real hr
  obtain ⟨x, ⟨σ', rfl, hconv⟩, hx_lt⟩ := sInf_lt_iff.mp hσ_gt
  have hconv_s : ConvergesAt lam (fun _ ↦ (1 : ℂ)) (σ : ℂ) :=
    hconv (σ : ℂ) (mem_shiftedRightHalfPlane.mpr (by
      simpa using EReal.coe_lt_coe_iff.mp hx_lt))
  have hterm_lim : Tendsto (fun N : ℕ ↦ partialSum lam (fun _ ↦ (1 : ℂ)) (N + 1) (σ : ℂ) -
      partialSum lam (fun _ ↦ (1 : ℂ)) N (σ : ℂ)) atTop (𝓝 0) := by
    have hL := hconv_s.tendsto_partialSum
    simpa using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hσ_pos : 0 < σ := by
    by_contra hle
    push Not at hle
    have hge1 : ∀ N : ℕ, 1 ≤ ‖partialSum lam (fun _ ↦ (1 : ℂ)) (N + 1) (σ : ℂ) -
        partialSum lam (fun _ ↦ (1 : ℂ)) N (σ : ℂ)‖ := fun N ↦ by
      have hdiff : partialSum lam (fun _ ↦ (1 : ℂ)) (N + 1) (σ : ℂ) -
          partialSum lam (fun _ ↦ (1 : ℂ)) N (σ : ℂ) =
          dirichletTerm lam (fun _ ↦ (1 : ℂ)) (N + 1) (σ : ℂ) := by
        simp [partialSum_def, dirichletTerm_def, Finset.sum_range_succ]
      rw [hdiff, norm_dirichletTerm]
      have hnonneg : 0 ≤ -lam (N + 1) * (σ : ℂ).re := by
        have h1 : (σ : ℂ).re = σ := rfl
        rw [h1]; nlinarith [hlam.nonneg (N + 1)]
      simpa using Real.one_le_exp hnonneg
    have hlim_ge : (1 : ℝ) ≤ 0 :=
      ge_of_tendsto (by simpa using hterm_lim.norm) (Filter.Eventually.of_forall hge1)
    norm_num at hlim_ge
  obtain ⟨M, hM⟩ := hconv_s.tendsto_partialSum.cauchySeq.isBounded_range.subset_closedBall 0
  let C : ℝ := max M 1
  have hC_pos : 0 < C := by positivity
  have hps_le : ∀ N : ℕ, ((N : ℝ) + 1) * Real.exp (-lam N * σ) ≤ C := fun N ↦ by
    have hmem : ‖partialSum lam (fun _ ↦ (1 : ℂ)) N (σ : ℂ)‖ ≤ C := by
      have h1 : dist (partialSum lam (fun _ ↦ (1 : ℂ)) N (σ : ℂ)) 0 ≤ M := by
        simpa [Metric.mem_closedBall] using hM (Set.mem_range_self N)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left M 1)
    have h_eq : partialSum lam (fun _ ↦ (1 : ℂ)) N (σ : ℂ) =
        ((∑ n ∈ Finset.range (N + 1), Real.exp (-lam n * σ) : ℝ) : ℂ) := by
      simp [partialSum_def, Complex.ofReal_exp]
    rw [h_eq, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)] at hmem
    have h_low : ((N : ℝ) + 1) * Real.exp (-lam N * σ) ≤
        ∑ n ∈ Finset.range (N + 1), Real.exp (-lam n * σ) := by
      calc ((N : ℝ) + 1) * Real.exp (-lam N * σ)
          = ∑ _n ∈ Finset.range (N + 1), Real.exp (-lam N * σ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ n ∈ Finset.range (N + 1), Real.exp (-lam n * σ) := by
            refine Finset.sum_le_sum fun n hn ↦ Real.exp_le_exp.mpr ?_
            have hle : lam n ≤ lam N :=
              hlam.strictMono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
            nlinarith
    exact h_low.trans hmem
  have hbohr_le : bohrExponent lam ≤ (σ : EReal) := by
    rw [bohrExponent_eq]
    refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
    obtain ⟨y, hy_gt, hy_lt⟩ := EReal.exists_between_coe_real hu
    have hη : 0 < y - σ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy_gt)
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop
      (max 1 (|Real.log C| / (y - σ) + 1))
    refine (limsup_le_of_le (h := Filter.Eventually.mono (eventually_ge_atTop (max N₁ 1))
      fun N hN ↦ ?_)).trans hy_lt.le
    have hlam_ge : max 1 (|Real.log C| / (y - σ) + 1) ≤ lam N :=
      hN₁ N ((le_max_left N₁ 1).trans hN)
    have hlam_pos : 0 < lam N := hlam.pos_of_pos ((le_max_right N₁ 1).trans hN)
    rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos),
      EReal.coe_le_coe_iff, div_le_iff₀ hlam_pos]
    have hlog := Real.log_le_log (by positivity) (hps_le N)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hlogC : Real.log C ≤ (y - σ) * lam N := by
      have h1 : |Real.log C| / (y - σ) ≤ lam N := by linarith [(le_max_right _ _).trans hlam_ge]
      calc Real.log C ≤ |Real.log C| := le_abs_self _
        _ ≤ (y - σ) * lam N := ((div_le_iff₀ hη).mp h1).trans_eq (mul_comm _ _)
    linarith
  exact hbohr_le.trans hσ_lt.le

/-- **Bohr's geometric formula, absolute abscissa (`main.tex:577`)**:
$\sigma_a\left(\sum_{n=0}^\infty e^{-\lambda_n s}\right) = L(\lambda)$. -/
theorem abscissaAbsConv_one_eq_bohrExponent {lam : ℕ → ℝ} (hlam : IsFrequency lam) :
    abscissaAbsConv lam (fun _ ↦ (1 : ℂ)) = bohrExponent lam :=
  le_antisymm
    (abscissaAbsConv_le_bohrExponent_of_bdd_coeff hlam _ (C := 1) fun _ ↦ by simp)
    ((abscissaConv_one_eq_bohrExponent hlam).symm.trans_le
      (abscissaConv_le_abscissaAbsConv_of_freq hlam _))

/-- If $D = \sum a_n e^{-\lambda_n s}$ converges at $\sigma_0 \in \mathbb{R}$, then
$\sigma_a(D) \le \sigma_0 + L(\lambda)$ (`main.tex:577`). -/
theorem abscissaAbsConv_le_of_convergesAt {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {σ₀ : ℝ} (hconv : ConvergesAt lam a (σ₀ : ℂ)) :
    abscissaAbsConv lam a ≤ (σ₀ : EReal) + bohrExponent lam := by
  obtain ⟨M, hM⟩ := hconv.tendsto_partialSum.cauchySeq.isBounded_range.subset_closedBall 0
  let C : ℝ := 2 * max M 1
  have hcoeff_bd : ∀ n : ℕ, ‖a n‖ * Real.exp (-lam n * σ₀) ≤ C := fun n ↦ by
    have h_ps_le : ∀ k : ℕ, ‖partialSum lam a k (σ₀ : ℂ)‖ ≤ max M 1 := fun k ↦ by
      have h1 : dist (partialSum lam a k (σ₀ : ℂ)) 0 ≤ M := by
        simpa [Metric.mem_closedBall] using hM (Set.mem_range_self k)
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left M 1)
    cases n with
    | zero =>
      have h0 : ‖partialSum lam a 0 (σ₀ : ℂ)‖ = ‖a 0‖ * Real.exp (-lam 0 * σ₀) := by
        simpa [partialSum_def, dirichletTerm_def] using norm_dirichletTerm lam a 0 (σ₀ : ℂ)
      rw [← h0]
      exact (h_ps_le 0).trans (le_mul_of_one_le_left (by positivity) one_le_two)
    | succ m =>
      have hdiff : dirichletTerm lam a (m + 1) (σ₀ : ℂ) =
          partialSum lam a (m + 1) (σ₀ : ℂ) - partialSum lam a m (σ₀ : ℂ) := by
        simp [partialSum_def, dirichletTerm_def, Finset.sum_range_succ]
      calc ‖a (m + 1)‖ * Real.exp (-lam (m + 1) * σ₀)
          = ‖dirichletTerm lam a (m + 1) (σ₀ : ℂ)‖ := by
              simp [norm_dirichletTerm]
        _ ≤ ‖partialSum lam a (m + 1) (σ₀ : ℂ)‖ + ‖partialSum lam a m (σ₀ : ℂ)‖ := by
            rw [hdiff]; exact norm_sub_le _ _
        _ ≤ max M 1 + max M 1 := add_le_add (h_ps_le (m + 1)) (h_ps_le m)
        _ = C := by dsimp [C]; ring
  rcases eq_or_ne (bohrExponent lam) ⊤ with htop | hfin
  · rw [htop, EReal.coe_add_top]; exact le_top
  · refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    obtain ⟨σ, hσ_gt, hσ_lt⟩ := EReal.exists_between_coe_real hr
    have hL_lt : bohrExponent lam < ((σ - σ₀ : ℝ) : EReal) := by
      have hL_fin : ∃ L₀ : ℝ, bohrExponent lam = (L₀ : EReal) := by
        induction h : bohrExponent lam using EReal.rec with
        | bot => exact absurd (h ▸ bohrExponent_nonneg hlam) (by simp)
        | top => exact absurd h hfin
        | coe L₀ => exact ⟨L₀, rfl⟩
      obtain ⟨L₀, hL₀⟩ := hL_fin
      rw [hL₀] at hσ_gt ⊢
      norm_cast at hσ_gt ⊢
      linarith
    have hsum_exp : Summable (fun n : ℕ ↦ Real.exp (-(σ - σ₀) * lam n)) :=
      summable_exp_neg_mul_of_bohrExponent_lt hlam hL_lt
    have hC0 : 0 ≤ C := by positivity
    have habs : AbsConvergesOnRightHalfPlane lam a σ := fun z hz ↦ by
      have hz_gt : σ < z.re := mem_shiftedRightHalfPlane.mp hz
      refine (hsum_exp.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [norm_dirichletTerm]
      have h1 : ‖a n‖ ≤ C * Real.exp (lam n * σ₀) := by
        calc ‖a n‖ = (‖a n‖ * Real.exp (-lam n * σ₀)) * Real.exp (lam n * σ₀) := by
              rw [mul_assoc, ← Real.exp_add]; simp
          _ ≤ C * Real.exp (lam n * σ₀) :=
              mul_le_mul_of_nonneg_right (hcoeff_bd n) (Real.exp_pos _).le
      calc ‖a n‖ * Real.exp (-lam n * z.re)
          ≤ (C * Real.exp (lam n * σ₀)) * Real.exp (-lam n * z.re) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = C * Real.exp (-(z.re - σ₀) * lam n) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C * Real.exp (-(σ - σ₀) * lam n) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hlam.nonneg n])) hC0
    exact (sInf_le (s := {x : EReal | ∃ σ' : ℝ, x = (σ' : EReal) ∧
      AbsConvergesOnRightHalfPlane lam a σ'}) ⟨σ, rfl, habs⟩).trans hσ_lt.le

/-! ### Polynomial gap condition implies Landau's condition (`main.tex:643`) -/

/-- **Eq. (26) (`main.tex:641–643`)**: any frequency satisfying the polynomial
gap condition of order $d > 0$ also satisfies Landau's condition $(LC)$. -/
theorem satisfiesLandauCondition_of_satisfiesPolyGapCondition {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    {d : ℝ} (hd : 0 < d) (hpoly : SatisfiesPolyGapCondition lam d) :
    SatisfiesLandauCondition lam := by
  obtain ⟨l, hl0, hgap⟩ := hpoly
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hgap 1 zero_lt_one
  intro δ hδ
  let m : ℕ := ⌈d⌉₊ + 1
  have hm_gt_d : d < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil d) (by dsimp [m]; push_cast; linarith)
  let c : ℝ := δ / ((m + 1 : ℕ) : ℝ)
  have hc_pos : 0 < c := by positivity
  let R : ℝ := max 1 ((l + 1) / c ^ (m + 1) + 1)
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hlam.tendsto_atTop R
  have hpos_gap : ∀ n : ℕ, 0 < lam (n + 1) - lam n := fun n ↦
    sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self n))
  let S_init : Finset ℝ := (Finset.range (N₀ + 1)).image (fun n ↦ lam (n + 1) - lam n)
  have hS_ne : S_init.Nonempty := ⟨lam 1 - lam 0, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀), rfl⟩⟩
  let C_init : ℝ := S_init.min' hS_ne
  have hC_init_pos : 0 < C_init := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
    exact hpos_gap n
  refine ⟨min C_init C₁, lt_min hC_init_pos hC₁_pos, fun n ↦ ?_⟩
  by_cases hn : n < N₀ + 1
  · calc min C_init C₁ * Real.exp (-Real.exp (δ * lam n))
        ≤ C_init * 1 := mul_le_mul (min_le_left _ _)
          (Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (δ * lam n)]))
          (Real.exp_pos _).le hC_init_pos.le
      _ = C_init := mul_one _
      _ ≤ lam (n + 1) - lam n :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
  · push Not at hn
    have hlam_ge : R ≤ lam n := hN₀ n (by omega)
    have hlam_ge1 : 1 ≤ lam n := (le_max_left _ _).trans hlam_ge
    have hlam_pos : 0 < lam n := lt_of_lt_of_le zero_lt_one hlam_ge1
    have h_rpow_le : (lam n) ^ d ≤ (lam n) ^ (m : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlam_ge1 hm_gt_d.le
    have h_exp_pow : (c * lam n) ^ (m + 1) ≤ Real.exp (δ * lam n) := by
      have h1 : c * lam n ≤ Real.exp (c * lam n) := by linarith [Real.add_one_le_exp (c * lam n)]
      have hmul_eq : ((m + 1 : ℕ) : ℝ) * (c * lam n) = δ * lam n := by
        dsimp [c]; field_simp [show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      calc (c * lam n) ^ (m + 1) ≤ (Real.exp (c * lam n)) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) h1 (m + 1)
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (c * lam n)) := (Real.exp_nat_mul _ (m + 1)).symm
        _ = Real.exp (δ * lam n) := by rw [hmul_eq]
    have h_dom : (l + 1) * (lam n) ^ d ≤ Real.exp (δ * lam n) := by
      have h1 : (l + 1) / c ^ (m + 1) ≤ lam n := by linarith [(le_max_right _ _).trans hlam_ge]
      have h2 : l + 1 ≤ c ^ (m + 1) * lam n :=
        ((div_le_iff₀ (pow_pos hc_pos (m + 1))).mp h1).trans_eq (mul_comm _ _)
      calc (l + 1) * (lam n) ^ d ≤ (l + 1) * (lam n) ^ (m : ℝ) :=
            mul_le_mul_of_nonneg_left h_rpow_le (by linarith)
        _ = (l + 1) * (lam n) ^ m := by rw [Real.rpow_natCast]
        _ ≤ (c ^ (m + 1) * lam n) * (lam n) ^ m :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hlam_pos.le m)
        _ = (c * lam n) ^ (m + 1) := by rw [mul_pow, pow_succ]; ring
        _ ≤ Real.exp (δ * lam n) := h_exp_pow
    calc min C_init C₁ * Real.exp (-Real.exp (δ * lam n))
        ≤ C₁ * Real.exp (-(l + 1) * (lam n) ^ d) :=
          mul_le_mul (min_le_right _ _) (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le hC₁_pos.le
      _ ≤ lam (n + 1) - lam n := hC₁ n

/-! ### Separating frequency examples (Remark 4.1, `main.tex:581–597, 752`) -/

/-- Frequency $\lambda_{2n} = n$, $\lambda_{2n+1} = n + e^{-(n+1)^2}$ (`main.tex:590, 752`),
satisfying $(LC)$ and $L(\lambda) = 0$ but failing $(BC)$. -/
noncomputable def lamLCNotBC (n : ℕ) : ℝ :=
  if Even n then ((n / 2 : ℕ) : ℝ)
  else ((n / 2 : ℕ) : ℝ) + Real.exp (-(((n / 2 + 1 : ℕ) : ℝ) ^ 2))

lemma isFrequency_lamLCNotBC : IsFrequency lamLCNotBC := by
  refine ⟨fun i j hij ↦ ?_, by simp [lamLCNotBC], ?_⟩
  · have hstep : ∀ m : ℕ, lamLCNotBC m < lamLCNotBC (m + 1) := fun m ↦ by
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have he : Even (2 * k) := even_two_mul k
        have ho : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [lamLCNotBC, he, ↓reduceIte, ho, h1, h2]
        linarith [Real.exp_pos (-(((k + 1 : ℕ) : ℝ) ^ 2))]
      · have he : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
        have ho : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        simp only [lamLCNotBC, ho, ↓reduceIte, he, h1, h2, Nat.cast_add, Nat.cast_one]
        have hsq_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
        have hexp_lt : Real.exp (-(((k : ℝ) + 1) ^ 2)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        linarith
    exact strictMono_nat_of_lt_succ hstep hij
  · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * (⌈max B 0⌉₊ + 1), fun n hn ↦ ?_⟩
    have hdiv : ⌈max B 0⌉₊ + 1 ≤ n / 2 := by omega
    have hlow : ((n / 2 : ℕ) : ℝ) ≤ lamLCNotBC n := by
      dsimp [lamLCNotBC]; split_ifs
      · exact le_rfl
      · linarith [Real.exp_pos (-(((n / 2 + 1 : ℕ) : ℝ) ^ 2))]
    have h1 : B ≤ (⌈max B 0⌉₊ : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    have h2 : (⌈max B 0⌉₊ : ℝ) + 1 ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith

lemma bohrExponent_lamLCNotBC : bohrExponent lamLCNotBC = 0 := by
  refine le_antisymm ?_ (bohrExponent_nonneg isFrequency_lamLCNotBC)
  rw [bohrExponent_eq]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd hr (by simp)
  | top => exact le_top
  | coe r₀ =>
  have hr0 : 0 < r₀ := EReal.coe_pos.mp hr
  refine limsup_le_of_le (hf := ⟨⊥, fun _ _ ↦ bot_le⟩) ?_
  let M : ℕ := max 4 (⌈(4 / r₀) ^ 2⌉₊ + 1)
  filter_upwards [eventually_ge_atTop (2 * M)] with n hn
  have hdiv : M ≤ n / 2 := by omega
  have hdiv_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 4 ≤ n / 2 := (le_max_left _ _).trans hdiv
    exact Nat.cast_pos.mpr (by omega)
  have hlow : ((n / 2 : ℕ) : ℝ) ≤ lamLCNotBC n := by
    dsimp [lamLCNotBC]; split_ifs
    · exact le_rfl
    · linarith [Real.exp_pos (-(((n / 2 + 1 : ℕ) : ℝ) ^ 2))]
  have hlam_pos : 0 < lamLCNotBC n := lt_of_lt_of_le hdiv_pos hlow
  rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos),
    EReal.coe_le_coe_iff, div_le_iff₀ hlam_pos]
  have hn_le : (n : ℝ) + 1 ≤ (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast show n + 1 ≤ 2 * (n / 2) + 2 by omega
    have h4n : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left 4 _).trans hdiv
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) + 2 ≤ 4 * ((n / 2 : ℕ) : ℝ) := by linarith
    have h3 : (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) ^ 2 = 4 * ((n / 2 : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hdiv_pos.le]; ring
    linarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt ((n / 2 : ℕ) : ℝ) := by
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) hn_le
      _ = 2 * Real.log (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) zero_le_two
      _ = 4 * Real.sqrt ((n / 2 : ℕ) : ℝ) := by ring
  have hsqrt_le : 4 / r₀ ≤ Real.sqrt ((n / 2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / r₀)]
    refine Real.sqrt_le_sqrt ?_
    have hceil : (4 / r₀) ^ 2 ≤ (⌈(4 / r₀) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hge : (⌈(4 / r₀) ^ 2⌉₊ : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hdiv))
    linarith
  have h4 : 4 ≤ r₀ * Real.sqrt ((n / 2 : ℕ) : ℝ) :=
    ((div_le_iff₀ hr0).mp hsqrt_le).trans_eq (mul_comm _ _)
  calc Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt ((n / 2 : ℕ) : ℝ) := hlog
    _ ≤ r₀ * ((n / 2 : ℕ) : ℝ) := by
        nlinarith [Real.sqrt_nonneg ((n / 2 : ℕ) : ℝ), Real.sq_sqrt hdiv_pos.le]
    _ ≤ r₀ * lamLCNotBC n := mul_le_mul_of_nonneg_left hlow hr0.le

lemma satisfiesLandauCondition_lamLCNotBC : SatisfiesLandauCondition lamLCNotBC := by
  intro δ hδ
  let c : ℝ := δ / 3
  have hc_pos : 0 < c := by positivity
  let M : ℕ := max 2 (⌈4 / c ^ 3⌉₊ + 1)
  have h_even_gap : ∀ m : ℕ, Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)) ≤
      lamLCNotBC (2 * m + 1) - lamLCNotBC (2 * m) := fun m ↦ by
    have he : Even (2 * m) := even_two_mul m
    have ho : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp [lamLCNotBC, he, ho, show (2 * m) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
  have h_odd_gap : ∀ m : ℕ, (1 - Real.exp (-1) : ℝ) ≤
      lamLCNotBC (2 * m + 2) - lamLCNotBC (2 * m + 1) := fun m ↦ by
    have he : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    have ho : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp only [lamLCNotBC, he, ↓reduceIte, ho, show (2 * m + 2) / 2 = m + 1 by omega,
      show (2 * m + 1) / 2 = m by omega, Nat.cast_add, Nat.cast_one]
    have hsq1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hexp : Real.exp (-(((m : ℝ) + 1) ^ 2)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have h_pos_gap : ∀ n : ℕ, 0 < lamLCNotBC (n + 1) - lamLCNotBC n := fun n ↦
    sub_pos.mpr (isFrequency_lamLCNotBC.strictMono (Nat.lt_succ_self n))
  let S_init : Finset ℝ := (Finset.range (2 * M + 1)).image
    (fun n ↦ lamLCNotBC (n + 1) - lamLCNotBC n)
  have hS_ne : S_init.Nonempty := ⟨lamLCNotBC 1 - lamLCNotBC 0, Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let C_init : ℝ := S_init.min' hS_ne
  have hC_init_pos : 0 < C_init := by
    rw [Finset.lt_min'_iff]
    intro y hy
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hy
    exact h_pos_gap n
  have h1_sub_exp_pos : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  refine ⟨min (min C_init (1 - Real.exp (-1))) 1, ?_, fun n ↦ ?_⟩
  · have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    positivity
  · by_cases hn : n < 2 * M + 1
    · calc min (min C_init (1 - Real.exp (-1))) 1 * Real.exp (-Real.exp (δ * lamLCNotBC n))
          ≤ C_init * 1 := mul_le_mul ((min_le_left _ _).trans (min_le_left _ _))
            (Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (δ * lamLCNotBC n)]))
            (Real.exp_pos _).le hC_init_pos.le
        _ = C_init := mul_one _
        _ ≤ lamLCNotBC (n + 1) - lamLCNotBC n :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn))
    · push Not at hn
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : M ≤ m := by omega
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left 2 _) hm
        have hm_big : 4 / c ^ 3 ≤ (m : ℝ) := by
          have h1 : 4 / c ^ 3 ≤ (⌈4 / c ^ 3⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : (⌈4 / c ^ 3⌉₊ : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right 2 _) hm)
          linarith
        have h4_le : (4 : ℝ) ≤ c ^ 3 * (m : ℝ) :=
          ((div_le_iff₀ (pow_pos hc_pos 3)).mp hm_big).trans_eq (mul_comm _ _)
        have hsq_le : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ Real.exp (δ * (m : ℝ)) := by
          have h1 : c * (m : ℝ) ≤ Real.exp (c * (m : ℝ)) := by
            linarith [Real.add_one_le_exp (c * (m : ℝ))]
          have hexp3 : (c * (m : ℝ)) ^ 3 ≤ Real.exp (δ * (m : ℝ)) := by
            calc (c * (m : ℝ)) ^ 3 ≤ (Real.exp (c * (m : ℝ))) ^ 3 :=
                  pow_le_pow_left₀ (by positivity) h1 3
              _ = Real.exp ((3 : ℕ) * (c * (m : ℝ))) := (Real.exp_nat_mul _ 3).symm
              _ = Real.exp (δ * (m : ℝ)) := by dsimp [c]; ring_nf
          have hquad : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
            push_cast; nlinarith
          calc ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := hquad
            _ ≤ (c ^ 3 * (m : ℝ)) * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right h4_le (sq_nonneg _)
            _ = (c * (m : ℝ)) ^ 3 := by ring
            _ ≤ Real.exp (δ * (m : ℝ)) := hexp3
        have hlam_2m : lamLCNotBC (2 * m) = (m : ℝ) := by
          simp [lamLCNotBC, even_two_mul m, show (2 * m) / 2 = m by omega]
        calc min (min C_init (1 - Real.exp (-1))) 1 *
              Real.exp (-Real.exp (δ * lamLCNotBC (2 * m)))
            ≤ 1 * Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)) := by
              rw [hlam_2m]
              exact mul_le_mul (min_le_right _ _) (Real.exp_le_exp.mpr (by linarith))
                (Real.exp_pos _).le zero_le_one
          _ = Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)) := one_mul _
          _ ≤ lamLCNotBC (2 * m + 1) - lamLCNotBC (2 * m) := h_even_gap m
      · calc min (min C_init (1 - Real.exp (-1))) 1 *
              Real.exp (-Real.exp (δ * lamLCNotBC (2 * m + 1)))
            ≤ (1 - Real.exp (-1)) * 1 := mul_le_mul ((min_le_left _ _).trans (min_le_right _ _))
              (Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (δ * lamLCNotBC (2 * m + 1))]))
              (Real.exp_pos _).le h1_sub_exp_pos
          _ = 1 - Real.exp (-1) := mul_one _
          _ ≤ lamLCNotBC (2 * m + 2) - lamLCNotBC (2 * m + 1) := h_odd_gap m
          _ = lamLCNotBC (2 * m + 1 + 1) - lamLCNotBC (2 * m + 1) := by ring_nf

lemma not_satisfiesBohrCondition_lamLCNotBC : ¬ SatisfiesBohrCondition lamLCNotBC := by
  rintro ⟨l, hl0, hbc⟩
  obtain ⟨C, hC0, hgap⟩ := hbc 1 zero_lt_one
  let m : ℕ := max 2 (⌈(l + 1) + |Real.log C| + 1⌉₊ + 1)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 2 _
  have h1 := hgap (2 * m)
  have he : Even (2 * m) := even_two_mul m
  have ho : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  have hlam_2m : lamLCNotBC (2 * m) = (m : ℝ) := by
    simp [lamLCNotBC, he, show (2 * m) / 2 = m by omega]
  have hgap_val : lamLCNotBC (2 * m + 1) - lamLCNotBC (2 * m) =
      Real.exp (-(((m + 1 : ℕ) : ℝ) ^ 2)) := by
    simp [lamLCNotBC, he, ho, show (2 * m) / 2 = m by omega,
      show (2 * m + 1) / 2 = m by omega]
  rw [hgap_val, hlam_2m] at h1
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hlog
  have hceil : (l + 1) + |Real.log C| + 1 ≤ (m : ℝ) := by
    have : (⌈(l + 1) + |Real.log C| + 1⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans this
  have hdiff : (l + 1) * (m : ℝ) + |Real.log C| + 1 ≤ (m : ℝ) ^ 2 := by
    nlinarith [abs_nonneg (Real.log C)]
  have hsq_mono : (m : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  linarith [neg_abs_le (Real.log C)]

/-- Frequency $\lambda_{2n} = n$, $\lambda_{2n+1} = n + e^{-e^{(n+1)^2}}$ (`main.tex:593, 752`),
satisfying $L(\lambda) = 0$ (hence $L(\lambda) < \infty$) but failing $(LC)$. -/
noncomputable def lamFinNotLC (n : ℕ) : ℝ :=
  if Even n then ((n / 2 : ℕ) : ℝ)
  else ((n / 2 : ℕ) : ℝ) + Real.exp (-Real.exp (((n / 2 + 1 : ℕ) : ℝ) ^ 2))

lemma isFrequency_lamFinNotLC : IsFrequency lamFinNotLC := by
  refine ⟨fun i j hij ↦ ?_, by simp [lamFinNotLC], ?_⟩
  · have hstep : ∀ m : ℕ, lamFinNotLC m < lamFinNotLC (m + 1) := fun m ↦ by
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · have he : Even (2 * k) := even_two_mul k
        have ho : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have h1 : (2 * k) / 2 = k := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [lamFinNotLC, he, ↓reduceIte, ho, h1, h2]
        linarith [Real.exp_pos (-Real.exp (((k + 1 : ℕ) : ℝ) ^ 2))]
      · have he : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
        have ho : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        simp only [lamFinNotLC, ho, ↓reduceIte, he, h1, h2, Nat.cast_add, Nat.cast_one]
        have hexp : Real.exp (-Real.exp (((k : ℝ) + 1) ^ 2)) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith [Real.exp_pos (((k : ℝ) + 1) ^ 2)])
        linarith
    exact strictMono_nat_of_lt_succ hstep hij
  · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * (⌈max B 0⌉₊ + 1), fun n hn ↦ ?_⟩
    have hdiv : ⌈max B 0⌉₊ + 1 ≤ n / 2 := by omega
    have hlow : ((n / 2 : ℕ) : ℝ) ≤ lamFinNotLC n := by
      dsimp [lamFinNotLC]; split_ifs
      · exact le_rfl
      · linarith [Real.exp_pos (-Real.exp (((n / 2 + 1 : ℕ) : ℝ) ^ 2))]
    have h1 : B ≤ (⌈max B 0⌉₊ : ℝ) := (le_max_left B 0).trans (Nat.le_ceil _)
    have h2 : (⌈max B 0⌉₊ : ℝ) + 1 ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hdiv
    linarith

lemma bohrExponent_lamFinNotLC : bohrExponent lamFinNotLC = 0 := by
  refine le_antisymm ?_ (bohrExponent_nonneg isFrequency_lamFinNotLC)
  rw [bohrExponent_eq]
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd hr (by simp)
  | top => exact le_top
  | coe r₀ =>
  have hr0 : 0 < r₀ := EReal.coe_pos.mp hr
  refine limsup_le_of_le (hf := ⟨⊥, fun _ _ ↦ bot_le⟩) ?_
  let M : ℕ := max 4 (⌈(4 / r₀) ^ 2⌉₊ + 1)
  filter_upwards [eventually_ge_atTop (2 * M)] with n hn
  have hdiv : M ≤ n / 2 := by omega
  have hdiv_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
    have : 4 ≤ n / 2 := (le_max_left _ _).trans hdiv
    exact Nat.cast_pos.mpr (by omega)
  have hlow : ((n / 2 : ℕ) : ℝ) ≤ lamFinNotLC n := by
    dsimp [lamFinNotLC]; split_ifs
    · exact le_rfl
    · linarith [Real.exp_pos (-Real.exp (((n / 2 + 1 : ℕ) : ℝ) ^ 2))]
  have hlam_pos : 0 < lamFinNotLC n := lt_of_lt_of_le hdiv_pos hlow
  rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos),
    EReal.coe_le_coe_iff, div_le_iff₀ hlam_pos]
  have hn_le : (n : ℝ) + 1 ≤ (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) ^ 2 := by
    have h1 : (n : ℝ) + 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast show n + 1 ≤ 2 * (n / 2) + 2 by omega
    have h4n : (4 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left 4 _).trans hdiv
    have h2 : 2 * ((n / 2 : ℕ) : ℝ) + 2 ≤ 4 * ((n / 2 : ℕ) : ℝ) := by linarith
    have h3 : (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) ^ 2 = 4 * ((n / 2 : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hdiv_pos.le]; ring
    linarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt ((n / 2 : ℕ) : ℝ) := by
    calc Real.log ((n : ℝ) + 1) ≤ Real.log ((2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) ^ 2) :=
          Real.log_le_log (by positivity) hn_le
      _ = 2 * Real.log (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 * Real.sqrt ((n / 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)) zero_le_two
      _ = 4 * Real.sqrt ((n / 2 : ℕ) : ℝ) := by ring
  have hsqrt_le : 4 / r₀ ≤ Real.sqrt ((n / 2 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 / r₀)]
    refine Real.sqrt_le_sqrt ?_
    have hceil : (4 / r₀) ^ 2 ≤ (⌈(4 / r₀) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hge : (⌈(4 / r₀) ^ 2⌉₊ : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) ((le_max_right _ _).trans hdiv))
    linarith
  have h4 : 4 ≤ r₀ * Real.sqrt ((n / 2 : ℕ) : ℝ) :=
    ((div_le_iff₀ hr0).mp hsqrt_le).trans_eq (mul_comm _ _)
  calc Real.log ((n : ℝ) + 1) ≤ 4 * Real.sqrt ((n / 2 : ℕ) : ℝ) := hlog
    _ ≤ r₀ * ((n / 2 : ℕ) : ℝ) := by
        nlinarith [Real.sqrt_nonneg ((n / 2 : ℕ) : ℝ), Real.sq_sqrt hdiv_pos.le]
    _ ≤ r₀ * lamFinNotLC n := mul_le_mul_of_nonneg_left hlow hr0.le

lemma not_satisfiesLandauCondition_lamFinNotLC : ¬ SatisfiesLandauCondition lamFinNotLC := by
  intro hlc
  obtain ⟨C, hC0, hgap⟩ := hlc 1 zero_lt_one
  let m : ℕ := max 2 (⌈|Real.log C| + 2⌉₊ + 1)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left 2 _
  have h1 := hgap (2 * m)
  have he : Even (2 * m) := even_two_mul m
  have ho : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
  have hlam_2m : lamFinNotLC (2 * m) = (m : ℝ) := by
    simp [lamFinNotLC, he, show (2 * m) / 2 = m by omega]
  have hgap_val : lamFinNotLC (2 * m + 1) - lamFinNotLC (2 * m) =
      Real.exp (-Real.exp (((m + 1 : ℕ) : ℝ) ^ 2)) := by
    simp [lamFinNotLC, he, ho, show (2 * m) / 2 = m by omega,
      show (2 * m + 1) / 2 = m by omega]
  rw [hgap_val, hlam_2m] at h1
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, one_mul] at hlog
  have hceil : |Real.log C| + 2 ≤ (m : ℝ) := by
    have : (⌈|Real.log C| + 2⌉₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
    exact (Nat.le_ceil _).trans this
  have hexp_sq : (Real.exp (m : ℝ)) ^ 2 ≤ Real.exp (((m + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
  have hm_exp : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := Real.add_one_le_exp (m : ℝ)
  have hgap_exp : Real.exp (m : ℝ) + |Real.log C| + 1 ≤ (Real.exp (m : ℝ)) ^ 2 := by
    nlinarith [abs_nonneg (Real.log C)]
  have h_log_m : Real.log C + -Real.exp (m : ℝ) ≤ -Real.exp (((m + 1 : ℕ) : ℝ) ^ 2) := hlog
  linarith [neg_abs_le (Real.log C)]

lemma not_satisfiesBohrCondition_lamFinNotLC : ¬ SatisfiesBohrCondition lamFinNotLC :=
  fun hbc ↦ not_satisfiesLandauCondition_lamFinNotLC
    (satisfiesLandauCondition_of_satisfiesBohrCondition isFrequency_lamFinNotLC hbc)

/-- Frequency $\lambda_n = \sqrt{\log(n + 1)}$ (`main.tex:591, 643`), satisfying
Eq. (26) with $d = 2$ (hence $(LC)$) while $L(\lambda) = +\infty$ (hence
failing $(BC)$). -/
noncomputable def lamSqrtLog (n : ℕ) : ℝ := Real.sqrt (Real.log ((n : ℝ) + 1))

lemma isFrequency_lamSqrtLog : IsFrequency lamSqrtLog := by
  refine ⟨fun i j hij ↦ ?_, by simp [lamSqrtLog], ?_⟩
  · exact Real.sqrt_lt_sqrt (Real.log_nonneg (by linarith))
      (Real.log_lt_log (by positivity) (by exact_mod_cast Nat.succ_lt_succ hij))
  · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈Real.exp ((max B 0) ^ 2)⌉₊, fun n hn ↦ ?_⟩
    have h1 : Real.exp ((max B 0) ^ 2) ≤ (⌈Real.exp ((max B 0) ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp ((max B 0) ^ 2)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (max B 0) ^ 2 ≤ Real.log ((n : ℝ) + 1) := by
      calc (max B 0) ^ 2 = Real.log (Real.exp ((max B 0) ^ 2)) := (Real.log_exp _).symm
        _ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (Real.exp_pos _) (by linarith)
    calc B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt (Real.log ((n : ℝ) + 1)) := Real.sqrt_le_sqrt h3

lemma satisfiesPolyGapCondition_lamSqrtLog : SatisfiesPolyGapCondition lamSqrtLog 2 := by
  refine ⟨2, by norm_num, fun δ hδ ↦ ⟨min (Real.sqrt (Real.log 2)) (1 / 8), ?_, fun n ↦ ?_⟩⟩
  · have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · cases n with
    | zero =>
      have h0 : lamSqrtLog 0 = 0 := by simp [lamSqrtLog]
      have h1 : lamSqrtLog 1 = Real.sqrt (Real.log 2) := by
        simp [lamSqrtLog]; norm_num
      rw [h1, h0, sub_zero, Real.zero_rpow (by norm_num), mul_zero, Real.exp_zero, mul_one]
      exact min_le_left _ _
    | succ m =>
      let u : ℝ := (m + 1 : ℕ) + 1
      have hu2 : 2 ≤ u := by dsimp [u]; push_cast; linarith
      have hlog_u : 0 < Real.log u := Real.log_pos (by linarith)
      have hlog_u1 : 0 < Real.log (u + 1) := Real.log_pos (by linarith)
      let a : ℝ := lamSqrtLog (m + 2)
      let b : ℝ := lamSqrtLog (m + 1)
      have ha_eq : a = Real.sqrt (Real.log (u + 1)) := by
        dsimp [a, lamSqrtLog, u]; push_cast; ring_nf
      have hb_eq : b = Real.sqrt (Real.log u) := by
        dsimp [b, lamSqrtLog, u]
      have hb_pos : 0 < b := by rw [hb_eq]; exact Real.sqrt_pos.mpr hlog_u
      have hba : b ≤ a := by
        rw [ha_eq, hb_eq]; exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
      have ha_le : a ≤ u + 1 := by
        rw [ha_eq]
        have h1 : Real.log (u + 1) ≤ u + 1 :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have h2 : Real.sqrt (u + 1) ≤ u + 1 := by
          calc Real.sqrt (u + 1) ≤ Real.sqrt ((u + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = u + 1 := Real.sqrt_sq (by linarith)
        exact (Real.sqrt_le_sqrt h1).trans h2
      have hdiff_mul : (a - b) * (a + b) = Real.log ((u + 1) / u) := by
        have ha2 : a ^ 2 = Real.log (u + 1) := by rw [ha_eq, Real.sq_sqrt hlog_u1.le]
        have hb2 : b ^ 2 = Real.log u := by rw [hb_eq, Real.sq_sqrt hlog_u.le]
        rw [Real.log_div (by linarith) (by linarith)]
        nlinarith
      have hlog_low : 1 / (u + 1) ≤ Real.log ((u + 1) / u) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith : 0 < u + 1)
          (by linarith : 0 < u))
        have h2 : 1 - ((u + 1) / u)⁻¹ = 1 / (u + 1) := by
          field_simp [show u ≠ 0 by linarith, show u + 1 ≠ 0 by linarith]; ring
        linarith
      have hgap_low : 1 / (8 * u ^ 2) ≤ a - b := by
        have h1 : 1 / (u + 1) ≤ (a - b) * (2 * (u + 1)) := by
          calc 1 / (u + 1) ≤ Real.log ((u + 1) / u) := hlog_low
            _ = (a - b) * (a + b) := hdiff_mul.symm
            _ ≤ (a - b) * (2 * (u + 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hba)
        have h2 : 1 / (2 * (u + 1) ^ 2) ≤ a - b := by
          rw [div_le_iff₀ (by positivity : 0 < 2 * (u + 1) ^ 2)]
          have h3 := (div_le_iff₀ (by linarith : 0 < u + 1)).mp h1
          nlinarith
        have h3 : 2 * (u + 1) ^ 2 ≤ 8 * u ^ 2 := by nlinarith
        calc 1 / (8 * u ^ 2) ≤ 1 / (2 * (u + 1) ^ 2) :=
              one_div_le_one_div_of_le (by positivity) h3
          _ ≤ a - b := h2
      have hexp_u : (1 / 8 : ℝ) * Real.exp (-(2 + δ) * (lamSqrtLog (m + 1)) ^ (2 : ℝ)) ≤
          1 / (8 * u ^ 2) := by
        have hb_sq : (lamSqrtLog (m + 1)) ^ (2 : ℝ) = Real.log u := by
          change b ^ (2 : ℝ) = Real.log u
          rw [Real.rpow_two, hb_eq, Real.sq_sqrt hlog_u.le]
        rw [hb_sq]
        have hle : -(2 + δ) * Real.log u ≤ -2 * Real.log u := by
          nlinarith [hlog_u]
        have hexp2 : Real.exp (-2 * Real.log u) = (u ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) * Real.log u = -((2 : ℕ) * Real.log u) by norm_num,
            Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by linarith)]
        calc (1 / 8 : ℝ) * Real.exp (-(2 + δ) * Real.log u)
            ≤ (1 / 8 : ℝ) * Real.exp (-2 * Real.log u) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)
          _ = (1 / 8 : ℝ) * (u ^ 2)⁻¹ := by rw [hexp2]
          _ = 1 / (8 * u ^ 2) := by ring
      calc min (Real.sqrt (Real.log 2)) (1 / 8) *
            Real.exp (-(2 + δ) * (lamSqrtLog (m + 1)) ^ (2 : ℝ))
          ≤ (1 / 8 : ℝ) * Real.exp (-(2 + δ) * (lamSqrtLog (m + 1)) ^ (2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
        _ ≤ 1 / (8 * u ^ 2) := hexp_u
        _ ≤ lamSqrtLog (m + 2) - lamSqrtLog (m + 1) := hgap_low

lemma satisfiesLandauCondition_lamSqrtLog : SatisfiesLandauCondition lamSqrtLog :=
  satisfiesLandauCondition_of_satisfiesPolyGapCondition isFrequency_lamSqrtLog
    (by norm_num : (0 : ℝ) < 2) satisfiesPolyGapCondition_lamSqrtLog

lemma bohrExponent_lamSqrtLog : bohrExponent lamSqrtLog = ⊤ := by
  rw [bohrExponent_eq, eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨r, hyr, _⟩ := EReal.exists_between_coe_real hy
  let R : ℝ := max r 1
  refine hyr.le.trans (le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
    ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩)
  filter_upwards [isFrequency_lamSqrtLog.tendsto_atTop (eventually_ge_atTop R),
    eventually_ge_atTop 1] with n hn hn1
  have hlam_pos : 0 < lamSqrtLog n := isFrequency_lamSqrtLog.pos_of_pos hn1
  rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos),
    EReal.coe_le_coe_iff, le_div_iff₀ hlam_pos]
  have hsq : lamSqrtLog n * lamSqrtLog n = Real.log ((n : ℝ) + 1) := by
    dsimp [lamSqrtLog]; exact Real.mul_self_sqrt (Real.log_nonneg (by linarith))
  calc r * lamSqrtLog n ≤ R * lamSqrtLog n := mul_le_mul_of_nonneg_right (le_max_left r 1)
        hlam_pos.le
    _ ≤ lamSqrtLog n * lamSqrtLog n := mul_le_mul_of_nonneg_right hn hlam_pos.le
    _ = Real.log ((n : ℝ) + 1) := hsq

lemma not_satisfiesBohrCondition_lamSqrtLog : ¬ SatisfiesBohrCondition lamSqrtLog := by
  intro hbc
  have hlt := bohrExponent_lt_top_of_satisfiesBohrCondition isFrequency_lamSqrtLog hbc
  rw [bohrExponent_lamSqrtLog] at hlt
  exact lt_irrefl ⊤ hlt

/-! ### Ordinary frequency $(\log(n+1))$ and slow $\mathbb{Q}$-linearly independent
frequencies (`main.tex:752`) -/

lemma bohrExponent_lamLog : bohrExponent lamLog = 1 := by
  rw [bohrExponent_eq]
  have hev : ∀ᶠ n : ℕ in atTop, bohrExponentTerm lamLog n = (1 : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < lamLog n := Real.log_pos (by exact_mod_cast show 1 < n + 1 by omega)
    have hlog_eq : Real.log ((n : ℝ) + 1) = lamLog n := rfl
    rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
      hlog_eq, div_self hpos.ne', EReal.coe_one]
  exact (limsup_congr hev).trans (limsup_const (1 : EReal))

private lemma lamLog_apply (n : ℕ) : lamLog n = Real.log ((n : ℝ) + 1) := rfl

private lemma lamLogPrime_apply (n : ℕ) : lamLogPrime n = Real.log (Nat.nth Nat.Prime n) := rfl

lemma satisfiesBohrCondition_lamLog : SatisfiesBohrCondition lamLog := by
  refine ⟨1, zero_lt_one, fun δ hδ ↦ ⟨1 / 2, by norm_num, fun n ↦ ?_⟩⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiff : lamLog (n + 1) - lamLog n = Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    have h_eq : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [lamLog_apply (n + 1), lamLog_apply n, h_eq, ← Real.log_div hn2.ne' hn1.ne']
  have hlow : 1 / ((n : ℝ) + 2) ≤ Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn2 hn1)
    have h2 : 1 - (((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹ = 1 / ((n : ℝ) + 2) := by
      field_simp [hn1.ne', hn2.ne']; ring
    linarith
  have hhalf : (1 / 2 : ℝ) * Real.exp (-lamLog n) ≤ 1 / ((n : ℝ) + 2) := by
    rw [lamLog_apply n, Real.exp_neg, Real.exp_log hn1]
    have h1 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
    calc (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp [hn1.ne']
      _ ≤ 1 / ((n : ℝ) + 2) := one_div_le_one_div_of_le hn2 h1
  have hexp_le : Real.exp (-(1 + δ) * lamLog n) ≤ Real.exp (-lamLog n) :=
    Real.exp_le_exp.mpr (by nlinarith [isFrequency_lamLog.nonneg n])
  calc (1 / 2 : ℝ) * Real.exp (-(1 + δ) * lamLog n)
      ≤ (1 / 2 : ℝ) * Real.exp (-lamLog n) :=
        mul_le_mul_of_nonneg_left hexp_le (by norm_num)
    _ ≤ 1 / ((n : ℝ) + 2) := hhalf
    _ ≤ lamLog (n + 1) - lamLog n := hdiff.symm ▸ hlow

/-- **Ordinary Bohr's Theorem, qualitative version (`main.tex:119–120`)**:
every somewhere convergent ordinary Dirichlet series
$D = \sum a_n (n+1)^{-s}$ allowing a bounded holomorphic extension to $[\mathrm{Re} > 0]$
converges uniformly on $[\mathrm{Re} > \varepsilon]$ for every $\varepsilon > 0$. -/
theorem hasBohrProperty_lamLog : HasBohrProperty lamLog :=
  hasBohrProperty_of_satisfiesLandauCondition isFrequency_lamLog
    (satisfiesLandauCondition_of_satisfiesBohrCondition isFrequency_lamLog
      satisfiesBohrCondition_lamLog)

/-- **Ordinary Bohr's Theorem, quantitative version (Eq. (1), `main.tex:122–126`)**:
there exists a universal constant $C > 0$ such that for all $D \in \mathcal{D}_\infty^{ext}((\log
(n + 1)))$ and all $N \ge 1$ (corresponding to $N + 1 \ge 2$ in 1-based indexing),
$$\|S_N(D)\|_\infty \le C \log(N + 1) \|D\|_\infty.$$ -/
theorem norm_partialSumOp_lamLog_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : DInftyExt lamLog) {N : ℕ}, 1 ≤ N →
      (partialSumOp isFrequency_lamLog N D).norm ≤ C * Real.log ((N : ℝ) + 1) * D.norm := by
  simpa [lamLog_def] using norm_partialSumOp_le_mul_of_bohr isFrequency_lamLog
    satisfiesBohrCondition_lamLog

/-- Existence of a $\mathbb{Q}$-linearly independent frequency $\lambda$ with $L(\lambda) = \infty$
(`main.tex:752`), showing $L(\lambda) < \infty$ is not necessary for completeness of
$\mathcal{D}_\infty(\lambda)$. -/
theorem exists_linearIndependent_bohrExponent_eq_top :
    ∃ lam : ℕ → ℝ, IsFrequency lam ∧ LinearIndependent ℚ lam ∧ bohrExponent lam = ⊤ := by
  let g : ℕ → ℝ := fun n ↦ Real.log (Real.log ((n : ℝ) + 5))
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have h_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h_neg1 : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := sq_le_sq.mpr (by
            rw [abs_of_nonneg (by norm_num), abs_of_pos (Real.exp_pos _)]; exact h_half)
        _ = Real.exp ((2 : ℕ) * (-(1 / 2 : ℝ))) := (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (-1 : ℝ) := by ring_nf
    calc Real.exp 1 = (Real.exp (-1 : ℝ))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_neg1
      _ = 4 := by norm_num
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦ Real.log_pos (by
    have h3 : Real.exp 1 < (n : ℝ) + 5 := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((n : ℝ) + 5) := Real.log_lt_log (Real.exp_pos 1) h3)
  have hg_lt : ∀ n : ℕ, g n < g (n + 1) := fun n ↦
    Real.log_lt_log (Real.log_pos (by linarith))
      (Real.log_lt_log (by positivity) (by push_cast; linarith))
  have hp_log_pos : ∀ n : ℕ, 0 < Real.log (Nat.nth Nat.Prime n) := fun n ↦ by
    have hp2 : 2 ≤ Nat.nth Nat.Prime n :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).two_le
    exact Real.log_pos (by exact_mod_cast show 1 < Nat.nth Nat.Prime n by omega)
  have hrat : ∀ n : ℕ, ∃ q : ℚ, g n < (q : ℝ) * Real.log (Nat.nth Nat.Prime n) ∧
      (q : ℝ) * Real.log (Nat.nth Nat.Prime n) < g (n + 1) := fun n ↦ by
    have hdiv : g n / Real.log (Nat.nth Nat.Prime n) < g (n + 1) / Real.log (Nat.nth Nat.Prime n) :=
      div_lt_div_of_pos_right (hg_lt n) (hp_log_pos n)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hdiv
    exact ⟨q, (div_lt_iff₀ (hp_log_pos n)).mp hq1, (lt_div_iff₀ (hp_log_pos n)).mp hq2⟩
  choose q hq_low hq_high using hrat
  let lam : ℕ → ℝ := fun n ↦ (q n : ℝ) * Real.log (Nat.nth Nat.Prime n)
  have hq_ne : ∀ n : ℕ, q n ≠ 0 := fun n h0 ↦ by
    have := hq_low n; simp [h0] at this; linarith [hg_pos n]
  refine ⟨lam, ?_, ?_, ?_⟩
  · refine ⟨strictMono_nat_of_lt_succ fun n ↦ (hq_high n).trans (hq_low (n + 1)),
      le_of_lt ((hg_pos 0).trans (hq_low 0)), ?_⟩
    refine tendsto_atTop_atTop.mpr fun B ↦ ⟨⌈Real.exp (Real.exp B)⌉₊ + 1, fun n hn ↦ ?_⟩
    have h1 : Real.exp (Real.exp B) ≤ (⌈Real.exp (Real.exp B)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp (Real.exp B)⌉₊ : ℝ) + 1 ≤ (n : ℝ) + 5 := by
      have : (⌈Real.exp (Real.exp B)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : Real.exp B < Real.log ((n : ℝ) + 5) := by
      calc Real.exp B = Real.log (Real.exp (Real.exp B)) := (Real.log_exp _).symm
        _ < Real.log ((n : ℝ) + 5) := Real.log_lt_log (Real.exp_pos _) (by linarith)
    have h4 : B < g n := by
      calc B = Real.log (Real.exp B) := (Real.log_exp B).symm
        _ < Real.log (Real.log ((n : ℝ) + 5)) := Real.log_lt_log (Real.exp_pos B) h3
    exact le_of_lt (h4.trans (hq_low n))
  · convert linearIndependent_log_nthPrime.units_smul (fun n ↦ Units.mk0 (q n) (hq_ne n)) using 1
    ext n; simp [lam, lamLogPrime_apply, Rat.smul_def]
  · rw [bohrExponent_eq, eq_top_iff]
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    obtain ⟨r, hyr, _⟩ := EReal.exists_between_coe_real hy
    let R : ℝ := max r 2
    have hR2 : 2 ≤ R := le_max_right r 2
    refine hyr.le.trans (le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
      ⟨⊤, Eventually.of_forall fun _ ↦ le_top⟩)
    let M : ℕ := ⌈Real.exp (Real.exp (4 * R))⌉₊ + 16
    filter_upwards [eventually_ge_atTop M] with n hn
    have hlam_pos : 0 < lam n := (hg_pos n).trans (hq_low n)
    rw [bohrExponentTerm_eq, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlam_pos),
      EReal.coe_le_coe_iff]
    set u : ℝ := Real.log ((n : ℝ) + 1)
    have hn_exp : Real.exp (Real.exp (4 * R)) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (by omega) hn)
    have hu_ge_exp : Real.exp (4 * R) ≤ u := by
      calc Real.exp (4 * R) = Real.log (Real.exp (Real.exp (4 * R))) := (Real.log_exp _).symm
        _ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (Real.exp_pos _) (by linarith)
    have hu_ge_sq : 8 * R ^ 2 ≤ u := by
      have h_quad : 8 * R ^ 2 ≤ Real.exp (4 * R) := by
        have h1 : 1 + R ≤ Real.exp R := by linarith [Real.add_one_le_exp R]
        have h2 : 4 * R ≤ Real.exp (2 * R) := by
          calc 4 * R ≤ (1 + R) ^ 2 := by nlinarith
            _ ≤ (Real.exp R) ^ 2 := sq_le_sq.mpr (by
                rw [abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]; exact h1)
            _ = Real.exp ((2 : ℕ) * R) := (Real.exp_nat_mul _ 2).symm
            _ = Real.exp (2 * R) := by norm_num
        calc 8 * R ^ 2 ≤ (4 * R) ^ 2 := by nlinarith
          _ ≤ (Real.exp (2 * R)) ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)]; exact h2)
          _ = Real.exp ((2 : ℕ) * (2 * R)) := (Real.exp_nat_mul _ 2).symm
          _ = Real.exp (4 * R) := by ring_nf
      exact h_quad.trans hu_ge_exp
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge_sq
    have h_g_le_2u : g (n + 1) ≤ Real.log (2 * u) := by
      refine Real.log_le_log (Real.log_pos (by push_cast; linarith)) ?_
      have h_n4 : ((n + 1 : ℕ) : ℝ) + 5 ≤ ((n : ℝ) + 1) ^ 2 := by
        have h_n16 : (16 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 16 ≤ n by omega)
        push_cast; nlinarith
      calc Real.log (((n + 1 : ℕ) : ℝ) + 5) ≤ Real.log (((n : ℝ) + 1) ^ 2) :=
            Real.log_le_log (by positivity) h_n4
        _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
        _ = 2 * u := rfl
    have h_log2u : Real.log (2 * u) ≤ 2 * Real.sqrt (2 * u) := by
      have h1 : Real.log (2 * u) = 2 * Real.log (Real.sqrt (2 * u)) := by
        calc Real.log (2 * u) = Real.log ((Real.sqrt (2 * u)) ^ 2) := by
              rw [Real.sq_sqrt (by positivity)]
          _ = 2 * Real.log (Real.sqrt (2 * u)) := by rw [Real.log_pow]; norm_num
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.sqrt (2 * u))
      linarith
    have h_sqrt_le_div : 2 * Real.sqrt (2 * u) ≤ u / R := by
      rw [le_div_iff₀ (by positivity : 0 < R)]
      have h_sq : (2 * Real.sqrt (2 * u) * R) ^ 2 ≤ u ^ 2 := by
        calc (2 * Real.sqrt (2 * u) * R) ^ 2 = (8 * R ^ 2) * (Real.sqrt (2 * u) ^ 2 / 2) := by
              ring
          _ = (8 * R ^ 2) * u := by rw [Real.sq_sqrt (by positivity)]; ring
          _ ≤ u * u := mul_le_mul_of_nonneg_right hu_ge_sq hu_pos.le
          _ = u ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' h_sq hu_pos.le).2
    have h_lam_le : lam n ≤ u / R :=
      le_of_lt ((hq_high n).trans_le (h_g_le_2u.trans (h_log2u.trans h_sqrt_le_div)))
    have hr_le : r * lam n ≤ u := by
      have h1 : r * lam n ≤ R * lam n := mul_le_mul_of_nonneg_right (le_max_left r 2) hlam_pos.le
      have h2 : R * lam n ≤ R * (u / R) := mul_le_mul_of_nonneg_left h_lam_le (by positivity)
      rw [mul_div_cancel₀ _ (by positivity : R ≠ 0)] at h2
      exact h1.trans h2
    exact (le_div_iff₀ hlam_pos).mpr hr_le

end Papers.arxiv_1812_04925
