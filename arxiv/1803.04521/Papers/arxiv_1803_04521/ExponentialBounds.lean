module

public import Papers.arxiv_1803_04521.Moments

import Mathlib.Analysis.Convex.Integral

/-!
# Exponential Moment Bounds and Sub-Gaussian Norm Estimates

Exponential moment bounds and $\psi_2$ Orlicz norm estimates for the without-replacement
root-of-unity subset-sum random variables $X_l(m, N) = U_l(m, N) + i V_l(m, N)$ from Section 2
of Romeo Meštrović, "A note on some sub-Gaussian random variables" (`arXiv:1803.04521v1`).

## Main declarations

* **Exponential moment bounds (unit-normalized)**: `theorem_2_1_i`, `theorem_2_1_ii`,
  `theorem_2_1_iii`.
* **Exponential moment bounds (unnormalized)**: `theorem_2_2_i`, `theorem_2_2_ii`,
  `theorem_2_2_iii`.
* **Sub-Gaussian tail and Orlicz $\psi_2$ norm bounds**: `proposition_2_3_i`,
  `proposition_2_3_ii`, `proposition_2_3_iii`.
* **Equivalent sub-Gaussian norm $\Vert \cdot \Vert_{\psi_2}'$ and moment-growth norm bounds**:
  `subGaussianNormPrime_norm_rvX_bounds`, `subGaussianNormPrime_rvU_bounds`,
  `subGaussianNormPrime_rvV_bounds`, `subGaussianNormMoment_norm_rvX_le`,
  `subGaussianNormMoment_rvU_le`, `subGaussianNormMoment_rvV_le`,
  `intendedDomain_three_one_one_witness`.

## Source correspondence

`main.tex` (`arXiv:1803.04521v1`), Section 2 (Theorem 2.1, Theorem 2.2, Proposition 2.3,
the equivalent norm $\Vert \cdot \Vert_{\psi_2}' = \Vert \cdot \Vert_{\psi_2}$ in lines 454–464,
and the moment-growth sub-Gaussian norm bound $\Vert X \Vert_{\psi_2}'' \le \Vert X \Vert_{\infty}$
in line 492) and Section 3 (Proofs of Theorem 2.1, Theorem 2.2, and Proposition 2.3).

## Formalization notes

Theorem 2.1(iii), Theorem 2.2(iii), and Proposition 2.3(iii) require $N \ne 2l$; when $N = 2l$
($l \ge 1$), $V_l(m, 2l) = 0$ identically so the positive lower bounds fail for $m < N$. See
`Papers/arxiv_1803_04521/Errata.lean` and `README.md` (`## Formalization Notes`) for counterexamples
at $(N, l, m) = (2, 1, 1)$ and the amended statements.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1803_04521

/-! ### General exponential moment and second-moment bounds on `SubsetOmega N m` -/

section Helpers

private lemma exp_mul_sq_integral_bounds {N m : ℕ} (hmN : m ≤ N) {Y : SubsetOmega N m → ℝ}
    {c L : ℝ} (hc : 0 ≤ c) (hbound : ∀ S : SubsetOmega N m, |Y S| ≤ (m : ℝ))
    (hL : L ≤ ∫ S, (Y S) ^ 2 ∂(uniformSubsetMeasure N m)) :
    Real.exp (c * L) ≤
      ∫ S, Real.exp (c * (Y S) ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (c * (Y S) ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp (c * (m : ℝ) ^ 2) := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  refine ⟨?_, ?_⟩
  · have hjensen : Real.exp (∫ S, c * (Y S) ^ 2 ∂μ) ≤ ∫ S, Real.exp (c * (Y S) ^ 2) ∂μ :=
      convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ Set.mem_univ _) Integrable.of_finite Integrable.of_finite
    rw [integral_const_mul] at hjensen
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hc)).trans hjensen
  · have hpt : ∀ S : SubsetOmega N m, Real.exp (c * (Y S) ^ 2) ≤ Real.exp (c * (m : ℝ) ^ 2) := by
      intro S
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound S) 2
    have hmono := integral_mono (μ := μ) Integrable.of_finite
      (integrable_const (Real.exp (c * (m : ℝ) ^ 2))) hpt
    simpa [integral_const, probReal_univ] using hmono

private lemma exp_div_sq_integral_bounds {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    {Y : SubsetOmega N m → ℝ} {L : ℝ} (hbound : ∀ S : SubsetOmega N m, |Y S| ≤ (m : ℝ))
    (hL : L ≤ ∫ S, (Y S) ^ 2 ∂(uniformSubsetMeasure N m)) :
    Real.exp (L / (m : ℝ) ^ 2) ≤
      ∫ S, Real.exp (Y S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (Y S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hlo, hhi⟩ :=
    exp_mul_sq_integral_bounds hmN (by positivity : 0 ≤ 1 / (m : ℝ) ^ 2) hbound hL
  have hrew : ∀ S : SubsetOmega N m,
      Real.exp (1 / (m : ℝ) ^ 2 * Y S ^ 2) = Real.exp (Y S ^ 2 / (m : ℝ) ^ 2) := fun S ↦ by
    rw [one_div_mul_eq_div]
  simp_rw [hrew, one_div_mul_eq_div] at hlo hhi
  have harg_hi : (m : ℝ) ^ 2 / (m : ℝ) ^ 2 = 1 := div_self (pow_ne_zero 2 hm_ne)
  rw [harg_hi] at hhi
  exact ⟨hlo, hhi⟩

private lemma variance_term_le_sq {N m : ℕ} (hN2 : 2 ≤ N) (hm1 : 1 ≤ m) :
    (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := zero_le_one.trans hm_ge1
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hle1 : (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) ≤ (m : ℝ) := by
    rw [div_le_iff₀ hNm1_pos]
    nlinarith
  nlinarith

private lemma rvX_zero_eq (N m : ℕ) (S : SubsetOmega N m) : rvX N 0 m S = (m : ℂ) := by
  rw [rvX_def]
  have h1 : ∀ n ∈ S.sets, rootUnit N 0 n = 1 := fun n _ ↦ rootUnit_freq_zero N n
  rw [Finset.sum_congr rfl h1, Finset.sum_const, S.card_sets, nsmul_eq_mul, mul_one]

private lemma le_integral_norm_sq_rvX {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) ≤
      ∫ S, ‖rvX N l m S‖ ^ 2 ∂(uniformSubsetMeasure N m) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · let μ := uniformSubsetMeasure N m
    have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
    have hpt : ∀ S : SubsetOmega N m, ‖rvX N 0 m S‖ ^ 2 = (m : ℝ) ^ 2 := fun S ↦ by
      rw [rvX_zero_eq, Complex.norm_natCast]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
    exact variance_term_le_sq hN2 hm1
  · exact (integral_norm_sq_rvX_eq hl1 hl hm1 hmN).ge

private lemma le_integral_rvU_sq {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1)) ≤
      ∫ S, (rvU N l m S) ^ 2 ∂(uniformSubsetMeasure N m) := by
  have hhalf_le : (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1)) ≤
      (m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1) := by
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hNm_nonneg : (0 : ℝ) ≤ (N : ℝ) - (m : ℝ) := by
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      linarith
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    rw [div_le_div_iff₀ (mul_pos two_pos hNm1_pos) hNm1_pos]
    nlinarith [mul_nonneg hm_nonneg hNm_nonneg]
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · let μ := uniformSubsetMeasure N m
    have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
    have hpt : ∀ S : SubsetOmega N m, (rvU N 0 m S) ^ 2 = (m : ℝ) ^ 2 := fun S ↦ by
      rw [rvU_def, rvX_zero_eq, Complex.natCast_re]
    simp_rw [hpt]
    rw [integral_const, probReal_univ, one_smul]
    exact hhalf_le.trans (variance_term_le_sq hN2 hm1)
  · by_cases hN2l : N = 2 * l
    · rw [integral_rvU_sq_eq_of_eq_two_mul hl1 hl hm1 hmN hN2l]
      exact hhalf_le
    · exact (integral_rvU_sq_eq hl1 hl hm1 hmN hN2l).ge

private lemma le_integral_rvV_sq {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    (m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1)) ≤
      ∫ S, (rvV N l m S) ^ 2 ∂(uniformSubsetMeasure N m) := by
  have hNm1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  rw [integral_rvV_sq_eq hl1 hl2 hm1 hmN hN2l]

private lemma subGaussian_bounds_of_abs_le {N m : ℕ} (hmN : m ≤ N) {Y : SubsetOmega N m → ℝ}
    {L : ℝ} (hbound : ∀ S : SubsetOmega N m, |Y S| ≤ (m : ℝ))
    (hL : L ≤ ∫ S, (Y S) ^ 2 ∂(uniformSubsetMeasure N m)) :
    IsSubGaussianTail Y (uniformSubsetMeasure N m) ∧
    Real.sqrt (L / Real.log 2) ≤
      ProbabilityTheory.psiOrliczNorm 2 Y (uniformSubsetMeasure N m) ∧
    ProbabilityTheory.psiOrliczNorm 2 Y (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  have hYm : AEStronglyMeasurable Y μ := Measurable.aestronglyMeasurable .of_discrete
  obtain ⟨hmem, hupper⟩ :=
    psiOrliczNorm_two_le_of_abs_le hYm (Nat.cast_nonneg m) (ae_of_all _ hbound)
  refine ⟨isSubGaussianTail_of_memOrliczPsi_two hYm hmem, ?_, hupper⟩
  have hsq_bound :=
    sqrt_integral_sq_div_log_two_le_psiOrliczNorm_two hYm hmem (Integrable.of_finite (μ := μ))
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hdiv : L / Real.log 2 ≤ (∫ S, (Y S) ^ 2 ∂μ) / Real.log 2 :=
    div_le_div_of_nonneg_right hL hlog2
  exact (Real.sqrt_le_sqrt hdiv).trans hsq_bound

end Helpers

/-! ### Exponential moment bounds for normalized subset sums -/

section NormalizedExpBounds

/-- Exponential moment lower and upper bounds for $|X_l(m, N)| / m$ under
`uniformSubsetMeasure N m`, valid for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem theorem_2_1_i {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (‖rvX N l m S‖ ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (‖rvX N l m S‖ ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbound : ∀ S : SubsetOmega N m, |‖rvX N l m S‖| ≤ (m : ℝ) := fun S ↦ by
    rw [abs_norm]
    exact norm_rvX_le N l m S
  obtain ⟨hlo, hhi⟩ :=
    exp_div_sq_integral_bounds hm1 hmN hbound (le_integral_norm_sq_rvX hN2 hl hm1 hmN)
  have harg_lo : ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) / (m : ℝ) ^ 2 =
      ((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1)) := by
    field_simp [hm_ne]
  rw [harg_lo] at hlo
  exact ⟨hlo, hhi⟩

/-- Exponential moment lower and upper bounds for $U_l(m, N) / m$ under
`uniformSubsetMeasure N m`, valid for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem theorem_2_1_ii {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp (((N : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvU N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (rvU N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hlo, hhi⟩ :=
    exp_div_sq_integral_bounds hm1 hmN (abs_rvU_le N l m) (le_integral_rvU_sq hN2 hl hm1 hmN)
  have harg_lo : ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) / (m : ℝ) ^ 2 =
      ((N : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * ((N : ℝ) - 1)) := by
    field_simp [hm_ne]
  rw [harg_lo] at hlo
  exact ⟨hlo, hhi⟩

/-- Exponential moment lower and upper bounds for $V_l(m, N) / m$ under
`uniformSubsetMeasure N m`, valid for $2 \le N$, $1 \le l \le N - 1$, $N \ne 2l$, and
$1 \le m \le N$. -/
theorem theorem_2_1_iii {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp (((N : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (rvV N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hlo, hhi⟩ := exp_div_sq_integral_bounds hm1 hmN (abs_rvV_le N l m)
    (le_integral_rvV_sq hN2 hl1 hl2 hN2l hm1 hmN)
  have harg_lo : ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) / (m : ℝ) ^ 2 =
      ((N : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * ((N : ℝ) - 1)) := by
    field_simp [hm_ne]
  rw [harg_lo] at hlo
  exact ⟨hlo, hhi⟩

end NormalizedExpBounds

/-! ### Exponential moment bounds for unnormalized subset sums -/

section UnnormalizedExpBounds

/-- Exponential moment lower and upper bounds for $|X_l(m, N)|$ under `uniformSubsetMeasure N m`,
valid for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem theorem_2_2_i {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) ≤
      ∫ S, Real.exp (‖rvX N l m S‖ ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (‖rvX N l m S‖ ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp ((m : ℝ) ^ 2) := by
  have hbound : ∀ S : SubsetOmega N m, |‖rvX N l m S‖| ≤ (m : ℝ) := fun S ↦ by
    rw [abs_norm]
    exact norm_rvX_le N l m S
  obtain ⟨hlo, hhi⟩ :=
    exp_mul_sq_integral_bounds hmN zero_le_one hbound (le_integral_norm_sq_rvX hN2 hl hm1 hmN)
  simpa only [one_mul] using And.intro hlo hhi

/-- Exponential moment lower and upper bounds for $U_l(m, N)$ under `uniformSubsetMeasure N m`,
valid for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem theorem_2_2_ii {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvU N l m S ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (rvU N l m S ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp ((m : ℝ) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := exp_mul_sq_integral_bounds hmN zero_le_one (abs_rvU_le N l m)
    (le_integral_rvU_sq hN2 hl hm1 hmN)
  simpa only [one_mul] using And.intro hlo hhi

/-- Exponential moment lower and upper bounds for $V_l(m, N)$ under `uniformSubsetMeasure N m`,
valid for $2 \le N$, $1 \le l \le N - 1$, $N \ne 2l$, and $1 \le m \le N$. -/
theorem theorem_2_2_iii {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV N l m S ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (rvV N l m S ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp ((m : ℝ) ^ 2) := by
  obtain ⟨hlo, hhi⟩ := exp_mul_sq_integral_bounds hmN zero_le_one (abs_rvV_le N l m)
    (le_integral_rvV_sq hN2 hl1 hl2 hN2l hm1 hmN)
  simpa only [one_mul] using And.intro hlo hhi

end UnnormalizedExpBounds

/-! ### Sub-Gaussian tail, Orlicz $\psi_2$ norm, and moment-growth norm bounds -/

section SubGaussianBounds

/-- Sub-Gaussian tail property and two-sided $\psi_2$ Orlicz norm bounds for $|X_l(m, N)|$ under
`uniformSubsetMeasure N m`, valid for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem proposition_2_3_i {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    IsSubGaussianTail (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ∧
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (((N : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ∧
    ProbabilityTheory.psiOrliczNorm 2 (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  have hbound : ∀ S : SubsetOmega N m, |‖rvX N l m S‖| ≤ (m : ℝ) := fun S ↦ by
    rw [abs_norm]
    exact norm_rvX_le N l m S
  obtain ⟨htail, hlo, hhi⟩ :=
    subGaussian_bounds_of_abs_le hmN hbound (le_integral_norm_sq_rvX hN2 hl hm1 hmN)
  rw [div_div] at hlo
  exact ⟨htail, hlo, hhi⟩

/-- Sub-Gaussian tail property and two-sided $\psi_2$ Orlicz norm bounds for $U_l(m, N)$ under
`uniformSubsetMeasure N m`, valid for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem proposition_2_3_ii {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    IsSubGaussianTail (rvU N l m) (uniformSubsetMeasure N m) ∧
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (rvU N l m) (uniformSubsetMeasure N m) ∧
    ProbabilityTheory.psiOrliczNorm 2 (rvU N l m) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  obtain ⟨htail, hlo, hhi⟩ :=
    subGaussian_bounds_of_abs_le hmN (abs_rvU_le N l m) (le_integral_rvU_sq hN2 hl hm1 hmN)
  rw [div_div] at hlo
  exact ⟨htail, hlo, hhi⟩

/-- Sub-Gaussian tail property and two-sided $\psi_2$ Orlicz norm bounds for $V_l(m, N)$ under
`uniformSubsetMeasure N m`, valid for $2 \le N$, $1 \le l \le N - 1$, $N \ne 2l$, and
$1 \le m \le N$. -/
theorem proposition_2_3_iii {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    IsSubGaussianTail (rvV N l m) (uniformSubsetMeasure N m) ∧
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m) ∧
    ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  obtain ⟨htail, hlo, hhi⟩ := subGaussian_bounds_of_abs_le hmN (abs_rvV_le N l m)
    (le_integral_rvV_sq hN2 hl1 hl2 hN2l hm1 hmN)
  rw [div_div] at hlo
  exact ⟨htail, hlo, hhi⟩

/-- Two-sided bounds on the equivalent sub-Gaussian norm $\Vert |X_l(m, N)| \Vert_{\psi_2}'$
for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem subGaussianNormPrime_norm_rvX_bounds {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (((N : ℝ) - 1) * Real.log 2)) ≤
      subGaussianNormPrime (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ∧
    subGaussianNormPrime (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (fun S ↦ ‖rvX N l m S‖) μ :=
    Measurable.aestronglyMeasurable .of_discrete
  have hmem : MemOrliczPsi 2 (fun S ↦ ‖rvX N l m S‖) μ :=
    (psiOrliczNorm_two_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ fun S ↦ by
      rw [abs_norm]; exact norm_rvX_le N l m S)).1
  rw [subGaussianNormPrime_eq_psiOrliczNorm_two hm hmem]
  exact (proposition_2_3_i hN2 hl hm1 hmN).2

/-- Two-sided bounds on the equivalent sub-Gaussian norm $\Vert U_l(m, N) \Vert_{\psi_2}'$
for $2 \le N$, $0 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem subGaussianNormPrime_rvU_bounds {N l m : ℕ} (hN2 : 2 ≤ N) (hl : l ≤ N - 1)
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1) * Real.log 2)) ≤
      subGaussianNormPrime (rvU N l m) (uniformSubsetMeasure N m) ∧
    subGaussianNormPrime (rvU N l m) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (rvU N l m) μ := Measurable.aestronglyMeasurable .of_discrete
  have hmem : MemOrliczPsi 2 (rvU N l m) μ :=
    (psiOrliczNorm_two_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ (abs_rvU_le N l m))).1
  rw [subGaussianNormPrime_eq_psiOrliczNorm_two hm hmem]
  exact (proposition_2_3_ii hN2 hl hm1 hmN).2

/-- Two-sided bounds on the equivalent sub-Gaussian norm $\Vert V_l(m, N) \Vert_{\psi_2}'$
for $2 \le N$, $1 \le l \le N - 1$, $N \ne 2l$, and $1 \le m \le N$. -/
theorem subGaussianNormPrime_rvV_bounds {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1) * Real.log 2)) ≤
      subGaussianNormPrime (rvV N l m) (uniformSubsetMeasure N m) ∧
    subGaussianNormPrime (rvV N l m) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (rvV N l m) μ := Measurable.aestronglyMeasurable .of_discrete
  have hmem : MemOrliczPsi 2 (rvV N l m) μ :=
    (psiOrliczNorm_two_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ (abs_rvV_le N l m))).1
  rw [subGaussianNormPrime_eq_psiOrliczNorm_two hm hmem]
  exact (proposition_2_3_iii hN2 hl1 hl2 hN2l hm1 hmN).2

/-- Upper bound $\Vert |X_l(m, N)| \Vert_{\psi_2}'' \le m$ on the moment-growth sub-Gaussian norm
for $m \le N$. -/
theorem subGaussianNormMoment_norm_rvX_le {N l m : ℕ} (hmN : m ≤ N) :
    subGaussianNormMoment (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) ≤ (m : ℝ) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure N m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) :=
    Measurable.aestronglyMeasurable .of_discrete
  exact subGaussianNormMoment_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ fun S ↦ by
    rw [abs_norm]
    exact norm_rvX_le N l m S)

/-- Upper bound $\Vert U_l(m, N) \Vert_{\psi_2}'' \le m$ on the moment-growth sub-Gaussian norm
for $m \le N$. -/
theorem subGaussianNormMoment_rvU_le {N l m : ℕ} (hmN : m ≤ N) :
    subGaussianNormMoment (rvU N l m) (uniformSubsetMeasure N m) ≤ (m : ℝ) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure N m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (rvU N l m) (uniformSubsetMeasure N m) :=
    Measurable.aestronglyMeasurable .of_discrete
  exact subGaussianNormMoment_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ (abs_rvU_le N l m))

/-- Upper bound $\Vert V_l(m, N) \Vert_{\psi_2}'' \le m$ on the moment-growth sub-Gaussian norm
for $m \le N$. -/
theorem subGaussianNormMoment_rvV_le {N l m : ℕ} (hmN : m ≤ N) :
    subGaussianNormMoment (rvV N l m) (uniformSubsetMeasure N m) ≤ (m : ℝ) := by
  have hprob : IsProbabilityMeasure (uniformSubsetMeasure N m) :=
    isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (rvV N l m) (uniformSubsetMeasure N m) :=
    Measurable.aestronglyMeasurable .of_discrete
  exact subGaussianNormMoment_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ (abs_rvV_le N l m))

/-- Non-degenerate intended-domain inhabitation witness at $(N, l, m) = (3, 1, 1)$:
$2 \le 3$, $1 \le 1 \le 2$, $3 \ne 2 \cdot 1$, $\gcd(3, 1) = 1$, $1 \le 1 \le 3$, and both
$\mathbb{E}[U_1(1, 3)^2] = 1/2 > 0$ and $\mathbb{E}[V_1(1, 3)^2] = 1/2 > 0$, verifying that all
standing hypotheses and non-degeneracy conditions of Theorems 2.1–2.2 and Propositions 2.3, 2.4,
and 2.6 are jointly satisfied by a genuinely complex-valued subset-sum random variable. -/
theorem intendedDomain_three_one_one_witness :
    2 ≤ (3 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3 - 1 ∧ (3 : ℕ) ≠ 2 * 1 ∧
      Nat.Coprime 3 1 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 3 ∧
      0 < ∫ S, (rvU 3 1 1 S) ^ 2 ∂(uniformSubsetMeasure 3 1) ∧
      0 < ∫ S, (rvV 3 1 1 S) ^ 2 ∂(uniformSubsetMeasure 3 1) := by
  refine ⟨by omega, by omega, by omega, by omega, by decide, by omega, by omega, ?_, ?_⟩
  · rw [integral_rvU_sq_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
    norm_num
  · rw [integral_rvV_sq_eq (by omega) (by omega) (by omega) (by omega) (by omega)]
    norm_num

end SubGaussianBounds

end Papers.arxiv_1803_04521

end
