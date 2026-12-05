module

public import Papers.arxiv_1803_04521.Moments

import Papers.arxiv_1803_04521.ExponentialBounds

/-!
# Formalization Notes: Degeneracy of $V_l(m, N)$ When $N = 2l$

Formal counterexamples, structural $N = 2l$ characterization, and amended statements for the
$N = 2l$ omission in Section 2 of Romeo Meštrović, "A note on some sub-Gaussian random variables"
(`arXiv:1803.04521v1`).

## Main declarations

* **Root-of-unity and random-variable degeneracy at $N = 2l$**:
  `rootUnit_eq_neg_one_pow_of_eq_two_mul`, `rvX_eq_ofReal_rvU_of_eq_two_mul`,
  `norm_rvX_eq_abs_rvU_of_eq_two_mul`, `integral_exp_rvV_sq_of_eq_two_mul`,
  `psiOrliczNorm_two_rvV_eq_zero_of_eq_two_mul`, `subGaussianNormPrime_rvV_eq_zero_of_eq_two_mul`,
  `subGaussianNormMoment_rvV_eq_zero_of_eq_two_mul`, `isSubGaussianTail_rvV_of_eq_two_mul`.
* **Sharpness for $U_l(m, 2l)$ when $N = 2l$**:
  `integral_exp_rvU_sq_eq_integral_exp_norm_rvX_sq_of_eq_two_mul`,
  `psiOrliczNorm_two_rvU_eq_norm_rvX_of_eq_two_mul`, `theorem_2_1_ii_sharp_of_eq_two_mul`,
  `theorem_2_2_ii_sharp_of_eq_two_mul`, `proposition_2_3_ii_sharp_of_eq_two_mul`.
* **Counterexamples at $(N, l, m) = (2, 1, 1)$ and general $N = 2l$**:
  `two_one_one_admissible`, `not_theorem_2_1_iii_at_two_one_one`,
  `not_theorem_2_2_iii_at_two_one_one`, `not_proposition_2_3_iii_at_two_one_one`,
  `not_theorem_2_1_iii_of_eq_two_mul`, `not_theorem_2_2_iii_of_eq_two_mul`,
  `not_proposition_2_3_iii_of_eq_two_mul`.
* **Amended statements with $N \ne 2l$**: `theorem_2_1_iii_repaired`,
  `theorem_2_2_iii_repaired`, `proposition_2_3_iii_repaired`.

## Source correspondence

`main.tex` (`arXiv:1803.04521v1`), Section 2 (Theorem 2.1(iii) at lines 375–377,
Theorem 2.2(iii) at lines 402–404, and Proposition 2.3(iii) at lines 513–515) and Section 3
(lines 634–638, which cite the second equality of Eq. (6) without assuming $N \ne 2l$).

## Formalization notes

In `main.tex`, Theorem 2.1(iii), Theorem 2.2(iii), and Proposition 2.3(iii) omit the hypothesis
$N \ne 2l$ required by Eq. (6) (`main.tex:204–208`). Whenever $N = 2l$ with $l \ge 1$, every root
$e^{-i 2 n l \pi / (2l)} = (-1)^n$ is real, so $X_l(m, 2l) = U_l(m, 2l) \in \mathbb{R}$ and
$V_l(m, 2l) = 0$ identically. Consequently, for any $1 \le m < N$, the left-hand side lower
bounds in part (iii) are strictly greater than $1$ (in Theorems 2.1(iii) and 2.2(iii)) or
strictly positive (in Proposition 2.3(iii)), whereas the integrals and $\psi_2$ norm evaluate to
$1$ and $0$, respectively. Adding $N \ne 2l$ repairs all three parts.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_1803_04521

/-! ### Collapse of exponential moments and sub-Gaussian norms of `rvV` when `N = 2 * l` -/

section DegenerateCase

/-- When $N = 2l$ ($1 \le l$), every root of unity $e^{-i 2 n l \pi / N}$ equals $(-1)^n$. -/
theorem rootUnit_eq_neg_one_pow_of_eq_two_mul {N l : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l) (n : ℕ) :
    rootUnit N l n = (-1 : ℂ) ^ n := by
  subst hN2l
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : -Complex.I * 2 * Real.pi * (n : ℂ) * (l : ℂ) / ((2 * l : ℕ) : ℂ) =
      -((n : ℂ) * (Real.pi * Complex.I)) := by
    push_cast
    field_simp [hl0]
  rw [rootUnit_def, ← Complex.exp_pi_mul_I, harg, Complex.exp_neg, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, ← inv_pow, inv_neg, inv_one]

/-- When $N = 2l$ ($1 \le l$), $X_l(m, 2l)$ is purely real and equals
$(U_l(m, 2l) : \mathbb{C})$. -/
theorem rvX_eq_ofReal_rvU_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l)
    (S : SubsetOmega N m) :
    rvX N l m S = (rvU N l m S : ℂ) := by
  rw [rvX_eq_re_add_im, rvV_eq_zero_of_eq_two_mul hl1 hN2l S, Complex.ofReal_zero, zero_mul,
    add_zero]

/-- When $N = 2l$ ($1 \le l$), $|X_l(m, 2l)(S)| = |U_l(m, 2l)(S)|$ pointwise. -/
theorem norm_rvX_eq_abs_rvU_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l)
    (S : SubsetOmega N m) :
    ‖rvX N l m S‖ = |rvU N l m S| := by
  rw [rvX_eq_ofReal_rvU_of_eq_two_mul hl1 hN2l S, Complex.norm_real, Real.norm_eq_abs]

/-- When $N = 2l$ ($1 \le l$) and $m \le N$, $V_l(m, 2l) = 0$ identically, so
$\mathbb{E}[\exp(c \, V_l(m, 2l)^2)] = 1$ for every real $c$. -/
theorem integral_exp_rvV_sq_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l)
    (hmN : m ≤ N) (c : ℝ) :
    ∫ S, Real.exp (c * rvV N l m S ^ 2) ∂(uniformSubsetMeasure N m) = 1 := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  have hpt : ∀ S : SubsetOmega N m, Real.exp (c * rvV N l m S ^ 2) = 1 := fun S ↦ by
    rw [rvV_eq_zero_of_eq_two_mul hl1 hN2l S, zero_pow two_ne_zero, mul_zero, Real.exp_zero]
  simp_rw [hpt]
  rw [integral_const, probReal_univ, one_smul]

/-- When $N = 2l$ ($1 \le l$), $\Vert V_l(m, 2l) \Vert_{\psi_2} = 0$. -/
theorem psiOrliczNorm_two_rvV_eq_zero_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l) :
    ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m) = 0 := by
  have hzero : rvV N l m = 0 := funext fun S ↦ rvV_eq_zero_of_eq_two_mul hl1 hN2l S
  rw [hzero, psiOrliczNorm_def, eOrliczPsiNorm_zero zero_lt_two, ENNReal.toReal_zero]

/-- When $N = 2l$ ($1 \le l$) and $m \le N$, $\Vert V_l(m, 2l) \Vert_{\psi_2}' = 0$. -/
theorem subGaussianNormPrime_rvV_eq_zero_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l)
    (hmN : m ≤ N) :
    subGaussianNormPrime (rvV N l m) (uniformSubsetMeasure N m) = 0 := by
  let μ := uniformSubsetMeasure N m
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformSubsetMeasure hmN
  have hm : AEStronglyMeasurable (rvV N l m) μ := Measurable.aestronglyMeasurable .of_discrete
  have hmem : MemOrliczPsi 2 (rvV N l m) μ :=
    (psiOrliczNorm_two_le_of_abs_le hm (Nat.cast_nonneg m) (ae_of_all _ (abs_rvV_le N l m))).1
  rw [subGaussianNormPrime_eq_psiOrliczNorm_two hm hmem,
    psiOrliczNorm_two_rvV_eq_zero_of_eq_two_mul hl1 hN2l]

/-- When $N = 2l$ ($1 \le l$), $\Vert V_l(m, 2l) \Vert_{\psi_2}'' = 0$. -/
theorem subGaussianNormMoment_rvV_eq_zero_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l)
    (hN2l : N = 2 * l) :
    subGaussianNormMoment (rvV N l m) (uniformSubsetMeasure N m) = 0 := by
  rw [subGaussianNormMoment_def]
  have hterm : ∀ p : ℝ,
      (⨆ (_ : p ∈ Set.Ici (1 : ℝ)),
        p ^ (-(1 / 2 : ℝ)) *
          (∫ S, |rvV N l m S| ^ p ∂(uniformSubsetMeasure N m)) ^ (1 / p)) = 0 := by
    intro p
    by_cases hp : p ∈ Set.Ici (1 : ℝ)
    · have hp0 : 0 < p := zero_lt_one.trans_le hp
      have hp_inv0 : 0 < 1 / p := one_div_pos.mpr hp0
      rw [ciSup_pos hp]
      have hpt : ∀ S : SubsetOmega N m, |rvV N l m S| ^ p = 0 := fun S ↦ by
        rw [rvV_eq_zero_of_eq_two_mul hl1 hN2l S, abs_zero, Real.zero_rpow hp0.ne']
      simp_rw [hpt]
      rw [integral_zero, Real.zero_rpow hp_inv0.ne', mul_zero]
    · have : IsEmpty (p ∈ Set.Ici (1 : ℝ)) := ⟨fun h ↦ hp h⟩
      rw [iSup_of_empty', Real.sSup_empty]
  simp_rw [hterm]
  exact Real.iSup_const_zero

/-- Even when $N = 2l$ ($1 \le l$), $V_l(m, 2l) = 0$ still satisfies the sub-Gaussian tail
property. -/
theorem isSubGaussianTail_rvV_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l) (hN2l : N = 2 * l) :
    IsSubGaussianTail (rvV N l m) (uniformSubsetMeasure N m) := by
  refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
  have hempty : {S : SubsetOmega N m | t < |rvV N l m S|} = ∅ := by
    ext S
    simp [rvV_eq_zero_of_eq_two_mul hl1 hN2l S, not_lt_of_ge ht]
  rw [hempty, measureReal_empty]
  exact Real.exp_nonneg _

end DegenerateCase

/-! ### Sharpness for `rvU` when `N = 2 * l` -/

section RealPartSharpness

/-- When $N = 2l$ ($1 \le l$), exponential moments of $U_l(m, 2l)^2$ equal those of
$|X_l(m, 2l)|^2$. -/
theorem integral_exp_rvU_sq_eq_integral_exp_norm_rvX_sq_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l)
    (hN2l : N = 2 * l) (c : ℝ) :
    ∫ S, Real.exp (c * rvU N l m S ^ 2) ∂(uniformSubsetMeasure N m) =
      ∫ S, Real.exp (c * ‖rvX N l m S‖ ^ 2) ∂(uniformSubsetMeasure N m) := by
  have hpt : ∀ S : SubsetOmega N m,
      Real.exp (c * rvU N l m S ^ 2) = Real.exp (c * ‖rvX N l m S‖ ^ 2) := fun S ↦ by
    rw [norm_rvX_eq_abs_rvU_of_eq_two_mul hl1 hN2l S, sq_abs]
  simp_rw [hpt]

/-- When $N = 2l$ ($1 \le l$), $\Vert U_l(m, 2l) \Vert_{\psi_2} =
\Vert |X_l(m, 2l)| \Vert_{\psi_2}$. -/
theorem psiOrliczNorm_two_rvU_eq_norm_rvX_of_eq_two_mul {N l m : ℕ} (hl1 : 1 ≤ l)
    (hN2l : N = 2 * l) :
    ProbabilityTheory.psiOrliczNorm 2 (rvU N l m) (uniformSubsetMeasure N m) =
      ProbabilityTheory.psiOrliczNorm 2 (fun S ↦ ‖rvX N l m S‖) (uniformSubsetMeasure N m) := by
  simp only [psiOrliczNorm_def, eOrliczPsiNorm_def]
  simp_rw [norm_rvX_eq_abs_rvU_of_eq_two_mul hl1 hN2l, abs_abs]

/-- When $N = 2l$ ($2 \le N$, $1 \le l \le N - 1$, $1 \le m \le N$), $U_l(m, 2l)$ attains the
stronger normalized exponential moment lower bound of $|X_l(m, N)|$. -/
theorem theorem_2_1_ii_sharp_of_eq_two_mul {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hN2l : N = 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp (((N : ℝ) - (m : ℝ)) / ((m : ℝ) * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvU N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) := by
  have hrew : ∀ S : SubsetOmega N m,
      Real.exp (rvU N l m S ^ 2 / (m : ℝ) ^ 2) =
        Real.exp ((1 / (m : ℝ) ^ 2) * rvU N l m S ^ 2) := fun S ↦ by
    rw [one_div_mul_eq_div]
  have hrewX : ∀ S : SubsetOmega N m,
      Real.exp ((1 / (m : ℝ) ^ 2) * ‖rvX N l m S‖ ^ 2) =
        Real.exp (‖rvX N l m S‖ ^ 2 / (m : ℝ) ^ 2) := fun S ↦ by
    rw [one_div_mul_eq_div]
  simp_rw [hrew]
  rw [integral_exp_rvU_sq_eq_integral_exp_norm_rvX_sq_of_eq_two_mul hl1 hN2l]
  simp_rw [hrewX]
  exact (theorem_2_1_i hN2 hl2 hm1 hmN).1

/-- When $N = 2l$ ($2 \le N$, $1 \le l \le N - 1$, $1 \le m \le N$), $U_l(m, 2l)$ attains the
stronger unnormalized exponential moment lower bound of $|X_l(m, N)|$. -/
theorem theorem_2_2_ii_sharp_of_eq_two_mul {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hN2l : N = 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) ≤
      ∫ S, Real.exp (rvU N l m S ^ 2) ∂(uniformSubsetMeasure N m) := by
  have hrew : ∀ S : SubsetOmega N m,
      Real.exp (rvU N l m S ^ 2) = Real.exp (1 * rvU N l m S ^ 2) := fun S ↦ by
    rw [one_mul]
  have hrewX : ∀ S : SubsetOmega N m,
      Real.exp (1 * ‖rvX N l m S‖ ^ 2) = Real.exp (‖rvX N l m S‖ ^ 2) := fun S ↦ by
    rw [one_mul]
  simp_rw [hrew]
  rw [integral_exp_rvU_sq_eq_integral_exp_norm_rvX_sq_of_eq_two_mul hl1 hN2l]
  simp_rw [hrewX]
  exact (theorem_2_2_i hN2 hl2 hm1 hmN).1

/-- When $N = 2l$ ($2 \le N$, $1 \le l \le N - 1$, $1 \le m \le N$), $U_l(m, 2l)$ attains the
stronger $\psi_2$ Orlicz norm lower bound of $|X_l(m, N)|$. -/
theorem proposition_2_3_ii_sharp_of_eq_two_mul {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hl2 : l ≤ N - 1) (hN2l : N = 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (((N : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (rvU N l m) (uniformSubsetMeasure N m) := by
  rw [psiOrliczNorm_two_rvU_eq_norm_rvX_of_eq_two_mul hl1 hN2l]
  exact (proposition_2_3_i hN2 hl2 hm1 hmN).2.1

end RealPartSharpness

/-! ### Counterexamples at `(N, l, m) = (2, 1, 1)` and for general `N = 2 * l` -/

section Counterexamples

/-- The parameter triple `(N, l, m) = (2, 1, 1)` satisfies all standing hypotheses
$2 \le N$, $1 \le l \le N - 1$, and $1 \le m \le N$. -/
theorem two_one_one_admissible :
    2 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 - 1 ∧ 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 2 := by
  decide

/-- For any $2 \le N$, $1 \le l \le N - 1$, and $1 \le m < N$ with $N = 2l$, the normalized
exponential moment lower bound for $V_l(m, N)$ fails. -/
theorem not_theorem_2_1_iii_of_eq_two_mul {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hN2l : N = 2 * l) (hm1 : 1 ≤ m) (hmN : m < N) :
    ¬ (Real.exp (((N : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m)) := by
  have hrew : ∀ S : SubsetOmega N m,
      Real.exp (rvV N l m S ^ 2 / (m : ℝ) ^ 2) =
        Real.exp ((1 / (m : ℝ) ^ 2) * rvV N l m S ^ 2) := fun S ↦ by
    rw [one_div_mul_eq_div]
  simp_rw [hrew]
  rw [integral_exp_rvV_sq_of_eq_two_mul hl1 hN2l hmN.le]
  rw [not_le, Real.one_lt_exp_iff]
  have hnum : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  exact div_pos hnum (mul_pos (mul_pos two_pos hm_pos) hNm1_pos)

/-- For any $2 \le N$, $1 \le l \le N - 1$, and $1 \le m < N$ with $N = 2l$, the unnormalized
exponential moment lower bound for $V_l(m, N)$ fails. -/
theorem not_theorem_2_2_iii_of_eq_two_mul {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hN2l : N = 2 * l) (hm1 : 1 ≤ m) (hmN : m < N) :
    ¬ (Real.exp ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV N l m S ^ 2) ∂(uniformSubsetMeasure N m)) := by
  have hrew : ∀ S : SubsetOmega N m,
      Real.exp (rvV N l m S ^ 2) = Real.exp (1 * rvV N l m S ^ 2) := fun S ↦ by
    rw [one_mul]
  simp_rw [hrew]
  rw [integral_exp_rvV_sq_of_eq_two_mul hl1 hN2l hmN.le]
  rw [not_le, Real.one_lt_exp_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  exact div_pos (mul_pos hm_pos hNm_pos) (mul_pos two_pos hNm1_pos)

/-- For any $2 \le N$, $1 \le l \le N - 1$, and $1 \le m < N$ with $N = 2l$, the $\psi_2$ Orlicz
norm lower bound for $V_l(m, N)$ fails. -/
theorem not_proposition_2_3_iii_of_eq_two_mul {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l)
    (hN2l : N = 2 * l) (hm1 : 1 ≤ m) (hmN : m < N) :
    ¬ (Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m)) := by
  rw [psiOrliczNorm_two_rvV_eq_zero_of_eq_two_mul hl1 hN2l, not_le, Real.sqrt_pos]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact div_pos (mul_pos hm_pos hNm_pos) (mul_pos (mul_pos two_pos hNm1_pos) hlog2_pos)

/-- Counterexample at $(N, l, m) = (2, 1, 1)$ refuting the unguarded normalized exponential
moment lower bound for $V_l(m, N)$. -/
theorem not_theorem_2_1_iii_at_two_one_one :
    ¬ (Real.exp (((2 : ℝ) - 1) / (2 * 1 * ((2 : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV 2 1 1 S ^ 2 / (1 : ℝ) ^ 2) ∂(uniformSubsetMeasure 2 1)) := by
  simpa using not_theorem_2_1_iii_of_eq_two_mul
    (N := 2) (l := 1) (m := 1) (by omega) (by omega) rfl (by omega) (by omega)

/-- Counterexample at $(N, l, m) = (2, 1, 1)$ refuting the unguarded unnormalized exponential
moment lower bound for $V_l(m, N)$. -/
theorem not_theorem_2_2_iii_at_two_one_one :
    ¬ (Real.exp ((1 : ℝ) * ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV 2 1 1 S ^ 2) ∂(uniformSubsetMeasure 2 1)) := by
  simpa using not_theorem_2_2_iii_of_eq_two_mul
    (N := 2) (l := 1) (m := 1) (by omega) (by omega) rfl (by omega) (by omega)

/-- Counterexample at $(N, l, m) = (2, 1, 1)$ refuting the unguarded $\psi_2$ Orlicz norm lower
bound for $V_l(m, N)$. -/
theorem not_proposition_2_3_iii_at_two_one_one :
    ¬ (Real.sqrt ((1 : ℝ) * ((2 : ℝ) - 1) / (2 * ((2 : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (rvV 2 1 1) (uniformSubsetMeasure 2 1)) := by
  simpa using not_proposition_2_3_iii_of_eq_two_mul
    (N := 2) (l := 1) (m := 1) (by omega) (by omega) rfl (by omega) (by omega)

end Counterexamples

/-! ### Repaired statements with the non-degeneracy condition `N ≠ 2 * l` -/

section RepairedStatements

/-- Repaired normalized exponential moment bounds for $V_l(m, N) / m$ with the explicit
non-degeneracy hypothesis $N \ne 2l$. -/
theorem theorem_2_1_iii_repaired {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp (((N : ℝ) - (m : ℝ)) / (2 * (m : ℝ) * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (rvV N l m S ^ 2 / (m : ℝ) ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp 1 :=
  theorem_2_1_iii hN2 hl1 hl2 hN2l hm1 hmN

/-- Repaired unnormalized exponential moment bounds for $V_l(m, N)$ with the explicit
non-degeneracy hypothesis $N \ne 2l$. -/
theorem theorem_2_2_iii_repaired {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    Real.exp ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1))) ≤
      ∫ S, Real.exp (rvV N l m S ^ 2) ∂(uniformSubsetMeasure N m) ∧
    ∫ S, Real.exp (rvV N l m S ^ 2) ∂(uniformSubsetMeasure N m) ≤
      Real.exp ((m : ℝ) ^ 2) :=
  theorem_2_2_iii hN2 hl1 hl2 hN2l hm1 hmN

/-- Repaired sub-Gaussian tail and $\psi_2$ Orlicz norm bounds for $V_l(m, N)$ with the explicit
non-degeneracy hypothesis $N \ne 2l$. -/
theorem proposition_2_3_iii_repaired {N l m : ℕ} (hN2 : 2 ≤ N) (hl1 : 1 ≤ l) (hl2 : l ≤ N - 1)
    (hN2l : N ≠ 2 * l) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    IsSubGaussianTail (rvV N l m) (uniformSubsetMeasure N m) ∧
    Real.sqrt ((m : ℝ) * ((N : ℝ) - (m : ℝ)) / (2 * ((N : ℝ) - 1) * Real.log 2)) ≤
      ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m) ∧
    ProbabilityTheory.psiOrliczNorm 2 (rvV N l m) (uniformSubsetMeasure N m) ≤
      (m : ℝ) / Real.sqrt (Real.log 2) :=
  proposition_2_3_iii hN2 hl1 hl2 hN2l hm1 hmN

end RepairedStatements

end Papers.arxiv_1803_04521

end
