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

public import Papers.arxiv_1812_04925.DInftySpace

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Papers.arxiv_1812_04925.RieszShiftKernel
import Papers.arxiv_1812_04925.RieszSummation

/-!
# Hardy's Riesz-Sum Inequality and the Main Quantitative Operator-Norm Theorem

Formalization of Lemma 3.5 (`main.tex:352, 548–565`), Theorem 3.2 (`main.tex:324–329`, Main
result / Eq. (5) at `main.tex:160–165`, proof at `main.tex:366`), and Remark 3.3
(`main.tex:330–335`) of Ingo Schoolmann, *On Bohr's theorem for general Dirichlet series*
(`arXiv:1812.04925v2`).

## Main declarations

- `rieszSumIntervalSup`, `norm_partialSum_zero_le_rieszSum_sup`
- `norm_partialSumOp_le`, `norm_partialSumOp_le_universal`, `hasBohrProperty_of_exists_exponent_seq`

## Source correspondence

- `main.tex` (`arXiv:1812.04925v2`), Section 1 (Main result / Eq. (5), lines 160–165) and
  Section 3 (Theorem 3.2, Remark 3.3, Lemma 3.5, lines 323–368 and 547–565).

## Formalization notes

- Proof of Theorem 3.2 (`main.tex:366`): states $\|S_N(D)\|_\infty \le
  3\frac{e}{\pi} \frac{\Gamma(k+1)}{k}\left(\frac{\lambda_{N+1}}{\lambda_{N+1}-\lambda_N}\right)^k
  \|D\|_\infty$, inheriting the missing factor $(k + 1)$ from Proposition 3.4 / Eq. (10)
  (`main.tex:346`). `norm_partialSumOp_le` states the valid bound with the factor $(k + 1)$, and
  `norm_partialSumOp_le_universal` establishes the existential universal-constant form of the Main
  result (Eq. (5)) and Theorem 3.2 with $C = 6e/\pi$.
-/

@[expose] public section

namespace Papers.arxiv_1812_04925

open Filter MeasureTheory Complex Set
open scoped Topology Interval

/-! ### Lemma 3.5 (`main.tex:352`): bounding partial sums by Riesz means -/

/-- The supremum $\sup_{0 \le x \le X} \left|\sum_{\lambda_n < x} a_n (x - \lambda_n)^k\right|$
of the $k$-th Riesz sum over $[0, X]$. -/
noncomputable def rieszSumIntervalSup (lam : ℕ → ℝ) (a : ℕ → ℂ) (k X : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖rieszSum lam a k x‖) '' Set.Icc 0 X)

private lemma bddAbove_norm_rieszSum_Icc {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k X : ℝ} (hk : 0 ≤ k) (_hX : 0 ≤ X) :
    BddAbove ((fun x : ℝ ↦ ‖rieszSum lam a k x‖) '' Set.Icc 0 X) := by
  let M : ℕ := rieszIndexBound lam (X + 1)
  refine ⟨∑ n ∈ Finset.range M, ‖a n‖ * max 1 (X ^ k), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hM : ∀ n, M ≤ n → x ≤ lam n := fun n hn ↦ by
    have hlt : X + 1 ≤ lam n := by
      by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam (X + 1) hlt)
    linarith [hx.2]
  rw [rieszSum_eq_sum_of_le hlam a k x hM, Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  by_cases hlt : lam n < x
  · simp only [hlt, ↓reduceIte, norm_mul, Complex.norm_real]
    have h0 : 0 ≤ x - lam n := sub_nonneg.mpr hlt.le
    have hleX : x - lam n ≤ X := by linarith [hlam.nonneg n, hx.2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow h0 hleX hk).trans (le_max_right _ _)) (norm_nonneg _)
  · simp only [hlt, ↓reduceIte, norm_zero]
    exact mul_nonneg (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))

lemma rieszSumIntervalSup_nonneg {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k X : ℝ} (hk : 0 ≤ k) (hX : 0 ≤ X) :
    0 ≤ rieszSumIntervalSup lam a k X := by
  have h0 : ‖rieszSum lam a k 0‖ ≤ rieszSumIntervalSup lam a k X :=
    le_csSup (bddAbove_norm_rieszSum_Icc hlam a hk hX) ⟨0, left_mem_Icc.mpr hX, rfl⟩
  exact (norm_nonneg _).trans h0

lemma norm_rieszSum_le_rieszSumIntervalSup {lam : ℕ → ℝ} (hlam : IsFrequency lam) (a : ℕ → ℂ)
    {k x X : ℝ} (hk : 0 ≤ k) (hx : x ∈ Set.Icc 0 X) :
    ‖rieszSum lam a k x‖ ≤ rieszSumIntervalSup lam a k X :=
  le_csSup (bddAbove_norm_rieszSum_Icc hlam a hk (hx.1.trans hx.2)) ⟨x, hx, rfl⟩

lemma rieszSumIntervalSup_dirichletTerm_le {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInftyExt lam) {k X : ℝ} (hk : 0 < k) (hX : 0 ≤ X) {s : ℂ} (hs : s ∈ rightHalfPlane) :
    rieszSumIntervalSup lam (fun n ↦ dirichletTerm lam D.1 n s) k X ≤
      X ^ k * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm) := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr hX⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hC_nonneg : 0 ≤ (Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm := by
    have hgam : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnorm : 0 ≤ D.norm := D.norm_nonneg
    positivity
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rw [rieszSum_of_nonpos hlam _ _ le_rfl, norm_zero]
    exact mul_nonneg (Real.rpow_nonneg hX _) hC_nonneg
  · have heq : rieszSum lam (fun n ↦ dirichletTerm lam D.1 n s) k x =
        ((x ^ k : ℝ) : ℂ) * rieszMean lam D.1 k x s := by
      rw [rieszSum_def, rieszMean_of_pos _ _ _ hx_pos, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : lam n < x := (Finset.mem_filter.mp hn).2
      have hdiv : 1 - lam n / x = (x - lam n) / x := by field_simp [hx_pos.ne']
      rw [hdiv, Real.div_rpow (sub_nonneg.mpr hlt.le) hx_pos.le]
      push_cast; field_simp [(Real.rpow_pos_of_pos hx_pos k).ne']
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    calc x ^ k * ‖rieszMean lam D.1 k x s‖
        ≤ X ^ k * rieszMeanSupNorm lam D.1 k x :=
          mul_le_mul (Real.rpow_le_rpow hx_pos.le hx.2 hk.le)
            (norm_rieszMean_apply_le_supNorm hlam D.1 hk.le x hs) (norm_nonneg _)
            (Real.rpow_nonneg hX _)
      _ ≤ X ^ k * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm) :=
          mul_le_mul_of_nonneg_left (rieszMeanSupNorm_le hlam D hk hx_pos.le)
            (Real.rpow_nonneg hX _)

private lemma rpow_kernel_identity {k u₀ ξ X : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hu₀ : u₀ < ξ) (hξX : ξ < X) :
    (Real.Gamma (k + 1) * Real.Gamma (1 - k)) * ∫ u in u₀..ξ, (X - u) ^ (k - 1) =
      ∫ y in u₀..ξ, (y - u₀) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) := by
  have hk1_pos : 0 < 1 - k := sub_pos.mpr hk1
  have hXξ_pos : 0 < X - ξ := sub_pos.mpr hξX
  have hXu₀_pos : 0 < X - u₀ := by linarith
  have hξu₀_pos : 0 < ξ - u₀ := sub_pos.mpr hu₀
  have h1 : ∀ y ∈ Ioo u₀ ξ,
      (1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k) =
        ((X - ξ) ^ (k - 1) * (ξ - y) ^ (1 - k)) / (X - y) := by
    intro y hy
    have hyX_pos : 0 < X - y := by linarith [hy.2]
    have hξy_pos : 0 < ξ - y := sub_pos.mpr hy.2
    let G : ℝ → ℝ := fun u ↦ -((X - u) ^ (k - 1) * (u - y) ^ (1 - k)) / ((1 - k) * (X - y))
    have hcont : ContinuousOn G (Icc y ξ) := by
      refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.mul ?_ ?_)) _
      · exact (continuousOn_const.sub continuousOn_id).rpow_const fun u hu ↦
          Or.inl (sub_pos.mpr ((show u ≤ ξ from hu.2).trans_lt hξX)).ne'
      · exact (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦
          Or.inr hk1_pos.le
    have hderiv : ∀ u ∈ Ioo y ξ,
        HasDerivAt G (-((X - u) ^ (k - 2) * (u - y) ^ (-k))) u := by
      intro u hu
      have hXu_pos : 0 < X - u := sub_pos.mpr (hu.2.trans hξX)
      have huy_pos : 0 < u - y := sub_pos.mpr hu.1
      have hd1 : HasDerivAt (fun v : ℝ ↦ (X - v) ^ (k - 1))
          (-1 * (k - 1) * (X - u) ^ (k - 1 - 1)) u :=
        ((hasDerivAt_id u).const_sub X).rpow_const (p := k - 1) (Or.inl hXu_pos.ne')
      have hd2 : HasDerivAt (fun v : ℝ ↦ (v - y) ^ (1 - k))
          (1 * (1 - k) * (u - y) ^ (1 - k - 1)) u :=
        ((hasDerivAt_id u).sub_const y).rpow_const (p := 1 - k) (Or.inl huy_pos.ne')
      convert ((hd1.mul hd2).neg).div_const ((1 - k) * (X - y)) using 1
      have hp1 : (X - u) ^ (k - 1) = (X - u) ^ (k - 2) * (X - u) := by
        calc (X - u) ^ (k - 1) = (X - u) ^ ((k - 2) + 1) := by ring_nf
          _ = (X - u) ^ (k - 2) * (X - u) ^ (1 : ℝ) := Real.rpow_add hXu_pos _ _
          _ = (X - u) ^ (k - 2) * (X - u) := by rw [Real.rpow_one]
      have hp2 : (u - y) ^ (1 - k) = (u - y) ^ (-k) * (u - y) := by
        calc (u - y) ^ (1 - k) = (u - y) ^ ((-k) + 1) := by ring_nf
          _ = (u - y) ^ (-k) * (u - y) ^ (1 : ℝ) := Real.rpow_add huy_pos _ _
          _ = (u - y) ^ (-k) * (u - y) := by rw [Real.rpow_one]
      have hsub1 : k - 1 - 1 = k - 2 := by ring
      have hsub2 : 1 - k - 1 = -k := by ring
      rw [hsub1, hsub2, hp1, hp2]
      field_simp [hk1_pos.ne', hyX_pos.ne']
      ring
    have hint_u : IntervalIntegrable
        (fun u : ℝ ↦ -((X - u) ^ (k - 2) * (u - y) ^ (-k))) volume y ξ := by
      have hbase : IntervalIntegrable (fun u : ℝ ↦ (u - y) ^ (-k)) volume y ξ := by
        simpa [zero_add, sub_add_cancel] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ξ - y)
            (by linarith : (-1 : ℝ) < -k)).comp_sub_right y)
      have hcont_l : ContinuousOn (fun u : ℝ ↦ -(X - u) ^ (k - 2)) (uIcc y ξ) := by
        rw [uIcc_of_le (a := y) (b := ξ) hy.2.le]
        exact ((continuousOn_const.sub continuousOn_id).rpow_const
          fun u (hu : u ∈ Icc y ξ) ↦ Or.inl (sub_pos.mpr ((show u ≤ ξ from hu.2).trans_lt
            hξX)).ne').neg
      exact (hbase.continuousOn_mul hcont_l).congr fun u _ ↦ by simp [neg_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2.le hcont hderiv hint_u
    have hGy : G y = 0 := by
      dsimp [G]; simp [hk1_pos.ne']
    rw [hGy, sub_zero, intervalIntegral.integral_neg] at hftc
    have hint_pos : ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k) = -G ξ := by linarith
    rw [hint_pos]
    dsimp [G]
    field_simp [hk1_pos.ne', hyX_pos.ne']
  have h2 : ∀ y ∈ Ioo u₀ ξ,
      (X - ξ) ^ (k - 1) * (ξ - y) ^ (-k) -
        (1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k) =
      (X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) := by
    intro y hy
    have hξy_pos : 0 < ξ - y := sub_pos.mpr hy.2
    have hyX_pos : 0 < X - y := by linarith [hy.2]
    rw [h1 y hy]
    have hpξ : (X - ξ) ^ k = (X - ξ) ^ (k - 1) * (X - ξ) := by
      calc (X - ξ) ^ k = (X - ξ) ^ ((k - 1) + 1) := by ring_nf
        _ = (X - ξ) ^ (k - 1) * (X - ξ) ^ (1 : ℝ) := Real.rpow_add hXξ_pos _ _
        _ = (X - ξ) ^ (k - 1) * (X - ξ) := by rw [Real.rpow_one]
    have hpy : (ξ - y) ^ (1 - k) = (ξ - y) ^ (-k) * (ξ - y) := by
      calc (ξ - y) ^ (1 - k) = (ξ - y) ^ ((-k) + 1) := by ring_nf
        _ = (ξ - y) ^ (-k) * (ξ - y) ^ (1 : ℝ) := Real.rpow_add hξy_pos _ _
        _ = (ξ - y) ^ (-k) * (ξ - y) := by rw [Real.rpow_one]
    rw [hpξ, hpy]
    field_simp [hyX_pos.ne']
    ring
  have h3 : (∫ u in u₀..ξ, (1 - k) * (X - u) ^ (k - 2) * (u - u₀)) =
      (X - ξ) ^ (k - 1) * (ξ - u₀) - ∫ u in u₀..ξ, (X - u) ^ (k - 1) := by
    have hderiv : ∀ u ∈ uIcc u₀ ξ,
        HasDerivAt (fun v : ℝ ↦ (X - v) ^ (k - 1) * (v - u₀))
          ((1 - k) * (X - u) ^ (k - 2) * (u - u₀) + (X - u) ^ (k - 1)) u := by
      intro u hu
      rw [uIcc_of_le hu₀.le] at hu
      have hXu_pos : 0 < X - u := sub_pos.mpr ((show u ≤ ξ from hu.2).trans_lt hξX)
      have hd1 : HasDerivAt (fun v : ℝ ↦ (X - v) ^ (k - 1))
          (-1 * (k - 1) * (X - u) ^ (k - 1 - 1)) u :=
        ((hasDerivAt_id u).const_sub X).rpow_const (p := k - 1) (Or.inl hXu_pos.ne')
      have hd2 : HasDerivAt (fun v : ℝ ↦ v - u₀) 1 u := (hasDerivAt_id u).sub_const u₀
      convert hd1.mul hd2 using 1
      have hsub1 : k - 1 - 1 = k - 2 := by ring
      rw [hsub1]; ring
    have hcont1 : ContinuousOn (fun u : ℝ ↦ (1 - k) * (X - u) ^ (k - 2) * (u - u₀)) (uIcc u₀ ξ)
      := by
      rw [uIcc_of_le hu₀.le]
      exact ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun u (hu : u ∈ Icc u₀ ξ) ↦
          Or.inl (sub_pos.mpr ((show u ≤ ξ from hu.2).trans_lt hξX)).ne')).mul
        (continuousOn_id.sub continuousOn_const))
    have hcont2 : ContinuousOn (fun u : ℝ ↦ (X - u) ^ (k - 1)) (uIcc u₀ ξ) := by
      rw [uIcc_of_le hu₀.le]
      exact (continuousOn_const.sub continuousOn_id).rpow_const
        fun u (hu : u ∈ Icc u₀ ξ) ↦ Or.inl (sub_pos.mpr ((show u ≤ ξ from hu.2).trans_lt hξX)).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.add hcont2).intervalIntegrable)
    simp only [sub_self, mul_zero, sub_zero] at hftc
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
    linarith
  have h4 : (∫ y in u₀..ξ, (y - u₀) ^ k * ((X - ξ) ^ (k - 1) * (ξ - y) ^ (-k))) =
      (Real.Gamma (k + 1) * Real.Gamma (1 - k)) * ((X - ξ) ^ (k - 1) * (ξ - u₀)) := by
    have hb := beta_integral_rpow_identity hk0 hk1_pos hξu₀_pos
    have hgam2 : Real.Gamma (k + (1 - k) + 1) = 1 := by
      have : k + (1 - k) + 1 = 2 := by ring
      rw [this]; simp
    rw [hgam2, div_one, show k + (1 - k) = 1 by ring, Real.rpow_one] at hb
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun z : ℝ ↦ z ^ k * ((ξ - u₀) - z) ^ (-k)) u₀ (a := u₀) (b := ξ)
    simp only [sub_self] at hshift
    have heq_s : (fun y : ℝ ↦ (y - u₀) ^ k * ((ξ - u₀) - (y - u₀)) ^ (-k)) =
        fun y : ℝ ↦ (y - u₀) ^ k * (ξ - y) ^ (-k) := by ext y; congr 2; ring
    rw [heq_s] at hshift
    calc (∫ y in u₀..ξ, (y - u₀) ^ k * ((X - ξ) ^ (k - 1) * (ξ - y) ^ (-k)))
        = (X - ξ) ^ (k - 1) * ∫ y in u₀..ξ, (y - u₀) ^ k * (ξ - y) ^ (-k) := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext y; ring
      _ = (X - ξ) ^ (k - 1) * ((ξ - u₀) * (Real.Gamma (k + 1) * Real.Gamma (1 - k))) := by
          rw [hshift, show -k = (1 - k) - 1 by ring, hb]
      _ = (Real.Gamma (k + 1) * Real.Gamma (1 - k)) * ((X - ξ) ^ (k - 1) * (ξ - u₀)) := by ring
  have h_fubini : (Real.Gamma (k + 1) * Real.Gamma (1 - k)) *
      (∫ u in u₀..ξ, (1 - k) * (X - u) ^ (k - 2) * (u - u₀)) =
      ∫ y in u₀..ξ, (y - u₀) ^ k *
        ((1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k)) := by
    let Φ : ℝ → ℝ → ℝ := fun u y ↦
      if y < u then (1 - k) * (X - u) ^ (k - 2) * (y - u₀) ^ k * (u - y) ^ (-k) else 0
    let μ := volume.restrict (Ioo u₀ ξ)
    have hmeas_Φ : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod μ) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦
          (1 - k) * (X - p.1) ^ (k - 2) * (p.2 - u₀) ^ k * (p.1 - p.2) ^ (-k)) := by
        fun_prop
      exact (hm1.ite (measurableSet_lt measurable_snd measurable_fst)
        measurable_const).aestronglyMeasurable
    have hint_y : ∀ u ∈ Ioo u₀ ξ, Integrable (Φ u) μ := by
      intro u hu
      have hu₀_u : 0 < u - u₀ := sub_pos.mpr hu.1
      have hb_int_ii : IntervalIntegrable (fun y : ℝ ↦ (u - y) ^ (-k)) volume u₀ u := by
        have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u - u₀)
          (by linarith : (-1 : ℝ) < -k)).comp_sub_left u
        simpa [sub_sub_cancel, sub_zero] using hcomp.symm
      have h_eq_ind : EqOn (Φ u)
          ((Ioo u₀ u).indicator fun y : ℝ ↦
            ((1 - k) * (X - u) ^ (k - 2)) * ((y - u₀) ^ k * (u - y) ^ (-k))) (Ioo u₀ ξ) := by
        intro y hy
        by_cases hyu : y < u
        · have hy_mem : y ∈ Ioo u₀ u := ⟨hy.1, hyu⟩
          simp [Φ, hyu, hy_mem]; ring
        · have hy_nmem : y ∉ Ioo u₀ u := fun h ↦ hyu h.2
          simp [Φ, hyu, hy_nmem]
      have h_on_u : IntegrableOn
          (fun y : ℝ ↦ ((1 - k) * (X - u) ^ (k - 2)) * ((y - u₀) ^ k * (u - y) ^ (-k)))
          (Ioo u₀ u) volume := by
        have hcont_k : ContinuousOn (fun y : ℝ ↦ ((1 - k) * (X - u) ^ (k - 2)) * (y - u₀) ^ k)
            (uIcc u₀ u) := by
          rw [uIcc_of_le (a := u₀) (b := u) hu.1.le]
          exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
            fun _ _ ↦ Or.inr hk0.le)
        have h1 := (hb_int_ii.continuousOn_mul hcont_k).1
        rw [integrableOn_Ioc_iff_integrableOn_Ioo] at h1
        exact h1.congr_fun (fun y _ ↦ by ring) measurableSet_Ioo
      have h_ind_int : Integrable ((Ioo u₀ u).indicator fun y : ℝ ↦
          ((1 - k) * (X - u) ^ (k - 2)) * ((y - u₀) ^ k * (u - y) ^ (-k))) μ :=
        (h_on_u.integrable_indicator measurableSet_Ioo).restrict
      exact h_ind_int.congr (ae_restrict_of_forall_mem measurableSet_Ioo
        fun y hy ↦ (h_eq_ind hy).symm)
    have heval_u : ∀ u ∈ Ioo u₀ ξ, (∫ y in Ioo u₀ ξ, Φ u y) =
        (Real.Gamma (k + 1) * Real.Gamma (1 - k)) *
          ((1 - k) * (X - u) ^ (k - 2) * (u - u₀)) := by
      intro u hu
      have hu₀_u : 0 < u - u₀ := sub_pos.mpr hu.1
      have h_eq_ind : EqOn (Φ u)
          ((Ioo u₀ u).indicator fun y : ℝ ↦
            ((1 - k) * (X - u) ^ (k - 2)) * ((y - u₀) ^ k * (u - y) ^ (-k))) (Ioo u₀ ξ) := by
        intro y hy
        by_cases hyu : y < u
        · simp [Φ, hyu, hy.1]; ring
        · have : y ∉ Ioo u₀ u := fun h ↦ hyu h.2
          simp [Φ, hyu, this]
      have h_ioc : (∫ t in Ioo u₀ u,
            ((1 - k) * (X - u) ^ (k - 2)) * ((t - u₀) ^ k * (u - t) ^ (-k))) =
          ∫ t in Ioc u₀ u,
            ((1 - k) * (X - u) ^ (k - 2)) * ((t - u₀) ^ k * (u - t) ^ (-k)) :=
        integral_Ioc_eq_integral_Ioo.symm
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq_ind,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Ioo_subset_Ioo le_rfl hu.2.le),
        h_ioc, ← intervalIntegral.integral_of_le hu.1.le,
        intervalIntegral.integral_const_mul]
      have hb := beta_integral_rpow_identity hk0 hk1_pos hu₀_u
      have hgam2 : Real.Gamma (k + (1 - k) + 1) = 1 := by
        have : k + (1 - k) + 1 = 2 := by ring
        rw [this]; simp
      rw [hgam2, div_one, show k + (1 - k) = 1 by ring, Real.rpow_one] at hb
      have hshift := intervalIntegral.integral_comp_sub_right
        (fun z : ℝ ↦ z ^ k * ((u - u₀) - z) ^ (-k)) u₀ (a := u₀) (b := u)
      simp only [sub_self] at hshift
      have heq_s : (fun y : ℝ ↦ (y - u₀) ^ k * ((u - u₀) - (y - u₀)) ^ (-k)) =
          fun y : ℝ ↦ (y - u₀) ^ k * (u - y) ^ (-k) := by ext y; congr 2; ring
      rw [heq_s] at hshift
      rw [hshift, show -k = (1 - k) - 1 by ring, hb]; ring
    have hint_Φ : Integrable (Function.uncurry Φ) (μ.prod μ) := by
      rw [integrable_prod_iff hmeas_Φ]
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo hint_y, ?_⟩
      have h_norm_eq : EqOn (fun u : ℝ ↦ ∫ y, ‖Φ u y‖ ∂μ)
          (fun u : ℝ ↦ (Real.Gamma (k + 1) * Real.Gamma (1 - k)) *
            ((1 - k) * (X - u) ^ (k - 2) * (u - u₀))) (Ioo u₀ ξ) := by
        intro u hu
        dsimp only [μ]
        have hnonneg : ∀ y ∈ Ioo u₀ ξ, 0 ≤ Φ u y := fun y hy ↦ by
          dsimp [Φ]; split_ifs
          · have : 0 < X - u := by linarith [hu.2]
            have : 0 < y - u₀ := sub_pos.mpr hy.1
            have : 0 < u - y := sub_pos.mpr ‹_›
            positivity
          · exact le_rfl
        rw [setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ Real.norm_of_nonneg (hnonneg y hy)]
        exact heval_u u hu
      have hcont_rhs : ContinuousOn (fun u : ℝ ↦ (Real.Gamma (k + 1) * Real.Gamma (1 - k)) *
          ((1 - k) * (X - u) ^ (k - 2) * (u - u₀))) (uIcc u₀ ξ) := by
        rw [uIcc_of_le hu₀.le]
        exact continuousOn_const.mul ((continuousOn_const.mul
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun u (hu : u ∈ Icc u₀ ξ) ↦ Or.inl (sub_pos.mpr ((show u ≤ ξ from hu.2).trans_lt
              hξX)).ne')).mul
          (continuousOn_id.sub continuousOn_const))
      have hint_rhs := (hcont_rhs.intervalIntegrable (μ := volume)).1
      rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint_rhs
      exact hint_rhs.congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ (h_norm_eq hu).symm)
    have hswap := MeasureTheory.integral_integral_swap hint_Φ
    have heval_y : ∀ y ∈ Ioo u₀ ξ, (∫ u in Ioo u₀ ξ, Φ u y) =
        (y - u₀) ^ k * ((1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k)) := by
      intro y hy
      have h_eq_ind : EqOn (fun u ↦ Φ u y)
          ((Ioo y ξ).indicator fun u : ℝ ↦
            ((y - u₀) ^ k * (1 - k)) * ((X - u) ^ (k - 2) * (u - y) ^ (-k))) (Ioo u₀ ξ) := by
        intro u hu
        by_cases hyu : y < u
        · simp [Φ, hyu, hu.2]; ring
        · have : u ∉ Ioo y ξ := fun h ↦ hyu h.1
          simp [Φ, hyu, this]
      have h_ioc : (∫ t in Ioo y ξ,
            ((y - u₀) ^ k * (1 - k)) * ((X - t) ^ (k - 2) * (t - y) ^ (-k))) =
          ∫ t in Ioc y ξ,
            ((y - u₀) ^ k * (1 - k)) * ((X - t) ^ (k - 2) * (t - y) ^ (-k)) :=
        integral_Ioc_eq_integral_Ioo.symm
      rw [setIntegral_congr_fun measurableSet_Ioo h_eq_ind,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Ioo_subset_Ioo hy.1.le le_rfl),
        h_ioc, ← intervalIntegral.integral_of_le hy.2.le,
        intervalIntegral.integral_const_mul]
      ring
    rw [intervalIntegral.integral_of_le hu₀.le, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul,
      setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (heval_u u hu).symm),
      hswap, intervalIntegral.integral_of_le hu₀.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo heval_y]
  have h_sub_y : (∫ y in u₀..ξ, (y - u₀) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y))) =
      (∫ y in u₀..ξ, (y - u₀) ^ k * ((X - ξ) ^ (k - 1) * (ξ - y) ^ (-k))) -
        (∫ y in u₀..ξ, (y - u₀) ^ k *
          ((1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k))) := by
    have h_f1 : IntervalIntegrable
        (fun y : ℝ ↦ (y - u₀) ^ k * ((X - ξ) ^ (k - 1) * (ξ - y) ^ (-k))) volume u₀ ξ := by
      have hcont_k : ContinuousOn (fun y : ℝ ↦ (y - u₀) ^ k * (X - ξ) ^ (k - 1)) (uIcc u₀ ξ) := by
        rw [uIcc_of_le hu₀.le]
        exact ((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr hk0.le).mul continuousOn_const
      have h_rpow_ii : IntervalIntegrable (fun y : ℝ ↦ (ξ - y) ^ (-k)) volume u₀ ξ := by
        have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ξ - u₀)
          (by linarith : (-1 : ℝ) < -k)).comp_sub_left ξ
        simpa [sub_sub_cancel, sub_zero] using hcomp.symm
      exact (h_rpow_ii.continuousOn_mul hcont_k).congr fun y _ ↦ by ring
    have h_f2 : IntervalIntegrable
        (fun y : ℝ ↦ (y - u₀) ^ k *
          ((1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k))) volume u₀ ξ := by
      have h_eq_on : EqOn (fun y : ℝ ↦ (y - u₀) ^ k *
          ((1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k)))
          (fun y : ℝ ↦ (y - u₀) ^ k *
            (((X - ξ) ^ (k - 1) * (ξ - y) ^ (1 - k)) / (X - y))) (Ioo u₀ ξ) := fun y hy ↦ by
        dsimp only; rw [h1 y hy]
      have hcont_rhs : ContinuousOn
          (fun y : ℝ ↦ (y - u₀) ^ k * (((X - ξ) ^ (k - 1) * (ξ - y) ^ (1 - k)) / (X - y)))
          (uIcc u₀ ξ) := by
        rw [uIcc_of_le hu₀.le]
        refine ((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr hk0.le).mul (ContinuousOn.div ?_ ?_ fun y hy ↦
            (sub_pos.mpr ((show y ≤ ξ from hy.2).trans_lt hξX)).ne')
        · exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
            fun _ _ ↦ Or.inr hk1_pos.le)
        · fun_prop
      have hae_eq : (volume.restrict (uIoc u₀ ξ)) = (volume.restrict (Ioo u₀ ξ)) := by
        rw [uIoc_of_le hu₀.le]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      refine hcont_rhs.intervalIntegrable.congr_ae ?_
      change (fun y : ℝ ↦ (y - u₀) ^ k * (((X - ξ) ^ (k - 1) * (ξ - y) ^ (1 - k)) / (X - y)))
        =ᵐ[volume.restrict (uIoc u₀ ξ)]
        fun y : ℝ ↦ (y - u₀) ^ k * ((1 - k) * ∫ u in y..ξ, (X - u) ^ (k - 2) * (u - y) ^ (-k))
      rw [hae_eq]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hy ↦ (h_eq_on hy).symm
    rw [← intervalIntegral.integral_sub h_f1 h_f2]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hu₀.le]
    filter_upwards with y hy
    by_cases hyξ : y = ξ
    · subst hyξ; simp [hk0.ne']
    · have hy_mem : y ∈ Ioo u₀ ξ := ⟨hy.1, lt_of_le_of_ne hy.2 hyξ⟩
      rw [← h2 y hy_mem]; ring
  rw [h_sub_y, h4, ← h_fubini, h3]; ring

private lemma integral_kernel_le_two_gamma {k ξ X : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hξ0 : 0 < ξ) (hξX : ξ < X) :
    ∫ y in (0 : ℝ)..ξ, (X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) ≤
      2 * (Real.Gamma (1 - k) * Real.Gamma k) := by
  have hk1_pos : 0 < 1 - k := sub_pos.mpr hk1
  let c : ℝ := X - ξ
  have hc_pos : 0 < c := sub_pos.mpr hξX
  let R : ℝ := ξ / c
  have hR_pos : 0 < R := div_pos hξ0 hc_pos
  have h_sub1 : (∫ y in (0 : ℝ)..ξ, c ^ k * (ξ - y) ^ (-k) / (X - y)) =
      ∫ s in (0 : ℝ)..R, s ^ (-k) / (1 + s) := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ c ^ k * u ^ (-k) / (c + u)) ξ (a := 0) (b := ξ)
    simp only [sub_zero, sub_self] at h1
    have h_eq1 : (fun y : ℝ ↦ c ^ k * (ξ - y) ^ (-k) / (c + (ξ - y))) =
        fun y : ℝ ↦ c ^ k * (ξ - y) ^ (-k) / (X - y) := by
      ext y; dsimp [c]; ring_nf
    rw [h_eq1] at h1
    have h2 := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ c ^ k * u ^ (-k) / (c + u)) hc_pos.ne' (a := 0) (b := R)
    have hcR : c * R = ξ := mul_div_cancel₀ _ hc_pos.ne'
    simp only [mul_zero, smul_eq_mul, hcR] at h2
    rw [h1, ← mul_inv_cancel_left₀ hc_pos.ne' (∫ x in (0 : ℝ)..ξ, c ^ k * x ^ (-k) / (c + x)),
      ← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (by
      rw [uIoc_of_le hR_pos.le]
      filter_upwards with s hs
      rw [Real.mul_rpow hc_pos.le hs.1.le]
      have hck : c ^ k * (c ^ (-k) * s ^ (-k)) = s ^ (-k) := by
        rw [Real.rpow_neg hc_pos.le, ← mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hc_pos k).ne', one_mul]
      calc c * (c ^ k * (c ^ (-k) * s ^ (-k)) / (c + c * s))
          = (c ^ k * (c ^ (-k) * s ^ (-k))) / (1 + s) := by
            field_simp [hc_pos.ne']
        _ = s ^ (-k) / (1 + s) := by rw [hck])
  rw [h_sub1]
  let b : ℝ := R / (1 + R)
  have hb0 : 0 < b := div_pos hR_pos (by linarith)
  have hb1 : b < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let φ : ℝ → ℝ := fun t ↦ t / (1 - t)
  have h_sub2 : (∫ s in (0 : ℝ)..R, s ^ (-k) / (1 + s)) =
      ∫ t in Ioo (0 : ℝ) b, t ^ (-k) * (1 - t) ^ (k - 1) := by
    rw [intervalIntegral.integral_of_le hR_pos.le, integral_Ioc_eq_integral_Ioo]
    have himg : φ '' Ioo (0 : ℝ) b = Ioo (0 : ℝ) R := by
      ext s; simp only [mem_image, mem_Ioo, φ]
      constructor
      · rintro ⟨t, ⟨ht0, htb⟩, rfl⟩
        have ht1 : 0 < 1 - t := by linarith
        refine ⟨div_pos ht0 ht1, ?_⟩
        rw [div_lt_iff₀ ht1]
        have h1R : 0 < 1 + R := by positivity
        have h1 : t * (1 + R) < R := (lt_div_iff₀ h1R).mp htb
        linarith
      · rintro ⟨hs0, hsR⟩
        refine ⟨s / (1 + s), ⟨div_pos hs0 (by linarith), ?_⟩, ?_⟩
        · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
        · field_simp [show 1 + s ≠ 0 by linarith]; ring
    have hinj : InjOn φ (Ioo (0 : ℝ) b) := by
      intro t₁ ht₁ t₂ ht₂ h
      have h1 : 0 < 1 - t₁ := by linarith [ht₁.2]
      have h2 : 0 < 1 - t₂ := by linarith [ht₂.2]
      dsimp [φ] at h
      rw [div_eq_div_iff h1.ne' h2.ne'] at h
      linarith
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) b,
        HasDerivWithinAt φ ((1 - t)⁻¹ ^ (2 : ℕ)) (Ioo (0 : ℝ) b) t := by
      intro t ht
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hd : HasDerivAt φ ((1 - t)⁻¹ ^ (2 : ℕ)) t := by
        have hd0 : HasDerivAt (fun x : ℝ ↦ x / (1 - x))
            ((1 * (1 - t) - t * (-1)) / (1 - t) ^ 2) t :=
          (hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1) ht1.ne'
        convert hd0 using 1
        field_simp [ht1.ne']; ring
      exact hd.hasDerivWithinAt
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
      hinj]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    rw [abs_of_pos (by positivity), smul_eq_mul]
    dsimp [φ]
    rw [Real.div_rpow ht0.le ht1.le, Real.rpow_neg ht1.le,
      show 1 + t / (1 - t) = (1 - t)⁻¹ by field_simp [ht1.ne']; ring]
    have hk_sub : (1 - t) ^ (k - 1) = (1 - t) ^ k * (1 - t)⁻¹ := by
      calc (1 - t) ^ (k - 1) = (1 - t) ^ (k + (-1 : ℝ)) := by ring_nf
        _ = (1 - t) ^ k * (1 - t) ^ (-1 : ℝ) := Real.rpow_add ht1 _ _
        _ = (1 - t) ^ k * (1 - t)⁻¹ := by rw [Real.rpow_neg_one]
    rw [hk_sub]
    field_simp [ht1.ne']
  rw [h_sub2]
  have h_beta_val : (∫ t in (0 : ℝ)..1, t ^ (-k) * (1 - t) ^ (k - 1)) =
      Real.Gamma (1 - k) * Real.Gamma k := by
    have hc := Complex.betaIntegral_scaled ((1 - k : ℝ) : ℂ) (k : ℂ) zero_lt_one
    have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral
      (s := ((1 - k : ℝ) : ℂ)) (t := (k : ℂ)) (by simp [hk1_pos]) (by simp [hk0])
    have hgam1 : Complex.Gamma (((1 - k : ℝ) : ℂ) + (k : ℂ)) = 1 := by
      have : ((1 - k : ℝ) : ℂ) + (k : ℂ) = 1 := by push_cast; ring
      rw [this, Complex.Gamma_one]
    rw [hgam1, one_mul] at hgam
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hc
    rw [← hgam] at hc
    have h_lhs : (∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (((1 - k : ℝ) : ℂ) - 1) * ((1 : ℂ) - (t : ℂ)) ^ ((k : ℂ) - 1)) =
        (((∫ t in (0 : ℝ)..1, t ^ (-k) * (1 - t) ^ (k - 1)) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
          (t : ℂ) ^ (((1 - k : ℝ) : ℂ) - 1) * ((1 : ℂ) - (t : ℂ)) ^ ((k : ℂ) - 1) =
            ((t ^ (-k) * (1 - t) ^ (k - 1) : ℝ) : ℂ) := fun t ht ↦ by
        have h1 : (((1 - k : ℝ) : ℂ) - 1) = ((-k : ℝ) : ℂ) := by push_cast; ring
        have h2 : ((k : ℂ) - 1) = ((k - 1 : ℝ) : ℂ) := by push_cast; ring
        have h3 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
        rw [h1, h2, h3, ← Complex.ofReal_cpow ht.1.le, ← Complex.ofReal_cpow (sub_pos.mpr ht.2).le,
          ← Complex.ofReal_mul]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
      exact integral_ofReal
    rw [h_lhs, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul] at hc
    exact Complex.ofReal_injective hc
  have hint_01 : IntegrableOn (fun t : ℝ ↦ t ^ (-k) * (1 - t) ^ (k - 1)) (Ioo (0 : ℝ) 1) volume :=
    by
    have hc := Complex.betaIntegral_scaled ((1 - k : ℝ) : ℂ) (k : ℂ) zero_lt_one
    have h_int : IntervalIntegrable
        (fun t : ℝ ↦ (t : ℂ) ^ (((1 - k : ℝ) : ℂ) - 1) * ((1 : ℂ) - (t : ℂ)) ^ ((k : ℂ) - 1))
        volume 0 1 := by
      by_contra hnot
      simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hc
      rw [intervalIntegral.integral_undef hnot] at hc
      have hgam := Complex.Gamma_mul_Gamma_eq_betaIntegral
        (s := ((1 - k : ℝ) : ℂ)) (t := (k : ℂ)) (by simp [hk1_pos]) (by simp [hk0])
      have hgam1 : Complex.Gamma (((1 - k : ℝ) : ℂ) + (k : ℂ)) = 1 := by
        have : ((1 - k : ℝ) : ℂ) + (k : ℂ) = 1 := by push_cast; ring
        rw [this, Complex.Gamma_one]
      rw [hgam1, one_mul] at hgam
      rw [← hgam] at hc
      exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp [hk1_pos]))
        (Complex.Gamma_ne_zero_of_re_pos (by simp [hk0])) hc.symm
    have h_norm : IntegrableOn
        (fun a : ℝ ↦ ‖(a : ℂ) ^ (((1 - k : ℝ) : ℂ) - 1) * ((1 : ℂ) - (a : ℂ)) ^ ((k : ℂ) - 1)‖)
        (Ioc 0 1) volume := h_int.1.norm
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at h_norm
    refine h_norm.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have h1 : (((1 - k : ℝ) : ℂ) - 1) = ((-k : ℝ) : ℂ) := by push_cast; ring
    have h2 : ((k : ℂ) - 1) = ((k - 1 : ℝ) : ℂ) := by push_cast; ring
    have h3 : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, ← Complex.ofReal_cpow ht0.le, ← Complex.ofReal_cpow ht1.le,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (∫ t in Ioo (0 : ℝ) b, t ^ (-k) * (1 - t) ^ (k - 1))
      ≤ ∫ t in Ioo (0 : ℝ) 1, t ^ (-k) * (1 - t) ^ (k - 1) :=
        setIntegral_mono_set hint_01 (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
          have : 0 < t := ht.1; have : 0 < 1 - t := sub_pos.mpr ht.2; positivity)
          (Ioo_subset_Ioo le_rfl hb1.le).eventuallySubset
    _ = ∫ t in (0 : ℝ)..1, t ^ (-k) * (1 - t) ^ (k - 1) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = Real.Gamma (1 - k) * Real.Gamma k := h_beta_val
    _ ≤ 2 * (Real.Gamma (1 - k) * Real.Gamma k) := by
        have h1 : 0 < Real.Gamma (1 - k) := Real.Gamma_pos_of_pos hk1_pos
        have h2 : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk0
        linarith [mul_pos h1 h2]

private lemma norm_integral_rieszSum_zero_mul_rpow_le {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) {k ξ X : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hξ0 : 0 ≤ ξ) (hξX : ξ < X) :
    ‖(k : ℂ) * ∫ t in (0 : ℝ)..ξ,
      rieszSum lam a 0 t * (((X - t) ^ (k - 1) : ℝ) : ℂ)‖ ≤
      2 * rieszSumIntervalSup lam a k X := by
  have hk1_pos : 0 < 1 - k := sub_pos.mpr hk1
  have hX_pos : 0 < X := lt_of_le_of_lt hξ0 hξX
  rcases eq_or_lt_of_le hξ0 with rfl | hξ_pos
  · simp [rieszSumIntervalSup_nonneg hlam a hk0.le hX_pos.le]
  let M : ℕ := rieszIndexBound lam ξ
  have hM : ∀ n, M ≤ n → ξ ≤ lam n := fun n hn ↦ by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam ξ hlt)
  let F := (Finset.range M).filter (fun n ↦ lam n < ξ)
  have h_lhs_eq : (∫ t in (0 : ℝ)..ξ, rieszSum lam a 0 t * (((X - t) ^ (k - 1) : ℝ) : ℂ)) =
      ∑ n ∈ F, a n * (((∫ u in (lam n)..ξ, (X - u) ^ (k - 1)) : ℝ) : ℂ) := by
    have h_eq : EqOn (fun t : ℝ ↦ rieszSum lam a 0 t * (((X - t) ^ (k - 1) : ℝ) : ℂ))
        (fun t : ℝ ↦ ∑ n ∈ F, if lam n < t then a n * (((X - t) ^ (k - 1) : ℝ) : ℂ) else 0)
        (uIcc (0 : ℝ) ξ) := by
      intro t ht; dsimp only; rw [uIcc_of_le hξ_pos.le] at ht
      have hF_filt : F.filter (fun n ↦ lam n < t) =
          (Finset.range M).filter (fun n ↦ lam n < t) := by
        ext n; simp only [F, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_le ht.2⟩, h3⟩⟩
      rw [rieszSum_eq_sum_of_le hlam a 0 t (fun n hn ↦ ht.2.trans (hM n hn)),
        ← hF_filt, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp
    have hcont_X : ContinuousOn (fun t : ℝ ↦ (((X - t) ^ (k - 1) : ℝ) : ℂ)) (uIcc (0 : ℝ) ξ) := by
      rw [uIcc_of_le hξ_pos.le]
      exact Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun t ht ↦ Or.inl (sub_pos.mpr ((show t ≤ ξ from ht.2).trans_lt hξX)).ne')
    have hm_int : ∀ m : ℕ, IntervalIntegrable
        (fun t : ℝ ↦ if lam m < t then a m * (((X - t) ^ (k - 1) : ℝ) : ℂ) else 0) volume 0 ξ := by
      intro m
      by_cases hlt : lam m < ξ
      · have hsub_c : ContinuousOn (fun t : ℝ ↦ (((X - t) ^ (k - 1) : ℝ) : ℂ))
            (uIcc (lam m) ξ) :=
          hcont_X.mono (by
            rw [uIcc_of_le hlt.le, uIcc_of_le hξ_pos.le]
            exact Icc_subset_Icc (hlam.nonneg m) le_rfl)
        exact ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
          rw [uIoc_of_le (hlam.nonneg m)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte]).trans
          ((hsub_c.intervalIntegrable.const_mul (a m)).congr fun y hy ↦ by
            rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte])
      · exact (intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
          rw [uIoc_of_le hξ_pos.le] at hy; simp only [not_lt.mpr (hy.2.trans (not_lt.mp hlt)),
            ↓reduceIte]
    have hint_n : ∀ n ∈ F,
        (∫ t in (0 : ℝ)..ξ, if lam n < t then a n * (((X - t) ^ (k - 1) : ℝ) : ℂ) else 0) =
          a n * (((∫ u in (lam n)..ξ, (X - u) ^ (k - 1)) : ℝ) : ℂ) := by
      intro n hn
      have hlt : lam n < ξ := (Finset.mem_filter.mp hn).2
      have hsub_c : ContinuousOn (fun t : ℝ ↦ (((X - t) ^ (k - 1) : ℝ) : ℂ))
          (uIcc (lam n) ξ) :=
        hcont_X.mono (by
          rw [uIcc_of_le hlt.le, uIcc_of_le hξ_pos.le]
          exact Icc_subset_Icc (hlam.nonneg n) le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := lam n)
        ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
          rw [uIoc_of_le (hlam.nonneg n)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte])
        ((hsub_c.intervalIntegrable.const_mul (a n)).congr fun y hy ↦ by
          rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte]),
        intervalIntegral.integral_of_le (hlam.nonneg n),
        setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp only [not_lt.mpr hy.2, ↓reduceIte],
        zero_add, intervalIntegral.integral_of_le hlt.le,
        setIntegral_congr_fun
          (g := fun y : ℝ ↦ a n * (((X - y) ^ (k - 1) : ℝ) : ℂ))
          measurableSet_Ioc fun y hy ↦ by simp only [hy.1, ↓reduceIte],
        ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr h_eq]
    have h_finset_int : ∀ s : Finset ℕ, IntervalIntegrable
        (fun t : ℝ ↦ ∑ n ∈ s, if lam n < t then a n * (((X - t) ^ (k - 1) : ℝ) : ℂ) else 0)
        volume 0 ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        exact (hm_int m).add ih
    have hsum_int : (∫ t in (0 : ℝ)..ξ,
          ∑ n ∈ F, if lam n < t then a n * (((X - t) ^ (k - 1) : ℝ) : ℂ) else 0) =
        ∑ n ∈ F, ∫ t in (0 : ℝ)..ξ, if lam n < t then a n * (((X - t) ^ (k - 1) : ℝ) : ℂ) else 0
          := by
      induction F using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        rw [intervalIntegral.integral_add (hm_int m) (h_finset_int s), ih]
    rw [hsum_int]
    exact Finset.sum_congr rfl hint_n
  have h_rhs_eq : (∫ y in (0 : ℝ)..ξ,
        rieszSum lam a k y * (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ)) =
      ∑ n ∈ F, a n *
        (((∫ y in (lam n)..ξ, (y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y))) : ℝ) :
          ℂ) := by
    have h_eq : EqOn (fun y : ℝ ↦ rieszSum lam a k y *
          (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ))
        (fun y : ℝ ↦ ∑ n ∈ F, if lam n < y then
          a n * ((((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ)) else 0)
        (uIcc (0 : ℝ) ξ) := by
      intro y hy; dsimp only; rw [uIcc_of_le hξ_pos.le] at hy
      have hF_filt : F.filter (fun n ↦ lam n < y) =
          (Finset.range M).filter (fun n ↦ lam n < y) := by
        ext n; simp only [F, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_le hy.2⟩, h3⟩⟩
      rw [rieszSum_eq_sum_of_le hlam a k y (fun n hn ↦ hy.2.trans (hM n hn)),
        ← hF_filt, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp [mul_assoc]
    have hsub_int : ∀ n : ℕ, IntervalIntegrable
        (fun y : ℝ ↦ if lam n < y then
          a n * ((((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ)) else 0)
        volume 0 ξ := by
      intro n
      by_cases hlt : lam n < ξ
      · have h1 := intervalIntegrable_ofReal_sub_rpow (x := ξ) (by linarith : (-1 : ℝ) < -k)
          (hlam.nonneg n) hlt.le le_rfl
        have hcont : ContinuousOn
            (fun y : ℝ ↦ (((y - lam n) ^ k * ((X - ξ) ^ k / (X - y)) : ℝ) : ℂ)) (uIcc (lam n) ξ)
              := by
          rw [uIcc_of_le hlt.le]
          refine Complex.continuous_ofReal.comp_continuousOn
            (((continuousOn_id.sub continuousOn_const).rpow_const
              fun _ _ ↦ Or.inr hk0.le).mul (ContinuousOn.div continuousOn_const
                (continuousOn_const.sub continuousOn_id)
                fun y hy ↦ (sub_pos.mpr ((show y ≤ ξ from hy.2).trans_lt hξX)).ne'))
        have h_piece : IntervalIntegrable
            (fun y : ℝ ↦ (((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ))
            volume (lam n) ξ :=
          (h1.continuousOn_mul hcont).congr fun y _ ↦ by push_cast; ring
        exact ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
          rw [uIoc_of_le (hlam.nonneg n)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte]).trans
          ((h_piece.const_mul (a n)).congr fun y hy ↦ by
            rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte])
      · exact (intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
          rw [uIoc_of_le hξ_pos.le] at hy; simp only [not_lt.mpr (hy.2.trans (not_lt.mp hlt)),
            ↓reduceIte]
    rw [intervalIntegral.integral_congr h_eq]
    have h_finset_int : ∀ s : Finset ℕ, IntervalIntegrable
        (fun y : ℝ ↦ ∑ n ∈ s, if lam n < y then
          a n * ((((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ)) else 0)
        volume 0 ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        exact (hsub_int m).add ih
    have hsum_int : (∫ y in (0 : ℝ)..ξ, ∑ n ∈ F, if lam n < y then
          a n * ((((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ)) else 0) =
        ∑ n ∈ F, ∫ y in (0 : ℝ)..ξ, if lam n < y then
          a n * ((((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ)) else 0 :=
            by
      induction F using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        rw [intervalIntegral.integral_add (hsub_int m) (h_finset_int s), ih]
    rw [hsum_int]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : lam n < ξ := (Finset.mem_filter.mp hn).2
    have h1 := intervalIntegrable_ofReal_sub_rpow (x := ξ) (by linarith : (-1 : ℝ) < -k)
      (hlam.nonneg n) hlt.le le_rfl
    have hcont : ContinuousOn
        (fun y : ℝ ↦ (((y - lam n) ^ k * ((X - ξ) ^ k / (X - y)) : ℝ) : ℂ)) (uIcc (lam n) ξ) := by
      rw [uIcc_of_le hlt.le]
      refine Complex.continuous_ofReal.comp_continuousOn
        (((continuousOn_id.sub continuousOn_const).rpow_const
          fun _ _ ↦ Or.inr hk0.le).mul (ContinuousOn.div continuousOn_const
            (continuousOn_const.sub continuousOn_id)
            fun y hy ↦ (sub_pos.mpr ((show y ≤ ξ from hy.2).trans_lt hξX)).ne'))
    have h_piece : IntervalIntegrable
        (fun y : ℝ ↦ (((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ))
        volume (lam n) ξ :=
      (h1.continuousOn_mul hcont).congr fun y _ ↦ by push_cast; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := lam n)
      ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
        rw [uIoc_of_le (hlam.nonneg n)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte])
      ((h_piece.const_mul (a n)).congr fun y hy ↦ by
        rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte]),
      intervalIntegral.integral_of_le (hlam.nonneg n),
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp only [not_lt.mpr hy.2, ↓reduceIte],
      zero_add, intervalIntegral.integral_of_le hlt.le,
      setIntegral_congr_fun
        (g := fun y : ℝ ↦
          a n * ((((y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) : ℝ) : ℂ)))
        measurableSet_Ioc fun y hy ↦ by simp only [hy.1, ↓reduceIte],
      ← intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  have h_id : ((Real.Gamma (k + 1) * Real.Gamma (1 - k) : ℝ) : ℂ) *
      (∫ t in (0 : ℝ)..ξ, rieszSum lam a 0 t * (((X - t) ^ (k - 1) : ℝ) : ℂ)) =
      ∫ y in (0 : ℝ)..ξ,
        rieszSum lam a k y * (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ) := by
    rw [h_lhs_eq, h_rhs_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hlt : lam n < ξ := (Finset.mem_filter.mp hn).2
    have hkid := rpow_kernel_identity hk0 hk1 hlt hξX
    have hkid_c := congr_arg Complex.ofReal hkid
    rw [Complex.ofReal_mul, Complex.ofReal_mul] at hkid_c
    rw [Complex.ofReal_mul]
    calc (Real.Gamma (k + 1) : ℂ) * (Real.Gamma (1 - k) : ℂ) *
          (a n * (((∫ u in (lam n)..ξ, (X - u) ^ (k - 1)) : ℝ) : ℂ))
        = a n * ((Real.Gamma (k + 1) : ℂ) * (Real.Gamma (1 - k) : ℂ) *
            (((∫ u in (lam n)..ξ, (X - u) ^ (k - 1)) : ℝ) : ℂ)) := by ring
      _ = a n * (((∫ y in (lam n)..ξ,
            (y - lam n) ^ k * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y))) : ℝ) : ℂ) := by
          rw [hkid_c]
  have hgam_pos : 0 < Real.Gamma k * Real.Gamma (1 - k) :=
    mul_pos (Real.Gamma_pos_of_pos hk0) (Real.Gamma_pos_of_pos hk1_pos)
  have hgam_k1 : Real.Gamma (k + 1) = k * Real.Gamma k := Real.Gamma_add_one hk0.ne'
  have h_norm_id : ‖(k : ℂ) * ∫ t in (0 : ℝ)..ξ,
        rieszSum lam a 0 t * (((X - t) ^ (k - 1) : ℝ) : ℂ)‖ *
      (Real.Gamma k * Real.Gamma (1 - k)) =
      ‖∫ y in (0 : ℝ)..ξ,
        rieszSum lam a k y * (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ)‖ := by
    have h1 := congr_arg norm h_id
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hgam_k1] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    linarith
  have h_rhs_bnd : ‖∫ y in (0 : ℝ)..ξ,
        rieszSum lam a k y * (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ)‖ ≤
      (2 * rieszSumIntervalSup lam a k X) * (Real.Gamma k * Real.Gamma (1 - k)) := by
    have hint_ker : IntervalIntegrable
        (fun y : ℝ ↦ rieszSumIntervalSup lam a k X *
          ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y))) volume 0 ξ := by
      have h1 := intervalIntegrable_sub_rpow_of_le (x := ξ) (by linarith : (-1 : ℝ) < -k)
        le_rfl hξ_pos.le le_rfl
      have hcont : ContinuousOn
          (fun y : ℝ ↦ rieszSumIntervalSup lam a k X * ((X - ξ) ^ k / (X - y))) (uIcc (0 : ℝ) ξ)
            := by
        rw [uIcc_of_le hξ_pos.le]
        exact continuousOn_const.mul (ContinuousOn.div continuousOn_const
          (continuousOn_const.sub continuousOn_id) fun y hy ↦
            (sub_pos.mpr ((show y ≤ ξ from hy.2).trans_lt hξX)).ne')
      exact (h1.continuousOn_mul hcont).congr fun y _ ↦ by ring
    have h_ae : ∀ᵐ y ∂volume, y ∈ Ioc (0 : ℝ) ξ →
        ‖rieszSum lam a k y * (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ)‖ ≤
          rieszSumIntervalSup lam a k X * ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) := by
      filter_upwards with y hy
      have hy_cc : y ∈ Icc (0 : ℝ) X := ⟨hy.1.le, hy.2.trans hξX.le⟩
      have hpos_ker : 0 ≤ (X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) := by
        have : 0 < X - ξ := sub_pos.mpr hξX
        have : 0 ≤ ξ - y := sub_nonneg.mpr hy.2
        have : 0 < X - y := by linarith [hy.2]
        positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_ker]
      exact mul_le_mul_of_nonneg_right (norm_rieszSum_le_rieszSumIntervalSup hlam a hk0.le hy_cc)
        hpos_ker
    calc ‖∫ y in (0 : ℝ)..ξ,
            rieszSum lam a k y * (((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) : ℝ) : ℂ)‖
        ≤ ∫ y in (0 : ℝ)..ξ, rieszSumIntervalSup lam a k X *
            ((X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y)) :=
          intervalIntegral.norm_integral_le_of_norm_le hξ_pos.le h_ae hint_ker
      _ = rieszSumIntervalSup lam a k X *
            ∫ y in (0 : ℝ)..ξ, (X - ξ) ^ k * (ξ - y) ^ (-k) / (X - y) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ rieszSumIntervalSup lam a k X * (2 * (Real.Gamma (1 - k) * Real.Gamma k)) :=
          mul_le_mul_of_nonneg_left (integral_kernel_le_two_gamma hk0 hk1 hξ_pos hξX)
            (rieszSumIntervalSup_nonneg hlam a hk0.le hX_pos.le)
      _ = (2 * rieszSumIntervalSup lam a k X) * (Real.Gamma k * Real.Gamma (1 - k)) := by ring
  rw [← h_norm_id] at h_rhs_bnd
  exact le_of_mul_le_mul_right h_rhs_bnd hgam_pos

/-- **Lemma 3.5 (`main.tex:352–356`)**: for any frequency $\lambda$, any coefficients
$(a_n)$, any $N \in \mathbb{N}$, and any $0 < k \le 1$,
$$\left|\sum_{n=0}^N a_n\right| \le 3 \left(\frac{1}{\lambda_{N+1} - \lambda_N}\right)^k
  \sup_{0 \le x \le \lambda_{N+1}} \left|\sum_{\lambda_n < x} a_n (x - \lambda_n)^k\right|.$$ -/
theorem norm_partialSum_zero_le_rieszSum_sup {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (a : ℕ → ℂ) (N : ℕ) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    ‖∑ n ∈ Finset.range (N + 1), a n‖ ≤
      3 * (1 / (lam (N + 1) - lam N)) ^ k * rieszSumIntervalSup lam a k (lam (N + 1)) := by
  have hgap : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hlamN1_nonneg : 0 ≤ lam (N + 1) := hlam.nonneg (N + 1)
  have hsup_nonneg : 0 ≤ rieszSumIntervalSup lam a k (lam (N + 1)) :=
    rieszSumIntervalSup_nonneg hlam a hk0.le hlamN1_nonneg
  suffices hmul : (lam (N + 1) - lam N) ^ k * ‖∑ n ∈ Finset.range (N + 1), a n‖ ≤
      3 * rieszSumIntervalSup lam a k (lam (N + 1)) by
    rw [one_div, Real.inv_rpow hgap.le, mul_assoc, mul_comm ((lam (N + 1) - lam N) ^ k)⁻¹,
      ← mul_assoc, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hgap k)).mpr (by rw [mul_comm]; exact hmul)
  rcases eq_or_lt_of_le hk1 with rfl | hk1_lt
  · rw [Real.rpow_one]
    have hdiff : rieszSum lam a 1 (lam (N + 1)) - rieszSum lam a 1 (lam N) =
        ((lam (N + 1) - lam N : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1), a n := by
      have h1 : rieszSum lam a 1 (lam (N + 1)) =
          ∑ n ∈ Finset.range (N + 1), a n * ((lam (N + 1) - lam n : ℝ) : ℂ) := by
        rw [rieszSum_eq_sum_of_le hlam a 1 (lam (N + 1)) fun n hn ↦ hlam.strictMono.monotone hn]
        have hfilt : (Finset.range (N + 1)).filter (fun n ↦ lam n < lam (N + 1)) =
            Finset.range (N + 1) := Finset.filter_true_of_mem fun n hn ↦
          hlam.strictMono (Finset.mem_range.mp hn)
        rw [hfilt]; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [Real.rpow_one]
      have h2 : rieszSum lam a 1 (lam N) =
          ∑ n ∈ Finset.range N, a n * ((lam N - lam n : ℝ) : ℂ) := by
        rw [rieszSum_eq_sum_of_le hlam a 1 (lam N) fun n hn ↦ hlam.strictMono.monotone hn]
        have hfilt : (Finset.range N).filter (fun n ↦ lam n < lam N) =
            Finset.range N := Finset.filter_true_of_mem fun n hn ↦
          hlam.strictMono (Finset.mem_range.mp hn)
        rw [hfilt]; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [Real.rpow_one]
      rw [h1, h2, Finset.sum_range_succ, Finset.mul_sum, Finset.sum_range_succ,
        add_sub_right_comm, ← Finset.sum_sub_distrib]
      push_cast
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
      · ring
    calc (lam (N + 1) - lam N) * ‖∑ n ∈ Finset.range (N + 1), a n‖
        = ‖((lam (N + 1) - lam N : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1), a n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgap.le]
      _ = ‖rieszSum lam a 1 (lam (N + 1)) - rieszSum lam a 1 (lam N)‖ := by rw [hdiff]
      _ ≤ ‖rieszSum lam a 1 (lam (N + 1))‖ + ‖rieszSum lam a 1 (lam N)‖ := norm_sub_le _ _
      _ ≤ rieszSumIntervalSup lam a 1 (lam (N + 1)) +
            rieszSumIntervalSup lam a 1 (lam (N + 1)) :=
          add_le_add (norm_rieszSum_le_rieszSumIntervalSup hlam a zero_le_one
            (right_mem_Icc.mpr hlamN1_nonneg))
            (norm_rieszSum_le_rieszSumIntervalSup hlam a zero_le_one
              ⟨hlam.nonneg N, (hlam.strictMono (Nat.lt_succ_self N)).le⟩)
      _ ≤ 3 * rieszSumIntervalSup lam a 1 (lam (N + 1)) := by linarith
  · have h_abel := rieszSum_eq_integral_rieszSum_zero hlam a hk0 hlamN1_nonneg
    have h_rk : rieszSum lam a k (lam (N + 1)) =
        (k : ℂ) * ∫ t in (0 : ℝ)..(lam (N + 1)),
          rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ) := by
      rw [h_abel]
      congr 1
      exact intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have h_tail_eval : (k : ℂ) * ∫ t in (lam N)..(lam (N + 1)),
          rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ) =
        (((lam (N + 1) - lam N) ^ k : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1), a n := by
      have h_eq_t : EqOn (fun t : ℝ ↦ rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
          (fun t : ℝ ↦ (∑ n ∈ Finset.range (N + 1), a n) *
            (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ)) (Ioo (lam N) (lam (N + 1))) := by
        intro t ht; dsimp only
        rw [rieszSum_eq_sum_of_le hlam a 0 t fun n hn ↦
          ht.2.le.trans (hlam.strictMono.monotone hn)]
        have hfilt : (Finset.range (N + 1)).filter (fun n ↦ lam n < t) =
            Finset.range (N + 1) := Finset.filter_true_of_mem fun n hn ↦
          lt_of_le_of_lt (hlam.strictMono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
            ht.1
        rw [hfilt]; simp
      have h_int_rpow : (∫ t in (lam N)..(lam (N + 1)),
            (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ)) =
          ((((lam (N + 1) - lam N) ^ k / k : ℝ)) : ℂ) := by
        rw [intervalIntegral.integral_ofReal]; congr 1
        let G : ℝ → ℝ := fun t ↦ -((lam (N + 1) - t) ^ k) / k
        have hcont : ContinuousOn G (Icc (lam N) (lam (N + 1))) :=
          ContinuousOn.div_const (ContinuousOn.neg
            ((continuousOn_const.sub continuousOn_id).rpow_const
              fun _ _ ↦ Or.inr hk0.le)) _
        have hderiv : ∀ t ∈ Ioo (lam N) (lam (N + 1)),
            HasDerivAt G ((lam (N + 1) - t) ^ (k - 1)) t := by
          intro t ht
          have hpos : 0 < lam (N + 1) - t := sub_pos.mpr ht.2
          have hd := ((hasDerivAt_id t).const_sub (lam (N + 1))).rpow_const (p := k)
            (Or.inl hpos.ne')
          have hd' : HasDerivAt G (-(-1 * k * (lam (N + 1) - t) ^ (k - 1)) / k) t := by
            simpa [G, id_eq, div_eq_mul_inv] using (hd.neg).div_const k
          convert hd' using 1
          field_simp [hk0.ne']
        have hint := intervalIntegrable_sub_rpow_of_le (x := lam (N + 1))
          (by linarith : (-1 : ℝ) < k - 1) (hlam.nonneg N)
          (hlam.strictMono (Nat.lt_succ_self N)).le le_rfl
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (hlam.strictMono (Nat.lt_succ_self N)).le hcont hderiv hint
        dsimp [G] at hftc
        simp only [sub_self, Real.zero_rpow hk0.ne', neg_zero, zero_div, zero_sub, neg_div,
          neg_neg] at hftc
        exact hftc
      have hint1 : IntervalIntegrable
          (fun t : ℝ ↦ rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
          volume (lam N) (lam (N + 1)) := by
        have hint_b := intervalIntegrable_ofReal_sub_rpow (x := lam (N + 1))
          (by linarith : (-1 : ℝ) < k - 1) (hlam.nonneg N)
          (hlam.strictMono (Nat.lt_succ_self N)).le le_rfl
        refine (hint_b.const_mul (∑ n ∈ Finset.range (N + 1), a n)).congr_ae ?_
        rw [uIoc_of_le (hlam.strictMono (Nat.lt_succ_self N)).le]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases ht1 : t = lam (N + 1)
        · subst ht1; simp [show k - 1 ≠ 0 by linarith]
        · exact (h_eq_t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).symm
      have h_congr_tail : (∫ t in (lam N)..(lam (N + 1)),
            rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ)) =
          ∫ t in (lam N)..(lam (N + 1)),
            (∑ n ∈ Finset.range (N + 1), a n) * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le (hlam.strictMono (Nat.lt_succ_self N)).le]
        filter_upwards with t ht
        by_cases ht1 : t = lam (N + 1)
        · subst ht1; simp [show k - 1 ≠ 0 by linarith]
        · exact h_eq_t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      rw [h_congr_tail, intervalIntegral.integral_const_mul, h_int_rpow]
      push_cast; field_simp [hk0.ne']
    have hint_0N : IntervalIntegrable
        (fun t : ℝ ↦ rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
        volume 0 (lam N) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
          (uIcc 0 (lam N)) := by
        rw [uIcc_of_le (hlam.nonneg N)]
        exact Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).rpow_const
            fun t ht ↦ Or.inl (sub_pos.mpr ((show t ≤ lam N from ht.2).trans_lt
              (hlam.strictMono (Nat.lt_succ_self N)))).ne')
      let M : ℕ := rieszIndexBound lam (lam N)
      have hM : ∀ n, M ≤ n → lam N ≤ lam n := fun n hn ↦ by
        by_contra hlt; push Not at hlt; exact not_lt_of_ge hn (rieszIndexBound_spec hlam (lam N)
          hlt)
      let F := (Finset.range M).filter (fun n ↦ lam n < lam N)
      have h_eq_s : EqOn (fun t : ℝ ↦ rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
          (fun t : ℝ ↦ ∑ n ∈ F, if lam n < t then
            a n * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ) else 0) (uIcc 0 (lam N)) := by
        intro t ht; dsimp only; rw [uIcc_of_le (hlam.nonneg N)] at ht
        have hF_filt : F.filter (fun n ↦ lam n < t) =
            (Finset.range M).filter (fun n ↦ lam n < t) := by
          ext n; simp only [F, Finset.mem_filter]
          exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans_le ht.2⟩, h3⟩⟩
        rw [rieszSum_eq_sum_of_le hlam a 0 t (fun n hn ↦ ht.2.trans (hM n hn)),
          ← hF_filt, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_; split_ifs <;> simp
      refine IntervalIntegrable.congr_ae ?_ (ae_restrict_of_forall_mem measurableSet_uIoc
        fun t ht ↦ (h_eq_s (uIoc_subset_uIcc ht)).symm)
      induction F using Finset.induction_on with
      | empty => simp
      | insert m s hm ih =>
        simp only [Finset.sum_insert hm]
        have hm_int : IntervalIntegrable
            (fun t : ℝ ↦ if lam m < t then
              a m * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ) else 0) volume 0 (lam N) := by
          by_cases hlt : lam m < lam N
          · have hsub_c : ContinuousOn (fun t : ℝ ↦ (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
                (uIcc (lam m) (lam N)) :=
              hcont.mono (by rw [uIcc_of_le hlt.le, uIcc_of_le (hlam.nonneg N)]; exact
                Icc_subset_Icc (hlam.nonneg m) le_rfl)
            exact ((intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
              rw [uIoc_of_le (hlam.nonneg m)] at hy; simp only [not_lt.mpr hy.2, ↓reduceIte]).trans
              ((hsub_c.intervalIntegrable.const_mul (a m)).congr fun y hy ↦ by
                rw [uIoc_of_le hlt.le] at hy; simp only [hy.1, ↓reduceIte])
          · exact (intervalIntegrable_const (c := (0 : ℂ))).congr fun y hy ↦ by
              rw [uIoc_of_le (hlam.nonneg N)] at hy; simp only [not_lt.mpr (hy.2.trans (not_lt.mp
                hlt)), ↓reduceIte]
        exact hm_int.add ih
    have hint_N1 : IntervalIntegrable
        (fun t : ℝ ↦ rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ))
        volume (lam N) (lam (N + 1)) := by
      have hint_b := intervalIntegrable_ofReal_sub_rpow (x := lam (N + 1))
        (by linarith : (-1 : ℝ) < k - 1) (hlam.nonneg N)
        (hlam.strictMono (Nat.lt_succ_self N)).le le_rfl
      refine (hint_b.const_mul (∑ n ∈ Finset.range (N + 1), a n)).congr_ae ?_
      rw [uIoc_of_le (hlam.strictMono (Nat.lt_succ_self N)).le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      by_cases ht1 : t = lam (N + 1)
      · subst ht1; simp [show k - 1 ≠ 0 by linarith]
      · rw [rieszSum_eq_sum_of_le hlam a 0 t fun n hn ↦
          ht.2.trans (hlam.strictMono.monotone hn)]
        have hfilt : (Finset.range (N + 1)).filter (fun n ↦ lam n < t) =
            Finset.range (N + 1) := Finset.filter_true_of_mem fun n hn ↦
          lt_of_le_of_lt (hlam.strictMono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
            ht.1
        rw [hfilt]; simp
    have h_split : (((lam (N + 1) - lam N) ^ k : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1), a n =
        rieszSum lam a k (lam (N + 1)) -
          (k : ℂ) * ∫ t in (0 : ℝ)..(lam N),
            rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ) := by
      rw [h_rk, ← intervalIntegral.integral_add_adjacent_intervals hint_0N hint_N1,
        mul_add, h_tail_eval]
      ring
    calc (lam (N + 1) - lam N) ^ k * ‖∑ n ∈ Finset.range (N + 1), a n‖
        = ‖(((lam (N + 1) - lam N) ^ k : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1), a n‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hgap.le _)]
      _ = ‖rieszSum lam a k (lam (N + 1)) -
            (k : ℂ) * ∫ t in (0 : ℝ)..(lam N),
              rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ)‖ := by rw [h_split]
      _ ≤ ‖rieszSum lam a k (lam (N + 1))‖ +
            ‖(k : ℂ) * ∫ t in (0 : ℝ)..(lam N),
              rieszSum lam a 0 t * (((lam (N + 1) - t) ^ (k - 1) : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ rieszSumIntervalSup lam a k (lam (N + 1)) +
            2 * rieszSumIntervalSup lam a k (lam (N + 1)) :=
          add_le_add (norm_rieszSum_le_rieszSumIntervalSup hlam a hk0.le
            (right_mem_Icc.mpr hlamN1_nonneg))
            (norm_integral_rieszSum_zero_mul_rpow_le hlam a hk0 hk1_lt (hlam.nonneg N)
              (hlam.strictMono (Nat.lt_succ_self N)))
      _ = 3 * rieszSumIntervalSup lam a k (lam (N + 1)) := by ring

/-! ### Main Result: Theorem 3.2 (`main.tex:324–329`) & Remark 3.3 (`main.tex:330–335`) -/

/-- **Main Theorem (Theorem 3.2, Eq. (5), `main.tex:324–329`)**: for every frequency $\lambda$,
every $0 < k \le 1$, every $N \in \mathbb{N}$, and every
$D = \sum a_n e^{-\lambda_n s} \in \mathcal{D}_\infty^{ext}(\lambda)$,
$$\|S_N(D)\|_\infty \le 3 \frac{e(k + 1)}{\pi} \frac{\Gamma(k + 1)}{k}
  \left(\frac{\lambda_{N+1}}{\lambda_{N+1} - \lambda_N}\right)^k \|D\|_\infty.$$
(Includes the repaired factor $(k + 1)$ from Proposition 3.4 / Eq. (10).) -/
theorem norm_partialSumOp_le {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (D : DInftyExt lam) (N : ℕ) {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) :
    (partialSumOp hlam N D).norm ≤
      3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
        (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by
  have hgap : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hlamN1_nonneg : 0 ≤ lam (N + 1) := hlam.nonneg (N + 1)
  have hgam : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hC_nonneg : 0 ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
      (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by
    have := D.norm_nonneg; positivity
  refine (partialSumOp hlam N D).norm_le_of_forall_norm_le hC_nonneg fun s hs ↦ ?_
  rw [partialSumOp_extFun_eqOn hlam N D hs, partialSum_def]
  have h1 := norm_partialSum_zero_le_rieszSum_sup hlam (fun n ↦ dirichletTerm lam D.1 n s) N hk0 hk1
  have h2 := rieszSumIntervalSup_dirichletTerm_le hlam D hk0 hlamN1_nonneg hs
  calc ‖∑ n ∈ Finset.range (N + 1), dirichletTerm lam D.1 n s‖
      ≤ 3 * (1 / (lam (N + 1) - lam N)) ^ k *
          rieszSumIntervalSup lam (fun n ↦ dirichletTerm lam D.1 n s) k (lam (N + 1)) := h1
    _ ≤ 3 * (1 / (lam (N + 1) - lam N)) ^ k *
          (lam (N + 1) ^ k *
            ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k) * D.norm)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by
        rw [Real.div_rpow hlamN1_nonneg hgap.le, one_div, Real.inv_rpow hgap.le]
        ring

/-- **Universal-constant Main Result (Eq. (5), `main.tex:160–165`; Theorem 3.2,
`main.tex:324–329`)**:
there exists a universal constant $C > 0$ (explicitly $C = 6e/\pi$) such that for every frequency
$\lambda$, every $0 < k \le 1$, every $N \in \mathbb{N}$, and every
$D \in \mathcal{D}_\infty^{ext}(\lambda)$,
$$\|S_N(D)\|_\infty \le C \frac{\Gamma(k + 1)}{k}
  \left(\frac{\lambda_{N+1}}{\lambda_{N+1} - \lambda_N}\right)^k \|D\|_\infty.$$ -/
theorem norm_partialSumOp_le_universal :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℕ → ℝ} (hlam : IsFrequency lam) (D : DInftyExt lam) (N : ℕ)
      {k : ℝ}, 0 < k → k ≤ 1 →
      (partialSumOp hlam N D).norm ≤
        C * (Real.Gamma (k + 1) / k) * (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by
  refine ⟨6 * Real.exp 1 / Real.pi, by have := Real.pi_pos; positivity,
    @fun lam hlam D N k hk0 hk1 ↦ ?_⟩
  have h1 := norm_partialSumOp_le hlam D N hk0 hk1
  have hgam : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hgap : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
  have hrpow : 0 ≤ (lam (N + 1) / (lam (N + 1) - lam N)) ^ k :=
    Real.rpow_nonneg (div_nonneg (hlam.nonneg _) hgap.le) k
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoef : 3 * (Real.exp 1 * (k + 1) / Real.pi) ≤ 6 * Real.exp 1 / Real.pi := by
    have : 3 * (Real.exp 1 * (k + 1)) ≤ 6 * Real.exp 1 := by
      nlinarith [Real.exp_pos 1]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right this hpi.le
  calc (partialSumOp hlam N D).norm
      ≤ 3 * ((Real.exp 1 * (k + 1) / Real.pi) * (Real.Gamma (k + 1) / k)) *
          (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := h1
    _ = (3 * (Real.exp 1 * (k + 1) / Real.pi)) * (Real.Gamma (k + 1) / k) *
          (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by ring
    _ ≤ (6 * Real.exp 1 / Real.pi) * (Real.Gamma (k + 1) / k) *
          (lam (N + 1) / (lam (N + 1) - lam N)) ^ k * D.norm := by
        have hD := D.norm_nonneg
        have hgk : 0 ≤ Real.Gamma (k + 1) / k := div_nonneg hgam.le hk0.le
        gcongr

/-- **Remark 3.3 (`main.tex:330–335`)**: if there exists a sequence $(k_N)$ in $(0, 1]$ with
$k_N \to 0$ as $N \to \infty$ such that
$$\limsup_{N \to \infty} \frac{\log\left(\frac{1}{k_N}
  \left(\frac{\lambda_{N+1}}{\lambda_{N+1} - \lambda_N}\right)^{k_N}\right)}{\lambda_N} \le 0,$$
then $\lambda$ satisfies Bohr's theorem ($\sigma_b^{ext}(D) = \sigma_u(D)$ for all
$D \in \mathcal{D}(\lambda)$). -/
theorem hasBohrProperty_of_exists_exponent_seq {lam : ℕ → ℝ} (hlam : IsFrequency lam)
    (k : ℕ → ℝ) (hk_pos : ∀ N, 0 < k N) (hk_le1 : ∀ N, k N ≤ 1)
    (hlimsup : limsup (fun N : ℕ ↦ if lam N ≤ 0 then (⊥ : EReal)
      else ((Real.log ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N : ℝ) :
        EReal))
      atTop ≤ 0) :
    HasBohrProperty lam := by
  refine hasBohrProperty_of_limsup_partialSumOp_le_zero hlam fun D ↦ ?_
  by_cases hD0 : D.norm = 0
  · have hev : (fun N : ℕ ↦ if lam N ≤ 0 then (⊥ : EReal)
        else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) =ᶠ[atTop]
        fun _ : ℕ ↦ (0 : EReal) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hlam_pos : 0 < lam N := hlam.pos_of_pos hN
      have hS0 : (partialSumOp hlam N D).norm = 0 := by
        have := norm_partialSumOp_le hlam D N (hk_pos N) (hk_le1 N)
        rw [hD0, mul_zero] at this
        exact le_antisymm this (partialSumOp hlam N D).norm_nonneg
      simp only [not_le.mpr hlam_pos, ↓reduceIte, hS0, Real.log_zero, zero_div, EReal.coe_zero]
    rw [limsup_congr hev, limsup_const]
  · have hD_pos : 0 < D.norm := lt_of_le_of_ne D.norm_nonneg (Ne.symm hD0)
    let M_const : ℝ := 3 * (Real.exp 1 * 2 / Real.pi) * 2 * D.norm + 1
    have hM_pos : 0 < M_const := by have := Real.pi_pos; positivity
    have h_term_le : ∀ N : ℕ, 1 ≤ N →
        (if lam N ≤ 0 then (⊥ : EReal)
          else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) ≤
        ((Real.log M_const / lam N : ℝ) : EReal) +
          (if lam N ≤ 0 then (⊥ : EReal)
            else ((Real.log ((k N)⁻¹ *
              (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N : ℝ) : EReal)) := by
      intro N hN
      have hlam_pos : 0 < lam N := hlam.pos_of_pos hN
      have hlamN1_pos : 0 < lam (N + 1) := hlam.succ_pos N
      have hgap : 0 < lam (N + 1) - lam N := sub_pos.mpr (hlam.strictMono (Nat.lt_succ_self N))
      have hrpow_pos : 0 < (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N) :=
        Real.rpow_pos_of_pos (div_pos hlamN1_pos hgap) _
      have hk_inv_pos : 0 < (k N)⁻¹ := inv_pos.mpr (hk_pos N)
      simp only [not_le.mpr hlam_pos, ↓reduceIte]
      rcases le_or_gt ((partialSumOp hlam N D).norm) 0 with hS_le | hS_pos
      · have hS0 : (partialSumOp hlam N D).norm = 0 :=
          le_antisymm hS_le (partialSumOp hlam N D).norm_nonneg
        rw [hS0, Real.log_zero, zero_div]
        have hbase_ge1 : 1 ≤ lam (N + 1) / (lam (N + 1) - lam N) :=
          (one_le_div hgap).mpr (by linarith [hlam.nonneg N])
        have hrpow_ge1 : 1 ≤ (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N) :=
          Real.one_le_rpow hbase_ge1 (hk_pos N).le
        have hM_ge1 : 1 ≤ M_const := by
          dsimp [M_const]; have := Real.pi_pos
          linarith [show 0 ≤ 3 * (Real.exp 1 * 2 / Real.pi) * 2 * D.norm by positivity]
        have h_sum_nonneg : 0 ≤ Real.log M_const / lam N +
            Real.log ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N := by
          rw [← add_div, ← Real.log_mul hM_pos.ne' (mul_pos hk_inv_pos hrpow_pos).ne']
          refine div_nonneg (Real.log_nonneg ?_) hlam_pos.le
          have h1 : 1 ≤ M_const * (k N)⁻¹ := by
            have : 1 ≤ (k N)⁻¹ := (one_le_inv₀ (hk_pos N)).mpr (hk_le1 N)
            nlinarith
          nlinarith
        exact_mod_cast h_sum_nonneg
      · have hgam_le2 : Real.Gamma (k N + 1) ≤ 2 := by
          have hg1 := Real.Gamma_eq_integral (by linarith [hk_pos N] : (0 : ℝ) < k N + 1)
          have hg0 := Real.Gamma_eq_integral (zero_lt_one : (0 : ℝ) < 1)
          have hg2 := Real.Gamma_eq_integral (zero_lt_two : (0 : ℝ) < 2)
          rw [Real.Gamma_one] at hg0
          have hg2_val : Real.Gamma 2 = 1 := by simp
          rw [hg2_val] at hg2
          have hint0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((1 : ℝ) - 1)) (Ioi 0) volume
            := by
            by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hg0; norm_num at hg0
          have hint2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) volume
            := by
            by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hg2; norm_num at hg2
          have h21 : (2 : ℝ) - 1 = 1 := by norm_num
          have hg0' : (1 : ℝ) = ∫ x in Ioi 0, Real.exp (-x) := by
            simpa using hg0
          have hg2' : (1 : ℝ) = ∫ x in Ioi 0, Real.exp (-x) * x := by
            simpa [h21] using hg2
          calc Real.Gamma (k N + 1)
              = ∫ x in Ioi 0, Real.exp (-x) * x ^ (k N + 1 - 1) := hg1
            _ ≤ ∫ x in Ioi 0, (Real.exp (-x) + Real.exp (-x) * x) := by
                refine setIntegral_mono_on (by
                  by_contra hnot; rw [MeasureTheory.integral_undef hnot] at hg1
                  exact (Real.Gamma_pos_of_pos (by linarith [hk_pos N])).ne' hg1)
                  ((hint0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi).add
                    (hint2.congr_fun (fun t _ ↦ by simp [h21]) measurableSet_Ioi))
                  measurableSet_Ioi fun t ht ↦ ?_
                have ht_pos : 0 < t := ht.out
                have hk_sub : k N + 1 - 1 = k N := by ring
                rw [hk_sub]
                have hrpow_le : t ^ (k N) ≤ 1 + t := by
                  rcases le_or_gt t 1 with ht1 | ht1
                  · linarith [Real.rpow_le_one ht_pos.le ht1 (hk_pos N).le]
                  · have := Real.rpow_le_rpow_of_exponent_le ht1.le (hk_le1 N)
                    rw [Real.rpow_one] at this; linarith
                calc Real.exp (-t) * t ^ (k N) ≤ Real.exp (-t) * (1 + t) :=
                      mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos _).le
                  _ = Real.exp (-t) + Real.exp (-t) * t := by ring
            _ = (∫ x in Ioi 0, Real.exp (-x)) + ∫ x in Ioi 0, Real.exp (-x) * x :=
                integral_add (hint0.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi)
                  (hint2.congr_fun (fun t _ ↦ by simp [h21]) measurableSet_Ioi)
            _ = 1 + 1 := by rw [← hg0', ← hg2']
            _ = 2 := one_add_one_eq_two
        have hbnd := norm_partialSumOp_le hlam D N (hk_pos N) (hk_le1 N)
        have h_prod : (partialSumOp hlam N D).norm ≤
            M_const * ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) := by
          have hk1_le2 : k N + 1 ≤ 2 := by linarith [hk_le1 N]
          have hpi : 0 < Real.pi := Real.pi_pos
          have hgam_pos : 0 < Real.Gamma (k N + 1) := Real.Gamma_pos_of_pos (by linarith [hk_pos N])
          have h1 : 3 * ((Real.exp 1 * (k N + 1) / Real.pi) * (Real.Gamma (k N + 1) / k N)) *
              (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N) * D.norm ≤
              (3 * (Real.exp 1 * 2 / Real.pi) * 2 * D.norm) *
                ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) := by
            have hcoef : 3 * (Real.exp 1 * (k N + 1) / Real.pi) * Real.Gamma (k N + 1) * D.norm ≤
                3 * (Real.exp 1 * 2 / Real.pi) * 2 * D.norm := by
              gcongr
            have h_eq1 : 3 * ((Real.exp 1 * (k N + 1) / Real.pi) * (Real.Gamma (k N + 1) / k N)) *
                (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N) * D.norm =
                (3 * (Real.exp 1 * (k N + 1) / Real.pi) * Real.Gamma (k N + 1) * D.norm) *
                  ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) := by ring
            rw [h_eq1]
            exact mul_le_mul_of_nonneg_right hcoef (mul_pos hk_inv_pos hrpow_pos).le
          have h2 : (3 * (Real.exp 1 * 2 / Real.pi) * 2 * D.norm) *
              ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) ≤
              M_const * ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) := by
            dsimp [M_const]
            exact mul_le_mul_of_nonneg_right (by linarith) (mul_pos hk_inv_pos hrpow_pos).le
          linarith
        have hlog : Real.log ((partialSumOp hlam N D).norm) / lam N ≤
            Real.log M_const / lam N +
              Real.log ((k N)⁻¹ * (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N := by
          rw [← add_div, ← Real.log_mul hM_pos.ne' (mul_pos hk_inv_pos hrpow_pos).ne']
          exact div_le_div_of_nonneg_right (Real.log_le_log hS_pos h_prod) hlam_pos.le
        exact_mod_cast hlog
    have h_lim_zero : Tendsto (fun N : ℕ ↦ ((Real.log M_const / lam N : ℝ) : EReal)) atTop (𝓝 0)
      := by
      have hreal : Tendsto (fun N : ℕ ↦ Real.log M_const / lam N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlam.tendsto_atTop
      simpa [Function.comp_def] using
        (EReal.continuous_coe_iff.mpr continuous_id).tendsto 0 |>.comp hreal
    calc limsup (fun N : ℕ ↦ if lam N ≤ 0 then (⊥ : EReal)
          else ((Real.log ((partialSumOp hlam N D).norm) / lam N : ℝ) : EReal)) atTop
        ≤ limsup (fun N : ℕ ↦ ((Real.log M_const / lam N : ℝ) : EReal) +
            (if lam N ≤ 0 then (⊥ : EReal)
              else ((Real.log ((k N)⁻¹ *
                (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N : ℝ) : EReal))) atTop :=
          limsup_le_limsup (Filter.eventually_atTop.mpr ⟨1, h_term_le⟩)
      _ ≤ limsup (fun N : ℕ ↦ ((Real.log M_const / lam N : ℝ) : EReal)) atTop +
            limsup (fun N : ℕ ↦ if lam N ≤ 0 then (⊥ : EReal)
              else ((Real.log ((k N)⁻¹ *
                (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N : ℝ) : EReal)) atTop :=
          EReal.limsup_add_le
            (Or.inl (by rw [h_lim_zero.limsup_eq]; simp))
            (Or.inl (by rw [h_lim_zero.limsup_eq]; simp))
      _ = 0 + limsup (fun N : ℕ ↦ if lam N ≤ 0 then (⊥ : EReal)
            else ((Real.log ((k N)⁻¹ *
              (lam (N + 1) / (lam (N + 1) - lam N)) ^ (k N)) / lam N : ℝ) : EReal)) atTop := by
          rw [h_lim_zero.limsup_eq]
      _ ≤ 0 := by simpa using hlimsup

end Papers.arxiv_1812_04925
