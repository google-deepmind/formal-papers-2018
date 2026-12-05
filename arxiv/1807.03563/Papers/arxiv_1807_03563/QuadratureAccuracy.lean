module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v1),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03563.QuadratureLocalSpace

/-!
# Quadrature Accuracy Bounds: Proposition 1 (`arXiv:1807.03563v1`)

Formalization of Proposition 1 (`\label{prn1}`, `Quadrature.tex:264–347`) of Falini, Giannelli,
Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM with hierarchical B-splines based on
quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`), proved under standard Lean axioms:

1. **Index-Independent Constants (`Quadrature.tex:278–285, 309, 321, 336`)**:
   * Positive constants `prop1RegularConst` ($C_1 = L_0 (d + 1)^{p + 1} n^{-p - 1}$) and
     `prop1SingularConst` ($C_2$), independent of the basis index $i = (\ell, j)$, integrand
     $g \in C^{p+1}[a, b]$, and source parameter $s \in [a, b]$.
2. **Regular Quadrature Error Bound (`\label{prn1}`, `Quadrature.tex:280, 299–309`)**:
   * $|e(h_{\ell_i})| \le C_1 h_{\ell_i}^{p+2} \|D^{p+1} g\|_{L^\infty(\overline{D}_i)}$
     (`abs_regularQuadError_le`, `prop1_regularQuadError_le`).
3. **Singular Quadrature Error Bound (`\label{prn1}`, `Quadrature.tex:282, 311–345`)**:
   * Logarithmic integral estimate `intervalIntegral_abs_singularSplitKernel_le` for both open
     and closed curves and the resulting error bound
     $|E(h_{\ell_i}, s)| \le C_2 h_{\ell_i}^{p+2} |\log h_{\ell_i}|
     \|D^{p+1} g\|_{L^\infty(\overline{D}_i)}$ whenever $h_{\ell_i} \le 1 / 2$
     (`abs_singularQuadError_le`, `prop1_singularQuadError_le`, `prop1_quadratureError_bounds`).

## Main declarations

* `Papers.«arxiv-1807.03563».prop1RegularConst`,
  `Papers.«arxiv-1807.03563».prop1LogFactor`,
  `Papers.«arxiv-1807.03563».prop1SingularConst`
* `Papers.«arxiv-1807.03563».abs_regularQuadError_le`,
  `Papers.«arxiv-1807.03563».prop1_regularQuadError_le`
* `Papers.«arxiv-1807.03563».abs_singularQuadError_le`,
  `Papers.«arxiv-1807.03563».prop1_singularQuadError_le`,
  `Papers.«arxiv-1807.03563».prop1_quadratureError_bounds`

## Source correspondence

* `Quadrature.tex` (`arXiv:1807.03563v1`, lines 264–347):
  Section 4.5, `\eqref{errquad}`, Proposition 1 (`\label{prn1}`), and its proof.
-/

public section

open Filter Finset MeasureTheory
open scoped BigOperators Interval Real Topology

namespace Papers.arxiv_1807_03563

/-! ### 1. Proposition 1 Constants and Regular Quadrature Estimate -/

/-- Explicit positive constant $C_1 := L_0 (d + 1)^{p + 1} n^{-p - 1}$ for the regular error
bound in Proposition 1 (`\label{prn1}`, `Quadrature.tex:309`). -/
noncomputable def prop1RegularConst (d n p : ℕ) : ℝ :=
  Quadrature.splineQuasiInterpErrorConst n p * ((d + 1 : ℝ) / (n : ℝ)) ^ (p + 1)

theorem prop1RegularConst_def (d n p : ℕ) :
    prop1RegularConst d n p =
      Quadrature.splineQuasiInterpErrorConst n p * ((d + 1 : ℝ) / (n : ℝ)) ^ (p + 1) := by rfl

theorem prop1RegularConst_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    0 < prop1RegularConst d n p :=
  mul_pos (Quadrature.splineQuasiInterpErrorConst_pos hn p)
    (pow_pos (div_pos (by positivity) (Nat.cast_pos.mpr (by omega))) _)

/-- Logarithmic integral prefactor used in the singular quadrature error constant
`prop1SingularConst` for both open (`isClosed = false`) and closed (`isClosed = true`) curves. -/
noncomputable def prop1LogFactor (d : ℕ) (σ M : ℝ) : ℝ :=
  (d + 1 : ℝ) * ((2 + 3 * |Real.log σ| + 3 * Real.log (d + 1 : ℝ) +
    Real.log (max 1 (M / σ))) / Real.log 2 + 3)

theorem prop1LogFactor_pos (d : ℕ) (σ M : ℝ) : 0 < prop1LogFactor d σ M := by
  have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hlogd : 0 ≤ Real.log (d + 1 : ℝ) := Real.log_nonneg (by norm_num)
  have hlogM : 0 ≤ Real.log (max 1 (M / σ)) := Real.log_nonneg (le_max_left _ _)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  dsimp [prop1LogFactor]
  positivity

/-- Explicit positive constant $C_2$ for the singular quadrature error bound in Proposition 1
(`\label{prn1}`, `Quadrature.tex:282, 321, 336`), independent of the index $i = (\ell, j)$, the
integrand $g$, and the source parameter $s \in [a, b]$. -/
noncomputable def prop1SingularConst (d n p : ℕ) (a b : ℝ) : ℝ :=
  prop1RegularConst d n p *
    (prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a)))

theorem prop1SingularConst_def (d n p : ℕ) (a b : ℝ) :
    prop1SingularConst d n p a b =
      prop1RegularConst d n p *
        (prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a))) := by rfl

theorem prop1SingularConst_pos (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) (a b : ℝ) :
    0 < prop1SingularConst d n p a b :=
  mul_pos (prop1RegularConst_pos d hn p)
    (add_pos (prop1LogFactor_pos d 1 (b - a))
      (mul_pos two_pos (prop1LogFactor_pos d (b - a) (2 * (b - a)))))

/-- General upper-bound form of the regular quadrature error estimate in Proposition 1
(`\label{prn1}`, `Quadrature.tex:280, 299–309`). -/
theorem abs_regularQuadError_le {k₀ : ℕ → ℝ} {d m₀ n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b h₀ : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ))
    {g : ℝ → ℝ} {B_g : ℝ}
    (hg : ContDiffOn ℝ (p + 1) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
      (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1))))
    (hBg : ∀ t ∈ Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)),
      ‖iteratedDerivWithin (p + 1) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1))) t‖ ≤ B_g) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ j; let c₂ := kℓ (j + d + 1)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ (localHierarchicalKnotVector k₀ d m₀ ℓ j)
    let B := localHierarchicalSpline k₀ d m₀ ℓ j; let h := dyadicCellSize h₀ ℓ
    |regularQuadError n p c₁ c₂ Ξ_prod B g| ≤ prop1RegularConst d n p * h ^ (p + 2) * B_g := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set c₁ := kℓ j
  set c₂ := kℓ (j + d + 1)
  set Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ j
  set Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
  set B := localHierarchicalSpline k₀ d m₀ ℓ j
  set h := dyadicCellSize h₀ ℓ
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hc : c₁ < c₂ := hsub.2.2.2.1
  have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj
  have hmem := localHierarchicalSpline_mem_splineSpace hk₀ hj
  have hf := firstKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hl := lastKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have herr_eq := regularQuadError_eq_integral_sub_quasiInterp (p := p) hn hc hcl hf hl hmem
    hg.continuousOn
  have hB_meas := measurable_of_mem_splineSpace hmem
  have hmono := Ξ_B.expandedKnot_monotone hcl.isAdmissible
  have hB_nn : ∀ t, 0 ≤ B t := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_nonneg hmono _ _ _ _
  have hB_le : ∀ t, B t ≤ 1 := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_le_one hmono _ _ _ _
  have hint_err : IntervalIntegrable
      (fun t ↦ B t * (g t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t)) volume c₁ c₂ :=
    intervalIntegrable_mul_of_abs_le zero_le_one
      ((hg.continuousOn.intervalIntegrable_of_Icc hc.le).sub
        (intervalIntegrable_nodalSplineQuasiInterp hn hc g))
      hB_meas (fun t ↦ by rw [abs_of_nonneg (hB_nn t)]; exact hB_le t)
  have hB_int : IntervalIntegrable B volume c₁ c₂ := by
    have hi := intervalIntegrable_of_mem_splineSpace hcl hmem
    rwa [hf, hl] at hi
  set E_g : ℝ := Quadrature.splineQuasiInterpErrorConst n p * ((c₂ - c₁) / (n : ℝ)) ^ (p + 1) * B_g
  have hnorm_le : |regularQuadError n p c₁ c₂ Ξ_prod B g| ≤ (∫ t in c₁..c₂, B t) * E_g := by
    rw [herr_eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hc.le).trans ?_
    refine (intervalIntegral.integral_mono_on hc.le hint_err.norm (hB_int.mul_const E_g)
      fun t ht ↦ ?_).trans_eq (intervalIntegral.integral_mul_const E_g B)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nn t)]
    exact mul_le_mul_of_nonneg_left
      (Quadrature.abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hc hg hBg ht) (hB_nn t)
  have hBg_nn : 0 ≤ B_g := (norm_nonneg _).trans (hBg c₁ (Set.left_mem_Icc.mpr hc.le))
  have hh_nn : 0 ≤ h := (dyadicCellSize_pos hh₀ ℓ).le
  have hL_nn : 0 ≤ Quadrature.splineQuasiInterpErrorConst n p :=
    (Quadrature.splineQuasiInterpErrorConst_pos hn p).le
  have hE_le : E_g ≤ prop1RegularConst d n p * h ^ (p + 1) * B_g := by
    dsimp [E_g]
    rw [prop1RegularConst_def, show Quadrature.splineQuasiInterpErrorConst n p *
          ((d + 1 : ℝ) / (n : ℝ)) ^ (p + 1) * h ^ (p + 1) * B_g =
        Quadrature.splineQuasiInterpErrorConst n p *
          ((d + 1 : ℝ) * h / (n : ℝ)) ^ (p + 1) * B_g by rw [div_pow, div_pow, mul_pow]; ring]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : ((c₂ - c₁) / (n : ℝ)) ^ (p + 1) ≤ ((d + 1 : ℝ) * h / (n : ℝ)) ^ (p + 1) :=
      pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hc.le) hn_pos.le)
        (div_le_div_of_nonneg_right hsub.2.2.1 hn_pos.le) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hL_nn) hBg_nn
  have hint_B_le : ∫ t in c₁..c₂, B t ≤ h :=
    integral_localHierarchicalSpline_le hk₀ hh₀ hunif hj
  have hE_nn : 0 ≤ E_g := mul_nonneg (mul_nonneg hL_nn (by positivity)) hBg_nn
  calc |regularQuadError n p c₁ c₂ Ξ_prod B g|
      ≤ (∫ t in c₁..c₂, B t) * E_g := hnorm_le
    _ ≤ h * (prop1RegularConst d n p * h ^ (p + 1) * B_g) :=
        mul_le_mul hint_B_le hE_le hE_nn hh_nn
    _ = prop1RegularConst d n p * h ^ (p + 2) * B_g := by
        rw [show p + 2 = (p + 1) + 1 by omega, pow_succ]; ring

/-- **Proposition 1 (`\label{prn1}`, part 1, `Quadrature.tex:280`)**: regular B-spline quadrature
error bound $|e(h_{\ell_i})| \le C_1 h_{\ell_i}^{p+2} \|D^{p+1} g\|_{L^\infty(\overline{D}_i)}$
for $g \in C^{p+1}[a, b]$, where $C_1 = \mathrm{prop1RegularConst}\,d\,n\,p > 0$ is independent of
$(\ell, j)$ and $g$. -/
theorem prop1_regularQuadError_le {k₀ : ℕ → ℝ} {d m₀ n p : ℕ} (hn : 1 ≤ n) (hpn : p ≤ n)
    {a b h₀ : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ j; let c₂ := kℓ (j + d + 1)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ (localHierarchicalKnotVector k₀ d m₀ ℓ j)
    let B := localHierarchicalSpline k₀ d m₀ ℓ j; let h := dyadicCellSize h₀ ℓ
    |regularQuadError n p c₁ c₂ Ξ_prod B g| ≤
      prop1RegularConst d n p * h ^ (p + 2) * linfDerivNormOn g (p + 1) (Set.Icc c₁ c₂) ∧
    |regularBsplineIntegral (BSpline.hierarchicalBasis k₀ d m₀ ℓ j) g c₁ c₂ -
        regularBsplineQuad n p c₁ c₂ Ξ_prod B g| ≤
      prop1RegularConst d n p * h ^ (p + 2) * linfDerivNormOn g (p + 1) (Set.Icc c₁ c₂) := by
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hg_loc := hg.mono hsub.2.2.2.2
  have hbd := abs_regularQuadError_le hn hpn hk₀ hh₀ hunif hj hg_loc
    (fun _ ht ↦ norm_iteratedDerivWithin_le_linfDerivNormOn hsub.2.2.2.1 hg_loc ht)
  refine ⟨hbd, ?_⟩
  rw [← regularBsplineIntegral_localHierarchicalSpline hk₀ hh₀ hunif hj g]
  simpa only [regularQuadError_apply] using hbd

/-! ### 2. Logarithmic Kernel Integral Estimate and Singular Quadrature Bound -/

private lemma abs_integral_log_abs_sub_div_le {d : ℕ} {σ M c₁ c₂ c h : ℝ}
    (hσ : 0 < σ) (hc : c₁ < c₂) (hh_pos : 0 < h) (hh_half : h ≤ 1 / 2)
    (hL_ge : h ≤ c₂ - c₁) (hL_le : c₂ - c₁ ≤ (d + 1 : ℝ) * h)
    (hbound : ∀ t ∈ Set.Icc c₁ c₂, |c - t| ≤ M) :
    ∫ t in c₁..c₂, |Real.log (|c - t| / σ)| ≤ prop1LogFactor d σ M * h * |Real.log h| := by
  set L := c₂ - c₁
  have hL_pos : 0 < L := sub_pos.mpr hc
  let φ : ℝ → ℝ := fun t ↦ max 0 (-Real.log (|c - t| / σ))
  let K_c : ℝ := Real.log (max 1 (M / σ)) + |Real.log σ| + |Real.log L|
  have hpt : ∀ t ∈ Set.Icc c₁ c₂,
      |Real.log (|c - t| / σ)| ≤ K_c + Set.indicator (Set.Icc (c - L) (c + L)) φ t := by
    intro t ht
    have hKc_nn : 0 ≤ K_c := add_nonneg (add_nonneg (Real.log_nonneg (le_max_left _ _))
      (abs_nonneg _)) (abs_nonneg _)
    have hind_nn : 0 ≤ Set.indicator (Set.Icc (c - L) (c + L)) φ t :=
      Set.indicator_nonneg (fun _ _ ↦ le_max_left _ _) t
    rcases eq_or_ne t c with rfl | htc
    · simp only [sub_self, abs_zero, zero_div, Real.log_zero, abs_zero]
      linarith [hKc_nn, hind_nn]
    · have hct_pos : 0 < |c - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm htc))
      rcases le_or_gt |c - t| σ with hle_σ | hgt_σ
      · have hdiv_le : |c - t| / σ ≤ 1 := (div_le_one hσ).mpr hle_σ
        have hlog_np : Real.log (|c - t| / σ) ≤ 0 := Real.log_nonpos (div_pos hct_pos hσ).le hdiv_le
        rw [abs_of_nonpos hlog_np]
        rcases le_or_gt |c - t| L with hle_L | hgt_L
        · have ht_mem : t ∈ Set.Icc (c - L) (c + L) := by
            have := abs_sub_le_iff.mp hle_L
            exact ⟨by linarith, by linarith⟩
          rw [Set.indicator_of_mem ht_mem]
          exact le_add_of_nonneg_of_le hKc_nn (le_max_right _ _)
        · have hdiv : L / σ ≤ |c - t| / σ := div_le_div_of_nonneg_right hgt_L.le hσ.le
          have hlog_le : -Real.log (|c - t| / σ) ≤ |Real.log σ| + |Real.log L| := by
            have h1 := Real.log_le_log (div_pos hL_pos hσ) hdiv
            rw [Real.log_div hL_pos.ne' hσ.ne'] at h1
            have := le_abs_self (Real.log σ)
            have := neg_le_abs (Real.log L)
            linarith
          have : -Real.log (|c - t| / σ) ≤ K_c := by
            have h0 : 0 ≤ Real.log (max 1 (M / σ)) := Real.log_nonneg (le_max_left _ _)
            dsimp [K_c]; linarith
          exact le_add_of_le_of_nonneg this hind_nn
      · have hdiv_ge : 1 ≤ |c - t| / σ := (one_le_div hσ).mpr hgt_σ.le
        have hlog_nn : 0 ≤ Real.log (|c - t| / σ) := Real.log_nonneg hdiv_ge
        rw [abs_of_nonneg hlog_nn]
        have hle_M : |c - t| / σ ≤ max 1 (M / σ) :=
          (div_le_div_of_nonneg_right (hbound t ht) hσ.le).trans (le_max_right _ _)
        have hlog_le : Real.log (|c - t| / σ) ≤ Real.log (max 1 (M / σ)) :=
          Real.log_le_log (div_pos hct_pos hσ) hle_M
        have hle_K : Real.log (|c - t| / σ) ≤ K_c := by
          dsimp [K_c]; linarith [abs_nonneg (Real.log σ), abs_nonneg (Real.log L)]
        exact le_add_of_le_of_nonneg hle_K hind_nn
  have hint_log_abs : ∀ u v : ℝ,
      IntervalIntegrable (fun t : ℝ ↦ Real.log |c - t|) volume u v := fun u v ↦ by
    have h := (intervalIntegral.intervalIntegrable_log' (a := c - v) (b := c - u)).comp_sub_left c
    rw [sub_sub_cancel, sub_sub_cancel] at h
    exact (h.congr fun t _ ↦ (Real.log_abs _).symm).symm
  have hint_log_div : IntervalIntegrable (fun t : ℝ ↦ Real.log (|c - t| / σ)) volume c₁ c₂ := by
    have hnull : volume ({c} : Set ℝ) = 0 := (Set.finite_singleton c).measure_zero volume
    refine ((hint_log_abs c₁ c₂).sub (intervalIntegrable_const (c := Real.log σ))).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht
    have hne : |c - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦
      ht (Set.mem_singleton_iff.mpr heq.symm))
    exact (Real.log_div hne hσ.ne').symm
  have hint_φ : ∀ u v : ℝ, IntervalIntegrable φ volume u v := fun u v ↦ by
    have hnull : volume ({c} : Set ℝ) = 0 := (Set.finite_singleton c).measure_zero volume
    let ψ : ℝ → ℝ := fun t ↦ Real.log σ - Real.log |c - t|
    have hψ_int : IntervalIntegrable ψ volume u v :=
      intervalIntegrable_const.sub (hint_log_abs u v)
    have hmax_int : IntervalIntegrable (fun t ↦ (ψ t + ‖ψ t‖) / 2) volume u v :=
      (hψ_int.add hψ_int.norm).div_const 2
    refine hmax_int.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht
    have hne : |c - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦
      ht (Set.mem_singleton_iff.mpr heq.symm))
    dsimp [φ, ψ]
    rw [Real.log_div hne hσ.ne', neg_sub]
    rcases le_or_gt 0 (Real.log σ - Real.log |c - t|) with h | h
    · rw [abs_of_nonneg h, max_eq_right h]; ring
    · rw [abs_of_neg h, max_eq_left h.le]; ring
  have hint_ind : IntervalIntegrable (Set.indicator (Set.Icc (c - L) (c + L)) φ) volume c₁ c₂ := by
    have hle_outer : min c₁ (c - L) ≤ max c₂ (c + L) :=
      (min_le_left c₁ (c - L)).trans (hc.le.trans (le_max_left c₂ (c + L)))
    have hφ_on : IntegrableOn φ (Set.Icc (min c₁ (c - L)) (max c₂ (c + L))) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle_outer).mp
        (hint_φ (min c₁ (c - L)) (max c₂ (c + L)))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hc.le).mpr
      ((hφ_on.mono_set (Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))).indicator
        measurableSet_Icc)
  have hmono_int : (∫ t in c₁..c₂, |Real.log (|c - t| / σ)|) ≤
      (∫ t in c₁..c₂, K_c) + ∫ t in c₁..c₂, Set.indicator (Set.Icc (c - L) (c + L)) φ t := by
    have h1 := intervalIntegral.integral_mono_on hc.le
      (hint_log_div.norm.congr fun t _ ↦ by rw [Real.norm_eq_abs])
      (intervalIntegrable_const.add hint_ind) hpt
    rwa [intervalIntegral.integral_add intervalIntegrable_const hint_ind] at h1
  have hconst_eval : (∫ _ in c₁..c₂, K_c) = L * K_c := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hind_bound : (∫ t in c₁..c₂, Set.indicator (Set.Icc (c - L) (c + L)) φ t) ≤
      ∫ t in (c - L)..(c + L), φ t := by
    have hle_band : c - L ≤ c + L := by linarith
    have hφ_on : IntegrableOn φ (Set.Icc (c - L) (c + L)) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle_band).mp (hint_φ (c - L) (c + L))
    rw [intervalIntegral.integral_of_le hc.le, intervalIntegral.integral_of_le hle_band,
      setIntegral_indicator measurableSet_Icc, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hφ_on (ae_of_all _ fun _ ↦ le_max_left _ _)
      Set.inter_subset_right.eventuallySubset
  have hsymm_band : (∫ t in (c - L)..(c + L), φ t) = 2 * ∫ z in (0 : ℝ)..L, φ (c + z) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_φ (c - L) c) (hint_φ c (c + L))
    have hleft : (∫ t in (c - L)..c, φ t) = ∫ z in (0 : ℝ)..L, φ (c + z) := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun t ↦ φ t) c (a := (0 : ℝ)) (b := L)
      simp only [sub_zero] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      dsimp [φ]
      rw [show c - (c - z) = z by ring, show c - (c + z) = -z by ring, abs_neg]
    have hright : (∫ t in c..(c + L), φ t) = ∫ z in (0 : ℝ)..L, φ (c + z) := by
      have h1 := intervalIntegral.integral_comp_add_left (fun t ↦ φ t) c (a := (0 : ℝ)) (b := L)
      simpa only [add_zero] using h1.symm
    rw [← hsplit, hleft, hright, two_mul]
  have hhalf_eval : (∫ z in (0 : ℝ)..L, φ (c + z)) ≤ L * (1 + |Real.log σ| + |Real.log L|) := by
    set u := min L σ
    have hu_pos : 0 < u := lt_min hL_pos hσ
    have hu_L : u ≤ L := min_le_left _ _
    have hu_σ : u ≤ σ := min_le_right _ _
    have hφ_shift : ∀ z : ℝ, φ (c + z) = max 0 (-Real.log (|z| / σ)) := fun z ↦ by
      dsimp [φ]; rw [show c - (c + z) = -z by ring, abs_neg]
    have hint_z : ∀ p q : ℝ, IntervalIntegrable (fun z ↦ φ (c + z)) volume p q := fun p q ↦ by
      have hcomp := (hint_φ (c + p) (c + q)).comp_add_left c
      simpa only [add_sub_cancel_left] using hcomp
    have hsplit : (∫ z in (0 : ℝ)..L, φ (c + z)) =
        (∫ z in (0 : ℝ)..u, φ (c + z)) + ∫ z in u..L, φ (c + z) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_z 0 u) (hint_z u L)).symm
    have hpart1 : (∫ z in (0 : ℝ)..u, φ (c + z)) = u * (1 + Real.log σ - Real.log u) := by
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := (Set.finite_singleton 0).measure_zero volume
      have hae : ∫ z in (0 : ℝ)..u, φ (c + z) =
          ∫ z in (0 : ℝ)..u, (Real.log σ - Real.log |z|) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz hz_mem
        rw [Set.uIoc_of_le hu_pos.le] at hz_mem
        have hz_pos : 0 < z := hz_mem.1
        have hz_le : z ≤ σ := hz_mem.2.trans hu_σ
        rw [hφ_shift, abs_of_pos hz_pos, Real.log_div hz_pos.ne' hσ.ne', neg_sub,
          max_eq_right (sub_nonneg.mpr (Real.log_le_log hz_pos hz_le))]
      have hlog0 : (∫ z in (0 : ℝ)..u, Real.log |z|) = u * (Real.log u - 1) := by
        have h := integral_log_abs_mul_pow 0 0 u
        have h1 : (∫ z in (0 : ℝ)..u, Real.log |z|) = ∫ z in (0 : ℝ)..u, Real.log |z| * z ^ 0 :=
          intervalIntegral.integral_congr fun z _ ↦ by rw [pow_zero, mul_one]
        rw [h1, h, logPowPrimitive_apply, logPowPrimitive_zero, sub_zero, abs_of_pos hu_pos]
        norm_num
      have hlog_int : IntervalIntegrable (fun z : ℝ ↦ Real.log |z|) volume 0 u :=
        (intervalIntegral.intervalIntegrable_log' (a := 0) (b := u)).congr fun z _ ↦
          (Real.log_abs z).symm
      rw [hae, intervalIntegral.integral_sub intervalIntegrable_const hlog_int,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, hlog0]
      ring
    have hpart2 : (∫ z in u..L, φ (c + z)) = 0 := by
      rcases le_or_gt L σ with hLσ | hσL
      · rw [show u = L from min_eq_left hLσ, intervalIntegral.integral_same]
      · rw [show u = σ from min_eq_right hσL.le]
        have hcongr : (∫ z in σ..L, φ (c + z)) = ∫ _ in σ..L, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun z hz ↦ ?_
          rw [Set.uIcc_of_le hσL.le] at hz
          have hz_pos : 0 < z := hσ.trans_le hz.1
          rw [hφ_shift, abs_of_pos hz_pos, max_eq_left]
          rw [neg_nonpos]
          exact Real.log_nonneg ((one_le_div hσ).mpr hz.1)
        exact hcongr.trans intervalIntegral.integral_zero
    rw [hsplit, hpart1, hpart2, add_zero]
    rcases le_or_gt L σ with hLσ | hσL
    · rw [show u = L from min_eq_left hLσ]
      have h1 : Real.log σ ≤ |Real.log σ| := le_abs_self _
      have h2 : -Real.log L ≤ |Real.log L| := neg_le_abs _
      nlinarith
    · rw [show u = σ from min_eq_right hσL.le, add_sub_cancel_right, mul_one]
      have : 1 ≤ 1 + |Real.log σ| + |Real.log L| := by
        linarith [abs_nonneg (Real.log σ), abs_nonneg (Real.log L)]
      nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogh_ge : Real.log 2 ≤ |Real.log h| := by
    have h1 : Real.log h ≤ Real.log (1 / 2) := Real.log_le_log hh_pos hh_half
    rw [one_div, Real.log_inv] at h1
    rw [abs_of_neg (by linarith)]
    linarith
  have hlogL_le : |Real.log L| ≤ |Real.log h| + Real.log (d + 1 : ℝ) := by
    rcases le_or_gt L 1 with hL1 | h1L
    · have hlogL_np : Real.log L ≤ 0 := Real.log_nonpos hL_pos.le hL1
      have hlogh_np : Real.log h ≤ 0 := Real.log_nonpos hh_pos.le (hh_half.trans (by norm_num))
      rw [abs_of_nonpos hlogL_np, abs_of_nonpos hlogh_np]
      have : Real.log h ≤ Real.log L := Real.log_le_log hh_pos hL_ge
      have : 0 ≤ Real.log (d + 1 : ℝ) := Real.log_nonneg (by norm_num)
      linarith
    · have hlogL_pos : 0 < Real.log L := Real.log_pos h1L
      have hlogh_neg : Real.log h < 0 := Real.log_neg hh_pos (by linarith)
      rw [abs_of_pos hlogL_pos]
      have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
      have hle := Real.log_le_log hL_pos hL_le
      rw [Real.log_mul hd1_pos.ne' hh_pos.ne'] at hle
      linarith [abs_nonneg (Real.log h)]
  have hsum_le : L * K_c + 2 * (L * (1 + |Real.log σ| + |Real.log L|)) ≤
      prop1LogFactor d σ M * h * |Real.log h| := by
    have hone_le : 1 ≤ |Real.log h| / Real.log 2 := (one_le_div hlog2_pos).mpr hlogh_ge
    have hc_le : 2 + 3 * |Real.log σ| + 3 * Real.log (d + 1 : ℝ) + Real.log (max 1 (M / σ)) ≤
        ((2 + 3 * |Real.log σ| + 3 * Real.log (d + 1 : ℝ) +
          Real.log (max 1 (M / σ))) / Real.log 2) * |Real.log h| := by
      let A := 2 + 3 * |Real.log σ| + 3 * Real.log (d + 1 : ℝ) + Real.log (max 1 (M / σ))
      have hnn : 0 ≤ A := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (d + 1 : ℝ) by norm_num)
        have := Real.log_nonneg (le_max_left (1 : ℝ) (M / σ))
        dsimp [A]; linarith [abs_nonneg (Real.log σ)]
      calc A = A * 1 := (mul_one A).symm
        _ ≤ A * (|Real.log h| / Real.log 2) := mul_le_mul_of_nonneg_left hone_le hnn
        _ = (A / Real.log 2) * |Real.log h| := by ring
    have hmain : K_c + 2 * (1 + |Real.log σ| + |Real.log L|) ≤
        ((2 + 3 * |Real.log σ| + 3 * Real.log (d + 1 : ℝ) +
          Real.log (max 1 (M / σ))) / Real.log 2 + 3) * |Real.log h| := by
      dsimp [K_c]; linarith
    have hmult := mul_le_mul hL_le hmain (by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (M / σ))
      dsimp [K_c]; linarith [abs_nonneg (Real.log σ), abs_nonneg (Real.log L)]) (by positivity)
    calc L * K_c + 2 * (L * (1 + |Real.log σ| + |Real.log L|))
        = L * (K_c + 2 * (1 + |Real.log σ| + |Real.log L|)) := by ring
      _ ≤ prop1LogFactor d σ M * h * |Real.log h| :=
          hmult.trans_eq (by dsimp [prop1LogFactor]; ring)
  calc ∫ t in c₁..c₂, |Real.log (|c - t| / σ)|
      ≤ L * K_c + 2 * (L * (1 + |Real.log σ| + |Real.log L|)) := by
        linarith [hmono_int, hconst_eval, hind_bound, hsymm_band, hhalf_eval]
    _ ≤ prop1LogFactor d σ M * h * |Real.log h| := hsum_le

/-- Proposition 1 logarithmic integral bound for $|K_2(s, t)|$ over $D_j = [c_1, c_2]$ for both
open (`isClosed = false`) and closed (`isClosed = true`) curves whenever $h \le 1 / 2$. -/
theorem intervalIntegral_abs_singularSplitKernel_le (isClosed : Bool) {d : ℕ}
    {a b c₁ c₂ s h : ℝ} (hab : isClosed = true → a < b) (hs : s ∈ Set.Icc a b)
    (hc : c₁ < c₂) (hsub_Icc : Set.Icc c₁ c₂ ⊆ Set.Icc a b)
    (hh_pos : 0 < h) (hh_half : h ≤ 1 / 2)
    (hL_ge : h ≤ c₂ - c₁) (hL_le : c₂ - c₁ ≤ (d + 1 : ℝ) * h) :
    ∫ t in c₁..c₂, |singularSplitKernel isClosed a b s t| ≤
      (prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a))) *
        h * |Real.log h| := by
  have hab' : a < b := by
    have ha1 := (hsub_Icc (Set.left_mem_Icc.mpr hc.le)).1
    have hb2 := (hsub_Icc (Set.right_mem_Icc.mpr hc.le)).2
    linarith
  have hγ : 0 < b - a := sub_pos.mpr hab'
  have hdist0 : ∀ t ∈ Set.Icc c₁ c₂, |s - t| ≤ b - a := fun t ht ↦ by
    have hta := hsub_Icc ht
    rw [abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, hta.1, hta.2]
  have h0 := abs_integral_log_abs_sub_div_le (d := d) one_pos hc hh_pos hh_half hL_ge hL_le hdist0
  simp only [div_one] at h0
  cases isClosed with
  | false =>
    have hnonneg : 0 ≤ 2 * prop1LogFactor d (b - a) (2 * (b - a)) * h * |Real.log h| := by
      have := prop1LogFactor_pos d (b - a) (2 * (b - a))
      positivity
    calc ∫ t in c₁..c₂, |singularSplitKernel false a b s t|
        = ∫ t in c₁..c₂, |Real.log (|s - t|)| :=
          intervalIntegral.integral_congr fun t _ ↦ by
            simp only [singularSplitKernel_apply, distSplit_false, openDistSplit_apply]
      _ ≤ prop1LogFactor d 1 (b - a) * h * |Real.log h| := h0
      _ ≤ _ := by linarith
  | true =>
    have hp := abs_integral_log_abs_sub_div_le (d := d) (M := 2 * (b - a)) hγ hc hh_pos hh_half
      hL_ge hL_le (c := s + (b - a)) fun t ht ↦ by
        have hta := hdist0 t ht
        rw [show (s + (b - a)) - t = (s - t) + (b - a) by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_pos hγ]; linarith)
    have hm := abs_integral_log_abs_sub_div_le (d := d) (M := 2 * (b - a)) hγ hc hh_pos hh_half
      hL_ge hL_le (c := s - (b - a)) fun t ht ↦ by
        have hta := hdist0 t ht
        rw [show (s - (b - a)) - t = (s - t) - (b - a) by ring]
        exact (abs_sub _ _).trans (by rw [abs_of_pos hγ]; linarith)
    have hsplit_int : ∀ t ∈ Set.Icc c₁ c₂,
        |singularSplitKernel true a b s t| ≤
          |Real.log (|s - t|)| + |Real.log (|(s + (b - a)) - t| / (b - a))| +
            |Real.log (|(s - (b - a)) - t| / (b - a))| := fun t _ ↦ by
      by_cases hst : s = t
      · subst hst; simp only [singularSplitKernel_apply, distSplit_true, closedDistSplit_def,
          sub_self, abs_zero, zero_mul, zero_div, Real.log_zero, abs_zero]
        positivity
      · by_cases hper : |s - t| = b - a
        · have hcl0 : closedDistSplit a b s t = 0 := by
            rw [closedDistSplit_def, show (s - t) ^ 2 - (b - a) ^ 2 = 0 by
              rw [← sq_abs (s - t), hper, sub_self], abs_zero, mul_zero, zero_div]
          simp only [singularSplitKernel_apply, distSplit_true, hcl0, Real.log_zero, abs_zero]
          positivity
        · rw [singularSplitKernel_apply, distSplit_true, log_closedDistSplit (hab rfl) hst hper]
          have heq1 : (s + (b - a)) - t = (s - t) + (b - a) := by ring
          have heq2 : (s - (b - a)) - t = (s - t) - (b - a) := by ring
          rw [heq1, heq2]
          linarith [abs_add_le (Real.log |s - t| + Real.log (|(s - t) + (b - a)| / (b - a)))
            (Real.log (|(s - t) - (b - a)| / (b - a))),
            abs_add_le (Real.log |s - t|) (Real.log (|(s - t) + (b - a)| / (b - a)))]
    have hintK : IntervalIntegrable (fun t ↦ |singularSplitKernel true a b s t|) volume c₁ c₂ :=
      (intervalIntegrable_singularSplitKernel true hab s c₁ c₂).norm.congr fun t _ ↦
        Real.norm_eq_abs _
    have hint_f : ∀ c' σ' : ℝ, σ' ≠ 0 →
        IntervalIntegrable (fun t ↦ |Real.log (|c' - t| / σ')|) volume c₁ c₂ := fun c' σ' hσ' ↦ by
      have hnull : volume ({c'} : Set ℝ) = 0 := (Set.finite_singleton c').measure_zero volume
      have hbase : IntervalIntegrable (fun t ↦ Real.log |c' - t|) volume c₁ c₂ := by
        have h := (intervalIntegral.intervalIntegrable_log' (a := c' - c₂)
          (b := c' - c₁)).comp_sub_left c'
        rw [sub_sub_cancel, sub_sub_cancel] at h
        exact (h.congr fun t _ ↦ (Real.log_abs _).symm).symm
      have hlog : IntervalIntegrable (fun t ↦ Real.log |c' - t| - Real.log σ') volume c₁ c₂ :=
        hbase.sub intervalIntegrable_const
      refine (hlog.congr_ae ?_).norm.congr fun t _ ↦ Real.norm_eq_abs _
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with t ht
      have hne : |c' - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦
        ht (Set.mem_singleton_iff.mpr heq.symm))
      exact (Real.log_div hne hσ').symm
    have hi0 := hint_f s 1 one_ne_zero
    have hip := hint_f (s + (b - a)) (b - a) hγ.ne'
    have him := hint_f (s - (b - a)) (b - a) hγ.ne'
    have hmono := intervalIntegral.integral_mono_on hc.le hintK ((hi0.add hip).add him)
      fun t ht ↦ by simpa only [div_one] using hsplit_int t ht
    rw [intervalIntegral.integral_add (hi0.add hip) him, intervalIntegral.integral_add hi0 hip]
      at hmono
    calc ∫ t in c₁..c₂, |singularSplitKernel true a b s t|
        ≤ (∫ t in c₁..c₂, |Real.log (|s - t|)|) +
            (∫ t in c₁..c₂, |Real.log (|(s + (b - a)) - t| / (b - a))|) +
            (∫ t in c₁..c₂, |Real.log (|(s - (b - a)) - t| / (b - a))|) := by
          simpa only [div_one] using hmono
      _ ≤ prop1LogFactor d 1 (b - a) * h * |Real.log h| +
            prop1LogFactor d (b - a) (2 * (b - a)) * h * |Real.log h| +
            prop1LogFactor d (b - a) (2 * (b - a)) * h * |Real.log h| :=
          add_le_add (add_le_add h0 hp) hm
      _ = _ := by ring

/-- General upper-bound form of the singular quadrature error estimate in Proposition 1
(`\label{prn1}`, `Quadrature.tex:282, 311–345`). -/
theorem abs_singularQuadError_le (isClosed : Bool) {k₀ : ℕ → ℝ} {d m₀ n p : ℕ}
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ} (hab : isClosed = true → a < b)
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ))
    (hh_small : dyadicCellSize h₀ ℓ ≤ 1 / 2)
    {g : ℝ → ℝ} {B_g : ℝ}
    (hg : ContDiffOn ℝ (p + 1) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
      (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1))))
    (hBg : ∀ t ∈ Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1)),
      ‖iteratedDerivWithin (p + 1) g (Set.Icc (BSpline.iteratedBisectKnot k₀ d m₀ ℓ j)
        (BSpline.iteratedBisectKnot k₀ d m₀ ℓ (j + d + 1))) t‖ ≤ B_g)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ j; let c₂ := kℓ (j + d + 1)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ (localHierarchicalKnotVector k₀ d m₀ ℓ j)
    let B := localHierarchicalSpline k₀ d m₀ ℓ j; let h := dyadicCellSize h₀ ℓ
    |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s| ≤
      prop1SingularConst d n p a b * h ^ (p + 2) * |Real.log h| * B_g := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set c₁ := kℓ j
  set c₂ := kℓ (j + d + 1)
  set Ξ_B := localHierarchicalKnotVector k₀ d m₀ ℓ j
  set Ξ_prod := bsplineProductKnotVector n p c₁ c₂ Ξ_B
  set B := localHierarchicalSpline k₀ d m₀ ℓ j
  set h := dyadicCellSize h₀ ℓ
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hc : c₁ < c₂ := hsub.2.2.2.1
  have hcl := isClampedGrid_localHierarchicalKnotVector hk₀ hj
  have hmem := localHierarchicalSpline_mem_splineSpace hk₀ hj
  have hf := firstKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have hl := lastKnot_localHierarchicalKnotVector k₀ d m₀ ℓ j
  have herr_eq := singularQuadError_eq_integral_sub_quasiInterp isClosed hab (p := p) hn hc hcl
    hf hl hmem hg.continuousOn s
  have hmono := Ξ_B.expandedKnot_monotone hcl.isAdmissible
  have hB_nn : ∀ t, 0 ≤ B t := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_nonneg hmono _ _ _ _
  have hB_le : ∀ t, B t ≤ 1 := fun t ↦ by
    dsimp only [B]
    rw [localHierarchicalSpline_def, BSpline.clampedBasisFun_apply]
    exact BSpline.clampedBasis_le_one hmono _ _ _ _
  have hk_int := intervalIntegrable_singularSplitKernel isClosed hab s c₁ c₂
  have hBd_sub : ∀ t ∈ Set.Icc c₁ c₂,
      |g t - Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g t| ≤
        Quadrature.splineQuasiInterpErrorConst n p * ((c₂ - c₁) / (n : ℝ)) ^ (p + 1) * B_g :=
    fun t ht ↦ Quadrature.abs_sub_nodalSplineQuasiInterp_le_of_contDiffOn hn hpn hc hg hBg ht
  set E_g : ℝ := Quadrature.splineQuasiInterpErrorConst n p * ((c₂ - c₁) / (n : ℝ)) ^ (p + 1) * B_g
  have hBg_nn : 0 ≤ B_g := (norm_nonneg _).trans (hBg c₁ (Set.left_mem_Icc.mpr hc.le))
  have hL_nn : 0 ≤ Quadrature.splineQuasiInterpErrorConst n p :=
    (Quadrature.splineQuasiInterpErrorConst_pos hn p).le
  have hE_nn : 0 ≤ E_g := mul_nonneg (mul_nonneg hL_nn (by positivity)) hBg_nn
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ι c₁ c₂)) :=
    (hg.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [Set.uIoc_of_le hc.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have hqi_meas : AEStronglyMeasurable (Quadrature.nodalSplineQuasiInterp n p c₁ c₂ g)
      (volume.restrict (Ι c₁ c₂)) :=
    (measurable_nodalSplineQuasiInterp n p c₁ c₂ g).aestronglyMeasurable
  have hint_err := intervalIntegrable_singularSplitKernel_mul_of_bound isClosed hab hcl hmem
    (hg_meas.sub hqi_meas) hE_nn (fun t ht ↦ by rw [Set.uIcc_of_le hc.le] at ht; exact hBd_sub t ht)
    s
  have hh_pos : 0 < h := dyadicCellSize_pos hh₀ ℓ
  have hK_abs_le := intervalIntegral_abs_singularSplitKernel_le isClosed hab hs hc hsub.2.2.2.2
    hh_pos hh_small hsub.2.1 hsub.2.2.1
  have hE_le : E_g ≤ prop1RegularConst d n p * h ^ (p + 1) * B_g := by
    dsimp [E_g]
    rw [prop1RegularConst_def, show Quadrature.splineQuasiInterpErrorConst n p *
          ((d + 1 : ℝ) / (n : ℝ)) ^ (p + 1) * h ^ (p + 1) * B_g =
        Quadrature.splineQuasiInterpErrorConst n p *
          ((d + 1 : ℝ) * h / (n : ℝ)) ^ (p + 1) * B_g by rw [div_pow, div_pow, mul_pow]; ring]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpow : ((c₂ - c₁) / (n : ℝ)) ^ (p + 1) ≤ ((d + 1 : ℝ) * h / (n : ℝ)) ^ (p + 1) :=
      pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hc.le) hn_pos.le)
        (div_le_div_of_nonneg_right hsub.2.2.1 hn_pos.le) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hL_nn) hBg_nn
  have hnorm_le : |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s| ≤
      (∫ t in c₁..c₂, |singularSplitKernel isClosed a b s t|) * E_g := by
    rw [herr_eq, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hc.le).trans ?_
    have hint_rhs : IntervalIntegrable (fun t ↦ |singularSplitKernel isClosed a b s t| * E_g)
        volume c₁ c₂ := hk_int.norm.const_mul _ |>.congr fun t _ ↦ by
      rw [Real.norm_eq_abs, mul_comm]
    refine (intervalIntegral.integral_mono_on hc.le hint_err.norm hint_rhs fun t ht ↦ ?_).trans_eq
      (intervalIntegral.integral_mul_const E_g _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hB_nn t)]
    exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hB_le t)) (hBd_sub t ht)
      (abs_nonneg _) (abs_nonneg _)
  calc |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s|
      ≤ (∫ t in c₁..c₂, |singularSplitKernel isClosed a b s t|) * E_g := hnorm_le
    _ ≤ ((prop1LogFactor d 1 (b - a) + 2 * prop1LogFactor d (b - a) (2 * (b - a))) *
          h * |Real.log h|) * (prop1RegularConst d n p * h ^ (p + 1) * B_g) := by
        refine mul_le_mul hK_abs_le hE_le hE_nn ?_
        have h1 := prop1LogFactor_pos d 1 (b - a)
        have h2 := prop1LogFactor_pos d (b - a) (2 * (b - a))
        positivity
    _ = prop1SingularConst d n p a b * h ^ (p + 2) * |Real.log h| * B_g := by
        rw [prop1SingularConst_def, show p + 2 = (p + 1) + 1 by omega, pow_succ]; ring

/-- **Proposition 1 (`\label{prn1}`, part 2, `Quadrature.tex:282`)**: singular B-spline quadrature
error bound
$|E(h_{\ell_i}, s)| \le C_2 h_{\ell_i}^{p+2} |\log h_{\ell_i}|$ times
$\|D^{p+1} g\|_{L^\infty(\overline{D}_i)}$
for $g \in C^{p+1}[a, b]$, $s \in [a, b]$, and $h_{\ell_i} \le 1 / 2$, where
$C_2 = \mathrm{prop1SingularConst}\,d\,n\,p\,a\,b > 0$ is independent of $(\ell, j)$, $g$, and
$s$. -/
theorem prop1_singularQuadError_le (isClosed : Bool) {k₀ : ℕ → ℝ} {d m₀ n p : ℕ}
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ} (hab : isClosed = true → a < b)
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ (p + 1) g (Set.Icc a b))
    {ℓ j : ℕ} (hj : j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ))
    (hh_small : dyadicCellSize h₀ ℓ ≤ 1 / 2) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    let c₁ := kℓ j; let c₂ := kℓ (j + d + 1)
    let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ (localHierarchicalKnotVector k₀ d m₀ ℓ j)
    let B := localHierarchicalSpline k₀ d m₀ ℓ j; let h := dyadicCellSize h₀ ℓ
    |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s| ≤
      prop1SingularConst d n p a b * h ^ (p + 2) * |Real.log h| *
        linfDerivNormOn g (p + 1) (Set.Icc c₁ c₂) ∧
    |singularBsplineIntegral isClosed a b (BSpline.hierarchicalBasis k₀ d m₀ ℓ j) g c₁ c₂ s -
        singularBsplineQuad isClosed a b n p c₁ c₂ Ξ_prod B g s| ≤
      prop1SingularConst d n p a b * h ^ (p + 2) * |Real.log h| *
        linfDerivNormOn g (p + 1) (Set.Icc c₁ c₂) := by
  have hsub := support_endpoints_sub_dyadicCellSize hk₀ hh₀ hunif hj
  have hg_loc := hg.mono hsub.2.2.2.2
  have hbd := abs_singularQuadError_le isClosed hn hpn hab hk₀ hh₀ hunif hj hh_small hg_loc
    (fun _ ht ↦ norm_iteratedDerivWithin_le_linfDerivNormOn hsub.2.2.2.1 hg_loc ht) hs
  refine ⟨hbd, ?_⟩
  rw [← singularBsplineIntegral_localHierarchicalSpline isClosed hk₀ hh₀ hunif hj g s]
  simpa only [singularQuadError_apply] using hbd

/-- **Proposition 1 (`\label{prn1}`, existential quantifier form, `Quadrature.tex:276–286`)**:
for fixed `(d, n, p)` with `1 ≤ n` and `p ≤ n` on a uniform hierarchical B-spline space over
`[a, b]`, there exist index-independent positive constants `C₁, C₂ > 0` yielding both error
estimates across all refinement levels `ℓ`, basis indices `j`, integrands `g ∈ C^{p+1}[a, b]`, and
parameters `s ∈ [a, b]` whenever `h_ℓ ≤ 1 / 2`. -/
theorem prop1_quadratureError_bounds (isClosed : Bool) {k₀ : ℕ → ℝ} {d m₀ n p : ℕ}
    (hn : 1 ≤ n) (hpn : p ≤ n) {a b h₀ : ℝ} (hab : isClosed = true → a < b)
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b) (hh₀ : 0 < h₀)
    (hunif : ∀ c ≤ BSpline.numSpans d m₀, k₀ (d + c) = a + (c : ℝ) * h₀) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ (g : ℝ → ℝ), ContDiffOn ℝ (p + 1) g (Set.Icc a b) →
      ∀ (ℓ j : ℕ), j < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ) →
        let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
        let c₁ := kℓ j; let c₂ := kℓ (j + d + 1)
        let Ξ_prod := bsplineProductKnotVector n p c₁ c₂ (localHierarchicalKnotVector k₀ d m₀ ℓ j)
        let B := localHierarchicalSpline k₀ d m₀ ℓ j; let h := dyadicCellSize h₀ ℓ
        |regularQuadError n p c₁ c₂ Ξ_prod B g| ≤
            C₁ * h ^ (p + 2) * linfDerivNormOn g (p + 1) (Set.Icc c₁ c₂) ∧
          (h ≤ 1 / 2 → ∀ s ∈ Set.Icc a b,
            |singularQuadError isClosed a b n p c₁ c₂ Ξ_prod B g s| ≤
              C₂ * h ^ (p + 2) * |Real.log h| * linfDerivNormOn g (p + 1) (Set.Icc c₁ c₂)) :=
  ⟨prop1RegularConst d n p, prop1RegularConst_pos d hn p,
   prop1SingularConst d n p a b, prop1SingularConst_pos d hn p a b,
   fun _ hg _ _ hj ↦
    ⟨(prop1_regularQuadError_le hn hpn hk₀ hh₀ hunif hg hj).1,
     fun hh _ hs ↦ (prop1_singularQuadError_le isClosed hn hpn hab hk₀ hh₀ hunif hg hj hh hs).1⟩⟩

end Papers.arxiv_1807_03563
