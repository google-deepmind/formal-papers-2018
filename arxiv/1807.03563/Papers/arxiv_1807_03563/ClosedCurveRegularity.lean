module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v2),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03563.Discretization
public import Papers.arxiv_1807_03563.KernelSplitting

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.NumericalAnalysis.Approximation.BSplineSupport

/-!
# Closed-Curve Regularity Witnesses and $H^{1/2}(\Gamma)$ Membership (`arXiv:1807.03563v2`)

Complements `KernelSplitting` and `Discretization` for closed boundary curves $\Gamma$
($F(a) = F(b)$):

1. **Closed-curve double-layer regularity witness (`Quadrature.tex:191–194`)**:
   * Non-vacuity witness `continuousOn_beta2ExtendedKernel_circleCurve` showing that the unit circle
     `BoundaryElement.circleCurve 0 1` on $[0, 2\pi]$ satisfies every hypothesis of
     `continuousOn_beta2ExtendedKernel true` (including periodic $C^2$ endpoint compatibility
     $\mathbf{F}'(0) = \mathbf{F}'(2\pi)$, $\mathbf{F}''(0) = \mathbf{F}''(2\pi)$) and takes the
     limiting curvature value `1 / 2` at the periodic seam corner `(0, 2 * π)`.
2. **Closed-curve Sobolev–Slobodeckij $H^{1/2}(\Gamma)$ membership (`BIE.tex:80–84`)**:
   * `memBoundaryHHalf_of_lipschitzOnWith_closed`: any Lipschitz function on $[a, b]$ with equal
     endpoint values $\psi(a) = \psi(b)$ lies in `MemBoundaryHHalf` on any regular $C^1$ closed
     chord-arc curve satisfying $c \min(|s - t|, (b - a) - |s - t|) \le \|\mathbf{F}(s) -
     \mathbf{F}(t)\|_2$.
   * `memBoundaryHHalf_hierarchicalBasis_closed`: every interior hierarchical B-spline
     (`1 ≤ j` and `j + 1 < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)`) of degree
     `d ≥ 1` lies in `MemBoundaryHHalf` on any regular $C^1$ closed chord-arc curve, while
     `memBoundaryHHalf_hierarchicalBasis_closed_endpointPair` covers the merged periodic endpoint
     pair $B_0 + B_{N-1}$, together with a non-vacuity witness on `BoundaryElement.circleCurve 0 1`.

## Main declarations

* `Papers.«arxiv-1807.03563».continuousOn_beta2ExtendedKernel_circleCurve`
* `Papers.«arxiv-1807.03563».memBoundaryHHalf_of_lipschitzOnWith_closed`
* `Papers.«arxiv-1807.03563».memBoundaryHHalf_hierarchicalBasis_closed`
* `Papers.«arxiv-1807.03563».memBoundaryHHalf_hierarchicalBasis_closed_endpointPair`
* `Papers.«arxiv-1807.03563».memBoundaryHHalf_circleCurve_sin`
-/

public section

open Filter Finset MeasureTheory Topology
open scoped BigOperators Interval Real

namespace Papers.arxiv_1807_03563

/-! ### 1. Closed-Curve Double-Layer Kernel Witness (`Quadrature.tex:191–194`) -/

private lemma circleCurve_eq_smul_basis (θ : ℝ) :
    BoundaryElement.circleCurve 0 1 θ =
      Real.cos θ • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.sin θ • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp

private lemma hasDerivAt_circleCurveDeriv_one (θ : ℝ) :
    HasDerivAt (BoundaryElement.circleCurveDeriv 1)
      (-BoundaryElement.circleCurve 0 1 θ) θ := by
  have hfn : BoundaryElement.circleCurveDeriv 1 = fun t ↦
      Real.sin t • (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.cos t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext t i; fin_cases i <;> simp [BoundaryElement.circleCurveDeriv_def]
  rw [hfn]
  have hd := ((Real.hasDerivAt_sin θ).smul_const (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))).add
    ((Real.hasDerivAt_cos θ).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  convert hd using 1
  ext i; fin_cases i <;> simp

/-- Non-vacuity witness for `continuousOn_beta2ExtendedKernel` and
`continuousOn_beta2ExtendedKernel_closed`: the unit circle `BoundaryElement.circleCurve 0 1` on
$[0, 2\pi]$ satisfies closed-curve periodicity, $C^2$ regularity, nonvanishing speed, matching
endpoint derivatives of order $1$ and $2$, joint continuity of `beta2ExtendedKernel true`, and
periodic-corner value `1 / 2`. -/
theorem continuousOn_beta2ExtendedKernel_circleCurve :
    BoundaryElement.IsClosedCurve (BoundaryElement.circleCurve 0 1) 0 (2 * Real.pi) ∧
      ContDiffOn ℝ 2 (BoundaryElement.circleCurve 0 1) (Set.Icc 0 (2 * Real.pi)) ∧
      (∀ t ∈ Set.Icc 0 (2 * Real.pi),
        derivWithin (BoundaryElement.circleCurve 0 1) (Set.Icc 0 (2 * Real.pi)) t ≠ 0) ∧
      derivWithin (BoundaryElement.circleCurve 0 1) (Set.Icc 0 (2 * Real.pi)) 0 =
        derivWithin (BoundaryElement.circleCurve 0 1) (Set.Icc 0 (2 * Real.pi)) (2 * Real.pi) ∧
      iteratedDerivWithin 2 (BoundaryElement.circleCurve 0 1) (Set.Icc 0 (2 * Real.pi)) 0 =
        iteratedDerivWithin 2 (BoundaryElement.circleCurve 0 1)
          (Set.Icc 0 (2 * Real.pi)) (2 * Real.pi) ∧
      ContinuousOn (Function.uncurry
          (beta2ExtendedKernel true (BoundaryElement.circleCurve 0 1) 0 (2 * Real.pi)))
        (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) ∧
      beta2ExtendedKernel true (BoundaryElement.circleCurve 0 1) 0 (2 * Real.pi)
        0 (2 * Real.pi) = 1 / 2 := by
  set F := BoundaryElement.circleCurve 0 1
  set F' := BoundaryElement.circleCurveDeriv 1
  set I := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hclosed := BoundaryElement.isClosedCurve_circleCurve 0 one_pos
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hpi_pos
  have hC2 : ContDiffOn ℝ 2 F I := by
    have hfun : F = fun θ ↦ Real.cos θ • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        Real.sin θ • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) :=
      funext circleCurve_eq_smul_basis
    rw [hfun]
    exact (((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const)).of_le le_top).contDiffOn
  have hd1 : ∀ t ∈ I, derivWithin F I t = F' t := fun t ht ↦
    (BoundaryElement.hasDerivAt_circleCurve 0 1 t).hasDerivWithinAt.derivWithin (hu t ht)
  have hd2 : ∀ t ∈ I, iteratedDerivWithin 2 F I t = -F t := fun t ht ↦ by
    change iteratedDerivWithin (1 + 1) F I t = -F t
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [derivWithin_congr hd1 (hd1 t ht)]
    exact (hasDerivAt_circleCurveDeriv_one t).hasDerivWithinAt.derivWithin (hu t ht)
  have hreg : ∀ t ∈ I, derivWithin F I t ≠ 0 := fun t ht ↦ by
    rw [hd1 t ht, ← norm_ne_zero_iff]
    change BoundaryElement.curveSpeed F' t ≠ 0
    rw [BoundaryElement.curveSpeed_circleCurveDeriv_eq one_pos.le t]
    exact one_ne_zero
  have h0_mem : (0 : ℝ) ∈ I := ⟨le_rfl, hpi_pos.le⟩
  have h2pi_mem : 2 * Real.pi ∈ I := ⟨hpi_pos.le, le_rfl⟩
  have hseam1 : derivWithin F I 0 = derivWithin F I (2 * Real.pi) := by
    rw [hd1 0 h0_mem, hd1 (2 * Real.pi) h2pi_mem]
    ext i; fin_cases i <;> simp [F', BoundaryElement.circleCurveDeriv_def]
  have hseam2 : iteratedDerivWithin 2 F I 0 = iteratedDerivWithin 2 F I (2 * Real.pi) := by
    rw [hd2 0 h0_mem, hd2 (2 * Real.pi) h2pi_mem]
    exact congrArg Neg.neg hclosed.endpoints_eq
  have hcont := continuousOn_beta2ExtendedKernel true hclosed hC2 hreg fun _ ↦ ⟨hseam1, hseam2⟩
  have hval : beta2ExtendedKernel true F 0 (2 * Real.pi) 0 (2 * Real.pi) = 1 / 2 := by
    have hper : |(0 : ℝ) - 2 * Real.pi| = 2 * Real.pi - 0 := by
      rw [zero_sub, abs_neg, abs_of_pos hpi_pos, sub_zero]
    rw [beta2ExtendedKernel_true_of_period F hper, hd2 0 h0_mem,
      BoundaryElement.outerUnitNormalParam_def, hd1 0 h0_mem,
      ← BoundaryElement.outerUnitNormalParam_def]
    have hnorm : ‖F' 0‖ = 1 := by
      change BoundaryElement.curveSpeed F' 0 = 1
      exact BoundaryElement.curveSpeed_circleCurveDeriv_eq one_pos.le 0
    have hν0 : BoundaryElement.outerUnitNormalParam F' 0 = F 0 := by
      rw [BoundaryElement.outerUnitNormalParam_def, hnorm, inv_one, one_smul]
      ext i; fin_cases i <;> simp [BoundaryElement.clockwiseRot2D_def, F, F']
    rw [hν0, hnorm, inner_neg_left, real_inner_self_eq_norm_sq]
    have hFn : ‖F 0‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg (F 0)), ← real_inner_self_eq_norm_sq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [F]
    rw [hFn]; norm_num
  exact ⟨hclosed, hC2, hreg, hseam1, hseam2, hcont, hval⟩

/-! ### 2. Closed-Curve $H^{1/2}(\Gamma)$ Membership (`BIE.tex:80–84`) -/

private lemma lipschitz_closed_chord_bound {ψ : ℝ → ℝ} {K : NNReal} {a b s t : ℝ}
    (hψ : LipschitzOnWith K ψ (Set.Icc a b)) (hψ_per : ψ a = ψ b)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    |ψ s - ψ t| ≤ (K : ℝ) * min |s - t| ((b - a) - |s - t|) := by
  have hlip := lipschitzOnWith_iff_dist_le_mul.mp hψ
  rcases min_cases |s - t| ((b - a) - |s - t|) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]; simpa [Real.dist_eq] using hlip s hs t ht
  rw [hmin]
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  have hb : b ∈ Set.Icc a b := ⟨hs.1.trans hs.2, le_rfl⟩
  have hsa : |ψ s - ψ a| ≤ (K : ℝ) * (s - a) := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] using hlip s hs a ha
  have hsb : |ψ b - ψ s| ≤ (K : ℝ) * (b - s) := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)] using hlip b hb s hs
  have hta : |ψ t - ψ a| ≤ (K : ℝ) * (t - a) := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hlip t ht a ha
  have htb : |ψ b - ψ t| ≤ (K : ℝ) * (b - t) := by
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] using hlip b hb t ht
  rcases le_or_gt s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr hst)]
    calc |ψ s - ψ t| = |(ψ s - ψ a) + (ψ b - ψ t)| := by rw [hψ_per]; ring_nf
      _ ≤ |ψ s - ψ a| + |ψ b - ψ t| := abs_add_le _ _
      _ ≤ (K : ℝ) * (s - a) + (K : ℝ) * (b - t) := add_le_add hsa htb
      _ = (K : ℝ) * ((b - a) - -(s - t)) := by ring
  · rw [abs_of_pos (sub_pos.mpr hts)]
    calc |ψ s - ψ t| = |(ψ a - ψ t) + (ψ s - ψ b)| := by rw [hψ_per]; ring_nf
      _ ≤ |ψ a - ψ t| + |ψ s - ψ b| := abs_add_le _ _
      _ = |ψ t - ψ a| + |ψ b - ψ s| := by rw [abs_sub_comm (ψ a), abs_sub_comm (ψ s)]
      _ ≤ (K : ℝ) * (t - a) + (K : ℝ) * (b - s) := add_le_add hta hsb
      _ = (K : ℝ) * ((b - a) - (s - t)) := by ring

/-- Any function Lipschitz on $[a, b]$ with equal endpoint values $\psi(a) = \psi(b)$ belongs to
`MemBoundaryHHalf` on any regular $C^1$ closed chord-arc curve $F : [a, b] \to \mathbb{R}^2$. -/
theorem memBoundaryHHalf_of_lipschitzOnWith_closed
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hF_cont : ContinuousOn F (Set.Icc a b)) (hFD_cont : ContinuousOn FDeriv (Set.Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hchord : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      c * min |s - t| ((b - a) - |s - t|) ≤ ‖F s - F t‖)
    {ψ : ℝ → ℝ} {K : NNReal} (hψ : LipschitzOnWith K ψ (Set.Icc a b)) (hψ_per : ψ a = ψ b) :
    MemBoundaryHHalf F FDeriv a b ψ := by
  have hIoo_lt : volume (Set.Ioo a b) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hprod_lt : (volume.prod volume) (Set.Ioo a b ×ˢ Set.Ioo a b) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hIoo_lt hIoo_lt
  have hψ_oo : LipschitzOnWith K ψ (Set.Ioo a b) := hψ.mono Set.Ioo_subset_Icc_self
  have hψ_cont : ContinuousOn ψ (Set.Ioo a b) := hψ_oo.continuousOn
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo a b)) :=
    hψ_cont.aestronglyMeasurable measurableSet_Ioo
  have hFD_meas : AEStronglyMeasurable FDeriv (volume.restrict (Set.Ioo a b)) :=
    (hFD_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C_D, hMD_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hFD_cont
  let M_D : ℝ := max 0 C_D
  have hMD : ∀ t ∈ Set.Icc a b, ‖FDeriv t‖ ≤ M_D :=
    fun t ht ↦ le_max_of_le_right (hMD_bd t ht)
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let M_ψ : ℝ := |ψ t₀| + (K : ℝ) * (b - a)
  have hMψ : ∀ t ∈ Set.Ioo a b, |ψ t| ≤ M_ψ := fun t ht ↦ by
    have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hψ_oo) t ht t₀ ht₀
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdist : |t - t₀| ≤ b - a := by
      dsimp only [t₀]; rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2]
    have habs : |ψ t| - |ψ t₀| ≤ |ψ t - ψ t₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) from K.2]
  rw [memBoundaryHHalf_iff]
  constructor
  · rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
    refine (integrableOn_const (C := M_ψ ^ 2 * M_D) hIoo_lt).mono'
      ((hψ_meas.pow 2).mul hFD_meas.norm) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMψ t ht) 2)
      (hMD t (Set.Ioo_subset_Icc_self ht)) (norm_nonneg _) (sq_nonneg _)
  · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.prod_restrict, ← IntegrableOn]
    have hF_oo := hF_cont.mono Set.Ioo_subset_Icc_self
    have hFD_oo := hFD_cont.mono Set.Ioo_subset_Icc_self
    have hmeas_slob : AEStronglyMeasurable (BoundaryElement.slobodeckijIntegrand F FDeriv ψ)
        ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) := by
      have hmS : MeasurableSet (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      have hψ1 : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hψ_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hψ2 : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.2) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hψ_cont.comp continuousOn_snd (fun _ hp ↦ hp.2)
      have hF1 : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hF_oo.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hF2 : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hF_oo.comp continuousOn_snd (fun _ hp ↦ hp.2)
      have hFD1 : ContinuousOn (fun p : ℝ × ℝ ↦ FDeriv p.1) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hFD_oo.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hFD2 : ContinuousOn (fun p : ℝ × ℝ ↦ FDeriv p.2) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hFD_oo.comp continuousOn_snd (fun _ hp ↦ hp.2)
      have heq : BoundaryElement.slobodeckijIntegrand F FDeriv ψ = fun p : ℝ × ℝ ↦
          ((ψ p.1 - ψ p.2) ^ 2 * (‖F p.1 - F p.2‖ ^ 2)⁻¹) * ‖FDeriv p.1‖ * ‖FDeriv p.2‖ := by
        ext p; simp [BoundaryElement.slobodeckijIntegrand_def, div_eq_mul_inv]
      rw [heq]
      exact ((((hψ1.sub hψ2).pow 2).aestronglyMeasurable hmS).mul
        ((measurable_inv.comp_aemeasurable
          (((hF1.sub hF2).norm.pow 2).aestronglyMeasurable hmS).aemeasurable).aestronglyMeasurable)
        ).mul (hFD1.norm.aestronglyMeasurable hmS) |>.mul (hFD2.norm.aestronglyMeasurable hmS)
    refine (integrableOn_const (C := ((K : ℝ) / c) ^ 2 * M_D ^ 2) hprod_lt).mono' hmeas_slob ?_
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    rw [Real.norm_of_nonneg (BoundaryElement.slobodeckijIntegrand_nonneg F FDeriv ψ p),
      BoundaryElement.slobodeckijIntegrand_apply, BoundaryElement.slobodeckijKernel_def]
    have hD1 : ‖FDeriv p.1‖ ≤ M_D := hMD p.1 (Set.Ioo_subset_Icc_self hp.1)
    have hD2 : ‖FDeriv p.2‖ ≤ M_D := hMD p.2 (Set.Ioo_subset_Icc_self hp.2)
    have hkern : (ψ p.1 - ψ p.2) ^ 2 / ‖F p.1 - F p.2‖ ^ 2 ≤ ((K : ℝ) / c) ^ 2 := by
      rcases eq_or_ne p.1 p.2 with h12 | h12
      · rw [h12, sub_self, zero_pow two_ne_zero, zero_div]; positivity
      · set dmin : ℝ := min |p.1 - p.2| ((b - a) - |p.1 - p.2|)
        have hdmin_pos : 0 < dmin := lt_min (abs_pos.mpr (sub_ne_zero.mpr h12)) <| by
          have : |p.1 - p.2| < b - a := abs_sub_lt_iff.mpr
            ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
          linarith
        have hch : c * dmin ≤ ‖F p.1 - F p.2‖ :=
          hchord p.1 (Set.Ioo_subset_Icc_self hp.1) p.2 (Set.Ioo_subset_Icc_self hp.2)
        have hlip := lipschitz_closed_chord_bound hψ hψ_per
          (Set.Ioo_subset_Icc_self hp.1) (Set.Ioo_subset_Icc_self hp.2)
        have hnum : (ψ p.1 - ψ p.2) ^ 2 ≤ ((K : ℝ) * dmin) ^ 2 := by
          rw [← sq_abs (ψ p.1 - ψ p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have hden : (c * dmin) ^ 2 ≤ ‖F p.1 - F p.2‖ ^ 2 :=
          pow_le_pow_left₀ (mul_pos hc hdmin_pos).le hch 2
        have hdiv := div_le_div₀ (by positivity) hnum (sq_pos_of_pos (mul_pos hc hdmin_pos)) hden
        refine hdiv.trans_eq ?_
        field_simp [hdmin_pos.ne', hc.ne']
    calc (ψ p.1 - ψ p.2) ^ 2 / ‖F p.1 - F p.2‖ ^ 2 * ‖FDeriv p.1‖ * ‖FDeriv p.2‖
        ≤ ((K : ℝ) / c) ^ 2 * M_D * M_D :=
          mul_le_mul (mul_le_mul hkern hD1 (norm_nonneg _) (by positivity)) hD2
            (norm_nonneg _) (by positivity)
      _ = ((K : ℝ) / c) ^ 2 * M_D ^ 2 := by ring

private lemma interior_basis_continuousOn_and_endpoints
    {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hd : 1 ≤ d) (ℓ j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j + 1 < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    let kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
    ContinuousOn (BSpline.basis kℓ d j) (Set.Icc a b) ∧
      BSpline.basis kℓ d j a = 0 ∧ BSpline.basis kℓ d j b = 0 := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set mℓ := BSpline.iteratedNumKnots d m₀ ℓ
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  obtain ⟨K, hK_oo⟩ := exists_lipschitzOnWith_basis_Ioo hkℓ hd j
  have hc_a : ContinuousAt (BSpline.basis kℓ d j) a := by
    refine BSpline.continuousAt_basis_of_knotCountIn_le hkℓ.monotone hd ?_
    rw [BSpline.knotCountIn_def]
    have hsub : (Finset.Icc j (j + d + 1)).filter (fun r ↦ kℓ r = a) ⊆ Finset.Icc 1 d := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      refine ⟨hj1.trans hr.1.1, ?_⟩
      by_contra hgt
      have hspan := hkℓ.strictMono_span (c := 0) hkℓ.numSpans_pos
      simp only [add_zero] at hspan
      have ha_lt : a < kℓ r :=
        (hkℓ.left_clamped le_rfl).symm.trans_lt (hspan.trans_le (hkℓ.monotone (by omega)))
      exact ha_lt.ne' hr.2
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  have hc_b : ContinuousAt (BSpline.basis kℓ d j) b := by
    refine BSpline.continuousAt_basis_of_knotCountIn_le hkℓ.monotone hd ?_
    rw [BSpline.knotCountIn_def]
    rw [BSpline.numBasis_def] at hj2
    have hsub : (Finset.Icc j (j + d + 1)).filter (fun r ↦ kℓ r = b) ⊆
        Finset.Icc (mℓ - d - 1) (mℓ - 2) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      refine ⟨?_, by omega⟩
      by_contra hlt
      have hr_lt : r < mℓ - d - 1 := Nat.lt_of_not_ge hlt
      rcases le_or_gt r d with hrd | hdr
      · exact hkℓ.lt_endpoints.ne ((hkℓ.left_clamped hrd).symm.trans hr.2)
      · have hmem1 : r ∈ Set.Icc d (mℓ - d - 1) := ⟨hdr.le, hr_lt.le⟩
        have hmem2 : mℓ - d - 1 ∈ Set.Icc d (mℓ - d - 1) := by
          have := hkℓ.two_mul_le; exact ⟨by omega, le_rfl⟩
        have hlt_b : kℓ r < b :=
          (hkℓ.strictMonoOn hmem1 hmem2 hr_lt).trans_eq (hkℓ.right_clamped le_rfl)
        exact hlt_b.ne hr.2
    have htwo := hkℓ.two_mul_le
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Nat.card_Icc]; omega
  have hcont_cc : ContinuousOn (BSpline.basis kℓ d j) (Set.Icc a b) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact hc_a.continuousWithinAt
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact hc_b.continuousWithinAt
      · exact (hK_oo.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨hax, hxb⟩)).continuousWithinAt
  have hfa : BSpline.basis kℓ d j a = 0 := by
    rcases le_or_gt j d with hjd | hdj
    · rw [← hkℓ.left_clamped hjd]
      have hspan := hkℓ.strictMono_span (c := 0) hkℓ.numSpans_pos
      simp only [add_zero] at hspan
      have hlt : kℓ j < kℓ (j + d) :=
        (hkℓ.left_clamped hjd).trans_lt
          ((hkℓ.left_clamped le_rfl).symm.trans_lt (hspan.trans_le (hkℓ.monotone (by omega))))
      exact BSpline.basis_eval_left_eq_zero_of_lt hkℓ.monotone hd hlt
    · have hspan := hkℓ.strictMono_span (c := 0) hkℓ.numSpans_pos
      simp only [add_zero] at hspan
      have ha_lt : a < kℓ j :=
        (hkℓ.left_clamped le_rfl).symm.trans_lt (hspan.trans_le (hkℓ.monotone (by omega)))
      exact BSpline.basis_eq_zero_of_lt hkℓ.monotone ha_lt
  have hfb : BSpline.basis kℓ d j b = 0 :=
    BSpline.basis_eq_zero_of_le hkℓ.monotone (hkℓ.mem_Icc (j + d + 1)).2
  exact ⟨hcont_cc, hfa, hfb⟩

/-- Interior degree $d \ge 1$ hierarchical B-splines (`1 ≤ j` and `j + 1 < numBasis`) belong to
`MemBoundaryHHalf` on any regular $C^1$ closed chord-arc curve $F : [a, b] \to \mathbb{R}^2$. -/
theorem memBoundaryHHalf_hierarchicalBasis_closed {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hd : 1 ≤ d) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hFD_cont : ContinuousOn FDeriv (Set.Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hchord : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      c * min |s - t| ((b - a) - |s - t|) ≤ ‖F s - F t‖)
    (ℓ j : ℕ) (hj1 : 1 ≤ j)
    (hj2 : j + 1 < BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)) :
    MemBoundaryHHalf F FDeriv a b (BSpline.hierarchicalBasis k₀ d m₀ ℓ j) := by
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  obtain ⟨K, hK_oo⟩ := exists_lipschitzOnWith_basis_Ioo hkℓ hd j
  obtain ⟨hcont_cc, hfa, hfb⟩ := interior_basis_continuousOn_and_endpoints hk₀ hd ℓ j hj1 hj2
  have hK_cc : LipschitzOnWith K (BSpline.basis kℓ d j) (Set.Icc a b) := by
    rw [← closure_Ioo hkℓ.lt_endpoints.ne] at hcont_cc ⊢
    exact hK_oo.closure hcont_cc
  have heq : BSpline.hierarchicalBasis k₀ d m₀ ℓ j = BSpline.basis kℓ d j := by
    ext x; rw [BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply]
  rw [heq]
  exact memBoundaryHHalf_of_lipschitzOnWith_closed hkℓ.lt_endpoints hF_cont hFD_cont hc hchord
    hK_cc (hfa.trans hfb.symm)

private lemma memBoundaryHHalf_congr_Ioo {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} {ψ₁ ψ₂ : ℝ → ℝ} (heq : Set.EqOn ψ₁ ψ₂ (Set.Ioo a b)) :
    MemBoundaryHHalf F FDeriv a b ψ₁ ↔ MemBoundaryHHalf F FDeriv a b ψ₂ := by
  have heq_ae : ψ₁ =ᵐ[volume.restrict (Set.Ioc a b)] ψ₂ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ heq ht)
  have hslob_eq : Set.EqOn (BoundaryElement.slobodeckijIntegrand F FDeriv ψ₁)
      (BoundaryElement.slobodeckijIntegrand F FDeriv ψ₂) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
    fun p hp ↦ by
      rw [BoundaryElement.slobodeckijIntegrand_apply, BoundaryElement.slobodeckijIntegrand_apply,
        BoundaryElement.slobodeckijKernel_def, BoundaryElement.slobodeckijKernel_def,
        heq hp.1, heq hp.2]
  have hslob_ae : BoundaryElement.slobodeckijIntegrand F FDeriv ψ₁ =ᵐ[(volume.prod volume).restrict
      (Set.Ioc a b ×ˢ Set.Ioc a b)]
      BoundaryElement.slobodeckijIntegrand F FDeriv ψ₂ := by
    rw [← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.prod_restrict]
    exact (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (ae_of_all _ fun p hp ↦ hslob_eq hp)
  rw [memBoundaryHHalf_iff, memBoundaryHHalf_iff]
  exact and_congr
    (integrableOn_congr_fun_ae (heq_ae.mono fun t ht ↦ by dsimp only; rw [ht]))
    (integrableOn_congr_fun_ae hslob_ae)

/-- The merged periodic endpoint pair $B_{\ell, 0} + B_{\ell, N_\ell - 1}$ of degree $d \ge 1$
lies in `MemBoundaryHHalf` on any regular $C^1$ closed chord-arc curve $F : [a, b] \to \mathbb{R}^2$
(`Cagd.tex:60–62`, `Hierarchical.tex:53`). -/
theorem memBoundaryHHalf_hierarchicalBasis_closed_endpointPair
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hd : 1 ≤ d) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hFD_cont : ContinuousOn FDeriv (Set.Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hchord : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      c * min |s - t| ((b - a) - |s - t|) ≤ ‖F s - F t‖)
    (ℓ : ℕ) :
    let N := BSpline.numBasis d (BSpline.iteratedNumKnots d m₀ ℓ)
    MemBoundaryHHalf F FDeriv a b
      (fun x ↦ BSpline.hierarchicalBasis k₀ d m₀ ℓ 0 x +
        BSpline.hierarchicalBasis k₀ d m₀ ℓ (N - 1) x) := by
  intro N
  set kℓ := BSpline.iteratedBisectKnot k₀ d m₀ ℓ
  set mℓ := BSpline.iteratedNumKnots d m₀ ℓ
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  have hN_eq : N = mℓ - d - 1 := BSpline.numBasis_def d mℓ
  have hspans_pos : 0 < mℓ - 2 * d - 1 := by
    have h := hkℓ.numSpans_pos
    rwa [BSpline.numSpans_def] at h
  have h2N : 2 ≤ N := by omega
  have hdN : d ≤ N - 1 := by omega
  obtain ⟨K₀, hK₀⟩ := exists_lipschitzOnWith_basis_Ioo hkℓ hd 0
  obtain ⟨K₁, hK₁⟩ := exists_lipschitzOnWith_basis_Ioo hkℓ hd (N - 1)
  let ψ : ℝ → ℝ := fun x ↦ 1 - ∑ j ∈ Finset.Ico 1 (N - 1), BSpline.basis kℓ d j x
  have h_sum_eq : ∀ x ∈ Set.Ico a b,
      BSpline.basis kℓ d 0 x + BSpline.basis kℓ d (N - 1) x = ψ x := fun x hx ↦ by
    have hpu : ∑ j ∈ Finset.range N, BSpline.basis kℓ d j x = 1 := by
      have ha_eq : kℓ d = a := hkℓ.left_clamped le_rfl
      have hb_eq : kℓ N = b := by rw [hN_eq]; exact hkℓ.right_clamped le_rfl
      have hN : N = (N - 1) + 1 := by omega
      have hx' : x ∈ Set.Ico (kℓ d) (kℓ ((N - 1) + 1)) := by
        rw [← hN, ha_eq, hb_eq]; exact hx
      rw [hN]
      exact BSpline.sum_basis_eq_one hkℓ.monotone hdN hx'
    have hsplit : ∑ j ∈ Finset.range N, BSpline.basis kℓ d j x =
        BSpline.basis kℓ d 0 x +
          (∑ j ∈ Finset.Ico 1 (N - 1), BSpline.basis kℓ d j x) +
          BSpline.basis kℓ d (N - 1) x := by
      have hrange : Finset.range N = insert 0 (insert (N - 1) (Finset.Ico 1 (N - 1))) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      ring
    dsimp only [ψ]; linarith
  have hcont_ψ : ContinuousOn ψ (Set.Icc a b) := by
    have hsum_cont : ∀ s : Finset ℕ,
        (∀ j ∈ s, ContinuousOn (BSpline.basis kℓ d j) (Set.Icc a b)) →
        ContinuousOn (fun x ↦ ∑ j ∈ s, BSpline.basis kℓ d j x) (Set.Icc a b) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s hjs ih =>
        simp_rw [Finset.sum_insert hjs]
        exact (hs j (Finset.mem_insert_self j s)).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    refine continuousOn_const.sub (hsum_cont (Finset.Ico 1 (N - 1)) fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    exact (interior_basis_continuousOn_and_endpoints hk₀ hd ℓ j hj.1 (by omega)).1
  have hK_oo : LipschitzOnWith (K₀ + K₁) ψ (Set.Ioo a b) := by
    intro x hx y hy
    have hadd := hK₀.add hK₁ hx hy
    change edist (BSpline.basis kℓ d 0 x + BSpline.basis kℓ d (N - 1) x)
        (BSpline.basis kℓ d 0 y + BSpline.basis kℓ d (N - 1) y) ≤
      ↑(K₀ + K₁) * edist x y at hadd
    rwa [h_sum_eq x ⟨hx.1.le, hx.2⟩, h_sum_eq y ⟨hy.1.le, hy.2⟩] at hadd
  have hK_cc : LipschitzOnWith (K₀ + K₁) ψ (Set.Icc a b) := by
    rw [← closure_Ioo hkℓ.lt_endpoints.ne] at hcont_ψ ⊢
    exact hK_oo.closure hcont_ψ
  have hper : ψ a = ψ b := by
    have ha_sum : ∑ j ∈ Finset.Ico 1 (N - 1), BSpline.basis kℓ d j a = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact (interior_basis_continuousOn_and_endpoints hk₀ hd ℓ j hj.1 (by omega)).2.1
    have hb_sum : ∑ j ∈ Finset.Ico 1 (N - 1), BSpline.basis kℓ d j b = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_Ico] at hj
        exact (interior_basis_continuousOn_and_endpoints hk₀ hd ℓ j hj.1 (by omega)).2.2
    simp only [ψ, ha_sum, hb_sum, sub_zero]
  have hmem_ψ := memBoundaryHHalf_of_lipschitzOnWith_closed hkℓ.lt_endpoints hF_cont hFD_cont hc
    hchord hK_cc hper
  exact (memBoundaryHHalf_congr_Ioo fun x hx ↦ by
    simp only [BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply]
    exact h_sum_eq x ⟨hx.1.le, hx.2⟩).mpr hmem_ψ


/-- Closed-curve $H^{1/2}(\Gamma)$ non-vacuity witness: `Real.sin` lies in `MemBoundaryHHalf` on
the closed unit circle `BoundaryElement.circleCurve 0 1` on `[0, 2 * Real.pi]`. -/
theorem memBoundaryHHalf_circleCurve_sin :
    MemBoundaryHHalf (BoundaryElement.circleCurve 0 1) (BoundaryElement.circleCurveDeriv 1)
      0 (2 * Real.pi) Real.sin := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_cont : ContinuousOn (BoundaryElement.circleCurve 0 1) (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (BoundaryElement.hasDerivAt_circleCurve 0 1 t).continuousAt).continuousOn
  have hFD_cont : ContinuousOn (BoundaryElement.circleCurveDeriv 1) (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_circleCurveDeriv_one t).continuousAt).continuousOn
  have hchord : ∀ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      (2 / Real.pi) * min |s - t| ((2 * Real.pi - 0) - |s - t|) ≤
        ‖BoundaryElement.circleCurve 0 1 s - BoundaryElement.circleCurve 0 1 t‖ := by
    intro s hs t ht
    have hnorm : ‖BoundaryElement.circleCurve 0 1 s - BoundaryElement.circleCurve 0 1 t‖ =
        2 * |Real.sin ((s - t) / 2)| := by
      have hsq : ‖BoundaryElement.circleCurve 0 1 s - BoundaryElement.circleCurve 0 1 t‖ ^ 2 =
          (2 * Real.sin ((s - t) / 2)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, BoundaryElement.circleCurve_apply_zero,
          BoundaryElement.circleCurve_apply_one, PiLp.zero_apply, zero_add, one_mul]
        rw [Real.cos_sub_cos, Real.sin_sub_sin]
        calc (-2 * Real.sin ((s + t) / 2) * Real.sin ((s - t) / 2)) ^ 2 +
              (2 * Real.sin ((s - t) / 2) * Real.cos ((s + t) / 2)) ^ 2
            = (2 * Real.sin ((s - t) / 2)) ^ 2 *
                (Real.sin ((s + t) / 2) ^ 2 + Real.cos ((s + t) / 2) ^ 2) := by ring
          _ = (2 * Real.sin ((s - t) / 2)) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      have h := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
        abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
      exact h
    rw [hnorm, sub_zero]
    set θ : ℝ := min |s - t| (2 * Real.pi - |s - t|)
    have hθ_nn : 0 ≤ θ := le_min (abs_nonneg _) <| by
      have : |s - t| ≤ 2 * Real.pi := abs_sub_le_iff.mpr
        ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
      linarith
    have hθ_le : θ ≤ Real.pi := by
      rcases le_or_gt |s - t| Real.pi with hle | hgt
      · exact (min_le_left _ _).trans hle
      · exact (min_le_right _ _).trans (by linarith)
    have hsin_abs : |Real.sin ((s - t) / 2)| = Real.sin (|s - t| / 2) := by
      rcases le_or_gt t s with hts | hst
      · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
        exact abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.2, ht.1]))
      · have hnn : 0 ≤ Real.sin ((t - s) / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hs.1, ht.2])
        rw [abs_of_neg (sub_neg.mpr hst), show -(s - t) / 2 = (t - s) / 2 by ring,
          show (s - t) / 2 = -((t - s) / 2) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    have hsin_eq : |Real.sin ((s - t) / 2)| = Real.sin (θ / 2) := by
      rw [hsin_abs]; dsimp only [θ]
      rcases le_or_gt |s - t| Real.pi with hle | hgt
      · rw [min_eq_left (by linarith : |s - t| ≤ 2 * Real.pi - |s - t|)]
      · rw [min_eq_right (by linarith : 2 * Real.pi - |s - t| ≤ |s - t|),
          show (2 * Real.pi - |s - t|) / 2 = Real.pi - |s - t| / 2 by ring, Real.sin_pi_sub]
    rw [hsin_eq]
    have hsin_lb := Real.mul_le_sin (by positivity : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    linarith
  have hsin_lip : LipschitzOnWith 1 Real.sin (Set.Icc 0 (2 * Real.pi)) :=
    Real.lipschitzWith_sin.lipschitzOnWith
  exact memBoundaryHHalf_of_lipschitzOnWith_closed hpi_pos hF_cont hFD_cont (by positivity)
    hchord hsin_lip (by simp)

end Papers.arxiv_1807_03563
