module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Guendouz, Faouzi Haddouchi, and
   Slimane Benaicha, "Existence of Positive Solutions for a Nonlinear Third-order Integral
   Boundary Value Problem", arXiv:1801.08990 (v1), https://arxiv.org/abs/1801.08990 (published in
   Ann. Acad. Rom. Sci. Ser. Math. Appl., Vol. 10, No. 2/2018). Original paper copyright (c) 2018
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen
public import Papers.arxiv_1801_08990.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of Positive Solutions for the Superlinear and Sublinear Third-Order Integral BVP

Formalizes the complete continuity of the Green integral operator and the superlinear and
sublinear existence theorems for positive classical solutions of the nonlinear third-order
integral boundary value problem
$$u'''(t) + f(u(t)) = 0 \quad (t \in (0, 1)), \qquad
u(0) = u'(0) = 0, \quad u(1) = \int_0^1 g(s) u(s)\,ds.$$

## Main declarations

- `isCompletelyContinuousMap_bvpOperator`, `isCompletelyContinuousOn_bvpOperator`: complete
  continuity of `bvpOperator f g` on $C([0, 1], \mathbb{R})$ and on any subset.
- `integral_s_mul_one_sub_sq`, `integral_s_mul_one_sub_sq_Icc`: exact polynomial integrals of
  $s(1 - s)^2$ over $[0, 1]$ and $[\theta, 1 - \theta]$.
- `exists_isPositiveBVPSolution_superlinear`: existence of at least one positive classical solution
  when $f_0 = 0$ and $f_\infty = \infty$.
- `exists_isPositiveBVPSolution_sublinear`: existence of at least one positive classical solution
  when $f_0 = \infty$ and $f_\infty = 0$.

## Source correspondence

- `main.tex` (`arXiv:1801.08990v1`):
  - Sec. 2, Lem. 2.9 (lines 369–374): `isCompletelyContinuousMap_bvpOperator`,
    `isCompletelyContinuousOn_bvpOperator`.
  - Sec. 3, eqs. (3.1)–(3.2): `integral_s_mul_one_sub_sq`, `integral_s_mul_one_sub_sq_Icc`.
  - Sec. 3, Thm. 3.1 (lines 381–420): `exists_isPositiveBVPSolution_superlinear`.
  - Sec. 3, Thm. 3.2 (lines 422–472): `exists_isPositiveBVPSolution_sublinear`.

## Formalization notes

- Both main existence theorems invoke Theorem 2.4 via
  `PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen`, whose general open-set cone fixed-point theorem
  makes explicit the standard boundedness of $\Omega_2$ and nontriviality $K \neq \{0\}$ hypotheses;
  both hold automatically for the open balls and `bvpCone g θ` used here.
-/

@[expose] public section

namespace Papers.arxiv_1801_08990

open Filter Metric Set Topology

/-! ### 1. Complete Continuity and Kernel Moment Integrals -/

/-- Global complete continuity of the integral operator `bvpOperator f g` on $C([0, 1], \mathbb{R})$
for continuous $f$ on $[0, \infty)$ and continuous $g$ on $[0, 1]$. -/
theorem isCompletelyContinuousMap_bvpOperator {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Icc 0 1)) : IsCompletelyContinuousMap (bvpOperator f g) :=
  isCompletelyContinuousMap_iff.mpr
    ⟨continuous_bvpOperator hf hg, fun B hB ↦ isCompact_closure_image_bvpOperator hf hg B hB⟩

/-- Complete continuity of `bvpOperator f g` on any subset $S \subseteq C([0, 1], \mathbb{R})$
for continuous $f$ on $[0, \infty)$ and continuous $g$ on $[0, 1]$. -/
theorem isCompletelyContinuousOn_bvpOperator {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (hg : ContinuousOn g (Set.Icc 0 1)) (S : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsCompletelyContinuousOn (bvpOperator f g) S :=
  (isCompletelyContinuousMap_bvpOperator hf hg).isCompletelyContinuousOn S

private lemma hasDerivAt_kernel_poly (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2 - 2 * x ^ 3 / 3 + x ^ 4 / 4) (s * (1 - s) ^ 2) s := by
  have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
    convert (hasDerivAt_pow 2 s).div_const 2 using 1; ring
  have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 / 3) (2 * s ^ 2) s := by
    convert ((hasDerivAt_pow 3 s).const_mul 2).div_const 3 using 1; ring
  have hd4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (s ^ 3) s := by
    convert (hasDerivAt_pow 4 s).div_const 4 using 1; ring
  convert (hd2.sub hd3).add hd4 using 1; ring

/-- Exact integral $\int_0^1 s(1 - s)^2\,ds = \frac{1}{12}$. -/
theorem integral_s_mul_one_sub_sq : (∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2) = 1 / 12 := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 2) MeasureTheory.volume 0 1 :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_kernel_poly s) hint]
  norm_num

/-- Exact integral $\int_\theta^{1 - \theta} s(1 - s)^2\,ds =
\frac{1}{6}(1 - 2\theta)(\frac{1}{2} + \theta - \theta^2)$. -/
theorem integral_s_mul_one_sub_sq_Icc (θ : ℝ) :
    (∫ s in θ..(1 - θ), s * (1 - s) ^ 2) =
      (1 / 6 : ℝ) * (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 2) MeasureTheory.volume θ (1 - θ) :=
    (continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable θ (1 - θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_kernel_poly s) hint]
  ring

/-! ### 2. Helper Bounds for Cone Compression and Expansion Estimates -/

private lemma kernelLowerConst_pos {g : ℝ → ℝ} (hg : IsAdmissibleBoundaryWeight g) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < (θ ^ 4 / 24) *
      ((1 - weightMoment g + weightTruncMoment g θ) ^ 2 /
        ((1 - weightMoment g) * (1 - weightMoment g + weightIntegral g))) *
      (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2) := by
  have hθ0 := hθ.1
  have hθ12 := hθ.2
  have h1m := hg.one_sub_weightMoment_pos
  have hnum := hg.one_sub_weightMoment_add_weightTruncMoment_pos ⟨hθ0.le, hθ12.le⟩
  have hden := hg.one_sub_weightMoment_add_weightIntegral_pos
  have h1_2θ : 0 < 1 - 2 * θ := by linarith
  have hpoly : 0 < 1 / 2 + θ - θ ^ 2 := by nlinarith only [hθ0, hθ12]
  positivity

private lemma norm_bvpOperator_le_of_pointwise_bound {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ s, 0 ≤ u s) {M : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, f (u (unitClamp s)) ≤ M)
    (hM_bound : ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) * M ≤ ‖u‖) :
    ‖bvpOperator f g u‖ ≤ ‖u‖ := by
  have hJ : ∫ s in (0 : ℝ)..1, s * (1 - s) ^ 2 * f (u (unitClamp s)) ≤ M := by
    have hint1 : IntervalIntegrable (fun s ↦ s * (1 - s) ^ 2 * f (u (unitClamp s)))
        MeasureTheory.volume 0 1 :=
      ((continuousOn_id.mul ((continuous_const.sub continuous_id).pow 2).continuousOn).mul
        ((hf.continuousOn.comp_continuous (u.continuous.comp continuous_unitClamp)
          fun _ ↦ hu _).continuousOn)).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 2 * M)
        MeasureTheory.volume 0 1 :=
      ((continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).mul
        continuous_const).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun s hs ↦
      mul_le_mul_of_nonneg_left (hM s hs) (mul_nonneg hs.1 (sq_nonneg (1 - s)))
    rw [intervalIntegral.integral_mul_const, integral_s_mul_one_sub_sq] at hmono
    have hM_nn : 0 ≤ M := (hf.nonneg (hu (unitClamp 0))).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    linarith
  have hcoef_nn := div_nonneg hg.one_sub_weightMoment_add_weightIntegral_pos.le
    hg.one_sub_weightMoment_pos.le
  exact (norm_bvpOperator_le hf hg hu).trans
    ((mul_le_mul_of_nonneg_left hJ hcoef_nn).trans hM_bound)

private lemma norm_le_norm_bvpOperator_of_lower_bound {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu_cone : u ∈ bvpCone g θ) {c : ℝ} (hc_nn : 0 ≤ c)
    (hlow : ∀ s ∈ Set.Icc θ (1 - θ), c * u (unitClamp s) ≤ f (u (unitClamp s)))
    (hc_ge : 1 ≤ c * ((θ ^ 4 / 24) *
      ((1 - weightMoment g + weightTruncMoment g θ) ^ 2 /
        ((1 - weightMoment g) * (1 - weightMoment g + weightIntegral g))) *
      (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2))) :
    ‖u‖ ≤ ‖bvpOperator f g u‖ := by
  have hu_nn : ∀ s, 0 ≤ u s := ((mem_bvpCone_iff).mp hu_cone).1
  have hu_ge : ∀ s ∈ Set.Icc θ (1 - θ), coneFactor g θ * ‖u‖ ≤ u (unitClamp s) := by
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le.trans hs.1, hs.2.trans (by linarith [hθ.1])⟩
    rw [unitClamp_of_mem hs01]
    exact ((mem_bvpCone_iff).mp hu_cone).2 ⟨s, hs01⟩ hs
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨θ, ⟨hθ.1.le, by linarith [hθ.2]⟩⟩
  have ht₀ : t₀.1 ∈ Set.Icc θ (1 - θ) := ⟨le_rfl, by linarith [hθ.2]⟩
  have hge_op := bvpOperator_apply_ge_of_mem_Icc_theta hf hg hθ hu_nn ht₀
  have hθ1 : θ ≤ 1 - θ := by linarith [hθ.2]
  have hf_cont : ContinuousOn (fun s ↦ f (u (unitClamp s))) (Set.Icc 0 1) :=
    (hf.continuousOn.comp_continuous (u.continuous.comp continuous_unitClamp)
      fun _ ↦ hu_nn _).continuousOn
  have hsub : Set.Icc θ (1 - θ) ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc hθ.1.le (by linarith [hθ.1])
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 2 * (c * (coneFactor g θ * ‖u‖)))
      MeasureTheory.volume θ (1 - θ) :=
    ((continuous_id.mul ((continuous_const.sub continuous_id).pow 2)).mul
      continuous_const).intervalIntegrable θ (1 - θ)
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) ^ 2 * f (u (unitClamp s)))
      MeasureTheory.volume θ (1 - θ) :=
    (((continuousOn_id.mul ((continuous_const.sub continuous_id).pow 2).continuousOn).mul
      hf_cont).mono hsub).intervalIntegrable_of_Icc hθ1
  have hint_mono := intervalIntegral.integral_mono_on hθ1 hint1 hint2 fun s hs ↦ by
    have hs_pos : 0 ≤ s * (1 - s) ^ 2 := mul_nonneg (hθ.1.le.trans hs.1) (sq_nonneg (1 - s))
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hu_ge s hs) hc_nn).trans
      (hlow s hs)) hs_pos
  rw [intervalIntegral.integral_mul_const, integral_s_mul_one_sub_sq_Icc] at hint_mono
  have hcoef_nn : 0 ≤ (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) /
      (1 - weightMoment g)) :=
    mul_nonneg (by positivity) (div_nonneg
      (hg.one_sub_weightMoment_add_weightTruncMoment_pos ⟨hθ.1.le, hθ.2.le⟩).le
      hg.one_sub_weightMoment_pos.le)
  have h1m := hg.one_sub_weightMoment_pos
  have hden := hg.one_sub_weightMoment_add_weightIntegral_pos
  have hcalc : (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) /
      (1 - weightMoment g)) * ((1 / 6) * (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2) *
        (c * (coneFactor g θ * ‖u‖))) =
      c * ((θ ^ 4 / 24) *
        ((1 - weightMoment g + weightTruncMoment g θ) ^ 2 /
          ((1 - weightMoment g) * (1 - weightMoment g + weightIntegral g))) *
        (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2)) * ‖u‖ := by
    rw [coneFactor_apply]; field_simp [h1m.ne', hden.ne']; ring
  have hnorm_le : ‖u‖ ≤ bvpOperator f g u t₀ := calc
    ‖u‖ = 1 * ‖u‖ := (one_mul _).symm
    _ ≤ c * ((θ ^ 4 / 24) *
          ((1 - weightMoment g + weightTruncMoment g θ) ^ 2 /
            ((1 - weightMoment g) * (1 - weightMoment g + weightIntegral g))) *
          (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2)) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hc_ge (norm_nonneg u)
    _ = (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) /
          (1 - weightMoment g)) * ((1 / 6) * (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2) *
          (c * (coneFactor g θ * ‖u‖))) := hcalc.symm
    _ ≤ (θ ^ 2 / 2) * ((1 - weightMoment g + weightTruncMoment g θ) /
          (1 - weightMoment g)) * ∫ s in θ..(1 - θ), s * (1 - s) ^ 2 * f (u (unitClamp s)) :=
        mul_le_mul_of_nonneg_left hint_mono hcoef_nn
    _ ≤ bvpOperator f g u t₀ := hge_op
  exact hnorm_le.trans
    (ContinuousMap.norm_coe_le_norm (bvpOperator f g u) t₀ |>.trans' (le_abs_self _))

/-! ### 3. Superlinear and Sublinear Existence Theorems -/

private lemma exists_isPositiveBVPSolution_superlinear_at {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    (hf0 : Tendsto (fun u ↦ f u / u) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hfInf : Tendsto (fun u ↦ f u / u) atTop atTop)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ u : ℝ → ℝ, IsPositiveBVPSolution f g u := by
  have h1m := hg.one_sub_weightMoment_pos
  have hnum := hg.one_sub_weightMoment_add_weightIntegral_pos
  let ε : ℝ := (1 - weightMoment g) / (1 - weightMoment g + weightIntegral g)
  have hε_pos : 0 < ε := div_pos h1m hnum
  have hε_eq : ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) * ε = 1 := by
    dsimp [ε]; field_simp [h1m.ne', hnum.ne']
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf0 ε hε_pos
  let ρ₁ : ℝ := r₁ / 2
  have hρ₁_pos : 0 < ρ₁ := half_pos hr₁_pos
  have hf_zero : f 0 = 0 := by
    have hf_cont0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf.continuousOn 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hf_mul : Tendsto (fun u : ℝ ↦ (f u / u) * u) (𝓝[>] (0 : ℝ)) (𝓝 (0 * 0)) :=
      hf0.mul (continuous_id.continuousWithinAt.mono_left le_rfl)
    have hf_eq : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [mul_zero] at hf_mul
      exact hf_mul.congr' (eventually_nhdsWithin_of_forall fun u hu ↦
        div_mul_cancel₀ (f u) (ne_of_gt hu))
    exact tendsto_nhds_unique hf_cont0 hf_eq
  have hf_small : ∀ x ∈ Set.Icc (0 : ℝ) ρ₁, f x ≤ ε * x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [hf_zero, mul_zero]
    · have hdist : dist x 0 < r₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact hx.2.trans_lt (half_lt_self hr₁_pos)
      have hdiv := hr₁ hx_pos hdist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hf.nonneg hx.1) hx_pos.le)] at hdiv
      exact (div_le_iff₀ hx_pos).mp hdiv.le
  let C := (θ ^ 4 / 24) *
    ((1 - weightMoment g + weightTruncMoment g θ) ^ 2 /
      ((1 - weightMoment g) * (1 - weightMoment g + weightIntegral g))) *
    (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2)
  have hC_pos : 0 < C := kernelLowerConst_pos hg hθ
  let δ : ℝ := C⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hC_pos
  have hδ_ge : 1 ≤ δ * C := by dsimp [δ]; rw [inv_mul_cancel₀ hC_pos.ne']
  obtain ⟨r₂_raw, hr₂_raw⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hfInf) δ)
  let r₂ : ℝ := max r₂_raw 1
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_large : ∀ x : ℝ, r₂ ≤ x → δ * x ≤ f x := fun x hx ↦
    (le_div_iff₀ (hr₂_pos.trans_le hx)).mp (hr₂_raw x ((le_max_left _ _).trans hx))
  have hcf_pos := coneFactor_pos hg hθ
  let ρ₂ : ℝ := max (2 * ρ₁) (r₂ / coneFactor g θ)
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hρ₂_pos : 0 < ρ₂ := hρ₁_pos.trans hρ₁_lt_ρ₂
  obtain ⟨u, huD, hfp, hne⟩ := exists_fixedPoint_of_isCompletelyContinuousOn_cone_expansion
    (isProperConvexCone_bvpCone hg hθ) (exists_ne_zero_mem_bvpCone hg hθ)
    isOpen_ball isOpen_ball (mem_ball_self hρ₁_pos) (ball_subset_ball hρ₁_lt_ρ₂.le) isBounded_ball
    (fun v hv ↦ mapsTo_bvpOperator_bvpCone hf hg hθ hv.1)
    (isCompletelyContinuousOn_bvpOperator hf.continuousOn hg.continuousOn _)
    (fun v hv ↦ by
      have hv_norm : ‖v‖ = ρ₁ := by
        have hfr := hv.2
        rw [frontier_ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) hρ₁_pos.ne'] at hfr
        exact mem_sphere_zero_iff_norm.mp hfr
      have hv_nn : ∀ s, 0 ≤ v s := ((mem_bvpCone_iff).mp hv.1).1
      refine norm_bvpOperator_le_of_pointwise_bound hf hg hv_nn (M := ε * ρ₁) (fun s _ ↦ ?_) ?_
      · have hle : v (unitClamp s) ≤ ρ₁ :=
          (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm v (unitClamp s)).trans_eq hv_norm)
        exact (hf_small _ ⟨hv_nn _, hle⟩).trans (mul_le_mul_of_nonneg_left hle hε_pos.le)
      · rw [← mul_assoc, hε_eq, one_mul, hv_norm])
    (fun v hv ↦ by
      have hv_norm : ‖v‖ = ρ₂ := by
        have hfr := hv.2
        rw [frontier_ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) hρ₂_pos.ne'] at hfr
        exact mem_sphere_zero_iff_norm.mp hfr
      refine norm_le_norm_bvpOperator_of_lower_bound hf hg hθ hv.1 hδ_pos.le (fun s hs ↦ ?_) hδ_ge
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le.trans hs.1, hs.2.trans (by linarith [hθ.1])⟩
      have hvs : r₂ ≤ v (unitClamp s) := by
        have hcf_bd : r₂ ≤ coneFactor g θ * ρ₂ :=
          (div_le_iff₀' hcf_pos).mp (le_max_right (2 * ρ₁) (r₂ / coneFactor g θ))
        calc r₂ ≤ coneFactor g θ * ρ₂ := hcf_bd
          _ = coneFactor g θ * ‖v‖ := by rw [hv_norm]
          _ ≤ v ⟨s, hs01⟩ := ((mem_bvpCone_iff).mp hv.1).2 ⟨s, hs01⟩ hs
          _ = v (unitClamp s) := by rw [unitClamp_of_mem hs01]
      exact hf_large _ hvs)
  obtain ⟨U, -, -, hU_pos⟩ := exists_isPositiveBVPSolution_of_fixedPt_bvpOperator
    hf hg ((mem_bvpCone_iff).mp huD.1).1 hfp hne
  exact ⟨U, hU_pos⟩

/-- Superlinear existence theorem: under `(H1)` and `(H2)`, if $f_0 = 0$ and $f_\infty = \infty$,
then the nonlinear third-order integral boundary value problem has at least one positive classical
solution. -/
theorem exists_isPositiveBVPSolution_superlinear {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    (hf0 : Tendsto (fun u ↦ f u / u) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hfInf : Tendsto (fun u ↦ f u / u) atTop atTop) :
    ∃ u : ℝ → ℝ, IsPositiveBVPSolution f g u :=
  exists_isPositiveBVPSolution_superlinear_at hf hg hf0 hfInf (θ := 1 / 4)
    ⟨by norm_num, by norm_num⟩

private lemma exists_isPositiveBVPSolution_sublinear_at {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    (hf0 : Tendsto (fun u ↦ f u / u) (𝓝[>] (0 : ℝ)) atTop)
    (hfInf : Tendsto (fun u ↦ f u / u) atTop (𝓝 0))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ u : ℝ → ℝ, IsPositiveBVPSolution f g u := by
  let C := (θ ^ 4 / 24) *
    ((1 - weightMoment g + weightTruncMoment g θ) ^ 2 /
      ((1 - weightMoment g) * (1 - weightMoment g + weightIntegral g))) *
    (1 - 2 * θ) * (1 / 2 + θ - θ ^ 2)
  have hC_pos : 0 < C := kernelLowerConst_pos hg hθ
  let lam : ℝ := C⁻¹
  have hlam_pos : 0 < lam := inv_pos.mpr hC_pos
  have hlam_ge : 1 ≤ lam * C := by dsimp [lam]; rw [inv_mul_cancel₀ hC_pos.ne']
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.tendsto_atTop.mp hf0 lam)
  let ρ₁ : ℝ := r₁ / 2
  have hρ₁_pos : 0 < ρ₁ := half_pos hr₁_pos
  have hf_small : ∀ x : ℝ, 0 < x → x ≤ ρ₁ → lam * x ≤ f x := fun x hx0 hx1 ↦ by
    have hmem : x ∈ ball (0 : ℝ) r₁ ∩ Set.Ioi 0 :=
      ⟨by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hx0]
          exact hx1.trans_lt (half_lt_self hr₁_pos), hx0⟩
    exact (le_div_iff₀ hx0).mp (hr₁ hmem)
  have h1m := hg.one_sub_weightMoment_pos
  have hnum := hg.one_sub_weightMoment_add_weightIntegral_pos
  let η : ℝ := (1 - weightMoment g) / (1 - weightMoment g + weightIntegral g)
  have hη_pos : 0 < η := div_pos h1m hnum
  have hη_eq : ((1 - weightMoment g + weightIntegral g) / (1 - weightMoment g)) * η = 1 := by
    dsimp [η]; field_simp [h1m.ne', hnum.ne']
  obtain ⟨r₂_raw, hr₂_raw⟩ := Metric.tendsto_atTop.mp hfInf η hη_pos
  let r₂ : ℝ := max r₂_raw (2 * ρ₁)
  have hr₂_gt : ρ₁ < r₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hf_tail : ∀ x : ℝ, r₂ ≤ x → f x ≤ η * x := fun x hx ↦ by
    have hx_pos : 0 < x := hρ₁_pos.trans (hr₂_gt.trans_le hx)
    have hdist := hr₂_raw x ((le_max_left _ _).trans hx)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hf.nonneg hx_pos.le) hx_pos.le)] at hdist
    exact (div_le_iff₀ hx_pos).mp hdist.le
  obtain ⟨L₀, hL₀⟩ := ((isCompact_Icc (a := 0) (b := r₂)).image_of_continuousOn
    (hf.continuousOn.mono Icc_subset_Ici_self)).bddAbove
  let σ : ℝ := max (L₀ / η) 0
  let ρ₂ : ℝ := max σ r₂
  have hρ₁_lt_ρ₂ : ρ₁ < ρ₂ := hr₂_gt.trans_le (le_max_right _ _)
  have hρ₂_pos : 0 < ρ₂ := hρ₁_pos.trans hρ₁_lt_ρ₂
  have hf_bound_ρ₂ : ∀ x ∈ Set.Icc (0 : ℝ) ρ₂, f x ≤ η * ρ₂ := fun x hx ↦ by
    rcases le_or_gt x r₂ with hle | hgt
    · have hxL : f x ≤ L₀ := hL₀ ⟨x, ⟨hx.1, hle⟩, rfl⟩
      have hL_le : L₀ ≤ η * ρ₂ := calc
        L₀ = η * (L₀ / η) := by field_simp [hη_pos.ne']
        _ ≤ η * σ := mul_le_mul_of_nonneg_left (le_max_left _ _) hη_pos.le
        _ ≤ η * ρ₂ := mul_le_mul_of_nonneg_left (le_max_left _ _) hη_pos.le
      exact hxL.trans hL_le
    · exact (hf_tail x hgt.le).trans (mul_le_mul_of_nonneg_left hx.2 hη_pos.le)
  obtain ⟨u, huD, hfp, hne⟩ := exists_fixedPoint_of_isCompletelyContinuousOn_cone_compression
    (isProperConvexCone_bvpCone hg hθ) (exists_ne_zero_mem_bvpCone hg hθ)
    isOpen_ball isOpen_ball (mem_ball_self hρ₁_pos) (ball_subset_ball hρ₁_lt_ρ₂.le) isBounded_ball
    (fun v hv ↦ mapsTo_bvpOperator_bvpCone hf hg hθ hv.1)
    (isCompletelyContinuousOn_bvpOperator hf.continuousOn hg.continuousOn _)
    (fun v hv ↦ by
      have hv_norm : ‖v‖ = ρ₁ := by
        have hfr := hv.2
        rw [frontier_ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) hρ₁_pos.ne'] at hfr
        exact mem_sphere_zero_iff_norm.mp hfr
      refine norm_le_norm_bvpOperator_of_lower_bound hf hg hθ hv.1 hlam_pos.le (fun s hs ↦ ?_)
        hlam_ge
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le.trans hs.1, hs.2.trans (by linarith [hθ.1])⟩
      have hvs_pos : 0 < v (unitClamp s) := by
        have hcf_pos := coneFactor_pos hg hθ
        have hlow : coneFactor g θ * ρ₁ ≤ v (unitClamp s) := by
          rw [unitClamp_of_mem hs01, ← hv_norm]
          exact ((mem_bvpCone_iff).mp hv.1).2 ⟨s, hs01⟩ hs
        exact (mul_pos hcf_pos hρ₁_pos).trans_le hlow
      have hvs_le : v (unitClamp s) ≤ ρ₁ :=
        (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm v (unitClamp s)).trans_eq hv_norm)
      exact hf_small _ hvs_pos hvs_le)
    (fun v hv ↦ by
      have hv_norm : ‖v‖ = ρ₂ := by
        have hfr := hv.2
        rw [frontier_ball (0 : C(Set.Icc (0 : ℝ) 1, ℝ)) hρ₂_pos.ne'] at hfr
        exact mem_sphere_zero_iff_norm.mp hfr
      have hv_nn : ∀ s, 0 ≤ v s := ((mem_bvpCone_iff).mp hv.1).1
      refine norm_bvpOperator_le_of_pointwise_bound hf hg hv_nn (M := η * ρ₂) (fun s _ ↦ ?_) ?_
      · have hle : v (unitClamp s) ≤ ρ₂ :=
          (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm v (unitClamp s)).trans_eq hv_norm)
        exact hf_bound_ρ₂ _ ⟨hv_nn _, hle⟩
      · rw [← mul_assoc, hη_eq, one_mul, hv_norm])
  obtain ⟨U, -, -, hU_pos⟩ := exists_isPositiveBVPSolution_of_fixedPt_bvpOperator
    hf hg ((mem_bvpCone_iff).mp huD.1).1 hfp hne
  exact ⟨U, hU_pos⟩

/-- Sublinear existence theorem: under `(H1)` and `(H2)`, if $f_0 = \infty$ and $f_\infty = 0$,
then the nonlinear third-order integral boundary value problem has at least one positive classical
solution. -/
theorem exists_isPositiveBVPSolution_sublinear {f g : ℝ → ℝ}
    (hf : IsNonnegContinuousNonlinear f) (hg : IsAdmissibleBoundaryWeight g)
    (hf0 : Tendsto (fun u ↦ f u / u) (𝓝[>] (0 : ℝ)) atTop)
    (hfInf : Tendsto (fun u ↦ f u / u) atTop (𝓝 0)) :
    ∃ u : ℝ → ℝ, IsPositiveBVPSolution f g u :=
  exists_isPositiveBVPSolution_sublinear_at hf hg hf0 hfInf (θ := 1 / 4)
    ⟨by norm_num, by norm_num⟩

end Papers.arxiv_1801_08990
