module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Rundell, Masahiro Yamamoto,
   "Recovery of a potential in a fractional diffusion equation", arXiv:1811.05971 (v1),
   https://arxiv.org/abs/1811.05971. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_1811_05971.MittagLefflerProps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Reconstruction, Kernel Asymptotics, and Sensitivity Setup (`arXiv:1811.05971`,
  Sections 4–5)

Formalizes the spectral-data reconstruction equations, step- and delta-forcing kernel asymptotics,
Jacobian parameter derivative, and linearized potential sensitivity IBVP from Sections 4–5 of
Rundell and Yamamoto (`pot_paper.tex`, lines 559–838):

1. **Parabolic Dirichlet series (Equation (22), lines 559–565)**:
   `parabolicDirichletSingle`, `eqn_lambda_residue_parabolic_single`, and
   `eqn_lambda_residue_parabolic`.
2. **Step-forcing kernel and forward map (Equations (23)–(24), lines 604–627)**:
   `kernelK`, `forwardMap`, `eqn_forward_map_single`, and `eqn_forward_map_tsum`.
3. **Large-`t` decay of `kernelK` (lines 642–650 disproof and sharp repair)**:
   `tendsto_rpow_mul_kernelK` shows $t^{1+\alpha} K_\alpha(t, \lambda) \to
   \alpha T / (\lambda^2 \Gamma(1 - \alpha)) > 0$, yielding `kernelK_isBigO_inv_rpow` and refuting
   the paper's $O(t^{-2})$ decay claim for $0 < \alpha < 1$ (`not_kernelK_isBigO_inv_sq`).
4. **Delta-forcing kernel (Equation (26), lines 670–685 disproof and repair)**:
   `deltaKernel`, `tendsto_kernelK_div_width`, `deltaKernel_asymptotic` with leading coefficient
   $-1 / (\lambda^2 \Gamma(-\alpha)) > 0$, and `not_eqn_delta_asymptotic_literal` refuting the
   literal sign-and-scale error $(\Gamma(-\alpha))^{-1} t^{-1-\alpha} + O(t^{-1-2\alpha})$.
5. **Jacobian entry derivative (Equation (27), lines 718–724 disproof and repair)**:
   `eqn_lambda_residue_delta_deriv_repaired` and `not_eqn_lambda_residue_delta_deriv`.
6. **Section 5 linearized sensitivity IBVP (Equation (29), lines 806–813) and frozen Jacobian
   matrix (lines 827–837)**: `IsLinearizedSensitivitySol`, linearity (`.zero`, `.add`, `.smul`),
   concrete nontrivial single-sine-mode witness (`exists_nontrivial_linearizedSensitivitySol`), and
   `frozenJacobianEntry`.

All declarations live in `namespace Papers.arxiv_1811_05971` and use only standard Lean axioms.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Interval Real Topology

namespace Papers.arxiv_1811_05971

/-! ### 1. Parabolic Dirichlet Series -/

/-- Single parabolic mode response
$\int_0^t \mathrm{e}^{-\lambda(t - \tau)} a(\tau)\,\mathrm{d}\tau$. -/
noncomputable def parabolicDirichletSingle (lam t : ℝ) (a : ℝ → ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * a τ

/-- Definitional unfolding of `parabolicDirichletSingle`. -/
theorem parabolicDirichletSingle_def :
    parabolicDirichletSingle = fun lam t a ↦
      ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * a τ := by
  rfl

/-- Fully applied unfolding of `parabolicDirichletSingle`. -/
@[simp]
theorem parabolicDirichletSingle_apply (lam t : ℝ) (a : ℝ → ℝ) :
    parabolicDirichletSingle lam t a =
      ∫ τ in (0 : ℝ)..t, Real.exp (-lam * (t - τ)) * a τ := by
  rfl

/-- For compactly supported forcing $a$ with $\mathrm{supp}(a) \subseteq [0, T]$ and $t > T > 0$,
the parabolic mode integral factors as
$\bigl(\int_0^T \mathrm{e}^{\lambda \tau} a(\tau)\,\mathrm{d}\tau\bigr)\,\mathrm{e}^{-\lambda t}$.
-/
theorem eqn_lambda_residue_parabolic_single {T t : ℝ} (hT : 0 < T) (ht : T < t) (lam : ℝ)
    {a : ℝ → ℝ} (ha_int : IntegrableOn a (Ioc 0 T)) (ha_supp : ∀ τ, T < τ → a τ = 0) :
    parabolicDirichletSingle lam t a =
      (∫ τ in (0 : ℝ)..T, Real.exp (lam * τ) * a τ) * Real.exp (-lam * t) := by
  rw [parabolicDirichletSingle_apply]
  have h_int1 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * a τ) volume 0 T := by
    have ha_ii : IntervalIntegrable a volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr ha_int
    have hcont : Continuous fun τ : ℝ ↦ Real.exp (-lam * (t - τ)) := by fun_prop
    exact ha_ii.continuousOn_mul hcont.continuousOn
  have h_eq_zero : EqOn (fun τ ↦ Real.exp (-lam * (t - τ)) * a τ) 0 (Ioc T t) := fun τ hτ ↦ by
    simp [ha_supp τ hτ.1]
  have h_int2 : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * a τ) volume T t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (integrableOn_zero (μ := volume) (s := Ioc T t)).congr_fun h_eq_zero.symm
      measurableSet_Ioc
  have h_zero : ∫ τ in T..t, Real.exp (-lam * (t - τ)) * a τ = 0 := by
    rw [intervalIntegral.integral_of_le ht.le]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ h_eq_zero hτ
  rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, h_zero, add_zero]
  have h_eq : EqOn (fun τ ↦ Real.exp (-lam * (t - τ)) * a τ)
      (fun τ ↦ (Real.exp (lam * τ) * a τ) * Real.exp (-lam * t)) (uIcc 0 T) := fun τ _ ↦ by
    dsimp only
    rw [show -lam * (t - τ) = lam * τ + (-lam * t) by ring, Real.exp_add]
    ring
  rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_mul_const]

/-- Equation (22) (`pot_paper.tex:559-565`): series form of the parabolic Dirichlet representation
for compactly supported forcing on $(0, T)$ and $t > T > 0$. -/
theorem eqn_lambda_residue_parabolic {T t : ℝ} (hT : 0 < T) (ht : T < t)
    {a : ℝ → ℝ} (ha_int : IntegrableOn a (Ioc 0 T)) (ha_supp : ∀ τ, T < τ → a τ = 0)
    {gamma lam : ℕ → ℝ}
    (hsumm : Summable fun j ↦ gamma j * parabolicDirichletSingle (lam j) t a) :
    (∑' j : ℕ, gamma j * parabolicDirichletSingle (lam j) t a) =
        (∑' j : ℕ, (gamma j * ∫ τ in (0 : ℝ)..T, Real.exp (lam j * τ) * a τ) *
          Real.exp (-lam j * t)) ∧
      Summable fun j : ℕ ↦
        (gamma j * ∫ τ in (0 : ℝ)..T, Real.exp (lam j * τ) * a τ) * Real.exp (-lam j * t) := by
  have heq : ∀ j : ℕ, gamma j * parabolicDirichletSingle (lam j) t a =
      (gamma j * ∫ τ in (0 : ℝ)..T, Real.exp (lam j * τ) * a τ) * Real.exp (-lam j * t) :=
    fun j ↦ by
      rw [eqn_lambda_residue_parabolic_single hT ht (lam j) ha_int ha_supp, mul_assoc]
  exact ⟨tsum_congr heq, hsumm.congr heq⟩

/-! ### 2. Step-Forcing Kernel and Forward Map -/

/-- Step-forcing modal kernel
$K_\alpha(t, \lambda) = t^\alpha E_{\alpha,\alpha+1}(-\lambda t^\alpha)
- (t - T)^\alpha E_{\alpha,\alpha+1}(-\lambda(t - T)^\alpha)$. -/
noncomputable def kernelK (α T t lam : ℝ) : ℝ :=
  t ^ α * Real.mittagLeffler α (α + 1) (-lam * t ^ α) -
    (t - T) ^ α * Real.mittagLeffler α (α + 1) (-lam * (t - T) ^ α)

/-- Definitional unfolding of `kernelK`. -/
theorem kernelK_def :
    kernelK = fun α T t lam ↦
      t ^ α * Real.mittagLeffler α (α + 1) (-lam * t ^ α) -
        (t - T) ^ α * Real.mittagLeffler α (α + 1) (-lam * (t - T) ^ α) := by
  rfl

/-- Fully applied unfolding of `kernelK`. -/
@[simp]
theorem kernelK_apply (α T t lam : ℝ) :
    kernelK α T t lam =
      t ^ α * Real.mittagLeffler α (α + 1) (-lam * t ^ α) -
        (t - T) ^ α * Real.mittagLeffler α (α + 1) (-lam * (t - T) ^ α) := by
  rfl

/-- Equations (23)–(24) (`pot_paper.tex:604-627`): finite-dimensional truncated forward map
$F(\{\lambda_j, \gamma_j\}_{j < N})(t) = \sum_{j < N} \gamma_j K_\alpha(t, \lambda_j)$. -/
noncomputable def forwardMap (α T : ℝ) (N : ℕ) (lam gamma : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, gamma j * kernelK α T t (lam j)

/-- Definitional unfolding of `forwardMap`. -/
theorem forwardMap_def :
    forwardMap = fun α T N lam gamma t ↦
      ∑ j ∈ Finset.range N, gamma j * kernelK α T t (lam j) := by
  rfl

/-- Fully applied unfolding of `forwardMap`. -/
@[simp]
theorem forwardMap_apply (α T : ℝ) (N : ℕ) (lam gamma : ℕ → ℝ) (t : ℝ) :
    forwardMap α T N lam gamma t =
      ∑ j ∈ Finset.range N, gamma j * kernelK α T t (lam j) := by
  rfl

private lemma continuousOn_sub_rpow_uIcc {T t : ℝ} (hT : 0 ≤ T) (ht : T < t) (r : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ (t - τ) ^ r) (uIcc 0 T) := by
  rw [uIcc_of_le hT]
  exact ContinuousOn.rpow_const ((continuousOn_const (s := Icc 0 T)).sub continuousOn_id)
    fun τ hτ ↦ Or.inl (sub_pos.mpr (lt_of_le_of_lt hτ.2 ht)).ne'

/-- Exact evaluation of the step-forcing integral via the fractional power-kernel recurrence
`eqn_ML_recur2_real`: for $\alpha > 0$, $T > 0$, $t > T$, and $\lambda \in \mathbb{R}$,
$\int_0^T (t - \tau)^{\alpha - 1} E_{\alpha,\alpha}(-\lambda (t - \tau)^\alpha)\,\mathrm{d}\tau
= K_\alpha(t, \lambda)$. -/
theorem eqn_forward_map_single {α T t : ℝ} (hα : 0 < α) (hT : 0 < T) (ht : T < t) (lam : ℝ) :
    (∫ τ in (0 : ℝ)..T, (t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - τ) ^ α)) =
      kernelK α T t lam := by
  let F : ℝ → ℝ := fun τ ↦
    -((t - τ) ^ α * Real.mittagLeffler α (α + 1) (-lam * (t - τ) ^ α))
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) T,
      HasDerivAt F ((t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - τ) ^ α)) τ := by
    intro τ hτ
    rw [uIcc_of_le hT.le] at hτ
    have hrec := eqn_ML_recur2_real hα (α + 1) (-lam) (sub_pos.mpr (lt_of_le_of_lt hτ.2 ht))
    rw [show (α + 1 : ℝ) - 1 = α by ring, show (α + 1 : ℝ) - 2 = α - 1 by ring] at hrec
    exact ((hrec.comp τ ((hasDerivAt_id' τ).const_sub t)).neg).congr_deriv (by ring)
  have hcont : ContinuousOn
      (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - τ) ^ α))
      (uIcc (0 : ℝ) T) :=
    (continuousOn_sub_rpow_uIcc hT.le ht (α - 1)).mul
      ((Real.contDiff_mittagLeffler hα α).continuous.comp_continuousOn
        (continuousOn_const.mul (continuousOn_sub_rpow_uIcc hT.le ht α)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp [F]
  rw [sub_zero, kernelK_apply]
  ring

/-- Series form of the step-forcing forward map representation for $t > T > 0$. -/
theorem eqn_forward_map_tsum {α T t : ℝ} (hα : 0 < α) (hT : 0 < T) (ht : T < t)
    (lam gamma : ℕ → ℝ) :
    (∑' j : ℕ, gamma j *
        ∫ τ in (0 : ℝ)..T, (t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam j * (t - τ) ^ α)) =
      ∑' j : ℕ, gamma j * kernelK α T t (lam j) :=
  tsum_congr fun j ↦ by rw [eqn_forward_map_single hα hT ht (lam j)]

/-! ### 3. Large-`t` Asymptotics of `kernelK` and Disproof of $O(t^{-2})$ Decay -/

private lemma Gamma_neg_lt_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (-α) < 0 := by
  have h1 := Real.Gamma_add_one (by linarith : -α ≠ 0)
  rw [show -α + 1 = 1 - α by ring] at h1
  have hmul : (-α) * Real.Gamma (-α) > 0 := h1 ▸ Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  nlinarith

private lemma neg_inv_Gamma_neg_eq {α : ℝ} (hα0 : 0 < α) :
    -1 / Real.Gamma (-α) = α / Real.Gamma (1 - α) := by
  have h1 := Real.Gamma_add_one (by linarith : -α ≠ 0)
  rw [show -α + 1 = 1 - α by ring] at h1
  rw [h1]
  by_cases hG : Real.Gamma (-α) = 0
  · simp [hG]
  · field_simp [(by linarith : -α ≠ 0), hG]

/-- Positivity of the leading coefficient $\alpha T / (\lambda^2 \Gamma(1 - \alpha))$ in the
large-`t` asymptotic of $K_\alpha(t, \lambda)$. -/
theorem kernelK_asymp_const_pos {α T lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (hlam : 0 < lam) :
    0 < α * T / (lam ^ 2 * Real.Gamma (1 - α)) :=
  div_pos (mul_pos hα0 hT) (mul_pos (sq_pos_of_pos hlam) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)))

private lemma exists_deltaKernel_asymp_bound {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    ∃ K₀ > 0, ∀ s : ℝ, 0 < s →
      |s ^ (α - 1) * Real.mittagLeffler α α (-lam * s ^ α) -
          (-1 / (lam ^ 2 * Real.Gamma (-α))) * s ^ (-(1 + α))| ≤
        K₀ * s ^ (-(1 + 2 * α)) := by
  obtain ⟨_, C, hC, hbd⟩ := lem_mlf_asymptotic hα0 hα1.le α 2
  refine ⟨C / lam ^ 3, div_pos hC (pow_pos hlam 3), fun s hs ↦ ?_⟩
  have h1 := hbd (lam * s ^ α) (mul_pos hlam (Real.rpow_pos_of_pos hs α))
  have hsum :
      (∑ k ∈ Finset.Icc (1 : ℕ) 2,
          (-1 : ℝ) ^ (k - 1) / Real.Gamma (α - α * k) / (lam * s ^ α) ^ k) =
        (-1 / (lam ^ 2 * Real.Gamma (-α))) / (s ^ α) ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1 + 1),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.cast_one, mul_one, sub_self, Real.Gamma_zero, div_zero, zero_div, zero_add]
    rw [show (1 + 1 : ℕ) = 2 by rfl, show ((2 : ℕ) : ℝ) = 2 by norm_num,
      show α - α * 2 = -α by ring, show (2 : ℕ) - 1 = 1 by rfl, pow_one, mul_pow]
    ring
  rw [hsum, ← neg_mul] at h1
  have hs_pow_pos : 0 < s ^ (α - 1) := Real.rpow_pos_of_pos hs (α - 1)
  have h2 := mul_le_mul_of_nonneg_left h1 hs_pow_pos.le
  rw [← abs_of_pos hs_pow_pos, ← abs_mul, abs_of_pos hs_pow_pos] at h2
  have hpow1 : s ^ (α - 1) / (s ^ α) ^ 2 = s ^ (-(1 + α)) := by
    rw [← Real.rpow_natCast (s ^ α) 2, ← Real.rpow_mul hs.le, div_eq_mul_inv,
      ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1; push_cast; ring
  have hpow2 : s ^ (α - 1) / (lam * s ^ α) ^ (2 + 1) = (1 / lam ^ 3) * s ^ (-(1 + 2 * α)) := by
    rw [show (2 + 1 : ℕ) = 3 by rfl, mul_pow, ← Real.rpow_natCast (s ^ α) 3,
      ← Real.rpow_mul hs.le, div_eq_mul_inv, mul_inv, mul_comm (lam ^ 3)⁻¹, ← Real.rpow_neg hs.le,
      ← mul_assoc, ← Real.rpow_add hs,
      show α - 1 + -(α * (3 : ℕ)) = -(1 + 2 * α) by push_cast; ring]
    ring
  have hlhs : s ^ (α - 1) * (Real.mittagLeffler α α (-lam * s ^ α) -
        (-1 / (lam ^ 2 * Real.Gamma (-α))) / (s ^ α) ^ 2) =
      s ^ (α - 1) * Real.mittagLeffler α α (-lam * s ^ α) -
        (-1 / (lam ^ 2 * Real.Gamma (-α))) * s ^ (-(1 + α)) := by
    calc s ^ (α - 1) * (Real.mittagLeffler α α (-lam * s ^ α) -
            (-1 / (lam ^ 2 * Real.Gamma (-α))) / (s ^ α) ^ 2)
        = s ^ (α - 1) * Real.mittagLeffler α α (-lam * s ^ α) -
            (-1 / (lam ^ 2 * Real.Gamma (-α))) * (s ^ (α - 1) / (s ^ α) ^ 2) := by ring
      _ = _ := by rw [hpow1]
  have hrhs : s ^ (α - 1) * (C / (lam * s ^ α) ^ (2 + 1)) =
      (C / lam ^ 3) * s ^ (-(1 + 2 * α)) := by
    rw [mul_div_assoc', mul_comm (s ^ _), ← mul_div_assoc', hpow2]
    ring
  rwa [hlhs, hrhs] at h2

/-- Sharp large-`t` asymptotic of $K_\alpha(t, \lambda)$ for $0 < \alpha < 1$, $\lambda > 0$,
and $T > 0$:
$\lim_{t \to \infty} t^{1 + \alpha} K_\alpha(t, \lambda) =
\frac{\alpha T}{\lambda^2 \Gamma(1 - \alpha)} > 0$. -/
theorem tendsto_rpow_mul_kernelK {α T lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ t ^ (1 + α) * kernelK α T t lam) atTop
      (𝓝 (α * T / (lam ^ 2 * Real.Gamma (1 - α)))) := by
  obtain ⟨K₀, hK₀, hbd⟩ := exists_deltaKernel_asymp_bound hα0 hα1 hlam
  let A : ℝ := α / (lam ^ 2 * Real.Gamma (1 - α))
  have hA_eq : -1 / (lam ^ 2 * Real.Gamma (-α)) = A := by
    dsimp [A]; rw [div_mul_eq_div_div_swap, neg_inv_Gamma_neg_eq hα0]; ring
  have hA_pos : 0 < A := by
    dsimp [A]
    exact div_pos hα0 (mul_pos (sq_pos_of_pos hlam) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)))
  have h_err_bd : ∀ᶠ t : ℝ in atTop,
      |t ^ (1 + α) * kernelK α T t lam -
          t ^ (1 + α) * ∫ τ in (0 : ℝ)..T, A * (t - τ) ^ (-(1 + α))| ≤
        T * K₀ * (t / (t - T)) ^ (1 + α) * (t - T) ^ (-α) := by
    filter_upwards [eventually_gt_atTop T] with t ht
    have ht0 : 0 < t := hT.trans ht
    rw [← eqn_forward_map_single hα0 hT ht lam]
    have hcont1 : ContinuousOn
        (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - τ) ^ α))
        (uIcc 0 T) :=
      (continuousOn_sub_rpow_uIcc hT.le ht (α - 1)).mul
        ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
          (continuousOn_const.mul (continuousOn_sub_rpow_uIcc hT.le ht α)))
    have hcont2 : ContinuousOn (fun τ : ℝ ↦ A * (t - τ) ^ (-(1 + α))) (uIcc 0 T) :=
      continuousOn_const.mul (continuousOn_sub_rpow_uIcc hT.le ht (-(1 + α)))
    rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 (1 + α)),
      ← intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable]
    have hint_le :
        |∫ τ in (0 : ℝ)..T,
            ((t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - τ) ^ α) -
              A * (t - τ) ^ (-(1 + α)))| ≤
          ∫ τ in (0 : ℝ)..T, K₀ * (t - T) ^ (-(1 + 2 * α)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans ?_
      refine intervalIntegral.integral_mono_on hT.le
        (hcont1.sub hcont2).abs.intervalIntegrable intervalIntegrable_const fun τ hτ ↦ ?_
      have h1 := hbd (t - τ) (sub_pos.mpr (lt_of_le_of_lt hτ.2 ht))
      rw [hA_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht) (by linarith [hτ.2]) (by linarith)) hK₀.le)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hpow_split : t ^ (1 + α) * (t - T) ^ (-(1 + 2 * α)) =
        (t / (t - T)) ^ (1 + α) * (t - T) ^ (-α) := by
      have htT : 0 < t - T := sub_pos.mpr ht
      rw [Real.div_rpow ht0.le htT.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg htT.le,
        ← Real.rpow_add htT]
      congr 2; ring
    calc t ^ (1 + α) * |∫ τ in (0 : ℝ)..T,
            ((t - τ) ^ (α - 1) * Real.mittagLeffler α α (-lam * (t - τ) ^ α) -
              A * (t - τ) ^ (-(1 + α)))|
        ≤ t ^ (1 + α) * (T * (K₀ * (t - T) ^ (-(1 + 2 * α)))) :=
          mul_le_mul_of_nonneg_left hint_le (Real.rpow_pos_of_pos ht0 _).le
      _ = T * K₀ * (t ^ (1 + α) * (t - T) ^ (-(1 + 2 * α))) := by ring
      _ = T * K₀ * (t / (t - T)) ^ (1 + α) * (t - T) ^ (-α) := by rw [hpow_split]; ring
  have h_ratio : Tendsto (fun t : ℝ ↦ t / (t - T)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ 1 - T / t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hinv
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hinv one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop T] with t ht
    have ht0 : t ≠ 0 := (hT.trans ht).ne'
    have htT : t - T ≠ 0 := (sub_pos.mpr ht).ne'
    dsimp only [Pi.div_apply]; field_simp [ht0, htT]
  have h_ratio_pow : Tendsto (fun t : ℝ ↦ (t / (t - T)) ^ (1 + α)) atTop (𝓝 1) := by
    simpa [Real.one_rpow] using h_ratio.rpow_const (Or.inl one_ne_zero)
  have h_err_rhs_zero :
      Tendsto (fun t : ℝ ↦ T * K₀ * (t / (t - T)) ^ (1 + α) * (t - T) ^ (-α)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_id.atTop_add (tendsto_const_nhds (x := -T))
    simpa using (tendsto_const_nhds.mul h_ratio_pow).mul ((tendsto_rpow_neg_atTop hα0).comp hsub)
  have h_err_zero : Tendsto (fun t : ℝ ↦
      t ^ (1 + α) * kernelK α T t lam -
        t ^ (1 + α) * ∫ τ in (0 : ℝ)..T, A * (t - τ) ^ (-(1 + α))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (h_err_rhs_zero.neg.trans (by simp)) h_err_rhs_zero
      (h_err_bd.mono fun _ h ↦ neg_le_of_abs_le h) (h_err_bd.mono fun _ h ↦ le_of_abs_le h)
  have h_main_lo : ∀ᶠ t : ℝ in atTop,
      A * T ≤ t ^ (1 + α) * ∫ τ in (0 : ℝ)..T, A * (t - τ) ^ (-(1 + α)) := by
    filter_upwards [eventually_gt_atTop T] with t ht
    have ht0 : 0 < t := hT.trans ht
    rw [← intervalIntegral.integral_const_mul]
    have hcont : ContinuousOn (fun τ : ℝ ↦ t ^ (1 + α) * (A * (t - τ) ^ (-(1 + α))))
        (uIcc 0 T) :=
      continuousOn_const.mul (continuousOn_const.mul (continuousOn_sub_rpow_uIcc hT.le ht _))
    have hle := intervalIntegral.integral_mono_on hT.le (intervalIntegrable_const (μ := volume))
      hcont.intervalIntegrable fun τ hτ ↦ by
        have h1 : t ^ (-(1 + α)) ≤ (t - τ) ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (lt_of_le_of_lt hτ.2 ht))
            (by linarith [hτ.1]) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos ht0 (1 + α)).le
        rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero] at h2
        calc A ≤ A * (t ^ (1 + α) * (t - τ) ^ (-(1 + α))) := le_mul_of_one_le_right hA_pos.le h2
          _ = t ^ (1 + α) * (A * (t - τ) ^ (-(1 + α))) := by ring
    simpa [sub_zero, smul_eq_mul, mul_comm T A] using hle
  have h_main_hi : ∀ᶠ t : ℝ in atTop,
      t ^ (1 + α) * ∫ τ in (0 : ℝ)..T, A * (t - τ) ^ (-(1 + α)) ≤
        A * T * (t / (t - T)) ^ (1 + α) := by
    filter_upwards [eventually_gt_atTop T] with t ht
    have ht0 : 0 < t := hT.trans ht
    have htT : 0 < t - T := sub_pos.mpr ht
    rw [← intervalIntegral.integral_const_mul]
    have hcont : ContinuousOn (fun τ : ℝ ↦ t ^ (1 + α) * (A * (t - τ) ^ (-(1 + α))))
        (uIcc 0 T) :=
      continuousOn_const.mul (continuousOn_const.mul (continuousOn_sub_rpow_uIcc hT.le ht _))
    have hle := intervalIntegral.integral_mono_on hT.le hcont.intervalIntegrable
      (intervalIntegrable_const (μ := volume)) fun τ hτ ↦ by
        have h1 : (t - τ) ^ (-(1 + α)) ≤ (t - T) ^ (-(1 + α)) :=
          Real.rpow_le_rpow_of_nonpos htT (by linarith [hτ.2]) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos ht0 (1 + α)).le
        have hpow : t ^ (1 + α) * (t - T) ^ (-(1 + α)) = (t / (t - T)) ^ (1 + α) := by
          rw [Real.div_rpow ht0.le htT.le, div_eq_mul_inv, Real.rpow_neg htT.le]
        rw [hpow] at h2
        calc t ^ (1 + α) * (A * (t - τ) ^ (-(1 + α)))
            = A * (t ^ (1 + α) * (t - τ) ^ (-(1 + α))) := by ring
          _ ≤ A * (t / (t - T)) ^ (1 + α) := mul_le_mul_of_nonneg_left h2 hA_pos.le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle.trans_eq (by ring)
  have h_main : Tendsto (fun t : ℝ ↦
      t ^ (1 + α) * ∫ τ in (0 : ℝ)..T, A * (t - τ) ^ (-(1 + α))) atTop (𝓝 (A * T)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.mul h_ratio_pow) h_main_lo h_main_hi
  have h_lim : Tendsto (fun t : ℝ ↦ t ^ (1 + α) * kernelK α T t lam) atTop (𝓝 (0 + A * T)) := by
    simpa only [sub_add_cancel] using h_err_zero.add h_main
  rw [zero_add] at h_lim
  simpa [A, div_mul_eq_mul_div, mul_comm α T] using h_lim

/-- Sharp polynomial decay rate $K_\alpha(t, \lambda) = O(t^{-(1 + \alpha)})$ as $t \to \infty$
for $0 < \alpha < 1$, $T > 0$, and $\lambda > 0$. -/
theorem kernelK_isBigO_inv_rpow {α T lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (hlam : 0 < lam) :
    (fun t : ℝ ↦ kernelK α T t lam) =O[atTop] fun t : ℝ ↦ t ^ (-(1 + α)) := by
  have h1 := (tendsto_rpow_mul_kernelK hα0 hα1 hT hlam).isBigO_one ℝ
  have h2 := (isBigO_refl (fun t : ℝ ↦ t ^ (-(1 + α))) atTop).mul h1
  refine h2.congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Disproof of $O(t^{-2})$ decay for $K_\alpha(t, \lambda)$: for every $0 < \alpha < 1$,
$T > 0$, and $\lambda > 0$, the step-forcing kernel $K_\alpha(t, \lambda)$ does not decay as
$O(t^{-2})$ because $t^{1+\alpha} K_\alpha(t, \lambda)$ converges to a strictly positive limit
while $1 + \alpha < 2$. -/
theorem not_kernelK_isBigO_inv_sq {α T lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 < T) (hlam : 0 < lam) :
    ¬ ((fun t : ℝ ↦ kernelK α T t lam) =O[atTop] fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
  intro hO
  have hmul : (fun t : ℝ ↦ t ^ (1 + α) * kernelK α T t lam) =O[atTop]
      fun t : ℝ ↦ t ^ (1 + α) * t ^ (-2 : ℝ) :=
    (isBigO_refl (fun t : ℝ ↦ t ^ (1 + α)) atTop).mul hO
  have hcongr : (fun t : ℝ ↦ t ^ (1 + α) * t ^ (-2 : ℝ)) =ᶠ[atTop] fun t : ℝ ↦ t ^ (α - 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1; ring
  have hO' := hmul.congr' EventuallyEq.rfl hcongr
  have htend0 : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) atTop (𝓝 0) := by
    simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hα1)
  have hzero : Tendsto (fun t : ℝ ↦ t ^ (1 + α) * kernelK α T t lam) atTop (𝓝 0) :=
    hO'.trans_tendsto htend0
  have hpos := kernelK_asymp_const_pos hα0 hα1 hT hlam
  have heq := tendsto_nhds_unique (tendsto_rpow_mul_kernelK hα0 hα1 hT hlam) hzero
  linarith

/-! ### 4. Delta-Forcing Kernel and Disproof of Literal Asymptotic -/

/-- Equation (26) (`pot_paper.tex:671-675`): delta-forcing modal kernel
$\tilde t^{\alpha - 1} E_{\alpha,\alpha}(-\lambda \tilde t^\alpha)$. -/
noncomputable def deltaKernel (α lam ttilde : ℝ) : ℝ :=
  ttilde ^ (α - 1) * Real.mittagLeffler α α (-lam * ttilde ^ α)

/-- Definitional unfolding of `deltaKernel`. -/
theorem deltaKernel_def :
    deltaKernel = fun α lam ttilde ↦
      ttilde ^ (α - 1) * Real.mittagLeffler α α (-lam * ttilde ^ α) := by
  rfl

/-- Fully applied unfolding of `deltaKernel`. -/
@[simp]
theorem deltaKernel_apply (α lam ttilde : ℝ) :
    deltaKernel α lam ttilde =
      ttilde ^ (α - 1) * Real.mittagLeffler α α (-lam * ttilde ^ α) := by
  rfl

/-- Narrow-step limit connecting normalized step forcing $K_\alpha(\tilde t + \varepsilon, \lambda)
/ \varepsilon$ to the delta-forcing kernel as the support width $\varepsilon \to 0^+$. -/
theorem tendsto_kernelK_div_width {α lam ttilde : ℝ} (hα : 0 < α) (ht : 0 < ttilde) :
    Tendsto (fun ε : ℝ ↦ kernelK α ε (ttilde + ε) lam / ε) (𝓝[>] 0)
      (𝓝 (deltaKernel α lam ttilde)) := by
  let f : ℝ → ℝ := fun s ↦ s ^ α * Real.mittagLeffler α (α + 1) (-lam * s ^ α)
  have hrec := eqn_ML_recur2_real hα (α + 1) (-lam) ht
  rw [show (α + 1 : ℝ) - 1 = α by ring, show (α + 1 : ℝ) - 2 = α - 1 by ring] at hrec
  have hder : HasDerivAt f (deltaKernel α lam ttilde) ttilde := by
    simpa [f, deltaKernel_apply] using hrec
  have hsl := hasDerivAt_iff_tendsto_slope.mp hder
  have hlim : Tendsto (fun ε : ℝ ↦ (f (ttilde + ε) - f ttilde) / ε) (𝓝[≠] 0)
      (𝓝 (deltaKernel α lam ttilde)) := by
    have hcomp : Tendsto (fun ε : ℝ ↦ ttilde + ε) (𝓝[≠] 0) (𝓝[≠] ttilde) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds |>.trans
          (by rw [add_zero]),
        eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ ({0}ᶜ : Set ℝ)) ↦ by simp_all⟩
    refine (hsl.comp hcomp).congr fun ε ↦ ?_
    simp [slope_def_field, f]
  have hsub : Tendsto (fun ε : ℝ ↦ (f (ttilde + ε) - f ttilde) / ε) (𝓝[>] 0)
      (𝓝 (deltaKernel α lam ttilde)) :=
    hlim.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) from fun _ h ↦ h.ne'))
  refine hsub.congr fun ε ↦ ?_
  simp [f, kernelK_apply]

/-- Sharp large-$\tilde t$ asymptotic of the delta-forcing kernel: for $0 < \alpha < 1$ and
$\lambda > 0$,
$\tilde t^{\alpha - 1} E_{\alpha,\alpha}(-\lambda \tilde t^\alpha) =
-\frac{1}{\lambda^2 \Gamma(-\alpha)} \tilde t^{-1-\alpha} + O(\tilde t^{-1-2\alpha})$
with strictly positive leading coefficient $-\frac{1}{\lambda^2 \Gamma(-\alpha)} > 0$. -/
theorem deltaKernel_asymptotic {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    ((fun t : ℝ ↦ deltaKernel α lam t -
          (-1 / (lam ^ 2 * Real.Gamma (-α))) * t ^ (-(1 + α))) =O[atTop]
        fun t : ℝ ↦ t ^ (-(1 + 2 * α))) ∧
      0 < -1 / (lam ^ 2 * Real.Gamma (-α)) := by
  obtain ⟨K₀, hK₀, hbd⟩ := exists_deltaKernel_asymp_bound hα0 hα1 hlam
  refine ⟨IsBigO.of_bound K₀ ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [deltaKernel_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht _)]
    exact hbd t ht
  · have hneg : Real.Gamma (-α) < 0 := Gamma_neg_lt_zero hα0 hα1
    exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (sq_pos_of_pos hlam) hneg)

/-- Refutation of the sign-and-scale asymptotic formula
$\Gamma(-\alpha)^{-1} \tilde t^{-1-\alpha} + O(\tilde t^{-1-2\alpha})$ for the delta-forcing
kernel: for every $0 < \alpha < 1$ and $\lambda > 0$, the remainder fails to be
$O(\tilde t^{-1-2\alpha})$ (wrong sign even at $\lambda = 1$ and missing factor
$\lambda^{-2}$). -/
theorem not_eqn_delta_asymptotic_literal {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    ¬ ((fun t : ℝ ↦ deltaKernel α lam t - (Real.Gamma (-α))⁻¹ * t ^ (-(1 + α))) =O[atTop]
        fun t : ℝ ↦ t ^ (-(1 + 2 * α))) := by
  intro hlit
  obtain ⟨hrep, hc1_pos⟩ := deltaKernel_asymptotic hα0 hα1 hlam
  let c₁ : ℝ := -1 / (lam ^ 2 * Real.Gamma (-α))
  let c₂ : ℝ := (Real.Gamma (-α))⁻¹
  have hc₂_neg : c₂ < 0 := inv_lt_zero.mpr (Gamma_neg_lt_zero hα0 hα1)
  have hdiff_pos : 0 < c₁ - c₂ := sub_pos.mpr (hc₂_neg.trans hc1_pos)
  have hdiffO : (fun t : ℝ ↦ (c₁ - c₂) * t ^ (-(1 + α))) =O[atTop]
      fun t : ℝ ↦ t ^ (-(1 + 2 * α)) := by
    refine (hlit.sub hrep).congr_left fun t ↦ ?_
    dsimp [c₁, c₂]
    ring
  have hmul : (fun t : ℝ ↦ t ^ (1 + α) * ((c₁ - c₂) * t ^ (-(1 + α)))) =O[atTop]
      fun t : ℝ ↦ t ^ (1 + α) * t ^ (-(1 + 2 * α)) :=
    (isBigO_refl (fun t : ℝ ↦ t ^ (1 + α)) atTop).mul hdiffO
  have hcongrL : (fun t : ℝ ↦ t ^ (1 + α) * ((c₁ - c₂) * t ^ (-(1 + α)))) =ᶠ[atTop]
      fun _ : ℝ ↦ c₁ - c₂ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    calc t ^ (1 + α) * ((c₁ - c₂) * t ^ (-(1 + α)))
        = (c₁ - c₂) * (t ^ (1 + α) * t ^ (-(1 + α))) := by ring
      _ = (c₁ - c₂) * t ^ ((1 + α) + -(1 + α)) := by rw [← Real.rpow_add ht]
      _ = c₁ - c₂ := by simp
  have hcongrR : (fun t : ℝ ↦ t ^ (1 + α) * t ^ (-(1 + 2 * α))) =ᶠ[atTop]
      fun t : ℝ ↦ t ^ (-α) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht]
    congr 1; ring
  have hO' := hmul.congr' hcongrL hcongrR
  have hzero : Tendsto (fun _ : ℝ ↦ c₁ - c₂) atTop (𝓝 0) :=
    hO'.trans_tendsto (tendsto_rpow_neg_atTop hα0)
  have hce : c₁ - c₂ = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
  linarith

/-! ### 5. Jacobian Entry Derivative Disproof and Repair -/

/-- Equation (27) (`pot_paper.tex:718-724`): repaired derivative of
$\lambda \mapsto E_{\alpha,\alpha+1}(-\lambda s^\alpha)$ for $\alpha > 0$, $s \in \mathbb{R}$,
and $\lambda \ne 0$: $\frac{\partial}{\partial \lambda} E_{\alpha,\alpha+1}(-\lambda s^\alpha) =
\frac{1}{\alpha \lambda} \bigl(E_{\alpha,\alpha}(-\lambda s^\alpha) -
\alpha E_{\alpha,\alpha+1}(-\lambda s^\alpha)\bigr)$. -/
theorem eqn_lambda_residue_delta_deriv_repaired {α s lam : ℝ} (hα : 0 < α) (hlam : lam ≠ 0) :
    HasDerivAt (fun lam' : ℝ ↦ Real.mittagLeffler α (α + 1) (-lam' * s ^ α))
      (1 / (α * lam) * (Real.mittagLeffler α α (-lam * s ^ α) -
        α * Real.mittagLeffler α (α + 1) (-lam * s ^ α))) lam := by
  have hc := eqn_ML_recur3_repaired (α := (α : ℂ)) (β := ((α + 1 : ℝ) : ℂ))
    (by simpa using hα) (-(s ^ α)) (Complex.ofReal_ne_zero.mpr hlam)
  have hr := hc.real_of_complex
  have hfun : (fun x : ℝ ↦
      (Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ) ((-(s ^ α) : ℝ) * (x : ℂ))).re) =
      fun x : ℝ ↦ Real.mittagLeffler α (α + 1) (-x * s ^ α) := by
    ext x
    rw [Real.mittagLeffler_def]
    congr 2; push_cast; ring
  have hderiv_eq :
      (1 / ((α : ℂ) * (lam : ℂ)) *
          (Complex.mittagLeffler (α : ℂ) (((α + 1 : ℝ) : ℂ) - 1) ((-(s ^ α) : ℝ) * (lam : ℂ)) -
            (((α + 1 : ℝ) : ℂ) - 1) *
              Complex.mittagLeffler (α : ℂ) ((α + 1 : ℝ) : ℂ)
                ((-(s ^ α) : ℝ) * (lam : ℂ)))).re =
        1 / (α * lam) * (Real.mittagLeffler α α (-lam * s ^ α) -
          α * Real.mittagLeffler α (α + 1) (-lam * s ^ α)) := by
    have h1 : (((α + 1 : ℝ) : ℂ) - 1) = (α : ℂ) := by push_cast; ring
    have h2 : ((-(s ^ α) : ℝ) : ℂ) * (lam : ℂ) = ((-lam * s ^ α : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, ← Complex.ofReal_mittagLeffler, ← Complex.ofReal_mittagLeffler]
    norm_cast
  rw [hfun, hderiv_eq] at hr
  exact hr

/-- Counterexample refuting the derivative formula with spurious numerator $s^\alpha$ and
reversed sign: at $\alpha = 1$, $s = 2$, $\lambda = 1$, the true derivative is
$\frac{3}{2}\mathrm{e}^{-2} - \frac{1}{2} < 0$, whereas the claimed formula gives
$1 - 3\mathrm{e}^{-2} > 0$. -/
theorem not_eqn_lambda_residue_delta_deriv :
    ¬ (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ s > 0, ∀ lam > 0,
      deriv (fun lam' : ℝ ↦ Real.mittagLeffler α (α + 1) (-lam' * s ^ α)) lam =
        s ^ α / (α * lam) *
          (α * Real.mittagLeffler α (α + 1) (-lam * s ^ α) -
            Real.mittagLeffler α α (-lam * s ^ α))) := by
  intro h
  have h1 := h 1 zero_lt_one le_rfl 2 zero_lt_two 1 zero_lt_one
  have hd := eqn_lambda_residue_delta_deriv_repaired (s := 2) zero_lt_one one_ne_zero
  rw [hd.deriv] at h1
  norm_num at h1
  have hml2 : Real.mittagLeffler 1 2 (-2) = (1 - Real.exp (-2)) / 2 := by
    have hm := Real.mul_mittagLeffler_one_two (-2)
    linarith
  rw [hml2] at h1
  have hexp_neg2 : 3 * Real.exp (-2) = 1 := by linarith
  have hexp_ge5 : (5 : ℝ) ≤ Real.exp 2 :=
    calc (5 : ℝ) = ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (i.factorial : ℝ) := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
      _ ≤ Real.exp 2 := Real.sum_le_exp_of_nonneg zero_le_two 3
  have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-2 : ℝ)]

/-! ### 6. Section 5 Linearized Sensitivity IBVP and Frozen Jacobian Matrix -/

/-- Equation (29) (`pot_paper.tex:806-813`): classical solution predicate for the linearized
potential sensitivity IBVP on $(0, 1) \times (0, \infty)$:
$D_t^\alpha v - v_{xx} + q(x) v = -\delta q(x)\,u(x, t)$ with $v(0, t) = v(1, t) = 0$ and
$v(x, 0) = 0$. -/
def IsLinearizedSensitivitySol (α : ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (dq : ℝ → ℝ)
    (v v_x v_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1)) ∧
  (∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun y ↦ v y t) (v_x x t) (Icc 0 1) x) ∧
  (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ v_x y t) (v_xx x t) x) ∧
  (∀ x ∈ Icc (0 : ℝ) 1, v x 0 = 0 ∧ ContinuousOn (fun s ↦ v x s) (Ici 0)) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    if α < 1 then
      RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun s ↦ v x s) t ∧
      caputoDeriv α 0 (fun s ↦ v x s) t - v_xx x t + q x * v x t = -dq x * u x t
    else
      HasDerivAt (fun s ↦ v x s) (v_xx x t - q x * v x t - dq x * u x t) t) ∧
  (∀ t > 0, v 0 t = 0 ∧ v 1 t = 0)

/-- Unfolding characterization of `IsLinearizedSensitivitySol`. -/
theorem isLinearizedSensitivitySol_iff (α : ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (dq : ℝ → ℝ)
    (v v_x v_xx : ℝ → ℝ → ℝ) :
    IsLinearizedSensitivitySol α q u dq v v_x v_xx ↔
      (∀ t > 0, ContinuousOn (fun x ↦ v x t) (Icc 0 1)) ∧
      (∀ t > 0, ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun y ↦ v y t) (v_x x t) (Icc 0 1) x) ∧
      (∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y ↦ v_x y t) (v_xx x t) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, v x 0 = 0 ∧ ContinuousOn (fun s ↦ v x s) (Ici 0)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ t > 0,
        DifferentiableAt ℝ (fun s ↦ v x s) t ∧
        if α < 1 then
          RiemannLiouvilleIntegrable (1 - α) 0 (deriv fun s ↦ v x s) t ∧
          caputoDeriv α 0 (fun s ↦ v x s) t - v_xx x t + q x * v x t = -dq x * u x t
        else
          HasDerivAt (fun s ↦ v x s) (v_xx x t - q x * v x t - dq x * u x t) t) ∧
      (∀ t > 0, v 0 t = 0 ∧ v 1 t = 0) :=
  Iff.rfl

/-- Zero sensitivity data solves `IsLinearizedSensitivitySol` with zero solution. -/
theorem IsLinearizedSensitivitySol.zero (α : ℝ) (q : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsLinearizedSensitivitySol α q u 0 0 0 0 := by
  rw [isLinearizedSensitivitySol_iff]
  refine ⟨fun _ _ ↦ continuousOn_const, fun _ _ x _ ↦ hasDerivWithinAt_const x _ 0,
    fun _ _ x _ ↦ hasDerivAt_const x 0, fun _ _ ↦ ⟨rfl, continuousOn_const⟩,
    fun x _ t _ ↦ ⟨differentiableAt_const (0 : ℝ), ?_⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩
  split_ifs
  · refine ⟨?_, ?_⟩
    · have hd : deriv (fun s : ℝ ↦ (0 : ℝ → ℝ → ℝ) x s) = 0 := by ext s; simp
      rw [hd]
      exact riemannLiouvilleIntegrable_zero (1 - α) 0 t
    · simp [caputoDeriv_def, riemannLiouvilleIntegral_def]
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- Linearity of `IsLinearizedSensitivitySol` under addition of potential perturbations $\delta q$.
-/
theorem IsLinearizedSensitivitySol.add {α : ℝ} {q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {dq₁ dq₂ : ℝ → ℝ} {v₁ v₁_x v₁_xx v₂ v₂_x v₂_xx : ℝ → ℝ → ℝ}
    (h₁ : IsLinearizedSensitivitySol α q u dq₁ v₁ v₁_x v₁_xx)
    (h₂ : IsLinearizedSensitivitySol α q u dq₂ v₂ v₂_x v₂_xx) :
    IsLinearizedSensitivitySol α q u (dq₁ + dq₂) (v₁ + v₂) (v₁_x + v₂_x) (v₁_xx + v₂_xx) := by
  rw [isLinearizedSensitivitySol_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hc₁, hdx₁, hdxx₁, hi₁, hpde₁, hbc₁⟩
  rcases h₂ with ⟨hc₂, hdx₂, hdxx₂, hi₂, hpde₂, hbc₂⟩
  refine ⟨fun t ht ↦ (hc₁ t ht).add (hc₂ t ht),
    fun t ht x hx ↦ (hdx₁ t ht x hx).add (hdx₂ t ht x hx),
    fun t ht x hx ↦ (hdxx₁ t ht x hx).add (hdxx₂ t ht x hx),
    fun x hx ↦ ⟨by simp [(hi₁ x hx).1, (hi₂ x hx).1], (hi₁ x hx).2.add (hi₂ x hx).2⟩,
    fun x hx t ht ↦ ?_,
    fun t ht ↦ ⟨by simp [(hbc₁ t ht).1, (hbc₂ t ht).1], by simp [(hbc₁ t ht).2, (hbc₂ t ht).2]⟩⟩
  have hdiff₁ := (hpde₁ x hx t ht).1
  have hdiff₂ := (hpde₂ x hx t ht).1
  refine ⟨hdiff₁.add hdiff₂, ?_⟩
  split_ifs with hα
  · have hrl₁ := (hpde₁ x hx t ht).2
    have hrl₂ := (hpde₂ x hx t ht).2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h] at hrl₁ hrl₂
    have hder_eq : EqOn (deriv fun s ↦ (v₁ + v₂) x s)
        (deriv (fun s ↦ v₁ x s) + deriv (fun s ↦ v₂ x s)) (Ioo 0 t) := fun s hs ↦
      ((hpde₁ x hx s hs.1).1.hasDerivAt.add (hpde₂ x hx s hs.1).1.hasDerivAt).deriv
    refine ⟨?_, ?_⟩
    · have hadd : RiemannLiouvilleIntegrable (1 - α) 0
          (deriv (fun s ↦ v₁ x s) + deriv (fun s ↦ v₂ x s)) t := hrl₁.1.add hrl₂.1
      rw [riemannLiouvilleIntegrable_iff] at hadd ⊢
      exact hadd.congr_fun (fun s hs ↦ by rw [hder_eq hs]) measurableSet_Ioo
    · have hcap : caputoDeriv α 0 (fun s ↦ (v₁ + v₂) x s) t =
          caputoDeriv α 0 (fun s ↦ v₁ x s) t + caputoDeriv α 0 (fun s ↦ v₂ x s) t := by
        rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hder_eq,
          riemannLiouvilleIntegral_add hrl₁.1 hrl₂.1]
        rfl
      rw [hcap]
      simp only [Pi.add_apply]
      linear_combination hrl₁.2 + hrl₂.2
  · have ht₁ := (hpde₁ x hx t ht).2
    have ht₂ := (hpde₂ x hx t ht).2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα] at ht₁ ht₂
    refine (ht₁.add ht₂).congr_deriv ?_
    simp only [Pi.add_apply]
    ring

/-- Linearity of `IsLinearizedSensitivitySol` under scalar multiplication of perturbations
$\delta q$. -/
theorem IsLinearizedSensitivitySol.smul {α : ℝ} {q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (c : ℝ) {dq : ℝ → ℝ} {v v_x v_xx : ℝ → ℝ → ℝ}
    (h : IsLinearizedSensitivitySol α q u dq v v_x v_xx) :
    IsLinearizedSensitivitySol α q u (c • dq) (c • v) (c • v_x) (c • v_xx) := by
  rw [isLinearizedSensitivitySol_iff] at h ⊢
  rcases h with ⟨hc, hdx, hdxx, hi, hpde, hbc⟩
  refine ⟨fun t ht ↦ (hc t ht).const_smul c,
    fun t ht x hx ↦ (hdx t ht x hx).const_smul c,
    fun t ht x hx ↦ (hdxx t ht x hx).const_smul c,
    fun x hx ↦ ⟨by simp [(hi x hx).1], (hi x hx).2.const_smul c⟩,
    fun x hx t ht ↦ ?_,
    fun t ht ↦ ⟨by simp [(hbc t ht).1], by simp [(hbc t ht).2]⟩⟩
  refine ⟨(hpde x hx t ht).1.const_smul c, ?_⟩
  split_ifs with hα
  · have hrl := (hpde x hx t ht).2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h] at hrl
    have hder_eq : EqOn (deriv fun s ↦ (c • v) x s) (c • deriv fun s ↦ v x s) (Ioo 0 t) :=
      fun s hs ↦ ((hpde x hx s hs.1).1.hasDerivAt.const_smul c).deriv
    refine ⟨?_, ?_⟩
    · have hsmul : RiemannLiouvilleIntegrable (1 - α) 0 (c • deriv fun s ↦ v x s) t :=
        hrl.1.smul c
      rw [riemannLiouvilleIntegrable_iff] at hsmul ⊢
      exact hsmul.congr_fun (fun s hs ↦ by rw [hder_eq hs]) measurableSet_Ioo
    · have hcap : caputoDeriv α 0 (fun s ↦ (c • v) x s) t =
          c * caputoDeriv α 0 (fun s ↦ v x s) t := by
        rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hder_eq,
          riemannLiouvilleIntegral_const_smul, smul_eq_mul]
        rfl
      rw [hcap]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination c * hrl.2
  · have ht1 := (hpde x hx t ht).2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα] at ht1
    refine (ht1.const_smul c).congr_deriv ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private noncomputable def sineSensTime (t : ℝ) : ℝ :=
  (Real.mittagLefflerOne (1 / 2) (-Real.pi ^ 2 * t ^ (1 / 2 : ℝ)) - 1) / Real.pi ^ 2

private lemma sineSensTime_zero : sineSensTime 0 = 0 := by
  simp [sineSensTime]

private lemma continuousOn_sineSensTime : ContinuousOn sineSensTime (Ici 0) :=
  (((Real.contDiff_mittagLefflerOne (by norm_num)).continuous.comp_continuousOn
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))).sub
    continuousOn_const).div_const _

private lemma hasDerivAt_sineSensTime {t : ℝ} (ht : 0 < t) :
    HasDerivAt sineSensTime
      (-t ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2) (-Real.pi ^ 2 * t ^ (1 / 2 : ℝ)))
      t := by
  have hd := ((Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
    (-Real.pi ^ 2) ht).sub_const 1).div_const (Real.pi ^ 2)
  refine hd.congr_deriv ?_
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  field_simp [hpi]

private lemma integrableOn_rpow_neg_half_mul_rpow_neg_half {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) (Ioo 0 t) := by
  have hcov : Ioo 0 t ⊆ Ioo 0 (2 * t / 3) ∪ Ioo (t / 3) t := fun s hs ↦ by
    rcases lt_or_ge s (2 * t / 3) with hlt | hge
    · exact Or.inl ⟨hs.1, hlt⟩
    · exact Or.inr ⟨by linarith, hs.2⟩
  have hmeas_all : AEStronglyMeasurable
      (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ))) (volume.restrict (Ioo 0 t)) :=
    (((measurable_const.sub measurable_id).pow_const _).mul
      (measurable_id.pow_const _)).aestronglyMeasurable
  have hleft : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
      (Ioo 0 (2 * t / 3)) := by
    have hbase : IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) (Ioo 0 (2 * t / 3)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    refine (hbase.const_mul ((t / 3) ^ (-(1 / 2 : ℝ)))).mono'
      (hmeas_all.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right (by linarith)) le_rfl))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hbd1 : (t - s) ^ (-(1 / 2 : ℝ)) ≤ (t / 3) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hs.2]) (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.2]) _),
      abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
    exact mul_le_mul_of_nonneg_right hbd1 (Real.rpow_pos_of_pos hs.1 _).le
  have hright : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)))
      (Ioo (t / 3) t) := by
    have hbase : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Ioo (t / 3) t) := by
      rw [show (-(1 / 2 : ℝ)) = 1 / 2 - 1 by norm_num]
      exact (Real.integrableOn_sub_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) t).mono_set
        (Ioo_subset_Ioo_left (by positivity : (0 : ℝ) ≤ t / 3))
    refine (hbase.const_mul ((t / 3) ^ (-(1 / 2 : ℝ)))).mono'
      (hmeas_all.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left (by positivity)) le_rfl))
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hbd1 : s ^ (-(1 / 2 : ℝ)) ≤ (t / 3) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hs.1.le (by norm_num)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hs.1]) _), mul_comm ((t / 3) ^ _)]
    exact mul_le_mul_of_nonneg_left hbd1 (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
  exact (hleft.union hright).mono_set hcov

/-- Joint non-vacuity witness for `IsLinearizedSensitivitySol` on $\alpha = 1/2$, $q = 0$,
$u(x, t) = \sin(\pi x)$, $\delta q \equiv 1$, and
$v(x, t) = \frac{E_{1/2}(-\pi^2 t^{1/2}) - 1}{\pi^2}\sin(\pi x)$, demonstrating nontrivial
sensitivity data and non-vanishing response and flux. -/
theorem exists_nontrivial_linearizedSensitivitySol :
    ∃ (dq : ℝ → ℝ) (v v_x v_xx : ℝ → ℝ → ℝ),
      IsLinearizedSensitivitySol (1 / 2) 0 (fun x _ ↦ Real.sin (Real.pi * x)) dq v v_x v_xx ∧
        dq ≠ 0 ∧ ∃ t > 0, v (1 / 2) t ≠ 0 ∧ v_x 1 t ≠ 0 := by
  let u : ℝ → ℝ → ℝ := fun x _ ↦ Real.sin (Real.pi * x)
  let dq : ℝ → ℝ := fun _ ↦ 1
  let v : ℝ → ℝ → ℝ := fun x t ↦ sineSensTime t * Real.sin (Real.pi * x)
  let v_x : ℝ → ℝ → ℝ := fun x t ↦ Real.pi * sineSensTime t * Real.cos (Real.pi * x)
  let v_xx : ℝ → ℝ → ℝ := fun x t ↦ -(Real.pi ^ 2) * sineSensTime t * Real.sin (Real.pi * x)
  refine ⟨dq, v, v_x, v_xx, ?_, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  · rw [isLinearizedSensitivitySol_iff]
    refine ⟨fun t _ ↦ (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn,
      fun t _ x _ ↦ ?_,
      fun t _ x _ ↦ ?_,
      fun x _ ↦ ⟨by simp [v, sineSensTime_zero],
        continuousOn_sineSensTime.mul continuousOn_const⟩,
      fun x _ t ht ↦ ?_,
      fun t _ ↦ ⟨by simp [v], by simp [v, Real.sin_pi]⟩⟩
    · have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact ((((Real.hasDerivAt_sin (Real.pi * x)).comp x hlin).const_mul
        (sineSensTime t)).congr_deriv (by dsimp [v_x]; ring)).hasDerivWithinAt
    · have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact ((Real.hasDerivAt_cos (Real.pi * x)).comp x hlin).const_mul
        (Real.pi * sineSensTime t) |>.congr_deriv (by dsimp [v_xx]; ring)
    · have hdt : HasDerivAt (fun s : ℝ ↦ v x s)
          ((-t ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2)
              (-Real.pi ^ 2 * t ^ (1 / 2 : ℝ))) * Real.sin (Real.pi * x)) t :=
        (hasDerivAt_sineSensTime ht).mul_const _
      refine ⟨hdt.differentiableAt, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (1 / 2 : ℝ) < 1) h]
      obtain ⟨C, hC, hML⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) (1 / 2)
      have hrl : RiemannLiouvilleIntegrable ((1 : ℝ) - 1 / 2) 0 (deriv fun s ↦ v x s) t := by
        rw [riemannLiouvilleIntegrable_iff]
        have hmeas : AEStronglyMeasurable
            (fun s : ℝ ↦ ((t - s) ^ ((1 : ℝ) - 1 / 2 - 1) / Real.Gamma ((1 : ℝ) - 1 / 2)) •
              deriv (fun r ↦ v x r) s) (volume.restrict (Ioo 0 t)) :=
          ((((measurable_const.sub measurable_id).pow_const _).div_const _).smul
            (measurable_deriv _)).aestronglyMeasurable
        refine ((integrableOn_rpow_neg_half_mul_rpow_neg_half ht).const_mul
          (C * |Real.sin (Real.pi * x)| / Real.Gamma (1 / 2))).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hder_s : deriv (fun r ↦ v x r) s =
            (-s ^ (-(1 / 2 : ℝ)) * Real.mittagLeffler (1 / 2) (1 / 2)
              (-Real.pi ^ 2 * s ^ (1 / 2 : ℝ))) * Real.sin (Real.pi * x) :=
          ((hasDerivAt_sineSensTime hs.1).mul_const (Real.sin (Real.pi * x))).deriv
        have hml_s := (hML (Real.pi ^ 2 * s ^ (1 / 2 : ℝ))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.1.le _))).trans
          (div_le_self hC.le (le_add_of_nonneg_right
            (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hs.1.le _))))
        rw [← neg_mul] at hml_s
        have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
        rw [hder_s, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG,
          abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        calc (t - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) *
              (s ^ (-(1 / 2 : ℝ)) *
                |Real.mittagLeffler (1 / 2) (1 / 2) (-Real.pi ^ 2 * s ^ (1 / 2 : ℝ))| *
                |Real.sin (Real.pi * x)|)
            ≤ (t - s) ^ (-(1 / 2 : ℝ)) / Real.Gamma (1 / 2) *
                (s ^ (-(1 / 2 : ℝ)) * C * |Real.sin (Real.pi * x)|) := by
              gcongr
              · exact div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le
              · exact Real.rpow_nonneg hs.1.le _
          _ = _ := by ring
      have hcap_time : caputoDeriv (1 / 2) 0 sineSensTime t =
          -Real.mittagLefflerOne (1 / 2) (-Real.pi ^ 2 * t ^ (1 / 2 : ℝ)) := by
        have hml_cap := caputoDeriv_mittagLefflerOne_mul_rpow
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (-Real.pi ^ 2) ht
        rw [sub_self, Real.rpow_zero, mul_one, show (1 / 2 : ℝ) + 1 - 1 / 2 = 1 by norm_num,
          ← Real.mittagLefflerOne_def] at hml_cap
        have hcongr : EqOn (deriv sineSensTime)
            ((Real.pi ^ 2)⁻¹ •
              deriv fun s ↦ Real.mittagLefflerOne (1 / 2) (-Real.pi ^ 2 * s ^ (1 / 2 : ℝ)))
            (Ioo 0 t) := fun s hs ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [(hasDerivAt_sineSensTime hs.1).deriv,
            (Real.hasDerivAt_mittagLefflerOne_mul_rpow (by norm_num : (0 : ℝ) < 1 / 2)
              (-Real.pi ^ 2) hs.1).deriv,
            show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
          have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
          field_simp [hpi]
        rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hcongr,
          riemannLiouvilleIntegral_const_smul, smul_eq_mul, ← caputoDeriv_def, hml_cap]
        have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
        field_simp [hpi]
      have hcap_v : caputoDeriv (1 / 2) 0 (fun s ↦ v x s) t =
          Real.sin (Real.pi * x) * caputoDeriv (1 / 2) 0 sineSensTime t := by
        have hcongr : EqOn (deriv fun s ↦ v x s) (Real.sin (Real.pi * x) • deriv sineSensTime)
            (Ioo 0 t) := fun s hs ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [((hasDerivAt_sineSensTime hs.1).mul_const (Real.sin (Real.pi * x))).deriv,
            (hasDerivAt_sineSensTime hs.1).deriv]
          ring
        rw [caputoDeriv_def, riemannLiouvilleIntegral_congr hcongr,
          riemannLiouvilleIntegral_const_smul, smul_eq_mul, ← caputoDeriv_def]
      refine ⟨hrl, ?_⟩
      rw [hcap_v, hcap_time]
      dsimp [v, v_xx, dq, u, sineSensTime]
      have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
      field_simp [hpi]
      ring
  · obtain ⟨C, _, hML⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) 1
    let t₀ : ℝ := ((C + 1) / Real.pi ^ 2) ^ 2
    have ht₀ : 0 < t₀ := by dsimp [t₀]; positivity
    have ht₀_sqrt : t₀ ^ (1 / 2 : ℝ) = (C + 1) / Real.pi ^ 2 := by
      dsimp [t₀]
      rw [← Real.rpow_natCast ((C + 1) / Real.pi ^ 2) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hml_lt : Real.mittagLefflerOne (1 / 2) (-Real.pi ^ 2 * t₀ ^ (1 / 2 : ℝ)) < 1 := by
      have hξ : -Real.pi ^ 2 * t₀ ^ (1 / 2 : ℝ) = -(C + 1) := by
        rw [ht₀_sqrt]; field_simp [hpi]
      have hbd := hML (C + 1) (by positivity)
      rw [← Real.mittagLefflerOne_def, ← hξ] at hbd
      exact (le_abs_self _).trans_lt (hbd.trans_lt ((div_lt_one (by linarith)).mpr (by linarith)))
    have htime_ne : sineSensTime t₀ ≠ 0 := by
      rw [sineSensTime, div_ne_zero_iff]
      exact ⟨sub_ne_zero.mpr hml_lt.ne, hpi⟩
    refine ⟨t₀, ht₀, ?_, ?_⟩
    · dsimp [v]
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
      exact htime_ne
    · dsimp [v_x]
      rw [mul_one, Real.cos_pi]
      exact mul_ne_zero (mul_ne_zero Real.pi_ne_zero htime_ne) (by norm_num)

/-- Entry $(j, k)$ of the frozen sensitivity Jacobian matrix
$J_\alpha = (\mathcal{F}'[0].\psi_k(t_j))_{j, k}$. -/
def frozenJacobianEntry {M N : ℕ} (Flin : (ℝ → ℝ) → ℝ → ℝ) (ψ : Fin N → ℝ → ℝ)
    (t_pts : Fin M → ℝ) (j : Fin M) (k : Fin N) : ℝ :=
  Flin (ψ k) (t_pts j)

/-- Definitional unfolding of `frozenJacobianEntry`. -/
theorem frozenJacobianEntry_def {M N : ℕ} (Flin : (ℝ → ℝ) → ℝ → ℝ) (ψ : Fin N → ℝ → ℝ)
    (t_pts : Fin M → ℝ) :
    frozenJacobianEntry Flin ψ t_pts = fun j k ↦ Flin (ψ k) (t_pts j) := by
  rfl

/-- Fully applied unfolding of `frozenJacobianEntry`. -/
@[simp]
theorem frozenJacobianEntry_apply {M N : ℕ} (Flin : (ℝ → ℝ) → ℝ → ℝ) (ψ : Fin N → ℝ → ℝ)
    (t_pts : Fin M → ℝ) (j : Fin M) (k : Fin N) :
    frozenJacobianEntry Flin ψ t_pts j k = Flin (ψ k) (t_pts j) := by
  rfl

/-- When the linearized forward operator evaluates the negative right-endpoint boundary flux
$\mathcal{F}'[0].\delta q(t) = -v_x^{\delta q}(1, t)$ of sensitivity solutions `v_k`
corresponding to basis perturbations $\psi_k$, the $(j, k)$ entry of the frozen Jacobian equals
$-v_{k, x}(1, t_j)$. -/
theorem frozenJacobianEntry_eq_neg_flux {M N : ℕ} (v_x : (ℝ → ℝ) → ℝ → ℝ → ℝ)
    (ψ : Fin N → ℝ → ℝ) (t_pts : Fin M → ℝ) (j : Fin M) (k : Fin N) :
    frozenJacobianEntry (fun dq t ↦ -(v_x dq 1 t)) ψ t_pts j k = -(v_x (ψ k) 1 (t_pts j)) := by
  rw [frozenJacobianEntry_apply]

end Papers.arxiv_1811_05971
