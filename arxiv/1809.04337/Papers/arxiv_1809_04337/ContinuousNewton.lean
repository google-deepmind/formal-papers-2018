module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein,
   "Adaptive Newton-Type Schemes Based on Projections", arXiv:1809.04337v2,
   https://arxiv.org/abs/1809.04337. Original paper copyright (c) 2018 Mario Amrein,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_1809_04337.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Continuous Newton Flow, Asymptotic Limits, and Local Linearization

Formalization of Sections 1 and 2 and Remark 3.2 of Mario Amrein's *Adaptive Newton-Type
Schemes Based on Projections* (`arXiv:1809.04337v2`) over `Mathlib`, `TauCeti`, and
`Papers.arxiv_1809_04337.Defs`.

## Main declarations

- **Root equivalence and asymptotic limits**: `precondField_eq_zero_iff`,
  `continuousNewtonField_eq_zero_iff`, `tendsto_ode_eq_zero`,
  `tendsto_ode_precondField_apply_eq_zero`, `tendsto_eulerIter_eq_zero`,
  `tendsto_eulerIter_precondField_apply_eq_zero`.
- **Purely linear model**: `linearTargetField`, `linearTargetField_def`,
  `linearTargetField_apply`, `linearTargetField_self`, `linearTargetField_eq_zero_iff`,
  `continuousNewtonField_linearTargetField`, `linearModelSol`, `linearModelSol_def`,
  `linearModelSol_apply`, `linearModelSol_zero`, `norm_linearModelSol_sub`,
  `isODESolOn_linearModelSol`, `tendsto_linearModelSol`, `eulerIter_linearTargetField`,
  `tendsto_eulerIter_linearTargetField`.
- **Jacobian of preconditioned field and second-order linearization**:
  `hasFDerivAt_precondField_of_apply_eq_zero`,
  `hasFDerivAt_continuousNewtonField_of_apply_eq_zero`, `newtonLinearRemainder`,
  `newtonLinearRemainder_def`, `newtonLinearRemainder_apply`,
  `continuousNewtonField_eq_linear_add_remainder`, `newtonLinearRemainder_self`,
  `continuousNewtonField_taylor_sub_linear`, `norm_newtonLinearRemainder_le_of_fderiv_lip`,
  `exists_ball_norm_newtonLinearRemainder_le`.
- **Continuous Newton exponential residual decay**:
  `hasDerivWithinAt_comp_continuousNewtonSol`, `apply_continuousNewtonSol_eq_exp_smul`,
  `norm_apply_continuousNewtonSol_eq_exp_mul`, `tendsto_apply_continuousNewtonSol`.
- **Initial step-size Taylor derivation**: `initialStepSize`, `initialStepSize_def`,
  `initialStepSize_nonneg`, `initialStepSize_le_one`, `initialStepSize_pos`,
  `half_sq_initialStepSize_mul_norm`, `half_sq_initialStepSize_mul_norm_le`,
  `initialStepSize_continuousNewtonField`, `remark_initialStepSize_ansatz`,
  `norm_secondOrderAnsatz_sub_eulerStep`.

## Source correspondence

- `arXiv:1809.04337v2`:
  - Section 1 (Eqs. (1)–(3)): `precondField_eq_zero_iff`, `continuousNewtonField_eq_zero_iff`,
    `tendsto_ode_eq_zero`, `tendsto_ode_precondField_apply_eq_zero`, `tendsto_eulerIter_eq_zero`,
    `tendsto_eulerIter_precondField_apply_eq_zero`.
  - Section 2, Local perspective (Figure 1): `linearTargetField`,
    `linearModelSol`, `isODESolOn_linearModelSol`, `tendsto_linearModelSol`,
    `eulerIter_linearTargetField`, `tendsto_eulerIter_linearTargetField`.
  - Section 2, Global perspective (Eqs. (4)–(6)): `hasFDerivAt_precondField_of_apply_eq_zero`,
    `hasFDerivAt_continuousNewtonField_of_apply_eq_zero`, `newtonLinearRemainder`,
    `continuousNewtonField_taylor_sub_linear`, `norm_newtonLinearRemainder_le_of_fderiv_lip`,
    `exists_ball_norm_newtonLinearRemainder_le`.
  - Section 2, Continuous Newton's method (Eq. (7)):
    `hasDerivWithinAt_comp_continuousNewtonSol`, `apply_continuousNewtonSol_eq_exp_smul`,
    `norm_apply_continuousNewtonSol_eq_exp_mul`, `tendsto_apply_continuousNewtonSol`.
  - Section 3, Remark 3.2 (Eqs. (17)–(18)): `initialStepSize`,
    `initialStepSize_pos`, `half_sq_initialStepSize_mul_norm`, `remark_initialStepSize_ansatz`,
    `norm_secondOrderAnsatz_sub_eulerStep`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_1809_04337

/-! ### 1. Root Equivalence and Asymptotic Limits -/

section RootEquivalenceAndLimits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When the preconditioner `A x` is invertible, zeros of `precondField A f` coincide with
zeros of `f`. -/
theorem precondField_eq_zero_iff {A : E → E →L[ℝ] E} {f : E → E} {x : E}
    (hA : (A x).IsInvertible) :
    precondField A f x = 0 ↔ f x = 0 := by
  obtain ⟨L, hL⟩ := hA
  rw [precondField_apply, ← hL, ContinuousLinearEquiv.coe_coe]
  exact map_eq_zero_iff L L.injective

/-- When the Fréchet derivative `fderiv ℝ f x` is invertible, zeros of
`continuousNewtonField f` coincide with zeros of `f`. -/
theorem continuousNewtonField_eq_zero_iff {f : E → E} {x : E}
    (hf : (fderiv ℝ f x).IsInvertible) :
    continuousNewtonField f x = 0 ↔ f x = 0 := by
  obtain ⟨L, hL⟩ := hf
  rw [continuousNewtonField_apply, ← hL, ContinuousLinearMap.inverse_equiv, neg_eq_zero]
  exact map_eq_zero_iff L.symm L.symm.injective

/-- Continuous asymptotic root limit: if `x : ℝ → E` solves `x'(t) = F(x(t))` on `[0, ∞)`,
converges to `xInf` as `t → ∞`, and `F` is continuous at `xInf`, then `F xInf = 0`. -/
theorem tendsto_ode_eq_zero {F : E → E} {Ω : Set E} {x₀ xInf : E} {x : ℝ → E}
    (hsol : IsODESolOn F Ω x₀ (Set.Ici 0) x)
    (hlim : Filter.Tendsto x Filter.atTop (nhds xInf))
    (hF : ContinuousAt F xInf) :
    F xInf = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hFlim : Filter.Tendsto (fun t : ℝ ↦ F (x t)) Filter.atTop (nhds (F xInf)) :=
    hF.tendsto.comp hlim
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hFlim ε hε)
  let T : ℝ := max 0 T₀
  have hT_nonneg : 0 ≤ T := le_max_left 0 T₀
  let φ : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F xInf)
  have hmvt : ∀ t : ℝ, T ≤ t → ‖x (t + 1) - x t - F xInf‖ ≤ ε := by
    intro t ht
    have hsub : Set.Ici T ⊆ Set.Ici (0 : ℝ) := Set.Ici_subset_Ici.mpr hT_nonneg
    have hbound : ∀ τ ∈ Set.Ici T,
        ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F (x τ)) - φ‖ ≤ ε := by
      intro τ hτ
      have hτT₀ : T₀ ≤ τ := (le_max_right 0 T₀).trans hτ
      have hdist : ‖F (x τ) - F xInf‖ ≤ ε := by
        simpa [dist_eq_norm] using (hT₀ τ hτT₀).le
      have hlin : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F (x τ)) - φ =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F (x τ) - F xInf) := by
        ext
        simp [φ, smul_sub]
      rw [hlin]
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun s ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul,
        Real.norm_eq_abs]
      calc
        |s| * ‖F (x τ) - F xInf‖ ≤ |s| * ε := mul_le_mul_of_nonneg_left hdist (abs_nonneg s)
        _ = ε * |s| := mul_comm _ _
    have hineq := (convex_Ici T).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun τ hτ ↦ (hsol.hasDerivWithinAt (hsub hτ)).mono hsub) hbound ht
      (show t + 1 ∈ Set.Ici T by simp [Set.mem_Ici]; linarith)
    simpa [φ, add_sub_cancel_left] using hineq
  have hdiff_lim : Filter.Tendsto (fun t : ℝ ↦ ‖x (t + 1) - x t - F xInf‖)
      Filter.atTop (nhds ‖F xInf‖) := by
    have ht1 : Filter.Tendsto (fun t : ℝ ↦ t + 1) Filter.atTop Filter.atTop :=
      tendsto_atTop_add_const_right Filter.atTop 1 tendsto_id
    have h1 : Filter.Tendsto (fun t : ℝ ↦ x (t + 1) - x t - F xInf)
        Filter.atTop (nhds (xInf - xInf - F xInf)) :=
      ((hlim.comp ht1).sub hlim).sub tendsto_const_nhds
    rw [sub_self, zero_sub] at h1
    simpa only [norm_neg] using h1.norm
  exact le_of_tendsto hdiff_lim ((Filter.eventually_ge_atTop T).mono hmvt)

/-- If an ODE trajectory for `precondField A f` on `[0, ∞)` converges to `xInf`,
`precondField A f` is continuous at `xInf`, and `A xInf` is invertible, then `f xInf = 0`. -/
theorem tendsto_ode_precondField_apply_eq_zero {A : E → E →L[ℝ] E} {f : E → E} {Ω : Set E}
    {x₀ xInf : E} {x : ℝ → E}
    (hsol : IsODESolOn (precondField A f) Ω x₀ (Set.Ici 0) x)
    (hlim : Filter.Tendsto x Filter.atTop (nhds xInf))
    (hF : ContinuousAt (precondField A f) xInf)
    (hA : (A xInf).IsInvertible) :
    f xInf = 0 :=
  (precondField_eq_zero_iff hA).mp (tendsto_ode_eq_zero hsol hlim hF)

/-- Discrete asymptotic root limit: if forward Euler iterates with step sizes bounded below by
`t_min > 0` converge to `xInf` and `F` is continuous at `xInf`, then `F xInf = 0`. -/
theorem tendsto_eulerIter_eq_zero {F : E → E} {tSeq : ℕ → ℝ} {x₀ xInf : E}
    (hlim : Filter.Tendsto (eulerIter F tSeq x₀) Filter.atTop (nhds xInf))
    {t_min : ℝ} (ht_min : 0 < t_min) (htSeq : ∀ n, t_min ≤ tSeq n)
    (hF : ContinuousAt F xInf) :
    F xInf = 0 := by
  let u : ℕ → E := eulerIter F tSeq x₀
  have hbound : ∀ n : ℕ, ‖F (u n)‖ ≤ ‖u (n + 1) - u n‖ / t_min := by
    intro n
    have hstep : u (n + 1) - u n = tSeq n • F (u n) := by
      simp [u, eulerIter_succ, eulerStep_apply]
    have ht_pos : 0 < tSeq n := ht_min.trans_le (htSeq n)
    have hnorm : ‖u (n + 1) - u n‖ = tSeq n * ‖F (u n)‖ := by
      rw [hstep, norm_smul, Real.norm_of_nonneg ht_pos.le]
    rw [le_div_iff₀ ht_min, mul_comm, hnorm]
    exact mul_le_mul_of_nonneg_right (htSeq n) (norm_nonneg _)
  have hdiff_lim :
      Filter.Tendsto (fun n : ℕ ↦ ‖u (n + 1) - u n‖ / t_min) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ u (n + 1) - u n) Filter.atTop (nhds (xInf - xInf)) :=
      (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
    rw [sub_self] at hsub
    simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hsub).div_const t_min
  have hF_norm : Filter.Tendsto (fun n : ℕ ↦ ‖F (u n)‖) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
      (fun _ ↦ norm_nonneg _) hbound
  have hF_lim : Filter.Tendsto (fun n : ℕ ↦ F (u n)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hF_norm
  exact tendsto_nhds_unique (hF.tendsto.comp hlim) hF_lim

/-- If forward Euler iterates for `precondField A f` with step sizes bounded below by
`t_min > 0` converge to `xInf`, `precondField A f` is continuous at `xInf`, and `A xInf` is
invertible, then `f xInf = 0`. -/
theorem tendsto_eulerIter_precondField_apply_eq_zero {A : E → E →L[ℝ] E} {f : E → E}
    {tSeq : ℕ → ℝ} {x₀ xInf : E}
    (hlim : Filter.Tendsto (eulerIter (precondField A f) tSeq x₀) Filter.atTop (nhds xInf))
    {t_min : ℝ} (ht_min : 0 < t_min) (htSeq : ∀ n, t_min ≤ tSeq n)
    (hF : ContinuousAt (precondField A f) xInf)
    (hA : (A xInf).IsInvertible) :
    f xInf = 0 :=
  (precondField_eq_zero_iff hA).mp (tendsto_eulerIter_eq_zero hlim ht_min htSeq hF)

end RootEquivalenceAndLimits

/-! ### 2. Purely Linear Model -/

section PurelyLinearModel

section LinearTargetDefs

variable {E : Type*} [AddCommGroup E]

/-- Purely linear target vector field `x ↦ xInf - x` having `xInf` as its unique zero. -/
@[expose] def linearTargetField (xInf x : E) : E := xInf - x

/-- Function-level defining formula for `linearTargetField`. -/
theorem linearTargetField_def (xInf : E) : linearTargetField xInf = fun x ↦ xInf - x := rfl

/-- Pointwise evaluation formula for `linearTargetField`. -/
@[simp, grind =]
theorem linearTargetField_apply (xInf x : E) : linearTargetField xInf x = xInf - x := rfl

/-- `xInf` is a zero of `linearTargetField xInf`. -/
theorem linearTargetField_self (xInf : E) : linearTargetField xInf xInf = 0 := sub_self xInf

/-- `linearTargetField xInf x = 0` holds if and only if `x = xInf`. -/
theorem linearTargetField_eq_zero_iff (xInf x : E) :
    linearTargetField xInf x = 0 ↔ x = xInf :=
  sub_eq_zero.trans eq_comm

end LinearTargetDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Applying the continuous Newton transformation to `linearTargetField xInf` returns
`linearTargetField xInf` itself. -/
theorem continuousNewtonField_linearTargetField (xInf x : E) :
    continuousNewtonField (linearTargetField xInf) x = linearTargetField xInf x := by
  have hsub : HasFDerivAt (fun z : E ↦ xInf - z) (0 - ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_const xInf x).sub (hasFDerivAt_id x)
  rw [zero_sub] at hsub
  have hinv : (-ContinuousLinearMap.id ℝ E).inverse = -ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.inverse_eq (by ext v; simp) (by ext v; simp)
  rw [linearTargetField_def, hasFDerivAt_continuousNewtonField_eq hsub, hinv]
  simp

/-- Exact exponential flow `t ↦ xInf + exp(-t) • (x₀ - xInf)` of `linearTargetField xInf`. -/
@[expose] noncomputable def linearModelSol (xInf x₀ : E) (t : ℝ) : E :=
  xInf + Real.exp (-t) • (x₀ - xInf)

/-- Function-level defining formula for `linearModelSol`. -/
theorem linearModelSol_def (xInf x₀ : E) :
    linearModelSol xInf x₀ = fun t ↦ xInf + Real.exp (-t) • (x₀ - xInf) := rfl

/-- Pointwise evaluation formula for `linearModelSol`. -/
@[simp, grind =]
theorem linearModelSol_apply (xInf x₀ : E) (t : ℝ) :
    linearModelSol xInf x₀ t = xInf + Real.exp (-t) • (x₀ - xInf) := rfl

/-- Initial value `linearModelSol xInf x₀ 0 = x₀`. -/
theorem linearModelSol_zero (xInf x₀ : E) : linearModelSol xInf x₀ 0 = x₀ := by simp

/-- Exponential decay of the distance `‖linearModelSol xInf x₀ t - xInf‖`. -/
theorem norm_linearModelSol_sub (xInf x₀ : E) (t : ℝ) :
    ‖linearModelSol xInf x₀ t - xInf‖ = Real.exp (-t) * ‖x₀ - xInf‖ := by
  rw [linearModelSol_apply, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- `linearModelSol xInf x₀` solves the global initial value problem `x'(t) = xInf - x(t)` with
`x(0) = x₀`. -/
theorem isODESolOn_linearModelSol (xInf x₀ : E) :
    IsODESolOn (linearTargetField xInf) Set.univ x₀ Set.univ (linearModelSol xInf x₀) := by
  refine ⟨linearModelSol_zero xInf x₀, ?_, fun _ _ ↦ trivial, fun t _ ↦ ?_⟩
  · exact continuousOn_const.add
      ((Real.continuous_exp.comp continuous_neg).continuousOn.smul continuousOn_const)
  · have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      change HasDerivAt (Real.exp ∘ fun τ : ℝ ↦ -τ) (-Real.exp (-t)) t
      simpa using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hsol : HasDerivAt (linearModelSol xInf x₀) ((-Real.exp (-t)) • (x₀ - xInf)) t :=
      (hexp.smul_const (x₀ - xInf)).const_add xInf
    have hfield : linearTargetField xInf (linearModelSol xInf x₀ t) =
        (-Real.exp (-t)) • (x₀ - xInf) := by
      rw [linearTargetField_apply, linearModelSol_apply, sub_add_cancel_left, neg_smul]
    rw [hfield]
    exact hsol.hasDerivWithinAt

/-- Every trajectory `linearModelSol xInf x₀` converges to `xInf` as `t → ∞`. -/
theorem tendsto_linearModelSol (xInf x₀ : E) :
    Filter.Tendsto (linearModelSol xInf x₀) Filter.atTop (nhds xInf) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  rw [linearModelSol_def]
  simpa using tendsto_const_nhds.add (hexp.smul_const (x₀ - xInf))

/-- Closed-form forward Euler iterates for `linearTargetField xInf` with constant step size `t`. -/
theorem eulerIter_linearTargetField (xInf x₀ : E) (t : ℝ) (n : ℕ) :
    eulerIter (linearTargetField xInf) (fun _ ↦ t) x₀ n =
      xInf + (1 - t) ^ n • (x₀ - xInf) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [eulerIter_succ, ih, eulerStep_apply, linearTargetField_apply, sub_add_cancel_left,
      smul_neg, smul_smul, ← sub_eq_add_neg, add_sub_assoc, ← sub_smul, pow_succ]
    congr 2
    ring

/-- Forward Euler iterates for `linearTargetField xInf` with constant step size `t ∈ (0, 2)`
converge to `xInf` (in particular for `t ∈ (0, 1]`). -/
theorem tendsto_eulerIter_linearTargetField {xInf x₀ : E} {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    Filter.Tendsto (eulerIter (linearTargetField xInf) (fun _ ↦ t) x₀)
      Filter.atTop (nhds xInf) := by
  have habs : |1 - t| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 - t) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  have hlim : Filter.Tendsto (fun n : ℕ ↦ xInf + (1 - t) ^ n • (x₀ - xInf))
      Filter.atTop (nhds xInf) := by
    simpa using tendsto_const_nhds.add (hpow.smul_const (x₀ - xInf))
  rw [funext (eulerIter_linearTargetField xInf x₀ t)]
  exact hlim

end PurelyLinearModel

/-! ### 3. Jacobian of Preconditioned Field and Second-Order Linearization -/

section Linearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a root `xInf` of `f`, the preconditioned vector field `precondField A f` has Fréchet
derivative `(A xInf).comp J` whenever `f` has Fréchet derivative `J` at `xInf` and `A` is
continuous at `xInf`. -/
theorem hasFDerivAt_precondField_of_apply_eq_zero {A : E → E →L[ℝ] E} {f : E → E}
    {J : E →L[ℝ] E} {xInf : E}
    (hfx : f xInf = 0) (hf : HasFDerivAt f J xInf) (hA : ContinuousAt A xInf) :
    HasFDerivAt (precondField A f) ((A xInf).comp J) xInf := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hadd : Filter.Tendsto (fun h : E ↦ xInf + h) (nhds 0) (nhds xInf) := by
    simpa using (continuous_const_add xInf).tendsto (0 : E)
  have hA0 : Filter.Tendsto (fun h : E ↦ A (xInf + h)) (nhds 0) (nhds (A xInf)) :=
    hA.tendsto.comp hadd
  have hA_bound : ∀ᶠ h : E in nhds 0, ‖A (xInf + h)‖ ≤ ‖A xInf‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hA0 1 zero_lt_one] with h hh
    rw [dist_eq_norm] at hh
    calc
      ‖A (xInf + h)‖ = ‖A xInf + (A (xInf + h) - A xInf)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A xInf‖ + ‖A (xInf + h) - A xInf‖ := norm_add_le _ _
      _ ≤ ‖A xInf‖ + 1 := by linarith
  have h1 : Asymptotics.IsLittleO (nhds (0 : E))
      (fun h : E ↦ A (xInf + h) (f (xInf + h) - f xInf - J h)) (fun h : E ↦ h) := by
    have hbig : Asymptotics.IsBigO (nhds (0 : E))
        (fun h : E ↦ A (xInf + h) (f (xInf + h) - f xInf - J h))
        (fun h : E ↦ f (xInf + h) - f xInf - J h) := by
      refine Asymptotics.IsBigO.of_bound (‖A xInf‖ + 1) ?_
      filter_upwards [hA_bound] with h hh
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    exact hbig.trans_isLittleO (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf)
  have h2 : Asymptotics.IsLittleO (nhds (0 : E))
      (fun h : E ↦ (A (xInf + h) - A xInf) (J h)) (fun h : E ↦ h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hnorm0 : Filter.Tendsto (fun h : E ↦ ‖A (xInf + h) - A xInf‖ * ‖J‖)
        (nhds 0) (nhds 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_sub_nhds_zero_iff.mpr hA0)).mul_const ‖J‖
    filter_upwards [Metric.tendsto_nhds.mp hnorm0 c hc] with h hh
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
    calc
      ‖(A (xInf + h) - A xInf) (J h)‖ ≤ ‖A (xInf + h) - A xInf‖ * ‖J h‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A (xInf + h) - A xInf‖ * (‖J‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J h) (norm_nonneg _)
      _ = (‖A (xInf + h) - A xInf‖ * ‖J‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hsum : (fun h : E ↦ precondField A f (xInf + h) - precondField A f xInf -
      ((A xInf).comp J) h) =
      fun h : E ↦ A (xInf + h) (f (xInf + h) - f xInf - J h) + (A (xInf + h) - A xInf) (J h) := by
    ext h
    simp only [precondField_apply, hfx, map_zero, sub_zero, ContinuousLinearMap.comp_apply,
      map_sub, sub_apply]
    abel
  rw [hsum]
  exact h1.add h2

/-- At a regular root `xInf` of `f` on a Banach space `E`, the continuous Newton vector field
has Fréchet derivative `-id`. -/
theorem hasFDerivAt_continuousNewtonField_of_apply_eq_zero [CompleteSpace E]
    {f : E → E} {L : E ≃L[ℝ] E} {xInf : E}
    (hfx : f xInf = 0) (hf : HasFDerivAt f (L : E →L[ℝ] E) xInf)
    (hf' : ContinuousAt (fderiv ℝ f) xInf) :
    HasFDerivAt (continuousNewtonField f) (-ContinuousLinearMap.id ℝ E) xInf := by
  have hinv_cont : ContinuousAt ContinuousLinearMap.inverse (fderiv ℝ f xInf) := by
    rw [hf.fderiv]
    exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) L).continuousAt
  have hA_cont : ContinuousAt (fun x ↦ -(fderiv ℝ f x).inverse) xInf :=
    (hinv_cont.comp hf').neg
  have hderiv := hasFDerivAt_precondField_of_apply_eq_zero hfx hf hA_cont
  have hcomp : (-(fderiv ℝ f xInf).inverse).comp (L : E →L[ℝ] E) =
      -ContinuousLinearMap.id ℝ E := by
    rw [hf.fderiv, ContinuousLinearMap.inverse_equiv]
    ext v
    simp
  rw [hcomp] at hderiv
  exact hderiv

/-- Taylor remainder `R(xInf, x - xInf) = F(x) - (xInf - x)` measuring the departure of
`continuousNewtonField f` from its linear model `x ↦ xInf - x`. -/
@[expose] noncomputable def newtonLinearRemainder (f : E → E) (xInf x : E) : E :=
  continuousNewtonField f x - (xInf - x)

/-- Function-level defining formula for `newtonLinearRemainder`. -/
theorem newtonLinearRemainder_def (f : E → E) (xInf : E) :
    newtonLinearRemainder f xInf = fun x ↦ continuousNewtonField f x - (xInf - x) := rfl

/-- Pointwise evaluation formula for `newtonLinearRemainder`. -/
@[simp, grind =]
theorem newtonLinearRemainder_apply (f : E → E) (xInf x : E) :
    newtonLinearRemainder f xInf x = continuousNewtonField f x - (xInf - x) := rfl

/-- Decomposition `F(x) = (xInf - x) + R(xInf, x - xInf)` of the continuous Newton field. -/
theorem continuousNewtonField_eq_linear_add_remainder (f : E → E) (xInf x : E) :
    continuousNewtonField f x = (xInf - x) + newtonLinearRemainder f xInf x :=
  (add_sub_cancel (xInf - x) (continuousNewtonField f x)).symm

/-- At a root `xInf` of `f`, `newtonLinearRemainder f xInf xInf = 0`. -/
theorem newtonLinearRemainder_self {f : E → E} {xInf : E} (hfx : f xInf = 0) :
    newtonLinearRemainder f xInf xInf = 0 := by
  simp [newtonLinearRemainder_apply, hfx]

/-- First-order asymptotic linearization of `continuousNewtonField f` near a regular root
`xInf`: `R(xInf, x - xInf) = o(‖x - xInf‖)` as `x → xInf`. -/
theorem continuousNewtonField_taylor_sub_linear [CompleteSpace E]
    {f : E → E} {L : E ≃L[ℝ] E} {xInf : E}
    (hfx : f xInf = 0) (hf : HasFDerivAt f (L : E →L[ℝ] E) xInf)
    (hf' : ContinuousAt (fderiv ℝ f) xInf) :
    Asymptotics.IsLittleO (nhds xInf) (newtonLinearRemainder f xInf) (fun x ↦ x - xInf) := by
  have hF := hasFDerivAt_continuousNewtonField_of_apply_eq_zero hfx hf hf'
  have hlo := hF.isLittleO
  have heq : (fun x ↦ continuousNewtonField f x - continuousNewtonField f xInf -
      (-ContinuousLinearMap.id ℝ E) (x - xInf)) = newtonLinearRemainder f xInf := by
    ext x
    simp only [continuousNewtonField_of_eq_zero hfx, sub_zero, neg_apply,
      ContinuousLinearMap.id_apply, newtonLinearRemainder_apply]
    abel
  rwa [heq] at hlo

/-- Quadratic remainder bound `‖R(xInf, x - xInf)‖ ≤ (K / 2) * ‖x - xInf‖ ^ 2` on any convex set
`s` containing `xInf` on which `DF(y)` differs from `-id` by at most `K * ‖y - xInf‖`. -/
theorem norm_newtonLinearRemainder_le_of_fderiv_lip {f : E → E} {xInf : E} {s : Set E} {K : ℝ}
    (hs : Convex ℝ s) (hxInf : xInf ∈ s) (hfx : f xInf = 0)
    (hdiff : ∀ y ∈ s, DifferentiableAt ℝ (continuousNewtonField f) y)
    (hlip : ∀ y ∈ s,
      ‖fderiv ℝ (continuousNewtonField f) y - (-ContinuousLinearMap.id ℝ E)‖ ≤ K * ‖y - xInf‖)
    {x : E} (hx : x ∈ s) :
    ‖newtonLinearRemainder f xInf x‖ ≤ (K / 2) * ‖x - xInf‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ xInf + t • (x - xInf)
  let g : ℝ → E := fun t ↦ continuousNewtonField f (γ t) - t • (xInf - x)
  let g' : ℝ → E := fun t ↦
    (fderiv ℝ (continuousNewtonField f) (γ t) - (-ContinuousLinearMap.id ℝ E)) (x - xInf)
  let B : ℝ → ℝ := fun t ↦ (K / 2) * ‖x - xInf‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ K * ‖x - xInf‖ ^ 2 * t
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ s := by
    intro t ht
    have hcomb : (1 - t) • xInf + t • x ∈ s :=
      hs hxInf hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hγ_eq : γ t = (1 - t) • xInf + t • x := by
      dsimp [γ]
      module
    rwa [hγ_eq]
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hγ' : HasDerivAt γ (x - xInf) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (x - xInf)).const_add xInf
    have hFγ : HasDerivAt (fun τ ↦ continuousNewtonField f (γ τ))
        ((fderiv ℝ (continuousNewtonField f) (γ t)) (x - xInf)) t :=
      (hdiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t hγ'
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ • (xInf - x))
        ((-ContinuousLinearMap.id ℝ E) (x - xInf)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ • (xInf - x)) (xInf - x) t := by
        simpa using (hasDerivAt_id t).smul_const (xInf - x)
      have h2 : (-ContinuousLinearMap.id ℝ E) (x - xInf) = xInf - x := by
        simp [neg_sub]
      rwa [h2]
    exact hFγ.sub hlin
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have hp : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert hp.const_mul ((K / 2) * ‖x - xInf‖ ^ 2) using 1
    dsimp [B']
    ring
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := by
    intro t ht
    have hγ_sub : γ t - xInf = t • (x - xInf) := by simp [γ]
    calc
      ‖g' t‖ ≤ ‖fderiv ℝ (continuousNewtonField f) (γ t) - (-ContinuousLinearMap.id ℝ E)‖ *
          ‖x - xInf‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖γ t - xInf‖) * ‖x - xInf‖ :=
          mul_le_mul_of_nonneg_right (hlip (γ t) (hγ_mem t (Ico_subset_Icc_self ht)))
            (norm_nonneg _)
      _ = (K * (t * ‖x - xInf‖)) * ‖x - xInf‖ := by
          rw [hγ_sub, norm_smul, Real.norm_of_nonneg ht.1]
      _ = B' t := by
          dsimp [B']
          ring
  have ha : ‖g 0‖ ≤ B 0 := by
    simp [g, γ, B, hfx]
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary hg_cont
    (fun t ht ↦ (hg_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ha hB_deriv hbound
    (right_mem_Icc.mpr zero_le_one)
  simpa [g, γ, B, newtonLinearRemainder_apply] using h1

/-- When `continuousNewtonField f` is `C^2` at a regular root `xInf` on a Banach space `E`,
there exist `K ≥ 0` and a ball `Metric.ball xInf r` (`r > 0`) on which
`‖newtonLinearRemainder f xInf x‖ ≤ (K / 2) * ‖x - xInf‖ ^ 2`. -/
theorem exists_ball_norm_newtonLinearRemainder_le [CompleteSpace E]
    {f : E → E} {L : E ≃L[ℝ] E} {xInf : E}
    (hfx : f xInf = 0) (hf : HasFDerivAt f (L : E →L[ℝ] E) xInf)
    (hf' : ContinuousAt (fderiv ℝ f) xInf)
    (hF2 : ContDiffAt ℝ 2 (continuousNewtonField f) xInf) :
    ∃ K ≥ 0, ∃ r > 0, ∀ x ∈ Metric.ball xInf r,
      ‖newtonLinearRemainder f xInf x‖ ≤ (K / 2) * ‖x - xInf‖ ^ 2 := by
  have hF1 : ContDiffAt ℝ 1 (continuousNewtonField f) xInf := hF2.of_le one_le_two
  have hDF1 : ContDiffAt ℝ 1 (fderiv ℝ (continuousNewtonField f)) xInf := by
    have h2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    rw [h2] at hF2
    exact hF2.fderiv_right le_rfl
  obtain ⟨K, U, hU, hK⟩ := hDF1.exists_lipschitzOnWith
  have hdiff_ev : ∀ᶠ y in nhds xInf, DifferentiableAt ℝ (continuousNewtonField f) y := by
    filter_upwards [hF1.eventually (by norm_num)] with y hy
    exact hy.differentiableAt one_ne_zero
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hdiff_ev)
  have hF_deriv : fderiv ℝ (continuousNewtonField f) xInf = -ContinuousLinearMap.id ℝ E :=
    (hasFDerivAt_continuousNewtonField_of_apply_eq_zero hfx hf hf').fderiv
  refine ⟨(K : ℝ), K.coe_nonneg, r, hr_pos, fun x hx ↦ ?_⟩
  refine norm_newtonLinearRemainder_le_of_fderiv_lip (convex_ball xInf r)
    (Metric.mem_ball_self hr_pos) hfx
    (fun y hy ↦ (hr_sub hy).2)
    (fun y hy ↦ ?_) hx
  rw [← hF_deriv, ← dist_eq_norm, ← dist_eq_norm]
  exact hK.dist_le_mul y (hr_sub hy).1 xInf (hr_sub (Metric.mem_ball_self hr_pos)).1

end Linearization

/-! ### 4. Continuous Newton Flow Exponential Residual Decay -/

section ContinuousNewtonDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a continuous Newton trajectory `x(t)`, the residual `f(x(t))` satisfies the linear
differential equation `(d/dt) f(x(t)) = -f(x(t))`. -/
theorem hasDerivWithinAt_comp_continuousNewtonSol {f : E → E} {Ω : Set E} {x₀ : E}
    {s : Set ℝ} {x : ℝ → E} {t : ℝ}
    (hsol : IsContinuousNewtonSolOn f Ω x₀ s x) (ht : t ∈ s)
    (hf : DifferentiableAt ℝ f (x t)) :
    HasDerivWithinAt (fun τ ↦ f (x τ)) (-f (x t)) s t := by
  have hcomp : HasDerivWithinAt (fun τ ↦ f (x τ))
      ((fderiv ℝ f (x t)) (continuousNewtonField f (x t))) s t :=
    hf.hasFDerivAt.comp_hasDerivWithinAt t (hsol.toIsODESolOn.hasDerivWithinAt ht)
  have hval : (fderiv ℝ f (x t)) (continuousNewtonField f (x t)) = -f (x t) := by
    rw [continuousNewtonField_apply, map_neg,
      (hsol.isInvertible_fderiv ht).self_apply_inverse (f (x t))]
  rwa [hval] at hcomp

/-- Exact exponential decay `f(x(t)) = exp(-t) • f(x₀)` of the nonlinear residual along any
continuous Newton trajectory on a convex time domain `s` containing `0`. -/
theorem apply_continuousNewtonSol_eq_exp_smul {f : E → E} {Ω : Set E} {x₀ : E}
    {s : Set ℝ} {x : ℝ → E}
    (hsol : IsContinuousNewtonSolOn f Ω x₀ s x) (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f (x t)) {t : ℝ} (ht : t ∈ s) :
    f (x t) = Real.exp (-t) • f x₀ := by
  let w : ℝ → E := fun τ ↦ Real.exp τ • f (x τ)
  have hw_deriv : ∀ τ ∈ s, HasDerivWithinAt w 0 s τ := by
    intro τ hτ
    have hexp : HasDerivWithinAt (fun u : ℝ ↦ Real.exp u) (Real.exp τ) s τ :=
      (Real.hasDerivAt_exp τ).hasDerivWithinAt
    have hfτ := hasDerivWithinAt_comp_continuousNewtonSol hsol hτ (hf τ hτ)
    have hsmul := hexp.smul hfτ
    have hzero : Real.exp τ • (-f (x τ)) + Real.exp τ • f (x τ) = 0 := by
      rw [smul_neg, neg_add_cancel]
    rwa [hzero] at hsmul
  have huIcc : Set.Icc (min 0 t) (max 0 t) ⊆ s := by
    rcases le_total 0 t with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact hs.ordConnected.out h0 ht
    · rw [min_eq_right hle, max_eq_left hle]
      exact hs.ordConnected.out ht h0
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := min 0 t) (b := max 0 t)
    (f := w) (f' := fun _ ↦ (0 : E)) (C := 0)
    (fun τ hτ ↦ (hw_deriv τ (huIcc hτ)).mono huIcc)
    (fun _ _ ↦ norm_zero.le)
    (max 0 t) (right_mem_Icc.mpr min_le_max)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hseg
  have hw_eq : w t = w 0 := by
    rcases le_total 0 t with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using hseg
    · simpa [min_eq_right hle, max_eq_left hle] using hseg.symm
  have hw0 : w 0 = f x₀ := by
    simp [w, hsol.toIsODESolOn.apply_zero]
  rw [hw0] at hw_eq
  calc
    f (x t) = (Real.exp (-t) * Real.exp t) • f (x t) := by
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero t), one_smul]
    _ = Real.exp (-t) • w t := by rw [smul_smul]
    _ = Real.exp (-t) • f x₀ := by rw [hw_eq]

/-- Exponential decay `‖f(x(t))‖ = exp(-t) * ‖f(x₀)‖` of the residual norm along a continuous
Newton trajectory on a convex time domain `s` containing `0`. -/
theorem norm_apply_continuousNewtonSol_eq_exp_mul {f : E → E} {Ω : Set E} {x₀ : E}
    {s : Set ℝ} {x : ℝ → E}
    (hsol : IsContinuousNewtonSolOn f Ω x₀ s x) (hs : Convex ℝ s) (h0 : (0 : ℝ) ∈ s)
    (hf : ∀ t ∈ s, DifferentiableAt ℝ f (x t)) {t : ℝ} (ht : t ∈ s) :
    ‖f (x t)‖ = Real.exp (-t) * ‖f x₀‖ := by
  rw [apply_continuousNewtonSol_eq_exp_smul hsol hs h0 hf ht, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Along a global continuous Newton trajectory on `[0, ∞)`, `f(x(t)) → 0` as `t → ∞`. -/
theorem tendsto_apply_continuousNewtonSol {f : E → E} {Ω : Set E} {x₀ : E} {x : ℝ → E}
    (hsol : IsContinuousNewtonSolOn f Ω x₀ (Set.Ici 0) x)
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f (x t)) :
    Filter.Tendsto (fun t ↦ f (x t)) Filter.atTop (nhds 0) := by
  have hfun : (fun t : ℝ ↦ f (x t)) =ᶠ[Filter.atTop] fun t : ℝ ↦ Real.exp (-t) • f x₀ := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact apply_continuousNewtonSol_eq_exp_smul hsol (convex_Ici 0)
      (Set.mem_Ici.mpr le_rfl) hf ht
  rw [Filter.tendsto_congr' hfun]
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  simpa using hexp.smul_const (f x₀)

end ContinuousNewtonDecay

/-! ### 5. Initial Step-Size Taylor Derivation -/

section InitialStepSize

section StepSizeBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- Initial adaptive step size `t_init = min(1, sqrt(2 * τ / ‖F(x₀)‖))` from Algorithm 1 and
Remark 3.2 of `arXiv:1809.04337v2`. -/
@[expose] noncomputable def initialStepSize (F : E → E) (τ : ℝ) (x₀ : E) : ℝ :=
  min 1 (Real.sqrt (2 * τ / ‖F x₀‖))

/-- Defining formula for `initialStepSize`. -/
theorem initialStepSize_def (F : E → E) (τ : ℝ) (x₀ : E) :
    initialStepSize F τ x₀ = min 1 (Real.sqrt (2 * τ / ‖F x₀‖)) := rfl

/-- Nonnegativity of `initialStepSize F τ x₀`. -/
theorem initialStepSize_nonneg (F : E → E) (τ : ℝ) (x₀ : E) :
    0 ≤ initialStepSize F τ x₀ :=
  le_min zero_le_one (Real.sqrt_nonneg _)

/-- Upper bound `initialStepSize F τ x₀ ≤ 1`. -/
theorem initialStepSize_le_one (F : E → E) (τ : ℝ) (x₀ : E) :
    initialStepSize F τ x₀ ≤ 1 :=
  min_le_left 1 _

/-- Strict positivity `0 < initialStepSize F τ x₀` when `0 < τ` and `F x₀ ≠ 0`. -/
theorem initialStepSize_pos {F : E → E} {τ : ℝ} {x₀ : E} (hτ : 0 < τ) (hF : F x₀ ≠ 0) :
    0 < initialStepSize F τ x₀ :=
  lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos (by linarith) (norm_pos_iff.mpr hF)))

/-- When `0 < τ`, `F x₀ ≠ 0`, and `Real.sqrt (2 * τ / ‖F x₀‖) ≤ 1`, the leading second-order
local truncation estimate `(1 / 2) * t_init ^ 2 * ‖F x₀‖` matches the tolerance `τ`. -/
theorem half_sq_initialStepSize_mul_norm {F : E → E} {τ : ℝ} {x₀ : E}
    (hτ : 0 < τ) (hF : F x₀ ≠ 0) (hle : Real.sqrt (2 * τ / ‖F x₀‖) ≤ 1) :
    (1 / 2) * (initialStepSize F τ x₀) ^ 2 * ‖F x₀‖ = τ := by
  have hmin : initialStepSize F τ x₀ = Real.sqrt (2 * τ / ‖F x₀‖) := min_eq_right hle
  have hsq : (initialStepSize F τ x₀) ^ 2 = 2 * τ / ‖F x₀‖ := by
    rw [hmin, Real.sq_sqrt (div_nonneg (by linarith) (norm_nonneg _))]
  have hnorm : ‖F x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hF
  rw [hsq]
  field_simp [hnorm]

/-- General tolerance bound `(1 / 2) * (initialStepSize F τ x₀) ^ 2 * ‖F x₀‖ ≤ τ` for any
`τ ≥ 0`. -/
theorem half_sq_initialStepSize_mul_norm_le {F : E → E} {τ : ℝ} {x₀ : E} (hτ : 0 ≤ τ) :
    (1 / 2) * (initialStepSize F τ x₀) ^ 2 * ‖F x₀‖ ≤ τ := by
  have hle : initialStepSize F τ x₀ ≤ Real.sqrt (2 * τ / ‖F x₀‖) := min_le_right 1 _
  have hsq : (initialStepSize F τ x₀) ^ 2 ≤ 2 * τ / ‖F x₀‖ := by
    calc
      (initialStepSize F τ x₀) ^ 2 ≤ (Real.sqrt (2 * τ / ‖F x₀‖)) ^ 2 :=
        pow_le_pow_left₀ (initialStepSize_nonneg F τ x₀) hle 2
      _ = 2 * τ / ‖F x₀‖ := Real.sq_sqrt (div_nonneg (by linarith) (norm_nonneg _))
  by_cases hF : ‖F x₀‖ = 0
  · simp [hF, hτ]
  · calc
      (1 / 2) * (initialStepSize F τ x₀) ^ 2 * ‖F x₀‖ ≤ (1 / 2) * (2 * τ / ‖F x₀‖) * ‖F x₀‖ := by
        gcongr
      _ = τ := by field_simp [hF]

end StepSizeBasic

section StepSizeAnsatz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the continuous Newton vector field at a regular point `x₀` where `Df(x₀) = L`,
`initialStepSize (continuousNewtonField f) τ x₀` equals `min 1 (sqrt(2 * τ / ‖L⁻¹ f(x₀)‖))`. -/
theorem initialStepSize_continuousNewtonField {f : E → E} {L : E ≃L[ℝ] E} {x₀ : E}
    (hf : HasFDerivAt f (L : E →L[ℝ] E) x₀) (τ : ℝ) :
    initialStepSize (continuousNewtonField f) τ x₀ =
      min 1 (Real.sqrt (2 * τ / ‖L.symm (f x₀)‖)) := by
  rw [initialStepSize_def, hasFDerivAt_continuousNewtonField_eq_symm hf, norm_neg]

/-- Second-order Taylor coefficient matching in Remark 3.2: equating the quadratic ansatz
`f(x₀) - t • f(x₀) + t ^ 2 • L ξ` with `(1 - t + t ^ 2 / 2) • f(x₀)` for `t ≠ 0` uniquely
determines `ξ = (1 / 2 : ℝ) • L⁻¹ f(x₀)`. -/
theorem remark_initialStepSize_ansatz {f : E → E} {L : E ≃L[ℝ] E} {x₀ ξ : E} {t : ℝ}
    (ht : t ≠ 0) :
    f x₀ - t • f x₀ + (t ^ 2) • L ξ = (1 - t + t ^ 2 / 2) • f x₀ ↔
      ξ = (1 / 2 : ℝ) • L.symm (f x₀) := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hsub : f x₀ - t • f x₀ + (t ^ 2) • L ξ = (1 - t + t ^ 2 / 2) • f x₀ ↔
      (t ^ 2) • L ξ = (t ^ 2) • ((1 / 2 : ℝ) • f x₀) := by
    constructor
    · intro h
      have h1 : (1 - t + t ^ 2 / 2) • f x₀ =
          (f x₀ - t • f x₀) + (t ^ 2) • ((1 / 2 : ℝ) • f x₀) := by
        module
      rw [h1] at h
      exact add_left_cancel h
    · intro h
      rw [h]
      module
  rw [hsub, smul_right_inj ht2, ← L.eq_symm_apply, map_smul]

/-- With `ξ = (1 / 2 : ℝ) • L⁻¹ f(x₀)`, the quadratic ansatz
`x₀ + t • F(x₀) + t ^ 2 • ξ` differs from the forward Euler step `x₁ = x₀ + t • F(x₀)` by a
vector of norm `(1 / 2) * t ^ 2 * ‖L⁻¹ f(x₀)‖`. -/
theorem norm_secondOrderAnsatz_sub_eulerStep {f : E → E} {L : E ≃L[ℝ] E} {x₀ : E} (t : ℝ) :
    ‖(x₀ + t • continuousNewtonField f x₀ + (t ^ 2) • ((1 / 2 : ℝ) • L.symm (f x₀))) -
      eulerStep (continuousNewtonField f) t x₀‖ =
      (1 / 2) * t ^ 2 * ‖L.symm (f x₀)‖ := by
  rw [eulerStep_apply, add_sub_cancel_left, smul_smul, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  ring

end StepSizeAnsatz

end InitialStepSize

end Papers.arxiv_1809_04337
