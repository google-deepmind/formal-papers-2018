module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Rowan D. Brackston, Andrew Wynn, Michael P. H. Stumpf, "Construction of
quasi-potentials for stochastic dynamical systems: an optimization approach",
arXiv:1805.07273v1, https://arxiv.org/abs/1805.07273v1, Phys. Rev. E 98, 022136 (2018),
DOI: 10.1103/PhysRevE.98.022136. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sub-Orthogonal Vector-Field Decompositions, Lyapunov Potentials, and Quasi-Potential Bounds

This module formalizes Section II (Sections II.A–II.B) and Section V.C (action bounds, Eq. (35))
of R. D. Brackston, A. Wynn, and M. P. H. Stumpf, *Construction of quasi-potentials for stochastic
dynamical systems: an optimization approach* (`arXiv:1805.07273v1`, Phys. Rev. E 98, 022136,
2018), over any real Hilbert space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]
[CompleteSpace E]`, including `EuclideanSpace ℝ (Fin n)` and `ℝ`).

## Main declarations

* `Papers.arxiv_1805_07273.curlComponent`: remainder vector field `f_U = f + ∇ U` in
  `f = -∇ U + f_U`.
* `Papers.arxiv_1805_07273.IsSubOrthogonal`, `Papers.arxiv_1805_07273.IsOrthogonal`:
  sub-orthogonality `⟪∇ U x, f_U x⟫ ≤ 0` and orthogonality `⟪∇ U x, f_U x⟫ = 0`.
* `Papers.arxiv_1805_07273.IsLyapunovPotential`: nonnegativity `0 ≤ U x` and drift descent
  `⟪∇ U x, f x⟫ ≤ 0`.
* `Papers.arxiv_1805_07273.IsLyapunovPotential.antitone_along_ode`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal.isLyapunovPotential`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal.antitone_along_ode`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal.gradient_eq_zero_of_eq_zero`: Lyapunov sufficiency,
  monotone decrease along deterministic trajectories, and vanishing gradient at fixed points.
* `Papers.arxiv_1805_07273.IsAdmissibleActionPath`, `Papers.arxiv_1805_07273.fwAction`,
  `Papers.arxiv_1805_07273.quasiPotential`: Freidlin–Wentzell action functional `S(φ)` over
  continuously differentiable paths and its infimum `Q_a(x)`.
* `Papers.arxiv_1805_07273.fwAction_eq_potential_diff_add`,
  `Papers.arxiv_1805_07273.quasiPotential_le_fwAction`,
  `Papers.arxiv_1805_07273.le_quasiPotential_of_isSubOrthogonal`,
  `Papers.arxiv_1805_07273.potential_diff_le_quasiPotential_le_fwAction`,
  `Papers.arxiv_1805_07273.fwAction_reversed_predMAP`,
  `Papers.arxiv_1805_07273.quasiPotential_eq_of_isOrthogonal_of_tendsto`: exact action identity,
  pathwise upper bound, global sub-orthogonal lower bound `4 / σ^2 * (U x - U a) ≤ Q_a(x)`,
  two-sided bounds, finite-time reverse-flow identity, and equality along reverse-time predicted
  minimum-action paths converging to `a`.
* `Papers.arxiv_1805_07273.quasiPotential_strict_lt_witness_zero_potential`,
  `Papers.arxiv_1805_07273.quasiPotential_strict_lt_witness_bistable`: sharpness witnesses showing
  strict inequality when `U` vanishes or when `x` lies outside the basin of attraction of `a`.

## Source correspondence

* Sections I–II, Eqs. (2)–(3):
  `Papers.arxiv_1805_07273.curlComponent`,
  `Papers.arxiv_1805_07273.drift_eq_neg_gradient_add_curlComponent`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal`, `Papers.arxiv_1805_07273.IsOrthogonal`,
  `Papers.arxiv_1805_07273.IsOrthogonal.isSubOrthogonal`.
* Section II.A (Eqs. (5)–(8), Footnote 1) & Section V.C (Eq. (35)):
  `Papers.arxiv_1805_07273.IsAdmissibleActionPath`,
  `Papers.arxiv_1805_07273.fwAction`, `Papers.arxiv_1805_07273.quasiPotential`,
  `Papers.arxiv_1805_07273.quasiPotential_le_fwAction`,
  `Papers.arxiv_1805_07273.fwAction_eq_potential_diff_add`,
  `Papers.arxiv_1805_07273.le_quasiPotential_of_isSubOrthogonal`,
  `Papers.arxiv_1805_07273.potential_diff_le_quasiPotential_le_fwAction`,
  `Papers.arxiv_1805_07273.fwAction_reversed_predMAP`,
  `Papers.arxiv_1805_07273.quasiPotential_eq_of_isOrthogonal_of_tendsto`.
* Section II.B (Eqs. (9)–(10)): `Papers.arxiv_1805_07273.IsLyapunovPotential`,
  `Papers.arxiv_1805_07273.IsLyapunovPotential.antitone_along_ode`,
  `Papers.arxiv_1805_07273.inner_gradient_drift_eq`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal.isLyapunovPotential`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal.antitone_along_ode`,
  `Papers.arxiv_1805_07273.IsSubOrthogonal.gradient_eq_zero_of_eq_zero`.

## Formalization notes

The orthogonal equality claim in Section II.A (Footnote 1 and text after Eq. (8)) and Section V.C
(Eq. (35)) requires `f a = 0` and convergence of the reverse-time predicted trajectory to `a`
inside its basin of attraction, as established in
`Papers.arxiv_1805_07273.quasiPotential_eq_of_isOrthogonal_of_tendsto` and witnessed by
`Papers.arxiv_1805_07273.quasiPotential_strict_lt_witness_zero_potential` and
`Papers.arxiv_1805_07273.quasiPotential_strict_lt_witness_bistable`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

noncomputable section

namespace Papers.arxiv_1805_07273

section HilbertDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The remainder ("curl") vector field `f_U(x) = f(x) + ∇ U(x)` in the decomposition
`f(x) = -∇ U(x) + f_U(x)`. -/
def curlComponent (f : E → E) (U : E → ℝ) (x : E) : E :=
  f x + gradient U x

/-- Definitional unfolding of `curlComponent`. -/
theorem curlComponent_def (f : E → E) (U : E → ℝ) :
    curlComponent f U = fun x ↦ f x + gradient U x := by rfl

/-- Pointwise evaluation of `curlComponent`. -/
@[simp, grind =]
theorem curlComponent_apply (f : E → E) (U : E → ℝ) (x : E) :
    curlComponent f U x = f x + gradient U x := by rfl

/-- Additive shift of `U` by a constant leaves `gradient U` unchanged. -/
theorem gradient_add_const (U : E → ℝ) (c : ℝ) (x : E) :
    gradient (fun y ↦ U y + c) x = gradient U x := by
  by_cases h : DifferentiableAt ℝ U x
  · rw [((h.hasGradientAt.hasFDerivAt.add_const c).hasGradientAt).gradient,
      LinearIsometryEquiv.symm_apply_apply]
  · have h' : ¬ DifferentiableAt ℝ (fun y ↦ U y + c) x := fun hd ↦
      h (by simpa using hd.sub_const c)
    rw [gradient_eq_zero_of_not_differentiableAt h, gradient_eq_zero_of_not_differentiableAt h']

/-- Additive shift of `U` by a constant preserves `curlComponent`. -/
theorem curlComponent_add_const (f : E → E) (U : E → ℝ) (c : ℝ) (x : E) :
    curlComponent f (fun y ↦ U y + c) x = curlComponent f U x := by
  simp [curlComponent_apply, gradient_add_const]

/-- Decomposition identity `f(x) = -∇ U(x) + f_U(x)`. -/
theorem drift_eq_neg_gradient_add_curlComponent (f : E → E) (U : E → ℝ) (x : E) :
    f x = -gradient U x + curlComponent f U x := by
  simp [curlComponent_apply]

/-- A decomposition `f = -∇ U + f_U` is **sub-orthogonal** if `⟪∇ U(x), f_U(x)⟫ ≤ 0` for all
`x : E`. -/
def IsSubOrthogonal (f : E → E) (U : E → ℝ) : Prop :=
  ∀ x : E, ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsSubOrthogonal`. -/
theorem isSubOrthogonal_def (f : E → E) (U : E → ℝ) :
    IsSubOrthogonal f U = (∀ x : E, ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ 0) := by rfl

/-- Characterization of `IsSubOrthogonal`. -/
@[simp, grind =]
theorem isSubOrthogonal_iff {f : E → E} {U : E → ℝ} :
    IsSubOrthogonal f U ↔ ∀ x : E, ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ 0 := by rfl

/-- A decomposition `f = -∇ U + f_U` is **orthogonal** if `⟪∇ U(x), f_U(x)⟫ = 0` for all
`x : E`. -/
def IsOrthogonal (f : E → E) (U : E → ℝ) : Prop :=
  ∀ x : E, ⟪gradient U x, curlComponent f U x⟫_ℝ = 0

/-- Definitional unfolding of `IsOrthogonal`. -/
theorem isOrthogonal_def (f : E → E) (U : E → ℝ) :
    IsOrthogonal f U = (∀ x : E, ⟪gradient U x, curlComponent f U x⟫_ℝ = 0) := by rfl

/-- Characterization of `IsOrthogonal`. -/
@[simp, grind =]
theorem isOrthogonal_iff {f : E → E} {U : E → ℝ} :
    IsOrthogonal f U ↔ ∀ x : E, ⟪gradient U x, curlComponent f U x⟫_ℝ = 0 := by rfl

/-- Every orthogonal decomposition is sub-orthogonal. -/
theorem IsOrthogonal.isSubOrthogonal {f : E → E} {U : E → ℝ} (h : IsOrthogonal f U) :
    IsSubOrthogonal f U := fun x ↦ (h x).le

/-- A global potential `U : E → ℝ` is a **Lyapunov function** for `f : E → E` if `0 ≤ U x` and
`⟪∇ U(x), f(x)⟫ ≤ 0` everywhere on `E`. -/
def IsLyapunovPotential (f : E → E) (U : E → ℝ) : Prop :=
  (∀ x : E, 0 ≤ U x) ∧ (∀ x : E, ⟪gradient U x, f x⟫_ℝ ≤ 0)

/-- Definitional unfolding of `IsLyapunovPotential`. -/
theorem isLyapunovPotential_def (f : E → E) (U : E → ℝ) :
    IsLyapunovPotential f U =
      ((∀ x : E, 0 ≤ U x) ∧ (∀ x : E, ⟪gradient U x, f x⟫_ℝ ≤ 0)) := by rfl

/-- Characterization of `IsLyapunovPotential`. -/
@[simp, grind =]
theorem isLyapunovPotential_iff {f : E → E} {U : E → ℝ} :
    IsLyapunovPotential f U ↔
      (∀ x : E, 0 ≤ U x) ∧ (∀ x : E, ⟪gradient U x, f x⟫_ℝ ≤ 0) := by rfl

/-- Algebraic expansion `⟪∇ U(x), f(x)⟫ = -‖∇ U(x)‖^2 + ⟪∇ U(x), f_U(x)⟫`. -/
theorem inner_gradient_drift_eq (f : E → E) (U : E → ℝ) (x : E) :
    ⟪gradient U x, f x⟫_ℝ = -‖gradient U x‖ ^ 2 + ⟪gradient U x, curlComponent f U x⟫_ℝ := by
  have h : f x = -gradient U x + curlComponent f U x :=
    drift_eq_neg_gradient_add_curlComponent f U x
  rw [h, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Sub-orthogonality implies nonpositive directional derivative `⟪∇ U(x), f(x)⟫ ≤ 0`. -/
theorem IsSubOrthogonal.inner_gradient_drift_nonpos {f : E → E} {U : E → ℝ}
    (hsub : IsSubOrthogonal f U) (x : E) :
    ⟪gradient U x, f x⟫_ℝ ≤ 0 := by
  rw [inner_gradient_drift_eq]
  have h1 : 0 ≤ ‖gradient U x‖ ^ 2 := sq_nonneg _
  have h2 : ⟪gradient U x, curlComponent f U x⟫_ℝ ≤ 0 := hsub x
  linarith

/-- Sub-orthogonality together with global nonnegativity implies that `U` is a Lyapunov potential
(`IsLyapunovPotential`). -/
theorem IsSubOrthogonal.isLyapunovPotential {f : E → E} {U : E → ℝ}
    (hnonneg : ∀ x : E, 0 ≤ U x) (hsub : IsSubOrthogonal f U) :
    IsLyapunovPotential f U :=
  ⟨hnonneg, hsub.inner_gradient_drift_nonpos⟩

private lemma antitone_along_ode_of_nonpos {f : E → E} {U : E → ℝ}
    (hdesc : ∀ x : E, ⟪gradient U x, f x⟫_ℝ ≤ 0) (hU : Differentiable ℝ U) {γ : ℝ → E}
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) :
    Antitone (U ∘ γ) := by
  refine antitone_of_deriv_nonpos (fun t ↦ ?_) fun t ↦ ?_
  · exact (hU (γ t)).comp t (hγ t).differentiableAt
  · have hd : HasDerivAt (U ∘ γ) (⟪gradient U (γ t), f (γ t)⟫_ℝ) t := by
      have h1 := ((hU (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hγ t))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        InnerProductSpace.toDual_apply_apply] using h1
    rw [hd.deriv]
    exact hdesc (γ t)

/-- Along any differentiable trajectory of `γ'(t) = f(γ(t))`, a differentiable Lyapunov potential
`U` is nonincreasing (`Antitone`). -/
theorem IsLyapunovPotential.antitone_along_ode {f : E → E} {U : E → ℝ}
    (hlyap : IsLyapunovPotential f U) (hU : Differentiable ℝ U) {γ : ℝ → E}
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) :
    Antitone (U ∘ γ) :=
  antitone_along_ode_of_nonpos hlyap.2 hU hγ

/-- Along any differentiable trajectory of `γ'(t) = f(γ(t))`, a differentiable potential `U` from
a sub-orthogonal decomposition is nonincreasing (`Antitone`). -/
theorem IsSubOrthogonal.antitone_along_ode {f : E → E} {U : E → ℝ}
    (hsub : IsSubOrthogonal f U) (hU : Differentiable ℝ U) {γ : ℝ → E}
    (hγ : ∀ t : ℝ, HasDerivAt γ (f (γ t)) t) :
    Antitone (U ∘ γ) :=
  antitone_along_ode_of_nonpos hsub.inner_gradient_drift_nonpos hU hγ

/-- At any fixed point `f a = 0`, sub-orthogonality forces `∇ U(a) = 0` and `f_U(a) = 0`. -/
theorem IsSubOrthogonal.gradient_eq_zero_of_eq_zero {f : E → E} {U : E → ℝ}
    (hsub : IsSubOrthogonal f U) {a : E} (ha : f a = 0) :
    gradient U a = 0 ∧ curlComponent f U a = 0 := by
  have h := hsub a
  simp only [curlComponent_apply, ha, zero_add, real_inner_self_eq_norm_sq] at h
  have hnorm : ‖gradient U a‖ = 0 := by
    nlinarith [sq_nonneg ‖gradient U a‖, norm_nonneg (gradient U a)]
  have hg : gradient U a = 0 := norm_eq_zero.mp hnorm
  exact ⟨hg, by simp [curlComponent_apply, ha, hg]⟩

end HilbertDecomposition

section ActionBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A path `φ : ℝ → E` on `[0, T]` (`0 ≤ T`) is **action-admissible** from `a` to `x` if `φ 0 = a`,
`φ T = x`, and `φ` admits a continuous derivative on `[0, T]`. Requiring `HasDerivAt` with a
continuous derivative prevents non-integrable paths from triggering Mathlib's `∫ = 0` default. -/
def IsAdmissibleActionPath (a x : E) (T : ℝ) (φ : ℝ → E) : Prop :=
  0 ≤ T ∧ φ 0 = a ∧ φ T = x ∧
    ∃ φ' : ℝ → E, ContinuousOn φ' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t

/-- Definitional unfolding of `IsAdmissibleActionPath`. -/
theorem isAdmissibleActionPath_def (a x : E) (T : ℝ) (φ : ℝ → E) :
    IsAdmissibleActionPath a x T φ =
      (0 ≤ T ∧ φ 0 = a ∧ φ T = x ∧
        ∃ φ' : ℝ → E, ContinuousOn φ' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t) := by rfl

/-- Characterization of `IsAdmissibleActionPath`. -/
@[simp, grind =]
theorem isAdmissibleActionPath_iff {a x : E} {T : ℝ} {φ : ℝ → E} :
    IsAdmissibleActionPath a x T φ ↔
      0 ≤ T ∧ φ 0 = a ∧ φ T = x ∧
        ∃ φ' : ℝ → E, ContinuousOn φ' (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, HasDerivAt φ (φ' t) t := by rfl

/-- The straight-line path `t ↦ a + t • (x - a)` on `[0, 1]` is always action-admissible from `a`
to `x`. -/
theorem isAdmissibleActionPath_linear (a x : E) :
    IsAdmissibleActionPath a x 1 (fun t : ℝ ↦ a + t • (x - a)) := by
  refine ⟨zero_le_one, by simp, by simp, fun _ ↦ x - a, continuousOn_const, fun t _ ↦ ?_⟩
  simpa using ((hasDerivAt_id t).smul_const (x - a)).const_add a

/-- Along an admissible action path `(T, φ)` and a continuous drift `f`, `t ↦ ‖φ'(t) - f(φ(t))‖^2`
is interval-integrable on `0..T`. -/
theorem IsAdmissibleActionPath.intervalIntegrable_action {f : E → E} (hf : Continuous f)
    {a x : E} {T : ℝ} {φ : ℝ → E} (hφ : IsAdmissibleActionPath a x T φ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖deriv φ t - f (φ t)‖ ^ 2) volume 0 T := by
  obtain ⟨hT, -, -, φ', hφ'_cont, hderiv⟩ := hφ
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖φ' t - f (φ t)‖ ^ 2) (Icc 0 T) :=
    ((hφ'_cont.sub (hf.comp_continuousOn hφ_cont)).norm).pow 2
  have hcongr : EqOn (fun t : ℝ ↦ ‖deriv φ t - f (φ t)‖ ^ 2)
      (fun t : ℝ ↦ ‖φ' t - f (φ t)‖ ^ 2) (Icc 0 T) := by
    intro t ht
    dsimp only
    rw [(hderiv t ht).deriv]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  exact (hcont.integrableOn_Icc).congr_fun hcongr.symm measurableSet_Icc

/-- The Freidlin–Wentzell action functional
`S(φ) = (1 / σ^2) * ∫ t in 0..T, ‖φ'(t) - f(φ(t))‖^2`. -/
def fwAction (f : E → E) (σ T : ℝ) (φ : ℝ → E) : ℝ :=
  (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, ‖deriv φ t - f (φ t)‖ ^ 2

/-- Definitional unfolding of `fwAction`. -/
theorem fwAction_def (f : E → E) (σ T : ℝ) (φ : ℝ → E) :
    fwAction f σ T φ = (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, ‖deriv φ t - f (φ t)‖ ^ 2 := by rfl

/-- Pointwise evaluation of `fwAction`. -/
@[simp, grind =]
theorem fwAction_apply (f : E → E) (σ T : ℝ) (φ : ℝ → E) :
    fwAction f σ T φ = (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T, ‖deriv φ t - f (φ t)‖ ^ 2 := by rfl

/-- For `0 ≤ T`, the Freidlin–Wentzell action is nonnegative. -/
theorem fwAction_nonneg (f : E → E) (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) (φ : ℝ → E) :
    0 ≤ fwAction f σ T φ := by
  rw [fwAction_apply]
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) ?_
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- The Freidlin–Wentzell quasi-potential `Q_a(x) = inf_{φ, T} S(φ)` over all action-admissible
paths `(T, φ)` from `a` to `x`. -/
def quasiPotential (f : E → E) (σ : ℝ) (a x : E) : ℝ :=
  sInf {r : ℝ | ∃ T φ, IsAdmissibleActionPath a x T φ ∧ r = fwAction f σ T φ}

/-- Definitional unfolding of `quasiPotential`. -/
theorem quasiPotential_def (f : E → E) (σ : ℝ) (a x : E) :
    quasiPotential f σ a x =
      sInf {r : ℝ | ∃ T φ, IsAdmissibleActionPath a x T φ ∧ r = fwAction f σ T φ} := by rfl

/-- The set of admissible path actions from `a` to `x` is always nonempty and bounded below by
`0`. -/
theorem admissibleActionSet_nonempty_and_bddBelow (f : E → E) (σ : ℝ) (a x : E) :
    let S := {r : ℝ | ∃ T φ, IsAdmissibleActionPath a x T φ ∧ r = fwAction f σ T φ}
    S.Nonempty ∧ BddBelow S := by
  refine ⟨⟨fwAction f σ 1 (fun t : ℝ ↦ a + t • (x - a)),
      1, fun t : ℝ ↦ a + t • (x - a), isAdmissibleActionPath_linear a x, rfl⟩, ?_⟩
  refine ⟨0, ?_⟩
  rintro r ⟨T, φ, hφ, rfl⟩
  exact fwAction_nonneg f σ hφ.1 φ

/-- The quasi-potential `Q_a(x)` is always nonnegative. -/
theorem quasiPotential_nonneg (f : E → E) (σ : ℝ) (a x : E) :
    0 ≤ quasiPotential f σ a x := by
  obtain ⟨hne, _⟩ := admissibleActionSet_nonempty_and_bddBelow f σ a x
  refine Real.sInf_nonneg ?_
  rintro r ⟨T, φ, hφ, rfl⟩
  exact fwAction_nonneg f σ hφ.1 φ

/-- Every action-admissible path from `a` to `x` provides an upper bound `Q_a(x) ≤ S(φ)` on the
quasi-potential. -/
theorem quasiPotential_le_fwAction (f : E → E) (σ : ℝ) {a x : E} {T : ℝ} {φ : ℝ → E}
    (hφ : IsAdmissibleActionPath a x T φ) :
    quasiPotential f σ a x ≤ fwAction f σ T φ := by
  obtain ⟨_, hbdd⟩ := admissibleActionSet_nonempty_and_bddBelow f σ a x
  exact csInf_le hbdd ⟨T, φ, hφ, rfl⟩

private lemma norm_sq_sub_drift_identity (v g w : E) :
    ‖v - (-w + g)‖ ^ 2 = ‖v - w - g‖ ^ 2 + 4 * ⟪w, v⟫_ℝ - 4 * ⟪g, w⟫_ℝ := by
  have h1 : ‖v - (-w + g)‖ ^ 2 = ‖(v - g) + w‖ ^ 2 := by
    rw [show v - (-w + g) = (v - g) + w by abel]
  have h2 : ‖v - w - g‖ ^ 2 = ‖(v - g) - w‖ ^ 2 := by
    rw [show v - w - g = (v - g) - w by abel]
  rw [h1, h2]
  conv_lhs => rw [norm_add_sq_real]
  conv_rhs => rw [norm_sub_sq_real]
  rw [inner_sub_left, real_inner_comm w v, real_inner_comm w g]
  ring

private def hermiteBridge (a y₀ v₀ : E) (t : ℝ) : E :=
  a + (3 * t ^ 2 - 2 * t ^ 3) • (y₀ - a) + (t ^ 3 - t ^ 2) • v₀

private def hermiteBridgeDeriv (a y₀ v₀ : E) (t : ℝ) : E :=
  (6 * t - 6 * t ^ 2) • (y₀ - a) + (3 * t ^ 2 - 2 * t) • v₀

private lemma hermiteBridge_zero (a y₀ v₀ : E) : hermiteBridge a y₀ v₀ 0 = a := by
  simp [hermiteBridge]

private lemma hermiteBridge_one (a y₀ v₀ : E) : hermiteBridge a y₀ v₀ 1 = y₀ := by
  simp [hermiteBridge]
  norm_num

private lemma hermiteBridgeDeriv_zero (a y₀ v₀ : E) : hermiteBridgeDeriv a y₀ v₀ 0 = 0 := by
  simp [hermiteBridgeDeriv]

private lemma hermiteBridgeDeriv_one (a y₀ v₀ : E) : hermiteBridgeDeriv a y₀ v₀ 1 = v₀ := by
  simp [hermiteBridgeDeriv]
  norm_num

private lemma hasDerivAt_hermiteBridge (a y₀ v₀ : E) (t : ℝ) :
    HasDerivAt (hermiteBridge a y₀ v₀) (hermiteBridgeDeriv a y₀ v₀ t) t := by
  have hp1 : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t - 6 * t ^ 2) t := by
    have ha := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
    refine ha.congr_deriv ?_
    ring
  have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 - s ^ 2) (3 * t ^ 2 - 2 * t) t := by
    have hb := (hasDerivAt_pow 3 t).sub (hasDerivAt_pow 2 t)
    refine hb.congr_deriv ?_
    ring
  exact ((hp1.smul_const (y₀ - a)).const_add a).add (hp2.smul_const v₀)

private lemma norm_hermiteBridge_sub_le (a y₀ v₀ : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖hermiteBridge a y₀ v₀ t - a‖ ≤ ‖y₀ - a‖ + ‖v₀‖ := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hc1 : |3 * t ^ 2 - 2 * t ^ 3| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  have hc2 : |t ^ 3 - t ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  calc ‖hermiteBridge a y₀ v₀ t - a‖
      = ‖(3 * t ^ 2 - 2 * t ^ 3) • (y₀ - a) + (t ^ 3 - t ^ 2) • v₀‖ := by
          rw [hermiteBridge, add_assoc, add_sub_cancel_left]
    _ ≤ ‖(3 * t ^ 2 - 2 * t ^ 3) • (y₀ - a)‖ + ‖(t ^ 3 - t ^ 2) • v₀‖ := norm_add_le _ _
    _ = |3 * t ^ 2 - 2 * t ^ 3| * ‖y₀ - a‖ + |t ^ 3 - t ^ 2| * ‖v₀‖ := by
          simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖y₀ - a‖ + 1 * ‖v₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
    _ = ‖y₀ - a‖ + ‖v₀‖ := by ring

private lemma norm_hermiteBridgeDeriv_le (a y₀ v₀ : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖hermiteBridgeDeriv a y₀ v₀ t‖ ≤ 2 * ‖y₀ - a‖ + ‖v₀‖ := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hd1 : |6 * t - 6 * t ^ 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  have hd2 : |3 * t ^ 2 - 2 * t| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  calc ‖hermiteBridgeDeriv a y₀ v₀ t‖
      ≤ ‖(6 * t - 6 * t ^ 2) • (y₀ - a)‖ + ‖(3 * t ^ 2 - 2 * t) • v₀‖ := norm_add_le _ _
    _ = |6 * t - 6 * t ^ 2| * ‖y₀ - a‖ + |3 * t ^ 2 - 2 * t| * ‖v₀‖ := by
          simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 2 * ‖y₀ - a‖ + 1 * ‖v₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hd1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hd2 (norm_nonneg _))
    _ = 2 * ‖y₀ - a‖ + ‖v₀‖ := by ring

private def hermiteSplice (a : E) (ψ : ℝ → E) (T₀ : ℝ) (v₀ : E) (t : ℝ) : E :=
  if t ≤ 1 then hermiteBridge a (ψ T₀) v₀ t else ψ (1 + T₀ - t)

private def hermiteSpliceDeriv (a : E) (ψ : ℝ → E) (g : E → E) (T₀ : ℝ) (t : ℝ) : E :=
  if t ≤ 1 then hermiteBridgeDeriv a (ψ T₀) (g (ψ T₀)) t else g (ψ (1 + T₀ - t))

private lemma hermiteSplice_admissible_and_deriv (a x : E) (g : E → E) (hg_cont : Continuous g)
    {ψ : ℝ → E} (hψ0 : ψ 0 = x) (hψ_ode : ∀ t : ℝ, HasDerivAt ψ (-(g (ψ t))) t)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    let φ := hermiteSplice a ψ T₀ (g (ψ T₀))
    let φ' := hermiteSpliceDeriv a ψ g T₀
    IsAdmissibleActionPath a x (1 + T₀) φ ∧ (∀ t : ℝ, HasDerivAt φ (φ' t) t) ∧ Continuous φ' := by
  intro φ φ'
  let y₀ : E := ψ T₀
  let v₀ : E := g y₀
  have hψ_rev_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ ψ (1 + T₀ - s)) (g (ψ (1 + T₀ - t))) t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 + T₀ - s) (-1 : ℝ) t :=
      ((hasDerivAt_const t (1 + T₀)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hc := (hψ_ode (1 + T₀ - t)).scomp t hsub
    change HasDerivAt (fun s : ℝ ↦ ψ (1 + T₀ - s)) _ t at hc
    refine hc.congr_deriv ?_
    simp
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    rcases lt_trichotomy t 1 with ht | rfl | ht
    · have hev : φ =ᶠ[𝓝 t] hermiteBridge a y₀ v₀ := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        simp [φ, hermiteSplice, y₀, v₀, hs.le]
      have hd := (hasDerivAt_hermiteBridge a y₀ v₀ t).congr_of_eventuallyEq hev
      simpa [φ', hermiteSpliceDeriv, ht.le] using hd
    · have hleft : HasDerivWithinAt φ v₀ (Iic 1) 1 := by
        have heq : EqOn φ (hermiteBridge a y₀ v₀) (Iic 1) := fun s hs ↦ by
          simp [φ, hermiteSplice, y₀, v₀, Set.mem_Iic.mp hs]
        have h1 := ((hasDerivAt_hermiteBridge a y₀ v₀ 1).hasDerivWithinAt).congr heq
          (by simp [φ, hermiteSplice, y₀, v₀])
        rwa [hermiteBridgeDeriv_one] at h1
      have hright : HasDerivWithinAt φ v₀ (Ici 1) 1 := by
        have heq : EqOn φ (fun s ↦ ψ (1 + T₀ - s)) (Ici 1) := fun s hs ↦ by
          by_cases h1 : s ≤ 1
          · have hs1 : s = 1 := le_antisymm h1 hs
            subst hs1
            simp [φ, hermiteSplice, hermiteBridge_one]
          · simp [φ, hermiteSplice, h1]
        have h1 := ((hψ_rev_deriv 1).hasDerivWithinAt).congr heq
          (by simp [φ, hermiteSplice, hermiteBridge_one])
        simpa [v₀, y₀] using h1
      have hunion := hasDerivWithinAt_univ.mp (by simpa [Iic_union_Ici] using hleft.union hright)
      simpa [φ', hermiteSpliceDeriv, hermiteBridgeDeriv_one, v₀, y₀] using hunion
    · have hev : φ =ᶠ[𝓝 t] fun s ↦ ψ (1 + T₀ - s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp [φ, hermiteSplice, not_le.mpr hs]
      have hd := (hψ_rev_deriv t).congr_of_eventuallyEq hev
      simpa [φ', hermiteSpliceDeriv, not_le.mpr ht] using hd
  have hφ'_cont : Continuous φ' := by
    have h1 : Continuous (hermiteBridgeDeriv a y₀ v₀) := by
      unfold hermiteBridgeDeriv
      fun_prop
    have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun s ↦ (hψ_ode s).continuousAt
    have h2 : Continuous (fun t : ℝ ↦ g (ψ (1 + T₀ - t))) :=
      hg_cont.comp (hψ_cont.comp (by fun_prop))
    refine Continuous.if_le h1 h2 continuous_id continuous_const fun t ht ↦ ?_
    have ht1 : t = 1 := ht
    subst ht1
    simp [hermiteBridgeDeriv_one]
  have hT_nonneg : 0 ≤ 1 + T₀ := by linarith
  have hφ_adm : IsAdmissibleActionPath a x (1 + T₀) φ := by
    refine ⟨hT_nonneg, ?_, ?_, φ', hφ'_cont.continuousOn, fun t _ ↦ hφ_deriv t⟩
    · simp [φ, hermiteSplice, hermiteBridge_zero]
    · by_cases h1 : 1 + T₀ ≤ 1
      · have hT0 : T₀ = 0 := by linarith
        subst hT0
        simp [φ, hermiteSplice, hermiteBridge_one, hψ0]
      · simp [φ, hermiteSplice, h1, hψ0]
  exact ⟨hφ_adm, hφ_deriv, hφ'_cont⟩

private lemma hermiteSplice_residual_integral_le (a : E) (g : E → E) (hg_cont : Continuous g)
    (hga : g a = 0) (ψ : ℝ → E) {T₀ r η : ℝ} (hT₀ : 0 ≤ T₀) (hr_pos : 0 < r)
    (hφ_deriv : ∀ t : ℝ,
      HasDerivAt (hermiteSplice a ψ T₀ (g (ψ T₀))) (hermiteSpliceDeriv a ψ g T₀ t) t)
    (hφ'_cont : Continuous (hermiteSpliceDeriv a ψ g T₀))
    (hr : ∀ ⦃y : E⦄, dist y a < r → dist (g y) (g a) < η / 2)
    (hy₀_norm : ‖ψ T₀ - a‖ < min (r / 4) (η / 6))
    (hv₀_norm : ‖g (ψ T₀)‖ < min (r / 4) (η / 6)) :
    ∫ t in (0 : ℝ)..(1 + T₀),
      ‖hermiteSpliceDeriv a ψ g T₀ t - g (hermiteSplice a ψ T₀ (g (ψ T₀)) t)‖ ^ 2 ≤ η ^ 2 := by
  let y₀ : E := ψ T₀
  let v₀ : E := g y₀
  let φ := hermiteSplice a ψ T₀ v₀
  let φ' := hermiteSpliceDeriv a ψ g T₀
  have hbound_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ' t - g (φ t)‖ ≤ η := by
    intro t ht
    have ht1 : t ≤ 1 := ht.2
    have hφt : φ t = hermiteBridge a y₀ v₀ t := by simp [φ, hermiteSplice, y₀, v₀, ht1]
    have hφ't : φ' t = hermiteBridgeDeriv a y₀ v₀ t := by
      simp [φ', hermiteSpliceDeriv, y₀, v₀, ht1]
    have hdist_bridge : dist (hermiteBridge a y₀ v₀ t) a < r := by
      rw [dist_eq_norm]
      have hb := norm_hermiteBridge_sub_le a y₀ v₀ ht
      have h1 : ‖y₀ - a‖ < r / 4 := lt_of_lt_of_le hy₀_norm (min_le_left _ _)
      have h2 : ‖v₀‖ < r / 4 := lt_of_lt_of_le hv₀_norm (min_le_left _ _)
      linarith
    have hg_small : ‖g (hermiteBridge a y₀ v₀ t)‖ < η / 2 := by
      have hr' := hr hdist_bridge
      rwa [dist_eq_norm, hga, sub_zero] at hr'
    have hd_small : ‖hermiteBridgeDeriv a y₀ v₀ t‖ ≤ η / 2 := by
      have hd := norm_hermiteBridgeDeriv_le a y₀ v₀ ht
      have h1 : ‖y₀ - a‖ < η / 6 := lt_of_lt_of_le hy₀_norm (min_le_right _ _)
      have h2 : ‖v₀‖ < η / 6 := lt_of_lt_of_le hv₀_norm (min_le_right _ _)
      linarith
    rw [hφ't, hφt]
    calc ‖hermiteBridgeDeriv a y₀ v₀ t - g (hermiteBridge a y₀ v₀ t)‖
        ≤ ‖hermiteBridgeDeriv a y₀ v₀ t‖ + ‖g (hermiteBridge a y₀ v₀ t)‖ := norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add hd_small hg_small.le
      _ = η := add_halves η
  have hT_nonneg : 0 ≤ 1 + T₀ := by linarith
  have hφ_cont_all : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hint_res : IntervalIntegrable (fun t : ℝ ↦ ‖φ' t - g (φ t)‖ ^ 2) volume 0 (1 + T₀) :=
    (((hφ'_cont.sub (hg_cont.comp hφ_cont_all)).norm).pow 2).intervalIntegrable 0 (1 + T₀)
  have hint_01 : IntervalIntegrable (fun t : ℝ ↦ ‖φ' t - g (φ t)‖ ^ 2) volume 0 1 :=
    hint_res.mono_set (uIcc_subset_uIcc_left
      (by rw [uIcc_of_le hT_nonneg]; exact ⟨zero_le_one, by linarith⟩))
  have hint_1T : IntervalIntegrable (fun t : ℝ ↦ ‖φ' t - g (φ t)‖ ^ 2) volume 1 (1 + T₀) :=
    hint_res.mono_set (uIcc_subset_uIcc_right
      (by rw [uIcc_of_le hT_nonneg]; exact ⟨zero_le_one, by linarith⟩))
  have hsplit : ∫ t in (0 : ℝ)..(1 + T₀), ‖φ' t - g (φ t)‖ ^ 2 =
      (∫ t in (0 : ℝ)..1, ‖φ' t - g (φ t)‖ ^ 2) +
        ∫ t in (1 : ℝ)..(1 + T₀), ‖φ' t - g (φ t)‖ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1T).symm
  have htail_zero : ∫ t in (1 : ℝ)..(1 + T₀), ‖φ' t - g (φ t)‖ ^ 2 = 0 := by
    have hcongr : EqOn (fun t : ℝ ↦ ‖φ' t - g (φ t)‖ ^ 2) (fun _ ↦ (0 : ℝ))
        (Icc 1 (1 + T₀)) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht1
      · simp [φ, φ', hermiteSplice, hermiteSpliceDeriv, hermiteBridge_one, hermiteBridgeDeriv_one]
      · have hnot : ¬ t ≤ 1 := not_le.mpr ht1
        simp [φ, φ', hermiteSplice, hermiteSpliceDeriv, hnot]
    rw [intervalIntegral.integral_congr (uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + T₀) ▸ hcongr)]
    simp
  have hhead_le : ∫ t in (0 : ℝ)..1, ‖φ' t - g (φ t)‖ ^ 2 ≤ η ^ 2 := by
    have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖φ' t - g (φ t)‖ ^ 2 ≤ η ^ 2 := fun t ht ↦
      pow_le_pow_left₀ (norm_nonneg _) (hbound_norm t ht) 2
    simpa using intervalIntegral.integral_mono_on zero_le_one hint_01 intervalIntegrable_const hle
  rw [hsplit, htail_zero, add_zero]
  exact hhead_le

end ActionBasic

section ActionGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Freidlin–Wentzell action decomposition identity**: for any `C^1` potential `U`
(`Differentiable ℝ U` with continuous `gradient U`), continuous drift `f`, `σ ≠ 0`, and
action-admissible path `(T, φ)` from `a` to `x`,
`S(φ) = (4 / σ^2)(U x - U a) + (1 / σ^2) ∫_0^T (‖φ' - ∇ U - f_U‖^2 - 4 ⟪f_U, ∇ U⟫)`. -/
theorem fwAction_eq_potential_diff_add {f : E → E} {U : E → ℝ}
    (hf : Continuous f) (hU : Differentiable ℝ U) (hgrad : Continuous (gradient U))
    {σ : ℝ} (hσ : σ ≠ 0) {a x : E} {T : ℝ} {φ : ℝ → E}
    (hφ : IsAdmissibleActionPath a x T φ) :
    fwAction f σ T φ =
      4 / σ ^ 2 * (U x - U a) +
        (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T,
          (‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
            4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) := by
  rcases hφ with ⟨hT, hφ0, hφT, φ', hφ'_cont, hderiv⟩
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  have hUφ_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s : ℝ ↦ U (φ s)) ⟪gradient U (φ t), φ' t⟫_ℝ t := fun t ht ↦ by
    have h1 := (hU (φ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hderiv t ht)
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply] using h1
  have hgrad_cont : ContinuousOn (fun t : ℝ ↦ gradient U (φ t)) (Icc 0 T) :=
    hgrad.comp_continuousOn hφ_cont
  have hf_cont : ContinuousOn (fun t : ℝ ↦ f (φ t)) (Icc 0 T) :=
    hf.comp_continuousOn hφ_cont
  have hcurl_cont : ContinuousOn (fun t : ℝ ↦ curlComponent f U (φ t)) (Icc 0 T) :=
    hf_cont.add hgrad_cont
  have h_inner_cont : ContinuousOn (fun t : ℝ ↦ ⟪gradient U (φ t), φ' t⟫_ℝ) (Icc 0 T) :=
    hgrad_cont.inner hφ'_cont
  have h_inner_int : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient U (φ t), φ' t⟫_ℝ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact h_inner_cont.integrableOn_Icc
  have hftc : ∫ t in (0 : ℝ)..T, ⟪gradient U (φ t), φ' t⟫_ℝ = U x - U a := by
    have hUφ_cont : ContinuousOn (fun s : ℝ ↦ U (φ s)) (Icc 0 T) :=
      hU.continuous.comp_continuousOn hφ_cont
    have h1 : ∫ t in (0 : ℝ)..T, ⟪gradient U (φ t), φ' t⟫_ℝ = U (φ T) - U (φ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hUφ_cont
        (fun t ht ↦ (hUφ_deriv t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) h_inner_int
    rwa [hφT, hφ0] at h1
  have hres_cont : ContinuousOn
      (fun t : ℝ ↦ ‖φ' t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) (Icc 0 T) :=
    (((hφ'_cont.sub hgrad_cont).sub hcurl_cont).norm.pow 2).sub
      (continuousOn_const.mul (hcurl_cont.inner hgrad_cont))
  have hres_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖φ' t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact hres_cont.integrableOn_Icc
  have hcongr_lhs : EqOn (fun t : ℝ ↦ ‖deriv φ t - f (φ t)‖ ^ 2)
      (fun t : ℝ ↦ (‖φ' t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) +
        4 * ⟪gradient U (φ t), φ' t⟫_ℝ) (Icc 0 T) := by
    intro t ht
    dsimp only
    rw [(hderiv t ht).deriv]
    have hd : f (φ t) = -gradient U (φ t) + curlComponent f U (φ t) :=
      drift_eq_neg_gradient_add_curlComponent f U (φ t)
    conv_lhs => rw [hd]
    rw [norm_sq_sub_drift_identity (φ' t) (curlComponent f U (φ t)) (gradient U (φ t))]
    ring
  have hcongr_rhs : EqOn
      (fun t : ℝ ↦ ‖φ' t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ)
      (fun t : ℝ ↦ ‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) (Icc 0 T) := by
    intro t ht
    dsimp only
    rw [(hderiv t ht).deriv]
  have hint_lhs : ∫ t in (0 : ℝ)..T, ‖deriv φ t - f (φ t)‖ ^ 2 =
      (∫ t in (0 : ℝ)..T,
        (‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
          4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ)) +
        4 * (U x - U a) := by
    rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hcongr_lhs)]
    rw [intervalIntegral.integral_add hres_int (h_inner_int.const_mul 4)]
    rw [intervalIntegral.integral_const_mul, hftc]
    rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hcongr_rhs)]
  rw [fwAction_apply, hint_lhs]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  ring

/-- **Quasi-potential lower bound**: if `f = -∇ U + f_U` is sub-orthogonal for a `C^1` potential
`U` (`Differentiable ℝ U` with continuous `gradient U`), continuous `f`, and `σ ≠ 0`, then
`(4 / σ^2)(U(x) - U(a)) ≤ Q_a(x)`. -/
theorem le_quasiPotential_of_isSubOrthogonal {f : E → E} {U : E → ℝ}
    (hf : Continuous f) (hU : Differentiable ℝ U) (hgrad : Continuous (gradient U))
    (hsub : IsSubOrthogonal f U) {σ : ℝ} (hσ : σ ≠ 0) (a x : E) :
    4 / σ ^ 2 * (U x - U a) ≤ quasiPotential f σ a x := by
  obtain ⟨hne, _⟩ := admissibleActionSet_nonempty_and_bddBelow f σ a x
  refine le_csInf hne ?_
  rintro r ⟨T, φ, hφ, rfl⟩
  rw [fwAction_eq_potential_diff_add hf hU hgrad hσ hφ]
  have hT : 0 ≤ T := hφ.1
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
      (‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) := by
    refine intervalIntegral.integral_nonneg hT fun t _ ↦ ?_
    have h1 : 0 ≤ ‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 := sq_nonneg _
    have h2 : ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ ≤ 0 := by
      rw [real_inner_comm]
      exact hsub (φ t)
    linarith
  have hmul : 0 ≤ (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..T,
      (‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) hint_nn
  linarith

/-- **Two-sided quasi-potential bounds**: if `f = -∇ U + f_U` is sub-orthogonal for a `C^1`
potential `U`, `f` is continuous, `σ ≠ 0`, and `(T, φ)` is any action-admissible path from `a` to
`x`, then `(4 / σ^2)(U(x) - U(a)) ≤ Q_a(x) ≤ S(φ)`. -/
theorem potential_diff_le_quasiPotential_le_fwAction {f : E → E} {U : E → ℝ}
    (hf : Continuous f) (hU : Differentiable ℝ U) (hgrad : Continuous (gradient U))
    (hsub : IsSubOrthogonal f U) {σ : ℝ} (hσ : σ ≠ 0) {a x : E} {T : ℝ} {φ : ℝ → E}
    (hφ : IsAdmissibleActionPath a x T φ) :
    4 / σ ^ 2 * (U x - U a) ≤ quasiPotential f σ a x ∧
      quasiPotential f σ a x ≤ fwAction f σ T φ :=
  ⟨le_quasiPotential_of_isSubOrthogonal hf hU hgrad hsub hσ a x,
    quasiPotential_le_fwAction f σ hφ⟩

/-- **Finite-time reverse-flow predicted MAP identity**: if `ψ` solves the reverse-time ODE
`ψ'(t) = -(∇ U(ψ(t)) + f_U(ψ(t)))` on `[0, T]` (`0 ≤ T`) with `ψ 0 = x` and `ψ T = a`, then the
time-reversed path `φ(t) := ψ(T - t)` is action-admissible from `a` to `x`, bounds `Q_a(x)` from
above, and satisfies
`S(φ) = (4 / σ^2)(U(x) - U(a)) - (4 / σ^2) ∫_0^T ⟪f_U(φ(t)), ∇ U(φ(t))⟫ dt`. -/
theorem fwAction_reversed_predMAP {f : E → E} {U : E → ℝ}
    (hf : Continuous f) (hU : Differentiable ℝ U) (hgrad : Continuous (gradient U))
    {σ : ℝ} (hσ : σ ≠ 0) {a x : E} {T : ℝ} (hT : 0 ≤ T) {ψ : ℝ → E}
    (hψ0 : ψ 0 = x) (hψT : ψ T = a)
    (hψ_ode : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt ψ (-(gradient U (ψ t) + curlComponent f U (ψ t))) t) :
    let φ : ℝ → E := fun t ↦ ψ (T - t)
    IsAdmissibleActionPath a x T φ ∧
      quasiPotential f σ a x ≤ fwAction f σ T φ ∧
      fwAction f σ T φ =
        4 / σ ^ 2 * (U x - U a) -
          4 / σ ^ 2 * ∫ t in (0 : ℝ)..T, ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ := by
  intro φ
  let g : E → E := fun y ↦ gradient U y + curlComponent f U y
  have hg_cont : Continuous g := hgrad.add (hf.add hgrad)
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt φ (g (φ t)) t := by
    intro t ht
    have ht' : T - t ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1 : ℝ) t :=
      ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hc := (hψ_ode (T - t) ht').scomp t hsub
    change HasDerivAt φ _ t at hc
    refine hc.congr_deriv ?_
    rw [neg_smul, one_smul, neg_neg]
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) T) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn (fun t ↦ g (φ t)) (Icc (0 : ℝ) T) :=
    hg_cont.comp_continuousOn hφ_cont
  have hφ_adm : IsAdmissibleActionPath a x T φ :=
    ⟨hT, by simp [φ, hψT], by simp [φ, hψ0], fun t ↦ g (φ t), hφ'_cont, hφ_deriv⟩
  have hQ_le : quasiPotential f σ a x ≤ fwAction f σ T φ :=
    quasiPotential_le_fwAction f σ hφ_adm
  have h_decomp := fwAction_eq_potential_diff_add hf hU hgrad hσ hφ_adm
  have hcongr : EqOn
      (fun t : ℝ ↦ ‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ)
      (fun t : ℝ ↦ -(4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ))
      (Icc (0 : ℝ) T) := by
    intro t ht
    dsimp only
    rw [(hφ_deriv t ht).deriv]
    have hzero : g (φ t) - gradient U (φ t) - curlComponent f U (φ t) = 0 := by
      simp [g]
    rw [hzero, norm_zero, sq, mul_zero, zero_sub]
  have hint_eq : ∫ t in (0 : ℝ)..T,
        (‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
          4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) =
      -(4 * ∫ t in (0 : ℝ)..T, ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) := by
    rw [intervalIntegral.integral_congr (uIcc_of_le hT ▸ hcongr),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hint_eq] at h_decomp
  refine ⟨hφ_adm, hQ_le, ?_⟩
  rw [h_decomp]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  ring

/-- **Exact quasi-potential formula for orthogonal decompositions**: if `f = -∇ U + f_U` is
orthogonal, `U` is `C^1` (`Differentiable ℝ U` with continuous `gradient U`), `f` is continuous
with fixed point `f a = 0`, `σ ≠ 0`, and `ψ` starts at `ψ 0 = x`, solves
`ψ'(t) = -(∇ U(ψ(t)) + f_U(ψ(t)))`, and converges to `a` as `t → ∞`, then
`Q_a(x) = (4 / σ^2)(U(x) - U(a))`. -/
theorem quasiPotential_eq_of_isOrthogonal_of_tendsto {f : E → E} {U : E → ℝ}
    (hf : Continuous f) (hU : Differentiable ℝ U) (hgrad : Continuous (gradient U))
    (horth : IsOrthogonal f U) {σ : ℝ} (hσ : σ ≠ 0) {a x : E} (ha : f a = 0)
    {ψ : ℝ → E} (hψ0 : ψ 0 = x)
    (hψ_ode : ∀ t : ℝ, HasDerivAt ψ (-(gradient U (ψ t) + curlComponent f U (ψ t))) t)
    (hψ_lim : Tendsto ψ atTop (𝓝 a)) :
    quasiPotential f σ a x = 4 / σ ^ 2 * (U x - U a) := by
  refine le_antisymm ?_
    (le_quasiPotential_of_isSubOrthogonal hf hU hgrad horth.isSubOrthogonal hσ a x)
  let g : E → E := fun y ↦ gradient U y + curlComponent f U y
  have hg_cont : Continuous g := hgrad.add (hf.add hgrad)
  have hga : g a = 0 := by
    obtain ⟨hga1, _⟩ := horth.isSubOrthogonal.gradient_eq_zero_of_eq_zero ha
    simp [g, hga1, ha]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hδ_mul : 0 < ε * σ ^ 2 := mul_pos hε (sq_pos_of_ne_zero hσ)
  let η : ℝ := Real.sqrt (ε * σ ^ 2 / 8)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (η / 2) (half_pos hη)
  have hη_min : 0 < min (r / 4) (η / 6) := lt_min (by positivity) (by positivity)
  have hball : ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ‖ψ T₀ - a‖ < min (r / 4) (η / 6) ∧ ‖g (ψ T₀)‖ < min (r / 4) (η / 6) := by
    have h1 : ∀ᶠ t in atTop, ‖ψ t - a‖ < min (r / 4) (η / 6) := by
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp hψ_lim) _ hη_min
    have hglim : Tendsto (fun t ↦ g (ψ t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hga] using (hg_cont.continuousAt.tendsto).comp hψ_lim
    have h2 : ∀ᶠ t in atTop, ‖g (ψ t)‖ < min (r / 4) (η / 6) := by
      simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp hglim) _ hη_min
    obtain ⟨T₀, hT₀⟩ := ((eventually_ge_atTop (0 : ℝ)).and (h1.and h2)).exists
    exact ⟨T₀, hT₀.1, hT₀.2⟩
  obtain ⟨T₀, hT₀, hy₀_norm, hv₀_norm⟩ := hball
  obtain ⟨hφ_adm, hφ_deriv, hφ'_cont⟩ :=
    hermiteSplice_admissible_and_deriv a x g hg_cont hψ0 hψ_ode hT₀
  let φ := hermiteSplice a ψ T₀ (g (ψ T₀))
  let φ' := hermiteSpliceDeriv a ψ g T₀
  have hQ_le := quasiPotential_le_fwAction f σ hφ_adm
  rw [fwAction_eq_potential_diff_add hf hU hgrad hσ hφ_adm] at hQ_le
  have horth_zero : ∀ t : ℝ, ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ = 0 := fun t ↦ by
    rw [real_inner_comm]
    exact horth (φ t)
  have hres_eq : (fun t : ℝ ↦
      ‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
        4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) =
      fun t : ℝ ↦ ‖φ' t - g (φ t)‖ ^ 2 := by
    funext t
    rw [(hφ_deriv t).deriv, horth_zero t]
    have hsub : φ' t - gradient U (φ t) - curlComponent f U (φ t) = φ' t - g (φ t) := by
      simp [g, sub_sub]
    rw [hsub, mul_zero, sub_zero]
  rw [hres_eq] at hQ_le
  have hint_le := hermiteSplice_residual_integral_le a g hg_cont hga ψ hT₀ hr_pos hφ_deriv
    hφ'_cont hr hy₀_norm hv₀_norm
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have h_inv_le : (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..(1 + T₀), ‖φ' t - g (φ t)‖ ^ 2 ≤ ε := by
    have h1 : (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..(1 + T₀), ‖φ' t - g (φ t)‖ ^ 2 ≤ (σ ^ 2)⁻¹ * η ^ 2 :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hσ2_pos.le)
    have hη_sq : η ^ 2 = ε * σ ^ 2 / 8 := Real.sq_sqrt (by positivity)
    rw [hη_sq] at h1
    have h2 : (σ ^ 2)⁻¹ * (ε * σ ^ 2 / 8) = ε / 8 := by field_simp [hσ2_pos.ne']
    linarith
  linarith

/-- **Sharpness witness 1 (trivial zero potential)**: for the globally asymptotically stable linear
system `f(x) = -x` on `EuclideanSpace ℝ (Fin 1)`, `U ≡ 0` gives an orthogonal decomposition and
every point lies in the deterministic basin of `0`, yet `Q_0(x) > 0 = (4 / σ^2)(U x - U 0)` for
`x ≠ 0` because the reverse-time predicted flow `-∇ U - f_U = -f` repels from `0`. -/
theorem quasiPotential_strict_lt_witness_zero_potential {σ : ℝ} (hσ : σ ≠ 0) :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let x : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm ![1]
    IsOrthogonal f U ∧ x ≠ 0 ∧
      4 / σ ^ 2 * (U x - U 0) < quasiPotential f σ 0 x := by
  intro f U x
  have hU : IsOrthogonal f U := by
    intro y
    simp [U]
  have hx : x ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [x] at h
  refine ⟨hU, hx, ?_⟩
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  have hV_grad : ∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt V y y := by
    intro y
    have hV_fderiv : HasFDerivAt V (innerSL ℝ y) y := by
      have hm := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (1 / 2 : ℝ)
      refine hm.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    rwa [hasGradientAt_iff_hasFDerivAt]
  have hV_diff : Differentiable ℝ V := fun y ↦ (hV_grad y).differentiableAt
  have hV_ge : ∀ y, gradient V y = y := fun y ↦ (hV_grad y).gradient
  have hV_gcont : Continuous (gradient V) := by
    rw [show gradient V = id from funext hV_ge]
    exact continuous_id
  have hV_orth : IsSubOrthogonal f V := by
    intro y
    simp [curlComponent_apply, f, hV_ge]
  have hlow := le_quasiPotential_of_isSubOrthogonal continuous_neg hV_diff hV_gcont hV_orth hσ 0 x
  have hVx : 0 < V x := by
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [V]
    positivity
  have hV0 : V 0 = 0 := by simp [V]
  have hσ2 : 0 < 4 / σ ^ 2 := div_pos (by norm_num) (sq_pos_of_ne_zero hσ)
  have hpos : 0 < 4 / σ ^ 2 * (V x - V 0) := by
    rw [hV0, sub_zero]
    exact mul_pos hσ2 hVx
  have hU0 : 4 / σ ^ 2 * (U x - U 0) = 0 := by simp [U]
  linarith

/-- **Sharpness witness 2 (points outside the basin of attraction)**: for the 1D bistable system
`f(x) = x - x^3` with exact orthogonal potential `U(x) = x^4 / 4 - x^2 / 2 + 1 / 4`, both `a = -1`
and `x = 1` are fixed points with `U(-1) = U(1) = 0`, yet every path from `-1` to `1` must cross
the barrier `0` (`U(0) = 1 / 4`), so `Q_{-1}(1) ≥ 1 / σ^2 > 0 = (4 / σ^2)(U(1) - U(-1))`. -/
theorem quasiPotential_strict_lt_witness_bistable {σ : ℝ} (hσ : σ ≠ 0) :
    let f : ℝ → ℝ := fun x ↦ x - x ^ 3
    let U : ℝ → ℝ := fun x ↦ x ^ 4 / 4 - x ^ 2 / 2 + 1 / 4
    IsOrthogonal f U ∧ f (-1) = 0 ∧ f 1 = 0 ∧
      4 / σ ^ 2 * (U 1 - U (-1)) < quasiPotential f σ (-1) 1 := by
  intro f U
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hU_deriv : ∀ x : ℝ, HasDerivAt U (x ^ 3 - x) x := by
    intro x
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) (x ^ 3) x := by
      have hd := (hasDerivAt_pow 4 x).div_const 4
      refine hd.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have hd := (hasDerivAt_pow 2 x).div_const 2
      refine hd.congr_deriv ?_
      ring
    exact (h4.sub h2).add_const (1 / 4)
  have hU_diff : Differentiable ℝ U := fun x ↦ (hU_deriv x).differentiableAt
  have hgrad_eq : ∀ x : ℝ, gradient U x = x ^ 3 - x := fun x ↦ by
    rw [gradient_eq_deriv', (hU_deriv x).deriv]
  have hgrad_cont : Continuous (gradient U) := by
    rw [show gradient U = fun x : ℝ ↦ x ^ 3 - x from funext hgrad_eq]
    fun_prop
  have horth : IsOrthogonal f U := by
    intro x
    have hc : curlComponent f U x = 0 := by
      simp [curlComponent_apply, f, hgrad_eq]
    rw [hc, inner_zero_right]
  refine ⟨horth, by norm_num [f], by norm_num [f], ?_⟩
  have hU_diff_val : 4 / σ ^ 2 * (U 1 - U (-1)) = 0 := by norm_num [U]
  rw [hU_diff_val]
  obtain ⟨hne, _⟩ := admissibleActionSet_nonempty_and_bddBelow f σ (-1) 1
  have hge : 1 / σ ^ 2 ≤ quasiPotential f σ (-1) 1 := by
    refine le_csInf hne ?_
    rintro r ⟨T, φ, hφ, rfl⟩
    rcases hφ with ⟨hT, hφ0, hφT, φ', hφ'_cont, hderiv⟩
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    have hivt : (0 : ℝ) ∈ Icc (φ 0) (φ T) := by
      rw [hφ0, hφT]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨t₀, ht₀, hφt₀⟩ := intermediate_value_Icc hT hφ_cont hivt
    have hφ_sub : IsAdmissibleActionPath (-1 : ℝ) 0 t₀ φ :=
      ⟨ht₀.1, hφ0, hφt₀, φ', hφ'_cont.mono (Icc_subset_Icc_right ht₀.2),
        fun t ht ↦ hderiv t (Icc_subset_Icc_right ht₀.2 ht)⟩
    have hlow := fwAction_eq_potential_diff_add hf_cont hU_diff hgrad_cont hσ hφ_sub
    have hsub_val : 4 / σ ^ 2 * (U 0 - U (-1)) = 1 / σ ^ 2 := by norm_num [U]
    have hnn_res : 0 ≤ (σ ^ 2)⁻¹ * ∫ t in (0 : ℝ)..t₀,
        (‖deriv φ t - gradient U (φ t) - curlComponent f U (φ t)‖ ^ 2 -
          4 * ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ) := by
      refine mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) ?_
      refine intervalIntegral.integral_nonneg ht₀.1 fun t _ ↦ ?_
      have horth_t : ⟪curlComponent f U (φ t), gradient U (φ t)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact horth (φ t)
      rw [horth_t, mul_zero, sub_zero]
      exact sq_nonneg _
    have hact_sub : 1 / σ ^ 2 ≤ fwAction f σ t₀ φ := by linarith
    have hint_all := (IsAdmissibleActionPath.intervalIntegrable_action hf_cont
      ⟨hT, hφ0, hφT, φ', hφ'_cont, hderiv⟩)
    have hint_t₀ : IntervalIntegrable (fun t : ℝ ↦ ‖deriv φ t - f (φ t)‖ ^ 2) volume 0 t₀ :=
      hint_all.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht₀))
    have hint_tail : IntervalIntegrable (fun t : ℝ ↦ ‖deriv φ t - f (φ t)‖ ^ 2) volume t₀ T :=
      hint_all.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le hT]; exact ht₀))
    have hsplit_act : ∫ t in (0 : ℝ)..T, ‖deriv φ t - f (φ t)‖ ^ 2 =
        (∫ t in (0 : ℝ)..t₀, ‖deriv φ t - f (φ t)‖ ^ 2) +
          ∫ t in t₀..T, ‖deriv φ t - f (φ t)‖ ^ 2 :=
      (intervalIntegral.integral_add_adjacent_intervals hint_t₀ hint_tail).symm
    have htail_nn : 0 ≤ ∫ t in t₀..T, ‖deriv φ t - f (φ t)‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ sq_nonneg _
    have hmono : fwAction f σ t₀ φ ≤ fwAction f σ T φ := by
      rw [fwAction_apply, fwAction_apply, hsplit_act]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn)
        (inv_nonneg.mpr (sq_nonneg σ))
    exact hact_sub.trans hmono
  have hσ_pos : 0 < 1 / σ ^ 2 := div_pos one_pos (sq_pos_of_ne_zero hσ)
  linarith

end ActionGradient

end Papers.arxiv_1805_07273
