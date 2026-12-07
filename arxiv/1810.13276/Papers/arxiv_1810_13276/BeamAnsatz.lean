module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Nicole Gehring, Markus
   Schöberl, "On the Calculation of Differential Parametrizations for the Feedforward Control of
   an Euler-Bernoulli Beam", arXiv:1810.13276v1, https://arxiv.org/abs/1810.13276, DOI:
   https://doi.org/10.1007/978-3-030-79325-8_11. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GevreyBump.Basic
public import PaperLib.Analysis.Analytic.Gevrey.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Series Ansatz and Formal Differential Parametrizations of the Euler-Bernoulli Beam

This module formalizes the foundational PDE model, Gevrey regularity on the nonnegative
half-line, formal differential parametrizations, fourth-order boundary value uniqueness, and
even-order polynomial ansatz for a boundary-actuated Euler-Bernoulli beam clamped at one end and
controlled by a bending moment at the free end.

## Main declarations

- `Papers.arxiv_1810_13276.IsEulerBernoulliBeamSolution`: normalized Euler-Bernoulli beam PDE
  `∂_t^2 w(z, t) = -∂_z^4 w(z, t)` on `[0, 1] × [0, ∞)` with clamped-free boundary conditions.
- `Papers.arxiv_1810_13276.IsPhysicalEulerBernoulliBeamSolution` and
  `Papers.arxiv_1810_13276.physical_scaling_iff`: dimensional Euler-Bernoulli beam on `[0, L]`
  with linear mass density `μ > 0` and flexural rigidity `EI > 0`, and its equivalence with the
  normalized system under spatial and temporal rescaling.
- `Papers.arxiv_1810_13276.IsGevreyOnHalfLine`,
  `Papers.arxiv_1810_13276.isGevreyOnHalfLine_of_isGevreyClass`,
  `Papers.arxiv_1810_13276.isGevreyOnHalfLine_of_isSpatialGevreyOn`,
  `Papers.arxiv_1810_13276.isGevreyOnHalfLine_one_analyticOn`, and
  `Papers.arxiv_1810_13276.isGevreyOnHalfLine_one_eq_const_of_eqOn_Ioo`: Gevrey regularity on
  `[0, ∞)`, compatibility bridges with uniform and spatial Gevrey classes, real-analyticity on
  `(0, ∞)` in Gevrey class `1`, and the equilibrium-to-equilibrium transition obstruction.
- `Papers.arxiv_1810_13276.IsFormalDiffParam`,
  `Papers.arxiv_1810_13276.beam_bvp_fourth_order_unique`,
  `Papers.arxiv_1810_13276.isFormalDiffParam_unique_of_beta`,
  `Papers.arxiv_1810_13276.isFormalDiffParam_odd_eq_zero`, and
  `Papers.arxiv_1810_13276.formal_series_satisfies_beam`: fourth-order boundary value system for
  formal differential parametrizations, uniqueness from input coefficients, decoupling of odd
  indices, and rigorous termwise differentiation criterion yielding classical beam solutions.
- `Papers.arxiv_1810_13276.IsEvenFormalDiffParam`,
  `Papers.arxiv_1810_13276.evenExtendProfile`,
  `Papers.arxiv_1810_13276.evenExtendCoeff`,
  `Papers.arxiv_1810_13276.isEvenFormalDiffParam_iff_isFormalDiffParam`,
  `Papers.arxiv_1810_13276.alphaEven_zero_eq`,
  `Papers.arxiv_1810_13276.equilibrium_of_const`, and
  `Papers.arxiv_1810_13276.alphaEvenPoly`: even-order formal differential parametrizations,
  the zeroth equilibrium profile `(1 / 2) * β₀ * z ^ 2`, and the polynomial ansatz with its
  spatial derivatives and boundary evaluations.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1810_13276

open Filter MeasureTheory PaperLib Set Topology
open scoped BigOperators ContDiff Nat

/-! ### Auxiliary iterated-derivative scaling and series differentiation helpers -/

private lemma differentiableAt_iteratedDeriv_infty {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) : DifferentiableAt ℝ (iteratedDeriv m f) x := by
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
    ContDiffAt.differentiableAt_iteratedFDeriv hf (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
  change DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ m f y (fun _ ↦ 1)) x
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ) ℝ
    (fun _ : Fin m ↦ (1 : ℝ))).differentiableAt (x := iteratedFDeriv ℝ m f x)).comp x h1

private lemma continuousAt_iteratedDeriv_infty {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) : ContinuousAt (iteratedDeriv m f) x :=
  (differentiableAt_iteratedDeriv_infty hf m).continuousAt

private lemma iteratedDeriv_add_eq (f : ℝ → ℝ) (m k : ℕ) :
    iteratedDeriv (m + k) f = iteratedDeriv m (iteratedDeriv k f) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, iteratedDeriv_succ, iteratedDeriv_succ, ih]

private lemma iteratedDeriv_comp_mul_left (c : ℝ) (hc : c ≠ 0) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv n (fun ξ ↦ f (c * ξ)) x = c ^ n * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun ξ ↦ f (c * ξ)) =
        fun ξ ↦ c ^ n * iteratedDeriv n f (c * ξ) := funext ih
    rw [hfun, deriv_const_mul_field]
    by_cases hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (c * x)
    · have hmul : HasDerivAt (fun ξ : ℝ ↦ c * ξ) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have hcomp : HasDerivAt (fun ξ ↦ iteratedDeriv n f (c * ξ))
          (deriv (iteratedDeriv n f) (c * x) * c) x :=
        hdiff.hasDerivAt.comp x hmul
      rw [hcomp.deriv]
      ring
    · have hndiff : ¬ DifferentiableAt ℝ (iteratedDeriv n f) (c * x) := hdiff
      have hndiff' : ¬ DifferentiableAt ℝ (fun ξ ↦ iteratedDeriv n f (c * ξ)) x := by
        intro hcd
        have hmul_inv : DifferentiableAt ℝ (fun y : ℝ ↦ c⁻¹ * y) (c * x) :=
          differentiableAt_id.const_mul c⁻¹
        have hcd' : DifferentiableAt ℝ (fun ξ ↦ iteratedDeriv n f (c * ξ)) (c⁻¹ * (c * x)) := by
          simpa [← mul_assoc, inv_mul_cancel₀ hc] using hcd
        have hcomp : DifferentiableAt ℝ
            (fun y ↦ (fun ξ ↦ iteratedDeriv n f (c * ξ)) (c⁻¹ * y)) (c * x) :=
          hcd'.comp (c * x) hmul_inv
        have heq : (fun y ↦ iteratedDeriv n f (c * (c⁻¹ * y))) = iteratedDeriv n f := by
          ext y
          simp [← mul_assoc, mul_inv_cancel₀ hc]
        rw [heq] at hcomp
        exact hndiff hcomp
      rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hndiff']
      ring

private lemma derivWithin_Ici_comp_mul_left {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    derivWithin (fun s ↦ g (c * s)) (Set.Ici 0) t = c * derivWithin g (Set.Ici 0) (c * t) := by
  have hmaps : Set.MapsTo (fun s : ℝ ↦ c * s) (Set.Ici 0) (Set.Ici 0) :=
    fun s hs ↦ mul_nonneg hc.le hs
  have hct : c * t ∈ Set.Ici (0 : ℝ) := hmaps ht
  have hgdiff : DifferentiableWithinAt ℝ g (Set.Ici 0) (c * t) :=
    (hg (c * t) hct).differentiableWithinAt (by simp)
  have hinner : HasDerivWithinAt (fun s : ℝ ↦ c * s) c (Set.Ici 0) t := by
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have hcomp := hgdiff.hasDerivWithinAt.comp t hinner hmaps
  change derivWithin (g ∘ fun s ↦ c * s) (Set.Ici 0) t = _
  rw [hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht), mul_comm]

private lemma iteratedDerivWithin_two_Ici_comp_mul_left {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Set.Ici 0)) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    iteratedDerivWithin 2 (fun s ↦ g (c * s)) (Set.Ici 0) t =
      c ^ 2 * iteratedDerivWithin 2 g (Set.Ici 0) (c * t) := by
  have hg1 : ContDiffOn ℝ ∞ (derivWithin g (Set.Ici 0)) (Set.Ici 0) :=
    hg.derivWithin (uniqueDiffOn_Ici 0) (m := ∞) (by simp)
  have htwo : ∀ (f : ℝ → ℝ) (s : ℝ),
      iteratedDerivWithin 2 f (Set.Ici 0) s =
        derivWithin (derivWithin f (Set.Ici 0)) (Set.Ici 0) s := by
    intro f s
    simp [iteratedDerivWithin_succ]
  rw [htwo, htwo]
  have heq : Set.EqOn (derivWithin (fun s ↦ g (c * s)) (Set.Ici 0))
      (fun s ↦ c * derivWithin g (Set.Ici 0) (c * s)) (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_comp_mul_left hc hg hs
  have hmaps : Set.MapsTo (fun s : ℝ ↦ c * s) (Set.Ici 0) (Set.Ici 0) :=
    fun s hs ↦ mul_nonneg hc.le hs
  have hd_comp : DifferentiableWithinAt ℝ (fun s ↦ derivWithin g (Set.Ici 0) (c * s))
      (Set.Ici 0) t := by
    have hd1 : DifferentiableWithinAt ℝ (derivWithin g (Set.Ici 0)) (Set.Ici 0) (c * t) :=
      (hg1 (c * t) (hmaps ht)).differentiableWithinAt (by simp)
    have hinner : DifferentiableWithinAt ℝ (fun s : ℝ ↦ c * s) (Set.Ici 0) t :=
      ((differentiableAt_id).const_mul c).differentiableWithinAt
    exact hd1.comp t hinner hmaps
  rw [derivWithin_congr heq (heq ht),
    derivWithin_const_mul c hd_comp,
    derivWithin_Ici_comp_mul_left hc hg1 ht]
  ring

private lemma contDiffAt_and_iteratedDeriv_tsum_on_open {U : Set ℝ} (hU : IsOpen U)
    (hUconn : IsPreconnected U) {x₀ : ℝ} (hx₀ : x₀ ∈ U) {g : ℕ → ℝ → ℝ}
    (hg : ∀ k : ℕ, ContDiffOn ℝ ∞ (g k) U) {M : ℕ → ℕ → ℝ}
    (hM : ∀ j : ℕ, Summable (M j))
    (hbound : ∀ (j k : ℕ) (x : ℝ), x ∈ U → |iteratedDeriv j (g k) x| ≤ M j k) :
    (∀ x ∈ U, ContDiffAt ℝ ∞ (fun ξ ↦ ∑' k, g k ξ) x) ∧
      (∀ (j : ℕ) (x : ℝ), x ∈ U →
        iteratedDeriv j (fun ξ ↦ ∑' k, g k ξ) x = ∑' k, iteratedDeriv j (g k) x) := by
  have hderiv_step : ∀ (j : ℕ) (x : ℝ), x ∈ U →
      HasDerivAt (fun ξ ↦ ∑' k, iteratedDeriv j (g k) ξ)
        (∑' k, iteratedDeriv (j + 1) (g k) x) x := by
    intro j x hx
    refine hasDerivAt_tsum_of_isPreconnected (hM (j + 1)) hU hUconn ?_ ?_ hx₀ ?_ hx
    · intro k y hy
      have hcdAt : ContDiffAt ℝ ∞ (g k) y := (hg k).contDiffAt (hU.mem_nhds hy)
      rw [iteratedDeriv_succ]
      exact (differentiableAt_iteratedDeriv_infty hcdAt j).hasDerivAt
    · intro k y hy
      simpa [Real.norm_eq_abs] using hbound (j + 1) k y hy
    · exact Summable.of_norm_bounded (hM j) fun k ↦ by
        simpa [Real.norm_eq_abs] using hbound j k x₀ hx₀
  have hiter : ∀ (j : ℕ) (x : ℝ), x ∈ U →
      iteratedDeriv j (fun ξ ↦ ∑' k, g k ξ) x = ∑' k, iteratedDeriv j (g k) x := by
    intro j
    induction j with
    | zero =>
      intro x _
      simp [iteratedDeriv_zero]
    | succ j ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv j (fun ξ ↦ ∑' k, g k ξ) =ᶠ[𝓝 x]
          fun ξ ↦ ∑' k, iteratedDeriv j (g k) ξ := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      rw [hev.deriv_eq, (hderiv_step j x hx).deriv]
  have hsmooth : ∀ (n j : ℕ) (x : ℝ), x ∈ U →
      ContDiffAt ℝ n (fun ξ ↦ ∑' k, iteratedDeriv j (g k) ξ) x := by
    intro n
    induction n with
    | zero =>
      intro j x hx
      rw [Nat.cast_zero, contDiffAt_zero]
      exact ⟨U, hU.mem_nhds hx, fun y hy ↦ (hderiv_step j y hy).continuousAt.continuousWithinAt⟩
    | succ n ih =>
      intro j x hx
      rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
      let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
      have hclm : ∀ c : ℝ,
          ContinuousLinearMap.toSpanSingleton ℝ c = L c := fun c ↦ by ext; simp [L]
      refine ⟨fun y ↦ L (∑' k, iteratedDeriv (j + 1) (g k) y), ?_, ?_⟩
      · refine ⟨U, hU.mem_nhds hx, fun y hy ↦ ?_⟩
        dsimp only
        rw [← hclm]
        exact (hderiv_step j y hy).hasFDerivAt
      · exact L.contDiff.contDiffAt.comp x (ih (j + 1) x hx)
  refine ⟨fun x hx ↦ contDiffAt_infty.mpr fun n ↦ ?_, hiter⟩
  simpa [iteratedDeriv_zero] using hsmooth n 0 x hx

private lemma eq_const_on_Icc_of_deriv_eq_zero {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hdiff : DifferentiableOn ℝ g (Set.Ioo 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, deriv g z = 0) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    g a = g b := by
  have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, g x = g y :=
    fun x hx y hy ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv hx hy
  have hmid : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hval : ∀ z ∈ Set.Icc (0 : ℝ) 1, g z = g (1 / 2) := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hz0
    · have hlim1 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
        ((hg 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)).mono_left
          (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT zero_lt_one))
      have hlim2 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g (1 / 2))) :=
        tendsto_const_nhds.congr'
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun x hx ↦
            (hIoo x hx _ hmid).symm)
      exact tendsto_nhds_unique hlim1 hlim2
    · rcases eq_or_lt_of_le hz.2 with rfl | hz1
      · have hlim1 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
          ((hg 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)).mono_left
            (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one))
        have hlim2 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g (1 / 2))) :=
          tendsto_const_nhds.congr'
            (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun x hx ↦
              (hIoo x hx _ hmid).symm)
        exact tendsto_nhds_unique hlim1 hlim2
      · exact hIoo z ⟨hz0, hz1⟩ _ hmid
  rw [hval a ha, hval b hb]

/-! ### Normalized and Physical Euler-Bernoulli Beam Equations -/

/-- **Normalized Euler-Bernoulli beam equations** (Section 2, Equations (1a)–(1b),
`ECC2019_Arxiv.tex:144-153`): a deflection field `w : ℝ → ℝ → ℝ` and bending-moment control
input `u : ℝ → ℝ` solve the normalized Euler-Bernoulli beam system on `[0, 1] × [0, ∞)` if `w` is
`C^∞` in `t ∈ [0, ∞)` and smooth around every `z ∈ [0, 1]`, satisfies `∂_t^2 w(z, t) =
-∂_z^4 w(z, t)` for all `z ∈ [0, 1]` and `t ∈ [0, ∞)`, and obeys the clamped-free boundary
conditions `w(0, t) = 0`, `∂_z w(0, t) = 0`, `∂_z^2 w(1, t) = u(t)`, and `∂_z^3 w(1, t) = 0` for
all `t ∈ [0, ∞)`. -/
def IsEulerBernoulliBeamSolution (w : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (w z) (Set.Ici 0)) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun ξ ↦ w ξ t) z) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
    iteratedDerivWithin 2 (w z) (Set.Ici 0) t = -iteratedDeriv 4 (fun ξ ↦ w ξ t) z) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    w 0 t = 0 ∧
    deriv (fun ξ ↦ w ξ t) 0 = 0 ∧
    iteratedDeriv 2 (fun ξ ↦ w ξ t) 1 = u t ∧
    iteratedDeriv 3 (fun ξ ↦ w ξ t) 1 = 0)

/-- Definitional unfolding for `IsEulerBernoulliBeamSolution`. -/
theorem isEulerBernoulliBeamSolution_def (w : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsEulerBernoulliBeamSolution w u =
      ((∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (w z) (Set.Ici 0)) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun ξ ↦ w ξ t) z) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
          iteratedDerivWithin 2 (w z) (Set.Ici 0) t = -iteratedDeriv 4 (fun ξ ↦ w ξ t) z) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          w 0 t = 0 ∧
          deriv (fun ξ ↦ w ξ t) 0 = 0 ∧
          iteratedDeriv 2 (fun ξ ↦ w ξ t) 1 = u t ∧
          iteratedDeriv 3 (fun ξ ↦ w ξ t) 1 = 0)) := by rfl

/-- Characterization of `IsEulerBernoulliBeamSolution`. -/
@[grind =]
theorem isEulerBernoulliBeamSolution_iff {w : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsEulerBernoulliBeamSolution w u ↔
      (∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (w z) (Set.Ici 0)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun ξ ↦ w ξ t) z) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
        iteratedDerivWithin 2 (w z) (Set.Ici 0) t = -iteratedDeriv 4 (fun ξ ↦ w ξ t) z) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        w 0 t = 0 ∧
        deriv (fun ξ ↦ w ξ t) 0 = 0 ∧
        iteratedDeriv 2 (fun ξ ↦ w ξ t) 1 = u t ∧
        iteratedDeriv 3 (fun ξ ↦ w ξ t) 1 = 0) := by exact Iff.rfl

/-- **Dimensional Euler-Bernoulli beam system** (Section 2, Footnote 1,
`ECC2019_Arxiv.tex:156-163`; cf. Remark 7, `ECC2019_Arxiv.tex:653-659`): system on
`[0, L] × [0, ∞)` with linear mass density `μ > 0`, flexural rigidity `EI > 0`, PDE
`μ ∂_t^2 w(z, t) = -EI ∂_z^4 w(z, t)`, and boundary conditions `w(0, t) = 0`, `∂_z w(0, t) = 0`,
`EI ∂_z^2 w(L, t) = u(t)`, and `∂_z^3 w(L, t) = 0`. -/
def IsPhysicalEulerBernoulliBeamSolution (μ EI L : ℝ) (w : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ ∞ (w z) (Set.Ici 0)) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffAt ℝ ∞ (fun ξ ↦ w ξ t) z) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Ici (0 : ℝ),
    μ * iteratedDerivWithin 2 (w z) (Set.Ici 0) t =
      -EI * iteratedDeriv 4 (fun ξ ↦ w ξ t) z) ∧
  (∀ t ∈ Set.Ici (0 : ℝ),
    w 0 t = 0 ∧
    deriv (fun ξ ↦ w ξ t) 0 = 0 ∧
    EI * iteratedDeriv 2 (fun ξ ↦ w ξ t) L = u t ∧
    iteratedDeriv 3 (fun ξ ↦ w ξ t) L = 0)

/-- Definitional unfolding for `IsPhysicalEulerBernoulliBeamSolution`. -/
theorem isPhysicalEulerBernoulliBeamSolution_def (μ EI L : ℝ) (w : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsPhysicalEulerBernoulliBeamSolution μ EI L w u =
      ((∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ ∞ (w z) (Set.Ici 0)) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffAt ℝ ∞ (fun ξ ↦ w ξ t) z) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Ici (0 : ℝ),
          μ * iteratedDerivWithin 2 (w z) (Set.Ici 0) t =
            -EI * iteratedDeriv 4 (fun ξ ↦ w ξ t) z) ∧
        (∀ t ∈ Set.Ici (0 : ℝ),
          w 0 t = 0 ∧
          deriv (fun ξ ↦ w ξ t) 0 = 0 ∧
          EI * iteratedDeriv 2 (fun ξ ↦ w ξ t) L = u t ∧
          iteratedDeriv 3 (fun ξ ↦ w ξ t) L = 0)) := by rfl

/-- Characterization of `IsPhysicalEulerBernoulliBeamSolution`. -/
@[grind =]
theorem isPhysicalEulerBernoulliBeamSolution_iff {μ EI L : ℝ} {w : ℝ → ℝ → ℝ} {u : ℝ → ℝ} :
    IsPhysicalEulerBernoulliBeamSolution μ EI L w u ↔
      (∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ ∞ (w z) (Set.Ici 0)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffAt ℝ ∞ (fun ξ ↦ w ξ t) z) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Ici (0 : ℝ),
        μ * iteratedDerivWithin 2 (w z) (Set.Ici 0) t =
          -EI * iteratedDeriv 4 (fun ξ ↦ w ξ t) z) ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        w 0 t = 0 ∧
        deriv (fun ξ ↦ w ξ t) 0 = 0 ∧
        EI * iteratedDeriv 2 (fun ξ ↦ w ξ t) L = u t ∧
        iteratedDeriv 3 (fun ξ ↦ w ξ t) L = 0) := by exact Iff.rfl

/-- Dimensionless rescaling equivalence: for `μ, EI, L > 0`, a pair `(w, u)` solves the physical
Euler-Bernoulli beam system on `[0, L]` if and only if the rescaled deflection
`w̃(z̃, t̃) = w(L z̃, L^2 √(μ / EI) t̃)` and rescaled input `ũ(t̃) = (L^2 / EI) u(L^2 √(μ / EI) t̃)`
solve the normalized Euler-Bernoulli beam system on `[0, 1]`. -/
theorem physical_scaling_iff {μ EI L : ℝ} (hμ : 0 < μ) (hEI : 0 < EI) (hL : 0 < L)
    (w : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsPhysicalEulerBernoulliBeamSolution μ EI L w u ↔
      IsEulerBernoulliBeamSolution
        (fun zNorm tNorm ↦ w (L * zNorm) (L ^ 2 * Real.sqrt (μ / EI) * tNorm))
        (fun tNorm ↦ (L ^ 2 / EI) * u (L ^ 2 * Real.sqrt (μ / EI) * tNorm)) := by
  set τ : ℝ := L ^ 2 * Real.sqrt (μ / EI)
  have hτ : 0 < τ := mul_pos (sq_pos_of_pos hL) (Real.sqrt_pos.mpr (div_pos hμ hEI))
  have hτ_sq : τ ^ 2 = L ^ 4 * (μ / EI) := by
    dsimp only [τ]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hμ.le hEI.le)]
    ring
  have hz_mem : ∀ {zNorm : ℝ}, zNorm ∈ Set.Icc (0 : ℝ) 1 → L * zNorm ∈ Set.Icc (0 : ℝ) L := by
    intro zNorm hz
    exact ⟨mul_nonneg hL.le hz.1, by simpa using mul_le_mul_of_nonneg_left hz.2 hL.le⟩
  have hz_inv : ∀ {z : ℝ}, z ∈ Set.Icc (0 : ℝ) L → L⁻¹ * z ∈ Set.Icc (0 : ℝ) 1 := by
    intro z hz
    refine ⟨mul_nonneg (inv_nonneg.mpr hL.le) hz.1, ?_⟩
    rw [inv_mul_le_iff₀ hL, mul_one]
    exact hz.2
  have ht_mem : ∀ {tNorm : ℝ}, tNorm ∈ Set.Ici (0 : ℝ) → τ * tNorm ∈ Set.Ici (0 : ℝ) :=
    fun ht ↦ mul_nonneg hτ.le ht
  have ht_inv : ∀ {t : ℝ}, t ∈ Set.Ici (0 : ℝ) → τ⁻¹ * t ∈ Set.Ici (0 : ℝ) :=
    fun ht ↦ mul_nonneg (inv_nonneg.mpr hτ.le) ht
  constructor
  · rintro ⟨ht_cd, hz_cd, hpde, hbc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro zNorm hz
      refine (ht_cd (L * zNorm) (hz_mem hz)).comp (contDiffOn_const.mul contDiffOn_id) ?_
      intro s hs
      exact ht_mem hs
    · intro tNorm ht zNorm hz
      have hcdAt := hz_cd (τ * tNorm) (ht_mem ht) (L * zNorm) (hz_mem hz)
      exact hcdAt.comp zNorm (contDiffAt_const.mul contDiffAt_id)
    · intro zNorm hz tNorm ht
      have hL_z : L * zNorm ∈ Set.Icc (0 : ℝ) L := hz_mem hz
      have hτ_t : τ * tNorm ∈ Set.Ici (0 : ℝ) := ht_mem ht
      rw [iteratedDerivWithin_two_Ici_comp_mul_left hτ (ht_cd (L * zNorm) hL_z) ht,
        iteratedDeriv_comp_mul_left L hL.ne' 4 (fun ξ ↦ w ξ (τ * tNorm)) zNorm]
      have hp := hpde (L * zNorm) hL_z (τ * tNorm) hτ_t
      have h1 : iteratedDerivWithin 2 (w (L * zNorm)) (Set.Ici 0) (τ * tNorm) =
          -(EI / μ) * iteratedDeriv 4 (fun ξ ↦ w ξ (τ * tNorm)) (L * zNorm) := by
        apply mul_left_cancel₀ hμ.ne'
        calc μ * iteratedDerivWithin 2 (w (L * zNorm)) (Set.Ici 0) (τ * tNorm)
            = -EI * iteratedDeriv 4 (fun ξ ↦ w ξ (τ * tNorm)) (L * zNorm) := hp
          _ = μ * (-(EI / μ) * iteratedDeriv 4 (fun ξ ↦ w ξ (τ * tNorm)) (L * zNorm)) := by
              field_simp
      rw [h1, hτ_sq]
      field_simp
    · intro tNorm ht
      have hτ_t : τ * tNorm ∈ Set.Ici (0 : ℝ) := ht_mem ht
      obtain ⟨h0, h1, h2, h3⟩ := hbc (τ * tNorm) hτ_t
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using h0
      · rw [← iteratedDeriv_one,
          iteratedDeriv_comp_mul_left L hL.ne' 1 (fun ξ ↦ w ξ (τ * tNorm)) 0,
          iteratedDeriv_one]
        simp [h1]
      · rw [iteratedDeriv_comp_mul_left L hL.ne' 2 (fun ξ ↦ w ξ (τ * tNorm)) 1, mul_one, ← h2]
        field_simp
      · rw [iteratedDeriv_comp_mul_left L hL.ne' 3 (fun ξ ↦ w ξ (τ * tNorm)) 1, mul_one, h3,
          mul_zero]
  · rintro ⟨ht_cd, hz_cd, hpde, hbc⟩
    have ht_cd_phys : ∀ z ∈ Set.Icc (0 : ℝ) L, ContDiffOn ℝ ∞ (w z) (Set.Ici 0) := by
      intro z hz
      have hlin : (fun t : ℝ ↦ w (L * (L⁻¹ * z)) (τ * (τ⁻¹ * t))) = w z := by
        ext t
        simp [← mul_assoc, mul_inv_cancel₀ hL.ne', mul_inv_cancel₀ hτ.ne']
      rw [← hlin]
      refine (ht_cd (L⁻¹ * z) (hz_inv hz)).comp (contDiffOn_const.mul contDiffOn_id) ?_
      intro t ht
      exact ht_inv ht
    refine ⟨ht_cd_phys, ?_, ?_, ?_⟩
    · intro t ht z hz
      have hlin : (fun ξ : ℝ ↦ w (L * (L⁻¹ * ξ)) (τ * (τ⁻¹ * t))) = (fun ξ ↦ w ξ t) := by
        ext ξ
        simp [← mul_assoc, mul_inv_cancel₀ hL.ne', mul_inv_cancel₀ hτ.ne']
      rw [← hlin]
      have hcdAt := hz_cd (τ⁻¹ * t) (ht_inv ht) (L⁻¹ * z) (hz_inv hz)
      exact hcdAt.comp z (contDiffAt_const.mul contDiffAt_id)
    · intro z hz t ht
      have hz' : L⁻¹ * z ∈ Set.Icc (0 : ℝ) 1 := hz_inv hz
      have ht' : τ⁻¹ * t ∈ Set.Ici (0 : ℝ) := ht_inv ht
      have hp := hpde (L⁻¹ * z) hz' (τ⁻¹ * t) ht'
      have h_id_z : L * (L⁻¹ * z) = z := by simp [← mul_assoc, mul_inv_cancel₀ hL.ne']
      have h_id_t : τ * (τ⁻¹ * t) = t := by simp [← mul_assoc, mul_inv_cancel₀ hτ.ne']
      simp only [h_id_z, h_id_t] at hp
      rw [iteratedDerivWithin_two_Ici_comp_mul_left hτ (ht_cd_phys z hz) ht',
        iteratedDeriv_comp_mul_left L hL.ne' 4 (fun ξ ↦ w ξ t) (L⁻¹ * z),
        h_id_z, h_id_t, hτ_sq] at hp
      apply mul_left_cancel₀ (pow_ne_zero 4 hL.ne')
      calc L ^ 4 * (μ * iteratedDerivWithin 2 (w z) (Set.Ici 0) t)
          = EI * (L ^ 4 * (μ / EI) * iteratedDerivWithin 2 (w z) (Set.Ici 0) t) := by
            field_simp
        _ = EI * (-(L ^ 4 * iteratedDeriv 4 (fun ξ ↦ w ξ t) z)) := by rw [hp]
        _ = L ^ 4 * (-EI * iteratedDeriv 4 (fun ξ ↦ w ξ t) z) := by ring
    · intro t ht
      have ht' : τ⁻¹ * t ∈ Set.Ici (0 : ℝ) := ht_inv ht
      have h_id_t : τ * (τ⁻¹ * t) = t := by simp [← mul_assoc, mul_inv_cancel₀ hτ.ne']
      obtain ⟨h0, h1, h2, h3⟩ := hbc (τ⁻¹ * t) ht'
      simp only [h_id_t, mul_zero] at h0 h1 h2 h3
      refine ⟨h0, ?_, ?_, ?_⟩
      · rw [← iteratedDeriv_one,
          iteratedDeriv_comp_mul_left L hL.ne' 1 (fun ξ ↦ w ξ t) 0,
          iteratedDeriv_one, pow_one, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hL.ne'
      · rw [iteratedDeriv_comp_mul_left L hL.ne' 2 (fun ξ ↦ w ξ t) 1, mul_one] at h2
        apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
        calc L ^ 2 * (EI * iteratedDeriv 2 (fun ξ ↦ w ξ t) L)
            = EI * (L ^ 2 * iteratedDeriv 2 (fun ξ ↦ w ξ t) L) := by ring
          _ = EI * ((L ^ 2 / EI) * u t) := by rw [h2]
          _ = L ^ 2 * u t := by field_simp
      · rw [iteratedDeriv_comp_mul_left L hL.ne' 3 (fun ξ ↦ w ξ t) 1, mul_one] at h3
        exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hL.ne')

/-! ### Gevrey Regularity on `[0, ∞)` and Gevrey-1 Analyticity Obstruction -/

/-- **Definition 1** (Section 2, Equation (3), `ECC2019_Arxiv.tex:187-193`): a smooth function
`y : ℝ → ℝ` defined on `[0, ∞)` belongs to the Gevrey class of order `γ` if `y` is `C^∞` on
`[0, ∞)` and there exist constants `M, R > 0` such that
`|iteratedDeriv m y t| ≤ M * (m!) ^ γ / R ^ m` for all `m : ℕ` and all `t ∈ [0, ∞)`. -/
def IsGevreyOnHalfLine (γ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ y (Set.Ici 0) ∧
    ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
      ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ici 0 →
        |iteratedDeriv m y t| ≤ M * (m.factorial : ℝ) ^ γ / R ^ m

/-- Definitional unfolding for `IsGevreyOnHalfLine`. -/
theorem isGevreyOnHalfLine_def (γ : ℝ) (y : ℝ → ℝ) :
    IsGevreyOnHalfLine γ y =
      (ContDiffOn ℝ ∞ y (Set.Ici 0) ∧
        ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
          ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ici 0 →
            |iteratedDeriv m y t| ≤ M * (m.factorial : ℝ) ^ γ / R ^ m) := by rfl

/-- Characterization of `IsGevreyOnHalfLine`. -/
@[grind =]
theorem isGevreyOnHalfLine_iff {γ : ℝ} {y : ℝ → ℝ} :
    IsGevreyOnHalfLine γ y ↔
      ContDiffOn ℝ ∞ y (Set.Ici 0) ∧
        ∃ M R : ℝ, 0 < M ∧ 0 < R ∧
          ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ici 0 →
            |iteratedDeriv m y t| ≤ M * (m.factorial : ℝ) ^ γ / R ^ m := by exact Iff.rfl

/-- Bridge from global uniform Gevrey regularity `IsGevreyClass γ y` on `ℝ` to
`IsGevreyOnHalfLine γ y` on `[0, ∞)`. -/
theorem isGevreyOnHalfLine_of_isGevreyClass {γ : ℝ} {y : ℝ → ℝ} (hy : IsGevreyClass γ y) :
    IsGevreyOnHalfLine γ y := by
  refine ⟨hy.1.contDiffOn, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hy.2
  refine ⟨C, C⁻¹, hC, inv_pos.mpr hC, fun m t _ ↦ ?_⟩
  calc |iteratedDeriv m y t|
      ≤ C ^ (m + 1) * (m.factorial : ℝ) ^ γ := hbound m t
    _ = C * (m.factorial : ℝ) ^ γ / (C⁻¹) ^ m := by
        rw [pow_succ', inv_pow, div_inv_eq_mul]
        ring

/-- Bridge from `Gevrey.IsSpatialGevreyOn γ C ρ y (Set.Ici 0)` (together with smoothness at `0`)
to `IsGevreyOnHalfLine γ y`. -/
theorem isGevreyOnHalfLine_of_isSpatialGevreyOn {γ C ρ : ℝ} {y : ℝ → ℝ}
    (hy : Gevrey.IsSpatialGevreyOn γ C ρ y (Set.Ici 0)) (hy0 : ContDiffAt ℝ ∞ y 0) :
    IsGevreyOnHalfLine γ y := by
  refine ⟨hy.1, ?_⟩
  let M : ℝ := max C 1
  let R : ℝ := (max |ρ| 1)⁻¹
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hRinv : 1 ≤ max |ρ| 1 := le_max_right |ρ| 1
  have hR : 0 < R := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hRinv)
  refine ⟨M, R, hM, hR, fun m t ht ↦ ?_⟩
  have hcontAt : ContDiffAt ℝ ∞ y t := by
    rcases eq_or_lt_of_le ht with rfl | hpos
    · exact hy0
    · exact hy.1.contDiffAt (Ici_mem_nhds hpos)
  have hwithin : iteratedDerivWithin m y (Set.Ici 0) t = iteratedDeriv m y t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hcontAt.of_le (WithTop.coe_le_coe.mpr le_top)) ht
  have hbound : |iteratedDeriv m y t| ≤ C * ρ ^ m * (m.factorial : ℝ) ^ γ := by
    simpa [hwithin, Real.norm_eq_abs] using hy.2 m t ht
  have hC_nn : 0 ≤ C := by
    have h0 := hy.2 0 0 (le_refl 0)
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.one_rpow] at h0
    exact (norm_nonneg _).trans h0
  have hfac_nn : 0 ≤ (m.factorial : ℝ) ^ γ := by positivity
  have hC_le : C ≤ M := le_max_left C 1
  have hρ_le : |ρ| ^ m ≤ (max |ρ| 1) ^ m :=
    pow_le_pow_left₀ (abs_nonneg ρ) (le_max_left |ρ| 1) m
  calc |iteratedDeriv m y t|
      ≤ C * ρ ^ m * (m.factorial : ℝ) ^ γ := hbound
    _ ≤ |C * ρ ^ m * (m.factorial : ℝ) ^ γ| := le_abs_self _
    _ = C * |ρ| ^ m * (m.factorial : ℝ) ^ γ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hC_nn, abs_pow, abs_of_nonneg hfac_nn]
    _ ≤ M * (max |ρ| 1) ^ m * (m.factorial : ℝ) ^ γ := by gcongr
    _ = M * (m.factorial : ℝ) ^ γ / R ^ m := by
        dsimp only [R]
        rw [inv_pow, div_inv_eq_mul]
        ring

private theorem isGevreyOnHalfLine_one_analyticOnNhd {y : ℝ → ℝ} (hy : IsGevreyOnHalfLine 1 y) :
    AnalyticOnNhd ℝ y (Set.Ioi 0) := by
  obtain ⟨hy_cd, M, R, hM, hR, hbound⟩ := hy
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun m ↦ iteratedDeriv m y t₀ / (m.factorial : ℝ)
  have hp_coeff : ∀ m : ℕ, p.coeff m = iteratedDeriv m y t₀ / (m.factorial : ℝ) := by
    intro m
    change p m (fun _ ↦ 1) = _
    simp [p]
  refine ⟨p, ?_⟩
  rw [hasFPowerSeriesAt_iff]
  let r : ℝ := min (t₀ / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos ht₀_pos) (half_pos hR)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with z hz
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
  have hz_t₀ : |z| < t₀ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_R : |z| < R / 2 := lt_of_lt_of_le hz (min_le_right _ _)
  by_cases hz0 : z = 0
  · subst hz0
    simp only [add_zero]
    have h0 : HasSum (fun n : ℕ ↦ (0 : ℝ) ^ n • p.coeff n) ((0 : ℝ) ^ 0 • p.coeff 0) :=
      hasSum_single 0 fun n hn ↦ by simp [hn]
    simpa [hp_coeff 0] using h0
  · have hne : t₀ ≠ t₀ + z := fun h ↦ hz0 (by linarith)
    have huIcc_sub : uIcc t₀ (t₀ + z) ⊆ Set.Ioi 0 := by
      intro s hs
      rcases le_total t₀ (t₀ + z) with hle | hge
      · rw [uIcc_of_le hle] at hs
        change 0 < s
        linarith [hs.1]
      · rw [uIcc_of_ge hge] at hs
        change 0 < s
        linarith [hs.1, neg_lt_of_abs_lt hz_t₀]
    have hu : UniqueDiffOn ℝ (uIcc t₀ (t₀ + z)) := uniqueDiffOn_uIcc hne
    have hcd_uIcc : ContDiffOn ℝ ∞ y (uIcc t₀ (t₀ + z)) :=
      hy_cd.mono (huIcc_sub.trans Ioi_subset_Ici_self)
    have hrem : ∀ n : ℕ,
        |y (t₀ + z) - ∑ k ∈ Finset.range (n + 1), z ^ k • p.coeff k| ≤
          M * (|z| / R) ^ (n + 1) := by
      intro n
      have hcd_n : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) y (uIcc t₀ (t₀ + z)) :=
        hcd_uIcc.of_le (WithTop.coe_le_coe.mpr le_top)
      obtain ⟨t', ht', ht'_eq⟩ :=
        taylor_mean_remainder_lagrange_iteratedDeriv (x := t₀ + z) (x₀ := t₀) hne hcd_n
      have ht'_mem : t' ∈ Set.Ici (0 : ℝ) :=
        Ioi_subset_Ici_self (huIcc_sub (Ioo_subset_Icc_self ht'))
      have htaylor_eq : taylorWithinEval y n (uIcc t₀ (t₀ + z)) t₀ (t₀ + z) =
          ∑ k ∈ Finset.range (n + 1), z ^ k • p.coeff k := by
        rw [taylor_within_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcontAt : ContDiffAt ℝ ∞ y t₀ := hy_cd.contDiffAt (Ici_mem_nhds ht₀_pos)
        have hdw : iteratedDerivWithin k y (uIcc t₀ (t₀ + z)) t₀ = iteratedDeriv k y t₀ :=
          iteratedDerivWithin_eq_iteratedDeriv hu
            (hcontAt.of_le (WithTop.coe_le_coe.mpr le_top)) left_mem_uIcc
        rw [hp_coeff k, hdw, add_sub_cancel_left, smul_eq_mul, div_eq_mul_inv]
        ring
      rw [← htaylor_eq, ht'_eq, add_sub_cancel_left, abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hb := hbound (n + 1) t' ht'_mem
      rw [Real.rpow_one] at hb
      have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (n + 1)
      have hRpow_pos : 0 < R ^ (n + 1) := pow_pos hR (n + 1)
      calc |iteratedDeriv (n + 1) y t'| * |z| ^ (n + 1) / ((n + 1).factorial : ℝ)
          ≤ (M * ((n + 1).factorial : ℝ) / R ^ (n + 1)) * |z| ^ (n + 1) /
              ((n + 1).factorial : ℝ) := by gcongr
        _ = M * (|z| / R) ^ (n + 1) := by
            rw [div_pow]
            field_simp
    have hq_nonneg : 0 ≤ |z| / R := div_nonneg (abs_nonneg z) hR.le
    have hq_lt : |z| / R < 1 := by
      rw [div_lt_one hR]
      linarith
    have hsumm : Summable fun k : ℕ ↦ ‖z ^ k • p.coeff k‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left M)
      rw [Real.norm_eq_abs, hp_coeff k, smul_eq_mul, abs_mul, abs_pow, abs_div, Nat.abs_cast]
      have hb := hbound k t₀ ht₀_pos.le
      rw [Real.rpow_one] at hb
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hRpow_pos : 0 < R ^ k := pow_pos hR k
      calc |z| ^ k * (|iteratedDeriv k y t₀| / (k.factorial : ℝ))
          ≤ |z| ^ k * ((M * (k.factorial : ℝ) / R ^ k) / (k.factorial : ℝ)) := by gcongr
        _ = M * (|z| / R) ^ k := by
            rw [div_pow]
            field_simp
    rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm, tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun n : ℕ ↦ M * (|z| / R) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul M
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa [Real.norm_eq_abs, norm_sub_rev] using hrem m

/-- Every Gevrey-`1` function on `[0, ∞)` is real-analytic on `(0, ∞)`. -/
theorem isGevreyOnHalfLine_one_analyticOn {y : ℝ → ℝ} (hy : IsGevreyOnHalfLine 1 y) :
    AnalyticOn ℝ y (Set.Ioi 0) :=
  (isGevreyOnHalfLine_one_analyticOnNhd hy).analyticOn

/-- Equilibrium-to-equilibrium transition obstruction: if `y` is Gevrey-`1` on `[0, ∞)` and
agrees with a constant `c` on a nonempty open interval `(a, b) ⊆ (0, ∞)`, then `y t = c` for all
`t ∈ [0, ∞)`. -/
theorem isGevreyOnHalfLine_one_eq_const_of_eqOn_Ioo {y : ℝ → ℝ} (hy : IsGevreyOnHalfLine 1 y)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hconst : Set.EqOn y (fun _ ↦ c) (Set.Ioo a b)) :
    ∀ t ∈ Set.Ici 0, y t = c := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀_mem : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have ht₀_pos : t₀ ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt ha ht₀_mem.1
  have hev : y =ᶠ[𝓝 t₀] fun _ ↦ c :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀_mem) hconst
  have heq_Ioi : Set.EqOn y (fun _ ↦ c) (Set.Ioi 0) :=
    (isGevreyOnHalfLine_one_analyticOnNhd hy).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_Ioi ht₀_pos hev
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hlim1 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 (y 0)) :=
      (hy.1 0 (le_refl 0)).continuousWithinAt.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hlim2 : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 c) :=
      tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦
        (heq_Ioi hx).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  · exact heq_Ioi hpos

/-! ### Formal Differential Parametrizations and Fourth-Order BVP Uniqueness -/

/-- **Formal differential parametrization** (Section 2, Equations (2a)–(2b) and (4a)–(4b),
`ECC2019_Arxiv.tex:167-230`): a pair `(α, β)` of spatial profile functions `α : ℕ → ℝ → ℝ` and
input coefficients `β : ℕ → ℝ` forms a formal differential parametrization of the Euler-Bernoulli
beam if each `α k` is smooth around every `z ∈ [0, 1]`, satisfies `α 0'''' = 0`, `α 1'''' = 0`,
and `α k'''' = -α (k - 2)` for `k ≥ 2` on `[0, 1]`, together with the boundary conditions
`α k 0 = 0`, `(α k)' 0 = 0`, `(α k)'' 1 = β k`, and `(α k)''' 1 = 0` for all `k : ℕ`. -/
def IsFormalDiffParam (α : ℕ → ℝ → ℝ) (β : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (α k) z) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α 0) z = 0) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α 1) z = 0) ∧
  (∀ k : ℕ, 2 ≤ k → ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α k) z = -α (k - 2) z) ∧
  (∀ k : ℕ,
    α k 0 = 0 ∧
    deriv (α k) 0 = 0 ∧
    iteratedDeriv 2 (α k) 1 = β k ∧
    iteratedDeriv 3 (α k) 1 = 0)

/-- Definitional unfolding for `IsFormalDiffParam`. -/
theorem isFormalDiffParam_def (α : ℕ → ℝ → ℝ) (β : ℕ → ℝ) :
    IsFormalDiffParam α β =
      ((∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (α k) z) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α 0) z = 0) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α 1) z = 0) ∧
        (∀ k : ℕ, 2 ≤ k → ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α k) z = -α (k - 2) z) ∧
        (∀ k : ℕ,
          α k 0 = 0 ∧
          deriv (α k) 0 = 0 ∧
          iteratedDeriv 2 (α k) 1 = β k ∧
          iteratedDeriv 3 (α k) 1 = 0)) := by rfl

/-- Characterization of `IsFormalDiffParam`. -/
@[grind =]
theorem isFormalDiffParam_iff {α : ℕ → ℝ → ℝ} {β : ℕ → ℝ} :
    IsFormalDiffParam α β ↔
      (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (α k) z) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α 0) z = 0) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α 1) z = 0) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (α k) z = -α (k - 2) z) ∧
      (∀ k : ℕ,
        α k 0 = 0 ∧
        deriv (α k) 0 = 0 ∧
        iteratedDeriv 2 (α k) 1 = β k ∧
        iteratedDeriv 3 (α k) 1 = 0) := by exact Iff.rfl

/-- Uniqueness for the homogeneous fourth-order clamped-free boundary value problem on `[0, 1]`:
if `f` is smooth on `[0, 1]`, `f'''' = 0` on `[0, 1]`, and `f 0 = f' 0 = f'' 1 = f''' 1 = 0`,
then `f = 0` on `[0, 1]`. -/
theorem beam_bvp_fourth_order_unique {f : ℝ → ℝ}
    (hf : ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f z)
    (h4 : ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 f z = 0)
    (hf0 : f 0 = 0) (hf1 : deriv f 0 = 0)
    (hf2 : iteratedDeriv 2 f 1 = 0) (hf3 : iteratedDeriv 3 f 1 = 0) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, f z = 0 := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcd_iter : ∀ (j : ℕ), ContinuousOn (iteratedDeriv j f) (Set.Icc 0 1) ∧
      DifferentiableOn ℝ (iteratedDeriv j f) (Set.Ioo 0 1) := by
    intro j
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · exact (continuousAt_iteratedDeriv_infty (hf z hz) j).continuousWithinAt
    · exact (differentiableAt_iteratedDeriv_infty
        (hf z (Ioo_subset_Icc_self hz)) j).differentiableWithinAt
  have h3 : ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 3 f z = 0 := by
    intro z hz
    rw [eq_const_on_Icc_of_deriv_eq_zero (hcd_iter 3).1 (hcd_iter 3).2
      (fun ξ hξ ↦ by rw [← iteratedDeriv_succ]; exact h4 ξ (Ioo_subset_Icc_self hξ)) hz hmem1,
      hf3]
  have h2 : ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 f z = 0 := by
    intro z hz
    rw [eq_const_on_Icc_of_deriv_eq_zero (hcd_iter 2).1 (hcd_iter 2).2
      (fun ξ hξ ↦ by rw [← iteratedDeriv_succ]; exact h3 ξ (Ioo_subset_Icc_self hξ)) hz hmem1,
      hf2]
  have h1 : ∀ z ∈ Set.Icc (0 : ℝ) 1, deriv f z = 0 := by
    intro z hz
    rw [← iteratedDeriv_one, eq_const_on_Icc_of_deriv_eq_zero (hcd_iter 1).1 (hcd_iter 1).2
      (fun ξ hξ ↦ by rw [← iteratedDeriv_succ]; exact h2 ξ (Ioo_subset_Icc_self hξ)) hz hmem0,
      iteratedDeriv_one, hf1]
  intro z hz
  have h0eq := eq_const_on_Icc_of_deriv_eq_zero (by simpa using (hcd_iter 0).1)
    (by simpa using (hcd_iter 0).2) (fun ξ hξ ↦ h1 ξ (Ioo_subset_Icc_self hξ)) hz hmem0
  rw [h0eq, hf0]

/-- Uniqueness of formal differential parametrizations: the input coefficient sequence
`(β_k)_{k ∈ ℕ}` uniquely determines every spatial profile function `α_k` on `[0, 1]`. -/
theorem isFormalDiffParam_unique_of_beta {α₁ α₂ : ℕ → ℝ → ℝ} {β : ℕ → ℝ}
    (h₁ : IsFormalDiffParam α₁ β) (h₂ : IsFormalDiffParam α₂ β) :
    ∀ (k : ℕ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 → α₁ k z = α₂ k z := by
  obtain ⟨hcd₁, h0₁, h1₁, hk₁, hbc₁⟩ := h₁
  obtain ⟨hcd₂, h0₂, h1₂, hk₂, hbc₂⟩ := h₂
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro z hz
    let f : ℝ → ℝ := fun ξ ↦ α₁ k ξ - α₂ k ξ
    have hf_cd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f ξ :=
      fun ξ hξ ↦ (hcd₁ k ξ hξ).sub (hcd₂ k ξ hξ)
    have hf4 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 f ξ = 0 := by
      intro ξ hξ
      change iteratedDeriv 4 (α₁ k - α₂ k) ξ = 0
      rw [iteratedDeriv_sub ((hcd₁ k ξ hξ).of_le (WithTop.coe_le_coe.mpr le_top))
        ((hcd₂ k ξ hξ).of_le (WithTop.coe_le_coe.mpr le_top))]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [h0₁ ξ hξ, h0₂ ξ hξ, sub_self]
      · rcases eq_or_ne k 1 with rfl | hk1
        · rw [h1₁ ξ hξ, h1₂ ξ hξ, sub_self]
        · have hk2 : 2 ≤ k := by omega
          rw [hk₁ k hk2 ξ hξ, hk₂ k hk2 ξ hξ, ih (k - 2) (by omega) ξ hξ, sub_self]
    have hf0 : f 0 = 0 := by simp [f, (hbc₁ k).1, (hbc₂ k).1]
    have hf1 : deriv f 0 = 0 := by
      have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      change deriv (α₁ k - α₂ k) 0 = 0
      rw [deriv_sub ((hcd₁ k 0 hmem0).differentiableAt (by simp))
        ((hcd₂ k 0 hmem0).differentiableAt (by simp)),
        (hbc₁ k).2.1, (hbc₂ k).2.1, sub_self]
    have hf2 : iteratedDeriv 2 f 1 = 0 := by
      have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      change iteratedDeriv 2 (α₁ k - α₂ k) 1 = 0
      rw [iteratedDeriv_sub ((hcd₁ k 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
        ((hcd₂ k 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top)),
        (hbc₁ k).2.2.1, (hbc₂ k).2.2.1, sub_self]
    have hf3 : iteratedDeriv 3 f 1 = 0 := by
      have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      change iteratedDeriv 3 (α₁ k - α₂ k) 1 = 0
      rw [iteratedDeriv_sub ((hcd₁ k 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
        ((hcd₂ k 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top)),
        (hbc₁ k).2.2.2, (hbc₂ k).2.2.2, sub_self]
    exact sub_eq_zero.mp (beam_bvp_fourth_order_unique hf_cd hf4 hf0 hf1 hf2 hf3 z hz)

/-- Decoupling of odd indices: if `β (2 * k + 1) = 0` for all `k : ℕ`, then `α (2 * k + 1)`
vanishes identically on `[0, 1]` for every `k : ℕ`. -/
theorem isFormalDiffParam_odd_eq_zero {α : ℕ → ℝ → ℝ} {β : ℕ → ℝ}
    (h : IsFormalDiffParam α β) (hodd : ∀ k : ℕ, β (2 * k + 1) = 0) :
    ∀ (k : ℕ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 → α (2 * k + 1) z = 0 := by
  obtain ⟨hcd, _, h1, hk, hbc⟩ := h
  intro k
  induction k with
  | zero =>
    intro z hz
    exact beam_bvp_fourth_order_unique (hcd 1) h1 (hbc 1).1 (hbc 1).2.1
      (by rw [(hbc 1).2.2.1]; simpa using hodd 0) (hbc 1).2.2.2 z hz
  | succ k ih =>
    intro z hz
    have hge2 : 2 ≤ 2 * (k + 1) + 1 := by omega
    have hsub2 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
    refine beam_bvp_fourth_order_unique (hcd (2 * (k + 1) + 1)) ?_
      (hbc (2 * (k + 1) + 1)).1 (hbc (2 * (k + 1) + 1)).2.1
      (by rw [(hbc (2 * (k + 1) + 1)).2.2.1, hodd (k + 1)])
      (hbc (2 * (k + 1) + 1)).2.2.2 z hz
    intro ξ hξ
    rw [hk (2 * (k + 1) + 1) hge2 ξ hξ, hsub2, ih ξ hξ, neg_zero]

/-- Rigorous termwise differentiation criterion: if `(α, β)` is a formal differential
parametrization whose profiles are `C^∞` on `(-1, 2)`, `y` is `C^∞` on `(-1, ∞)`, and the
series `∑' k, α k z * y^{(k)}(t)` admits uniform Weierstrass M-test bounds on `(-1, 2)` in space
and `(-1, ∞)` in time, then `w(z, t) = ∑' k, α k z * y^{(k)}(t)` and
`u(t) = ∑' k, β k * y^{(k)}(t)` solve `IsEulerBernoulliBeamSolution`. -/
theorem formal_series_satisfies_beam {α : ℕ → ℝ → ℝ} {β : ℕ → ℝ} {y : ℝ → ℝ}
    (hparam : IsFormalDiffParam α β)
    (hα_cd : ∀ k : ℕ, ContDiffOn ℝ ∞ (α k) (Set.Ioo (-1) 2))
    (hy_cd : ContDiffOn ℝ ∞ y (Set.Ioi (-1)))
    (hM_t : ∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ M : ℕ → ℕ → ℝ,
      (∀ m : ℕ, Summable (M m)) ∧
      ∀ (m k : ℕ) (t : ℝ), t ∈ Set.Ioi (-1) →
        |α k z * iteratedDeriv (k + m) y t| ≤ M m k)
    (hM_z : ∀ t ∈ Set.Ici (0 : ℝ), ∃ M : ℕ → ℕ → ℝ,
      (∀ j : ℕ, Summable (M j)) ∧
      ∀ (j k : ℕ) (z : ℝ), z ∈ Set.Ioo (-1) 2 →
        |iteratedDeriv j (α k) z * iteratedDeriv k y t| ≤ M j k) :
    IsEulerBernoulliBeamSolution
      (fun z t ↦ ∑' k : ℕ, α k z * iteratedDeriv k y t)
      (fun t ↦ ∑' k : ℕ, β k * iteratedDeriv k y t) := by
  obtain ⟨_, hα0, hα1, hαk, hbc⟩ := hparam
  have hy_iter_cd : ∀ k : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv k y) (Set.Ioi (-1)) := by
    intro k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hy_cd
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact (ih.derivWithin isOpen_Ioi.uniqueDiffOn (m := ∞) (by simp)).congr
        fun t ht ↦ (derivWithin_of_isOpen isOpen_Ioi ht).symm
  have ht_prop : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Ioi (-1 : ℝ),
        ContDiffAt ℝ ∞ (fun s ↦ ∑' k : ℕ, α k z * iteratedDeriv k y s) t) ∧
      (∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioi (-1 : ℝ) →
        iteratedDeriv m (fun s ↦ ∑' k : ℕ, α k z * iteratedDeriv k y s) t =
          ∑' k : ℕ, α k z * iteratedDeriv (k + m) y t) := by
    intro z hz
    obtain ⟨M, hM, hb⟩ := hM_t z hz
    have h0 : (0 : ℝ) ∈ Set.Ioi (-1 : ℝ) := by norm_num
    have hmain := contDiffAt_and_iteratedDeriv_tsum_on_open isOpen_Ioi isPreconnected_Ioi h0
      (g := fun k s ↦ α k z * iteratedDeriv k y s)
      (fun k ↦ contDiffOn_const.mul (hy_iter_cd k))
      hM (fun m k t ht ↦ by
        rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_add_eq, Nat.add_comm m k]
        exact hb m k t ht)
    refine ⟨hmain.1, fun m t ht ↦ ?_⟩
    rw [hmain.2 m t ht]
    refine tsum_congr fun k ↦ ?_
    rw [iteratedDeriv_const_mul_field, ← iteratedDeriv_add_eq, Nat.add_comm m k]
  have hz_prop : ∀ t ∈ Set.Ici (0 : ℝ),
      (∀ z ∈ Set.Ioo (-1 : ℝ) 2,
        ContDiffAt ℝ ∞ (fun ξ ↦ ∑' k : ℕ, α k ξ * iteratedDeriv k y t) z) ∧
      (∀ (j : ℕ) (z : ℝ), z ∈ Set.Ioo (-1 : ℝ) 2 →
        iteratedDeriv j (fun ξ ↦ ∑' k : ℕ, α k ξ * iteratedDeriv k y t) z =
          ∑' k : ℕ, iteratedDeriv j (α k) z * iteratedDeriv k y t) := by
    intro t ht
    obtain ⟨M, hM, hb⟩ := hM_z t ht
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hmain := contDiffAt_and_iteratedDeriv_tsum_on_open isOpen_Ioo isPreconnected_Ioo h0
      (g := fun k ξ ↦ α k ξ * iteratedDeriv k y t)
      (fun k ↦ (hα_cd k).mul contDiffOn_const)
      hM (fun j k z hz ↦ by
        rw [iteratedDeriv_mul_const_field]
        exact hb j k z hz)
    refine ⟨hmain.1, fun j z hz ↦ ?_⟩
    rw [hmain.2 j z hz]
    refine tsum_congr fun k ↦ ?_
    rw [iteratedDeriv_mul_const_field]
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-1 : ℝ) 2 :=
    fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIci_sub : Set.Ici (0 : ℝ) ⊆ Set.Ioi (-1 : ℝ) :=
    fun t ht ↦ by change (-1 : ℝ) < t; linarith [show (0 : ℝ) ≤ t from ht]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz t ht
    exact ((ht_prop z hz).1 t (hIci_sub ht)).contDiffWithinAt
  · intro t ht z hz
    exact (hz_prop t ht).1 z (hIcc_sub hz)
  · intro z hz t ht
    have ht_open : t ∈ Set.Ioi (-1 : ℝ) := hIci_sub ht
    have hz_open : z ∈ Set.Ioo (-1 : ℝ) 2 := hIcc_sub hz
    have hwithin : iteratedDerivWithin 2 (fun s ↦ ∑' k : ℕ, α k z * iteratedDeriv k y s)
        (Set.Ici 0) t =
        iteratedDeriv 2 (fun s ↦ ∑' k : ℕ, α k z * iteratedDeriv k y s) t :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        (((ht_prop z hz).1 t ht_open).of_le (WithTop.coe_le_coe.mpr le_top)) ht
    rw [hwithin, (ht_prop z hz).2 2 t ht_open, (hz_prop t ht).2 4 z hz_open]
    obtain ⟨Mz, hMz, hbz⟩ := hM_z t ht
    have hsumm4 : Summable fun k : ℕ ↦ iteratedDeriv 4 (α k) z * iteratedDeriv k y t :=
      Summable.of_norm_bounded (hMz 4) fun k ↦ by
        simpa [Real.norm_eq_abs] using hbz 4 k z hz_open
    have h4_shift := (hsumm4.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    dsimp only [Function.comp_apply] at h4_shift
    rw [hsumm4.tsum_eq_zero_add, h4_shift]
    simp only [hα0 z hz, zero_mul, zero_add, hα1 z hz]
    have htail : (∑' k : ℕ, iteratedDeriv 4 (α (k + 1 + 1)) z * iteratedDeriv (k + 1 + 1) y t) =
        -(∑' k : ℕ, α k z * iteratedDeriv (k + 2) y t) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      have hge2 : 2 ≤ k + 1 + 1 := by omega
      have hsub2 : k + 1 + 1 - 2 = k := by omega
      rw [hαk (k + 1 + 1) hge2 z hz, hsub2, show k + 1 + 1 = k + 2 by omega]
      ring
    rw [htail, neg_neg]
  · intro t ht
    have h0_open : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have h1_open : (1 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [(hbc _).1]
    · rw [← iteratedDeriv_one, (hz_prop t ht).2 1 0 h0_open]
      simp [iteratedDeriv_one, (hbc _).2.1]
    · rw [(hz_prop t ht).2 2 1 h1_open]
      refine tsum_congr fun k ↦ ?_
      rw [(hbc k).2.2.1]
    · rw [(hz_prop t ht).2 3 1 h1_open]
      simp [(hbc _).2.2.2]

/-! ### Even-Order Formal Differential Parametrizations and Polynomial Ansatz -/

/-- **Even-order formal differential parametrization** (Section 2, Equations (5a)–(5b),
`ECC2019_Arxiv.tex:246-254`): pair `(αEven, βEven)` where `αEven k` represents `α_{2k}` and
`βEven k` represents `β_{2k}`: each `αEven k` is smooth on `[0, 1]`, satisfies `(αEven 0)'''' = 0`
and `(αEven (k + 1))'''' = -αEven k` on `[0, 1]`, and obeys the boundary conditions
`αEven k 0 = 0`, `(αEven k)' 0 = 0`, `(αEven k)'' 1 = βEven k`, and `(αEven k)''' 1 = 0`. -/
def IsEvenFormalDiffParam (αEven : ℕ → ℝ → ℝ) (βEven : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (αEven k) z) ∧
  (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (αEven 0) z = 0) ∧
  (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (αEven (k + 1)) z = -αEven k z) ∧
  (∀ k : ℕ,
    αEven k 0 = 0 ∧
    deriv (αEven k) 0 = 0 ∧
    iteratedDeriv 2 (αEven k) 1 = βEven k ∧
    iteratedDeriv 3 (αEven k) 1 = 0)

/-- Definitional unfolding for `IsEvenFormalDiffParam`. -/
theorem isEvenFormalDiffParam_def (αEven : ℕ → ℝ → ℝ) (βEven : ℕ → ℝ) :
    IsEvenFormalDiffParam αEven βEven =
      ((∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (αEven k) z) ∧
        (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (αEven 0) z = 0) ∧
        (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (αEven (k + 1)) z = -αEven k z) ∧
        (∀ k : ℕ,
          αEven k 0 = 0 ∧
          deriv (αEven k) 0 = 0 ∧
          iteratedDeriv 2 (αEven k) 1 = βEven k ∧
          iteratedDeriv 3 (αEven k) 1 = 0)) := by rfl

/-- Characterization of `IsEvenFormalDiffParam`. -/
@[grind =]
theorem isEvenFormalDiffParam_iff {αEven : ℕ → ℝ → ℝ} {βEven : ℕ → ℝ} :
    IsEvenFormalDiffParam αEven βEven ↔
      (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (αEven k) z) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (αEven 0) z = 0) ∧
      (∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 (αEven (k + 1)) z = -αEven k z) ∧
      (∀ k : ℕ,
        αEven k 0 = 0 ∧
        deriv (αEven k) 0 = 0 ∧
        iteratedDeriv 2 (αEven k) 1 = βEven k ∧
        iteratedDeriv 3 (αEven k) 1 = 0) := by exact Iff.rfl

/-- Zero-padded extension of an even-index profile sequence `αEven` to all `n : ℕ`. -/
def evenExtendProfile (αEven : ℕ → ℝ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  if Even n then αEven (n / 2) z else 0

/-- Zero-padded extension of an even-index input coefficient sequence `βEven` to all `n : ℕ`. -/
def evenExtendCoeff (βEven : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Even n then βEven (n / 2) else 0

/-- Definitional unfolding for `evenExtendProfile`. -/
theorem evenExtendProfile_def (αEven : ℕ → ℝ → ℝ) (n : ℕ) (z : ℝ) :
    evenExtendProfile αEven n z = if Even n then αEven (n / 2) z else 0 := by rfl

/-- Definitional unfolding for `evenExtendCoeff`. -/
theorem evenExtendCoeff_def (βEven : ℕ → ℝ) (n : ℕ) :
    evenExtendCoeff βEven n = if Even n then βEven (n / 2) else 0 := by rfl

/-- Evaluation of `evenExtendProfile` at even indices `2 * k`. -/
@[simp, grind =]
theorem evenExtendProfile_two_mul (αEven : ℕ → ℝ → ℝ) (k : ℕ) (z : ℝ) :
    evenExtendProfile αEven (2 * k) z = αEven k z := by
  simp [evenExtendProfile]

/-- Evaluation of `evenExtendProfile` at odd indices `2 * k + 1`. -/
@[simp, grind =]
theorem evenExtendProfile_two_mul_add_one (αEven : ℕ → ℝ → ℝ) (k : ℕ) (z : ℝ) :
    evenExtendProfile αEven (2 * k + 1) z = 0 := by
  simp [evenExtendProfile]

/-- Evaluation of `evenExtendCoeff` at even indices `2 * k`. -/
@[simp, grind =]
theorem evenExtendCoeff_two_mul (βEven : ℕ → ℝ) (k : ℕ) :
    evenExtendCoeff βEven (2 * k) = βEven k := by
  simp [evenExtendCoeff]

/-- Evaluation of `evenExtendCoeff` at odd indices `2 * k + 1`. -/
@[simp, grind =]
theorem evenExtendCoeff_two_mul_add_one (βEven : ℕ → ℝ) (k : ℕ) :
    evenExtendCoeff βEven (2 * k + 1) = 0 := by
  simp [evenExtendCoeff]

/-- Equivalence between an even-order formal differential parametrization `(αEven, βEven)` and
its zero-padded full formal differential parametrization. -/
theorem isEvenFormalDiffParam_iff_isFormalDiffParam
    (αEven : ℕ → ℝ → ℝ) (βEven : ℕ → ℝ) :
    IsEvenFormalDiffParam αEven βEven ↔
      IsFormalDiffParam (evenExtendProfile αEven) (evenExtendCoeff βEven) := by
  constructor
  · rintro ⟨hcd, h0, hsucc, hbc⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n z hz
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : evenExtendProfile αEven (k + k) = αEven k := by
          ext ξ
          simpa [two_mul] using evenExtendProfile_two_mul αEven k ξ
        rw [heq]
        exact hcd k z hz
      · have heq : evenExtendProfile αEven (2 * k + 1) = fun _ ↦ 0 := by
          ext ξ
          exact evenExtendProfile_two_mul_add_one αEven k ξ
        rw [heq]
        exact contDiffAt_const
    · intro z hz
      have heq : evenExtendProfile αEven 0 = αEven 0 := by
        ext ξ
        simpa using evenExtendProfile_two_mul αEven 0 ξ
      rw [heq]
      exact h0 z hz
    · intro z hz
      have heq : evenExtendProfile αEven 1 = fun _ ↦ 0 := by
        ext ξ
        simpa using evenExtendProfile_two_mul_add_one αEven 0 ξ
      rw [heq]
      simp
    · intro n hn z hz
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have heq1 : evenExtendProfile αEven (m + 1 + (m + 1)) = αEven (m + 1) := by
          ext ξ
          simpa [two_mul] using evenExtendProfile_two_mul αEven (m + 1) ξ
        have heq2 : evenExtendProfile αEven (m + 1 + (m + 1) - 2) = αEven m := by
          ext ξ
          have hsub : m + 1 + (m + 1) - 2 = 2 * m := by omega
          rw [hsub]
          exact evenExtendProfile_two_mul αEven m ξ
        rw [heq1, heq2]
        exact hsucc m z hz
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have heq1 : evenExtendProfile αEven (2 * (m + 1) + 1) = fun _ ↦ 0 := by
          ext ξ
          exact evenExtendProfile_two_mul_add_one αEven (m + 1) ξ
        have heq2 : evenExtendProfile αEven (2 * (m + 1) + 1 - 2) = fun _ ↦ 0 := by
          ext ξ
          have hsub : 2 * (m + 1) + 1 - 2 = 2 * m + 1 := by omega
          rw [hsub]
          exact evenExtendProfile_two_mul_add_one αEven m ξ
        rw [heq1, heq2]
        simp
    · intro n
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : evenExtendProfile αEven (k + k) = αEven k := by
          ext ξ
          simpa [two_mul] using evenExtendProfile_two_mul αEven k ξ
        rw [heq, show k + k = 2 * k by omega, evenExtendCoeff_two_mul]
        exact hbc k
      · have heq : evenExtendProfile αEven (2 * k + 1) = fun _ ↦ 0 := by
          ext ξ
          exact evenExtendProfile_two_mul_add_one αEven k ξ
        rw [heq, evenExtendCoeff_two_mul_add_one]
        simp
  · rintro ⟨hcd, h0, _, hk, hbc⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k z hz
      have heq : evenExtendProfile αEven (2 * k) = αEven k := by
        ext ξ
        exact evenExtendProfile_two_mul αEven k ξ
      rw [← heq]
      exact hcd (2 * k) z hz
    · intro z hz
      have heq : evenExtendProfile αEven 0 = αEven 0 := by
        ext ξ
        simpa using evenExtendProfile_two_mul αEven 0 ξ
      rw [← heq]
      exact h0 z hz
    · intro k z hz
      have heq1 : evenExtendProfile αEven (2 * (k + 1)) = αEven (k + 1) := by
        ext ξ
        exact evenExtendProfile_two_mul αEven (k + 1) ξ
      have heq2 : evenExtendProfile αEven (2 * (k + 1) - 2) = αEven k := by
        ext ξ
        have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [hsub]
        exact evenExtendProfile_two_mul αEven k ξ
      rw [← heq1, ← heq2]
      exact hk (2 * (k + 1)) (by omega) z hz
    · intro k
      have heq : evenExtendProfile αEven (2 * k) = αEven k := by
        ext ξ
        exact evenExtendProfile_two_mul αEven k ξ
      have h := hbc (2 * k)
      rw [heq, evenExtendCoeff_two_mul] at h
      exact h

/-- Zeroth spatial profile formula: for any even formal differential parametrization
`(αEven, βEven)`, `αEven 0 z = (1 / 2) * βEven 0 * z ^ 2` for all `z ∈ [0, 1]`. -/
theorem alphaEven_zero_eq {αEven : ℕ → ℝ → ℝ} {βEven : ℕ → ℝ}
    (h : IsEvenFormalDiffParam αEven βEven) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    αEven 0 z = (1 / 2) * βEven 0 * z ^ 2 := by
  obtain ⟨hcd, h0, _, hbc⟩ := h
  let q : ℝ → ℝ := fun x ↦ (1 / 2) * βEven 0 * x ^ 2
  let f : ℝ → ℝ := fun ξ ↦ αEven 0 ξ - q ξ
  have hq_cd : ContDiff ℝ ∞ q := contDiff_const.mul (contDiff_id.pow 2)
  have hq1 : deriv q = fun x ↦ βEven 0 * x := by
    ext x
    have h1 : HasDerivAt q (βEven 0 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul ((1 / 2) * βEven 0)) using 1
      ring
    exact h1.deriv
  have hq2 : iteratedDeriv 2 q = fun _ ↦ βEven 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hq1]
    ext x
    simp
  have hq3 : iteratedDeriv 3 q = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, hq2]
    ext x
    exact deriv_const x _
  have hq4 : iteratedDeriv 4 q = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, hq3]
    ext x
    exact deriv_const x _
  have hf_cd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f ξ :=
    fun ξ hξ ↦ (hcd 0 ξ hξ).sub hq_cd.contDiffAt
  have hf4 : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 4 f ξ = 0 := by
    intro ξ hξ
    change iteratedDeriv 4 (αEven 0 - q) ξ = 0
    rw [iteratedDeriv_sub ((hcd 0 ξ hξ).of_le (WithTop.coe_le_coe.mpr le_top))
      (hq_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      h0 ξ hξ, hq4, sub_zero]
  have hf0 : f 0 = 0 := by simp [f, q, (hbc 0).1]
  have hf1 : deriv f 0 = 0 := by
    have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    change deriv (αEven 0 - q) 0 = 0
    rw [deriv_sub ((hcd 0 0 hmem0).differentiableAt (by simp))
      (hq_cd.contDiffAt.differentiableAt (by simp)), (hbc 0).2.1, hq1]
    ring
  have hf2 : iteratedDeriv 2 f 1 = 0 := by
    have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    change iteratedDeriv 2 (αEven 0 - q) 1 = 0
    rw [iteratedDeriv_sub ((hcd 0 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
      (hq_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      (hbc 0).2.2.1, hq2, sub_self]
  have hf3 : iteratedDeriv 3 f 1 = 0 := by
    have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    change iteratedDeriv 3 (αEven 0 - q) 1 = 0
    rw [iteratedDeriv_sub ((hcd 0 1 hmem1).of_le (WithTop.coe_le_coe.mpr le_top))
      (hq_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
      (hbc 0).2.2.2, hq3, sub_self]
  exact sub_eq_zero.mp (beam_bvp_fourth_order_unique hf_cd hf4 hf0 hf1 hf2 hf3 z hz)

/-- Steady-state equilibrium profile: for any constant `β₀, c : ℝ`, the static deflection
`w(z, t) = (1 / 2) * β₀ * c * z ^ 2` and constant bending-moment input `u(t) = β₀ * c` solve
the normalized Euler-Bernoulli beam equations. -/
theorem equilibrium_of_const (β₀ c : ℝ) :
    IsEulerBernoulliBeamSolution (fun z _ ↦ (1 / 2) * β₀ * c * z ^ 2) (fun _ ↦ β₀ * c) := by
  have hpoly_cd : ContDiff ℝ ∞ (fun ξ : ℝ ↦ (1 / 2) * β₀ * c * ξ ^ 2) :=
    contDiff_const.mul (contDiff_id.pow 2)
  have hd1 : deriv (fun ξ : ℝ ↦ (1 / 2) * β₀ * c * ξ ^ 2) = fun ξ ↦ β₀ * c * ξ := by
    ext ξ
    have h : HasDerivAt (fun s : ℝ ↦ (1 / 2) * β₀ * c * s ^ 2) (β₀ * c * ξ) ξ := by
      convert ((hasDerivAt_pow 2 ξ).const_mul ((1 / 2) * β₀ * c)) using 1
      ring
    exact h.deriv
  have hd2 : iteratedDeriv 2 (fun ξ : ℝ ↦ (1 / 2) * β₀ * c * ξ ^ 2) = fun _ ↦ β₀ * c := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext ξ
    simp
  have hd3 : iteratedDeriv 3 (fun ξ : ℝ ↦ (1 / 2) * β₀ * c * ξ ^ 2) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, hd2]
    ext ξ
    exact deriv_const ξ _
  have hd4 : iteratedDeriv 4 (fun ξ : ℝ ↦ (1 / 2) * β₀ * c * ξ ^ 2) = fun _ ↦ 0 := by
    rw [iteratedDeriv_succ, hd3]
    ext ξ
    exact deriv_const ξ _
  refine ⟨fun _ _ ↦ contDiffOn_const, fun _ _ _ _ ↦ hpoly_cd.contDiffAt, ?_, ?_⟩
  · intro z _ t _
    have hc0 :
        iteratedDerivWithin 2 (fun _ : ℝ ↦ (1 / 2) * β₀ * c * z ^ 2) (Set.Ici 0) t = 0 := by
      simp [iteratedDerivWithin_succ]
    rw [hc0, hd4]
    simp
  · intro _ _
    refine ⟨by ring, ?_, ?_, ?_⟩
    · rw [hd1]
      ring
    · rw [hd2]
    · rw [hd3]

/-- Polynomial ansatz for even-index spatial profile functions:
`alphaEvenPoly c d k z =
  ∑ i ∈ Finset.range (k + 1), (c k i * z ^ (4 * i + 2) + d k i * z ^ (4 * i + 3))`. -/
def alphaEvenPoly (c d : ℕ → ℕ → ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (c k i * z ^ (4 * i + 2) + d k i * z ^ (4 * i + 3))

/-- Definitional unfolding for `alphaEvenPoly`. -/
theorem alphaEvenPoly_def (c d : ℕ → ℕ → ℝ) (k : ℕ) (z : ℝ) :
    alphaEvenPoly c d k z =
      ∑ i ∈ Finset.range (k + 1), (c k i * z ^ (4 * i + 2) + d k i * z ^ (4 * i + 3)) := by rfl

/-- Every polynomial profile `alphaEvenPoly c d k` is `C^∞` on `ℝ`. -/
theorem contDiff_alphaEvenPoly (c d : ℕ → ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (alphaEvenPoly c d k) := by
  unfold alphaEvenPoly
  refine ContDiff.sum fun i _ ↦ ?_
  exact (contDiff_const.mul (contDiff_id.pow _)).add (contDiff_const.mul (contDiff_id.pow _))

private lemma hasDerivAt_monomial_mul (a : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ a * ξ ^ m) (a * (m : ℝ) * z ^ (m - 1)) z := by
  convert (hasDerivAt_pow m z).const_mul a using 1
  ring

private lemma deriv_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (z : ℝ) :
    deriv (fun ξ ↦ ∑ i ∈ s, f i ξ) z = ∑ i ∈ s, deriv (f i) z := by
  have h : HasDerivAt (fun ξ ↦ ∑ i ∈ s, f i ξ) (∑ i ∈ s, deriv (f i) z) z :=
    HasDerivAt.fun_sum fun i hi ↦ (hf i hi z).hasDerivAt
  exact h.deriv

/-- First spatial derivative of `alphaEvenPoly c d k`. -/
theorem deriv_alphaEvenPoly (c d : ℕ → ℕ → ℝ) (k : ℕ) (z : ℝ) :
    deriv (alphaEvenPoly c d k) z =
      ∑ i ∈ Finset.range (k + 1),
        (c k i * (4 * (i : ℝ) + 2) * z ^ (4 * i + 1) +
          d k i * (4 * (i : ℝ) + 3) * z ^ (4 * i + 2)) := by
  rw [show alphaEvenPoly c d k =
      fun ξ ↦ ∑ i ∈ Finset.range (k + 1), (c k i * ξ ^ (4 * i + 2) + d k i * ξ ^ (4 * i + 3))
      from funext (alphaEvenPoly_def c d k),
    deriv_finset_sum_real]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := hasDerivAt_monomial_mul (c k i) (4 * i + 2) z
    have h2 := hasDerivAt_monomial_mul (d k i) (4 * i + 3) z
    rw [(HasDerivAt.fun_add h1 h2).deriv]
    push_cast
    ring
  · intro i _
    exact (differentiable_const _ |>.mul (differentiable_id.pow _)).add
      (differentiable_const _ |>.mul (differentiable_id.pow _))

/-- Second spatial derivative of `alphaEvenPoly c d k`. -/
theorem iteratedDeriv_two_alphaEvenPoly (c d : ℕ → ℕ → ℝ) (k : ℕ) (z : ℝ) :
    iteratedDeriv 2 (alphaEvenPoly c d k) z =
      ∑ i ∈ Finset.range (k + 1),
        (c k i * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1) * z ^ (4 * i) +
          d k i * (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 2) * z ^ (4 * i + 1)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_alphaEvenPoly c d k), deriv_finset_sum_real]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := hasDerivAt_monomial_mul (c k i * (4 * (i : ℝ) + 2)) (4 * i + 1) z
    have h2 := hasDerivAt_monomial_mul (d k i * (4 * (i : ℝ) + 3)) (4 * i + 2) z
    rw [(HasDerivAt.fun_add h1 h2).deriv]
    push_cast
    ring
  · intro i _
    exact (differentiable_const _ |>.mul (differentiable_id.pow _)).add
      (differentiable_const _ |>.mul (differentiable_id.pow _))

/-- Third spatial derivative of `alphaEvenPoly c d k`. -/
theorem iteratedDeriv_three_alphaEvenPoly (c d : ℕ → ℕ → ℝ) (k : ℕ) (z : ℝ) :
    iteratedDeriv 3 (alphaEvenPoly c d k) z =
      ∑ i ∈ Finset.range (k + 1),
        (c k i * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1) * (4 * (i : ℝ)) * z ^ (4 * i - 1) +
          d k i * (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1) * z ^ (4 * i)) := by
  rw [iteratedDeriv_succ,
    funext (iteratedDeriv_two_alphaEvenPoly c d k), deriv_finset_sum_real]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := hasDerivAt_monomial_mul (c k i * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1)) (4 * i) z
    have h2 := hasDerivAt_monomial_mul (d k i * (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 2)) (4 * i + 1) z
    rw [(HasDerivAt.fun_add h1 h2).deriv]
    push_cast
    ring
  · intro i _
    exact (differentiable_const _ |>.mul (differentiable_id.pow _)).add
      (differentiable_const _ |>.mul (differentiable_id.pow _))

/-- Fourth spatial derivative of `alphaEvenPoly c d k` shifted to `Finset.range k`: the `i = 0`
cubic term vanishes upon fourfold differentiation, and `i = j + 1` shifts down by `4` in degree. -/
theorem iteratedDeriv_four_alphaEvenPoly (c d : ℕ → ℕ → ℝ) (k : ℕ) (z : ℝ) :
    iteratedDeriv 4 (alphaEvenPoly c d k) z =
      ∑ j ∈ Finset.range k,
        (c k (j + 1) * (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) * (4 * (j : ℝ) + 4) *
            (4 * (j : ℝ) + 3) * z ^ (4 * j + 2) +
          d k (j + 1) * (4 * (j : ℝ) + 7) * (4 * (j : ℝ) + 6) * (4 * (j : ℝ) + 5) *
            (4 * (j : ℝ) + 4) * z ^ (4 * j + 3)) := by
  rw [iteratedDeriv_succ,
    funext (iteratedDeriv_three_alphaEvenPoly c d k), deriv_finset_sum_real]
  · rw [Finset.sum_range_succ']
    have h0 : deriv (fun ξ : ℝ ↦
        c k 0 * (4 * ((0 : ℕ) : ℝ) + 2) * (4 * ((0 : ℕ) : ℝ) + 1) * (4 * ((0 : ℕ) : ℝ)) *
            ξ ^ (4 * 0 - 1) +
          d k 0 * (4 * ((0 : ℕ) : ℝ) + 3) * (4 * ((0 : ℕ) : ℝ) + 2) *
            (4 * ((0 : ℕ) : ℝ) + 1) * ξ ^ (4 * 0)) z = 0 := by
      have hfn : (fun ξ : ℝ ↦
          c k 0 * (4 * ((0 : ℕ) : ℝ) + 2) * (4 * ((0 : ℕ) : ℝ) + 1) * (4 * ((0 : ℕ) : ℝ)) *
              ξ ^ (4 * 0 - 1) +
            d k 0 * (4 * ((0 : ℕ) : ℝ) + 3) * (4 * ((0 : ℕ) : ℝ) + 2) *
              (4 * ((0 : ℕ) : ℝ) + 1) * ξ ^ (4 * 0)) =
          fun _ ↦ d k 0 * 6 := by
        ext ξ
        simp
        ring
      rw [hfn, deriv_const]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : 4 * (j + 1) - 1 = 4 * j + 3 := by omega
    have h1 := hasDerivAt_monomial_mul
      (c k (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) * (4 * ((j + 1 : ℕ) : ℝ) + 1) *
        (4 * ((j + 1 : ℕ) : ℝ))) (4 * j + 3) z
    have h2 := hasDerivAt_monomial_mul
      (d k (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
        (4 * ((j + 1 : ℕ) : ℝ) + 1)) (4 * (j + 1)) z
    have hterm : (fun ξ : ℝ ↦
        c k (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) * (4 * ((j + 1 : ℕ) : ℝ) + 1) *
            (4 * ((j + 1 : ℕ) : ℝ)) * ξ ^ (4 * (j + 1) - 1) +
          d k (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
            (4 * ((j + 1 : ℕ) : ℝ) + 1) * ξ ^ (4 * (j + 1))) =
        fun ξ : ℝ ↦
          c k (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 2) * (4 * ((j + 1 : ℕ) : ℝ) + 1) *
              (4 * ((j + 1 : ℕ) : ℝ)) * ξ ^ (4 * j + 3) +
            d k (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) + 3) * (4 * ((j + 1 : ℕ) : ℝ) + 2) *
              (4 * ((j + 1 : ℕ) : ℝ) + 1) * ξ ^ (4 * (j + 1)) := by
      ext ξ
      rw [hsub]
    rw [hterm, (HasDerivAt.fun_add h1 h2).deriv, hsub]
    push_cast
    ring
  · intro i _
    exact (differentiable_const _ |>.mul (differentiable_id.pow _)).add
      (differentiable_const _ |>.mul (differentiable_id.pow _))

/-- Boundary value of `alphaEvenPoly c d k` at `z = 0`. -/
@[simp, grind =]
theorem alphaEvenPoly_zero (c d : ℕ → ℕ → ℝ) (k : ℕ) :
    alphaEvenPoly c d k 0 = 0 := by
  unfold alphaEvenPoly
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [zero_pow (by omega : 4 * i + 2 ≠ 0), zero_pow (by omega : 4 * i + 3 ≠ 0)]

/-- Boundary first derivative of `alphaEvenPoly c d k` at `z = 0`. -/
@[simp, grind =]
theorem deriv_alphaEvenPoly_zero (c d : ℕ → ℕ → ℝ) (k : ℕ) :
    deriv (alphaEvenPoly c d k) 0 = 0 := by
  rw [deriv_alphaEvenPoly]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [zero_pow (by omega : 4 * i + 1 ≠ 0), zero_pow (by omega : 4 * i + 2 ≠ 0)]

/-- Boundary second derivative of `alphaEvenPoly c d k` at `z = 1`. -/
theorem iteratedDeriv_two_alphaEvenPoly_one (c d : ℕ → ℕ → ℝ) (k : ℕ) :
    iteratedDeriv 2 (alphaEvenPoly c d k) 1 =
      ∑ i ∈ Finset.range (k + 1),
        (c k i * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1) +
          d k i * (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 2)) := by
  rw [iteratedDeriv_two_alphaEvenPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Boundary third derivative of `alphaEvenPoly c d k` at `z = 1`. -/
theorem iteratedDeriv_three_alphaEvenPoly_one (c d : ℕ → ℕ → ℝ) (k : ℕ) :
    iteratedDeriv 3 (alphaEvenPoly c d k) 1 =
      ∑ i ∈ Finset.range (k + 1),
        (c k i * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1) * (4 * (i : ℝ)) +
          d k i * (4 * (i : ℝ) + 3) * (4 * (i : ℝ) + 2) * (4 * (i : ℝ) + 1)) := by
  rw [iteratedDeriv_three_alphaEvenPoly]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Criterion showing that a family of polynomial profiles `alphaEvenPoly c d` forms an even
formal differential parametrization whenever its coefficients satisfy the fourth-order recurrence
and the boundary conditions at `z = 1`. -/
theorem isEvenFormalDiffParam_alphaEvenPoly {c d : ℕ → ℕ → ℝ} {βEven : ℕ → ℝ}
    (hrec : ∀ (k : ℕ) (z : ℝ), z ∈ Set.Icc (0 : ℝ) 1 →
      iteratedDeriv 4 (alphaEvenPoly c d (k + 1)) z = -alphaEvenPoly c d k z)
    (hbc2 : ∀ k : ℕ, iteratedDeriv 2 (alphaEvenPoly c d k) 1 = βEven k)
    (hbc3 : ∀ k : ℕ, iteratedDeriv 3 (alphaEvenPoly c d k) 1 = 0) :
    IsEvenFormalDiffParam (alphaEvenPoly c d) βEven := by
  refine ⟨fun k _ _ ↦ (contDiff_alphaEvenPoly c d k).contDiffAt, ?_, hrec, fun k ↦ ?_⟩
  · intro z _
    rw [iteratedDeriv_four_alphaEvenPoly]
    simp
  · exact ⟨alphaEvenPoly_zero c d k, deriv_alphaEvenPoly_zero c d k, hbc2 k, hbc3 k⟩

end Papers.arxiv_1810_13276
