module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_1801_03450.DoiOnsagerDerivative

/-!
# Jacobian Matrix $a_{nm}(u)$ and Spectral Action at $u = 0$ for the 2D Doi–Onsager Model

This module formalizes the Jacobian matrix analysis in Section 4 (`main.tex:538–565`) of
Mohammad Niksirat, *"A new generalization of Browder's degree"* (`arXiv:1801.03450v4`):

* `doiJacobianEntry`: $a_{nm}(u) := \langle D\Gamma[u](\phi_n), \phi_m \rangle_{L^2}$ in the
  cosine basis $\phi_n(\theta) = \frac{1}{\sqrt{\pi}} \cos(2(n+1)\theta)$ (`doiBasisY n`);
* `inner_doiGammaFDeriv_doiBasisY_eq`: relation
  $\langle D\Gamma[u](\phi_n), \phi_m \rangle_Y = (1 + 4(m+1)^2)\, a_{nm}(u)$;
* `doiJacobianEntry_eq`: Gibbs-measure covariance representation (`main.tex:547–549`)
  $$a_{nm}(u) = k_{m+1}\left(\int_0^{2\pi}\cos(2(n+1)\theta)\,d\mu_u
    \int_0^{2\pi}\cos(2(m+1)\theta)\,d\mu_u
    - \int_0^{2\pi}\cos(2(n+1)\theta)\cos(2(m+1)\theta)\,d\mu_u\right);$$
* `abs_doiJacobianEntry_le`: uniform Grüss-type bound $|a_{nm}(u)| \le |k_{m+1}|$ (`main.tex:550`);
* `doiJacobianEntry_zero`: diagonal specialization $a_{nm}(0) = -\frac{k_{n+1}}{2}\delta_{nm}$
  (`main.tex:562`);
* `doiGammaFDeriv_zero_doiBasisY`, `inner_doiGammaFDeriv_zero_symm`, `doiGammaY_zero`:
  eigenfunction action $D\Gamma[0](\phi_n) = -\frac{k_{n+1}}{2}\phi_n$, symmetry of $D\Gamma[0]$ on
  `DoiY`, and fixed-point property $\Gamma[0] = 0$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1801_03450

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval

local instance instIsFiniteMeasureIoo2piJac :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_tsum_two_pi_jac {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ}
    (hf_cont : ∀ m : ℕ, Continuous (f m))
    (hf_bound : ∀ (m : ℕ) (θ : ℝ), ‖f m θ‖ ≤ c m)
    (hc_sum : Summable c) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' m : ℕ, f m θ =
      ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f m θ := by
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.integral_tsum (fun m ↦ (hf_cont m).aestronglyMeasurable) ?_
  have hbound_int : ∀ m : ℕ, ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖f m θ‖ₑ ≤
      ENNReal.ofReal ((2 * Real.pi) * c m) := fun m ↦ by
    calc
      ∫⁻ θ in Ioo 0 (2 * Real.pi), ‖f m θ‖ₑ
          ≤ ∫⁻ _ in Ioo 0 (2 * Real.pi), ENNReal.ofReal (c m) :=
            setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf_bound m θ)
      _ = ENNReal.ofReal ((2 * Real.pi) * c m) := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
              ← ENNReal.ofReal_mul Real.two_pi_pos.le]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound_int)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg Real.two_pi_pos.le ((norm_nonneg (f m 0)).trans (hf_bound m 0)))
    (hc_sum.mul_left (2 * Real.pi))]
  exact ENNReal.ofReal_ne_top

private lemma integral_cos_two_succ_zero (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) + 1) * θ) = 0 := by
  let c : ℝ := 2 * ((n : ℝ) + 1)
  have hc : c ≠ 0 := by positivity
  let f : ℝ → ℝ := fun θ ↦ Real.cos (c * θ)
  have hf_per : ∀ x : ℝ, f (x + 2 * Real.pi) = f x := fun x ↦ by
    dsimp only [f]
    rw [show c * (x + 2 * Real.pi) = c * x + ((4 * (n + 1) : ℕ) : ℝ) * Real.pi by
      dsimp [c]; push_cast; ring, Real.cos_add_nat_mul_pi,
      Even.neg_one_pow ⟨2 * (n + 1), by ring⟩, one_mul]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + Real.pi / c) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    rw [intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) f (Real.pi / c),
      zero_add]
    have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi / c) f (2 * Real.pi)
    rw [zero_add, add_comm (Real.pi / c) (2 * Real.pi)] at h1
    have h1' : ∫ x in (0 : ℝ)..(Real.pi / c), f x =
        ∫ x in (2 * Real.pi)..(2 * Real.pi + Real.pi / c), f x := by
      rw [← h1]; exact intervalIntegral.integral_congr fun x _ ↦ (hf_per x).symm
    have hcont : Continuous f := by dsimp only [f]; fun_prop
    calc
      ∫ x in (Real.pi / c)..(2 * Real.pi + Real.pi / c), f x
          = ((∫ x in (0 : ℝ)..(Real.pi / c), f x) +
              ∫ x in (Real.pi / c)..(2 * Real.pi + Real.pi / c), f x) -
            ∫ x in (0 : ℝ)..(Real.pi / c), f x :=
              (add_sub_cancel_left (∫ x in (0 : ℝ)..(Real.pi / c), f x)
                (∫ x in (Real.pi / c)..(2 * Real.pi + Real.pi / c), f x)).symm
      _ = (∫ x in (0 : ℝ)..(2 * Real.pi + Real.pi / c), f x) -
            ∫ x in (0 : ℝ)..(Real.pi / c), f x := by
            rw [sub_left_inj]
            exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      _ = ((∫ x in (0 : ℝ)..(2 * Real.pi), f x) +
              ∫ x in (2 * Real.pi)..(2 * Real.pi + Real.pi / c), f x) -
            ∫ x in (0 : ℝ)..(Real.pi / c), f x := by
            rw [sub_left_inj]
            exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
            rw [← h1']; exact add_sub_cancel_right _ _
  have hneg : ∀ θ : ℝ, f (θ + Real.pi / c) = -f θ := fun θ ↦ by
    dsimp only [f]
    rw [mul_add, mul_div_cancel₀ _ hc, Real.cos_add_pi]
  simp_rw [hneg, intervalIntegral.integral_neg] at hshift
  linarith

private lemma integral_two_pi_shift_of_periodic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : ∀ x : ℝ, g (x + 2 * Real.pi) = g x) (a : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + a) = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  rw [intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi) g a, zero_add]
  have h1 := intervalIntegral.integral_comp_add_right (a := 0) (b := a) g (2 * Real.pi)
  rw [zero_add, add_comm a (2 * Real.pi)] at h1
  have h1' : ∫ x in (0 : ℝ)..a, g x = ∫ x in (2 * Real.pi)..(2 * Real.pi + a), g x := by
    rw [← h1]; exact intervalIntegral.integral_congr fun x _ ↦ (hg_per x).symm
  calc
    ∫ x in a..(2 * Real.pi + a), g x
        = ((∫ x in (0 : ℝ)..a, g x) + ∫ x in a..(2 * Real.pi + a), g x) -
            ∫ x in (0 : ℝ)..a, g x :=
          (add_sub_cancel_left (∫ x in (0 : ℝ)..a, g x)
            (∫ x in a..(2 * Real.pi + a), g x)).symm
    _ = (∫ x in (0 : ℝ)..(2 * Real.pi + a), g x) - ∫ x in (0 : ℝ)..a, g x := by
          rw [sub_left_inj]
          exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a (2 * Real.pi + a))
    _ = ((∫ x in (0 : ℝ)..(2 * Real.pi), g x) +
            ∫ x in (2 * Real.pi)..(2 * Real.pi + a), g x) -
          ∫ x in (0 : ℝ)..a, g x := by
          rw [sub_left_inj]
          exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hg_cont.intervalIntegrable 0 (2 * Real.pi))
            (hg_cont.intervalIntegrable (2 * Real.pi) (2 * Real.pi + a))).symm
    _ = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
          rw [← h1']; exact add_sub_cancel_right _ _

private lemma integral_eval_sub_mul_cos_two_succ (K : DoiKernel) (m : ℕ) (θ' : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * Real.cos (2 * ((m : ℝ) + 1) * θ) =
      (Real.pi * K.coeff m) * Real.cos (2 * ((m : ℝ) + 1) * θ') := by
  let g : ℝ → ℝ := fun s ↦ K.eval s * Real.cos (2 * ((m : ℝ) + 1) * (s + θ'))
  have hg_cont : Continuous g := K.continuous_eval.mul (by fun_prop)
  have hg_per : ∀ x : ℝ, g (x + 2 * Real.pi) = g x := fun x ↦ by
    dsimp only [g]
    have hk : K.eval (x + 2 * Real.pi) = K.eval x := by
      rw [show x + 2 * Real.pi = x + Real.pi + Real.pi by ring, K.eval_add_pi, K.eval_add_pi]
    have hcos : Real.cos (2 * ((m : ℝ) + 1) * (x + 2 * Real.pi + θ')) =
        Real.cos (2 * ((m : ℝ) + 1) * (x + θ')) := by
      rw [show 2 * ((m : ℝ) + 1) * (x + 2 * Real.pi + θ') =
          2 * ((m : ℝ) + 1) * (x + θ') + ((4 * (m + 1) : ℕ) : ℝ) * Real.pi by
            push_cast; ring,
        Real.cos_add_nat_mul_pi, Even.neg_one_pow ⟨2 * (m + 1), by ring⟩, one_mul]
    rw [hk, hcos]
  have hshift := integral_two_pi_shift_of_periodic hg_cont hg_per (-θ')
  have hlhs : (∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + -θ')) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * Real.cos (2 * ((m : ℝ) + 1) * θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g]
    rw [show θ + -θ' = θ - θ' by ring, show θ - θ' + θ' = θ by ring]
  rw [← hlhs, hshift]
  have hsplit : ∀ s : ℝ, g s =
      (Real.cos (2 * ((m : ℝ) + 1) * θ')) * (K.eval s * Real.cos (2 * ((m : ℝ) + 1) * s)) -
      (Real.sin (2 * ((m : ℝ) + 1) * θ')) * (K.eval s * Real.sin (2 * ((m : ℝ) + 1) * s)) :=
    fun s ↦ by
      dsimp only [g]
      rw [mul_add, Real.cos_add]
      ring
  simp_rw [hsplit]
  have hi1 : IntervalIntegrable
      (fun s ↦ Real.cos (2 * ((m : ℝ) + 1) * θ') * (K.eval s * Real.cos (2 * ((m : ℝ) + 1) * s)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (K.continuous_eval.mul (by fun_prop))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun s ↦ Real.sin (2 * ((m : ℝ) + 1) * θ') * (K.eval s * Real.sin (2 * ((m : ℝ) + 1) * s)))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (K.continuous_eval.mul (by fun_prop))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    K.integral_eval_mul_cos_two_succ m]
  have hsin_zero :
      ∫ s in (0 : ℝ)..(2 * Real.pi), K.eval s * Real.sin (2 * ((m : ℝ) + 1) * s) = 0 := by
    have href := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi)
      (fun s : ℝ ↦ K.eval s * Real.sin (2 * ((m : ℝ) + 1) * s)) (2 * Real.pi)
    rw [sub_zero, sub_self] at href
    have hneg : ∫ s in (0 : ℝ)..(2 * Real.pi),
        K.eval (2 * Real.pi - s) * Real.sin (2 * ((m : ℝ) + 1) * (2 * Real.pi - s)) =
        -∫ s in (0 : ℝ)..(2 * Real.pi), K.eval s * Real.sin (2 * ((m : ℝ) + 1) * s) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [K.eval_two_pi_sub,
        show 2 * ((m : ℝ) + 1) * (2 * Real.pi - s) =
          (-(2 * ((m : ℝ) + 1) * s)) + ((4 * (m + 1) : ℕ) : ℝ) * Real.pi by
            push_cast; ring,
        Real.sin_add_nat_mul_pi, Even.neg_one_pow ⟨2 * (m + 1), by ring⟩, one_mul,
        Real.sin_neg]
      ring
    linarith
  rw [hsin_zero, mul_zero, sub_zero, mul_comm]

private lemma integral_eval_sub_mul_doiBasisFn (K : DoiKernel) (m : ℕ) (θ' : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * doiBasisFn m θ =
      (Real.sqrt Real.pi * K.coeff m) * Real.cos (2 * ((m : ℝ) + 1) * θ') := by
  have heq : (fun θ : ℝ ↦ K.eval (θ - θ') * doiBasisFn m θ) =
      fun θ : ℝ ↦ (1 / Real.sqrt Real.pi) *
        (K.eval (θ - θ') * Real.cos (2 * ((m : ℝ) + 1) * θ)) := by
    ext θ; rw [doiBasisFn_apply]; ring
  rw [heq, intervalIntegral.integral_const_mul, integral_eval_sub_mul_cos_two_succ]
  have hpi : 0 < Real.pi := Real.pi_pos
  calc
    1 / Real.sqrt Real.pi * (Real.pi * K.coeff m * Real.cos (2 * ((m : ℝ) + 1) * θ'))
        = 1 / Real.sqrt Real.pi *
            ((Real.sqrt Real.pi * Real.sqrt Real.pi) * K.coeff m *
              Real.cos (2 * ((m : ℝ) + 1) * θ')) := by
          rw [Real.mul_self_sqrt hpi.le]
    _ = Real.sqrt Real.pi * K.coeff m * Real.cos (2 * ((m : ℝ) + 1) * θ') := by
          field_simp [hpi.ne']

private lemma continuous_doiBasisFn (k : ℕ) : Continuous (doiBasisFn k) := by
  rw [show doiBasisFn k = fun θ ↦ (1 / Real.sqrt Real.pi) * Real.cos (2 * ((k : ℝ) + 1) * θ) from
    funext (doiBasisFn_apply k)]
  fun_prop

private lemma doiRep_doiBasisY_eq_on_Icc (n : ℕ) :
    Set.EqOn (fun θ : ℝ ↦ doiRep (doiBasisY n) (proj2pi θ)) (doiBasisFn n)
      (Icc 0 (2 * Real.pi)) := by
  have hae : (fun θ : ℝ ↦ doiRep (doiBasisY n) (proj2pi θ)) =ᵐ[
      volume.restrict (Ioo 0 (2 * Real.pi))] doiBasisFn n := by
    filter_upwards [coe_doiEmbed_ae_doiRep (doiBasisY n),
      doiEmbed_doiBasisY n ▸ coeFn_doiBasisX n] with θ h1 h2
    exact h1.symm.trans h2
  have hcont1 : Continuous fun θ : ℝ ↦ doiRep (doiBasisY n) (proj2pi θ) :=
    (doiRep (doiBasisY n)).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))
  have hcont2 : Continuous (doiBasisFn n) := continuous_doiBasisFn n
  have heq_Ioo : Set.EqOn (fun θ : ℝ ↦ doiRep (doiBasisY n) (proj2pi θ)) (doiBasisFn n)
      (Ioo 0 (2 * Real.pi)) := by
    intro θ hθ; by_contra hne
    have hopen : IsOpen (Ioo (0 : ℝ) (2 * Real.pi) ∩
        {x : ℝ | doiRep (doiBasisY n) (proj2pi x) ≠ doiBasisFn n x}) :=
      isOpen_Ioo.inter (isOpen_ne_fun hcont1 hcont2)
    have hpos := hopen.measure_pos volume ⟨θ, hθ, hne⟩
    have hzero : volume (Ioo (0 : ℝ) (2 * Real.pi) ∩
        {x : ℝ | doiRep (doiBasisY n) (proj2pi x) ≠ doiBasisFn n x}) = 0 := by
      have hae' := (ae_restrict_iff' measurableSet_Ioo).mp hae
      rw [ae_iff] at hae'
      refine le_antisymm ?_ bot_le
      calc
        volume (Ioo (0 : ℝ) (2 * Real.pi) ∩
            {x : ℝ | doiRep (doiBasisY n) (proj2pi x) ≠ doiBasisFn n x})
            ≤ volume {x : ℝ | ¬(x ∈ Ioo (0 : ℝ) (2 * Real.pi) →
                doiRep (doiBasisY n) (proj2pi x) = doiBasisFn n x)} :=
              measure_mono fun x ⟨hx1, hx2⟩ himp ↦ hx2 (himp hx1)
        _ = 0 := hae'
    exact hpos.ne' hzero
  intro θ hθ
  rw [← closure_Ioo Real.two_pi_pos.ne] at hθ
  exact heq_Ioo.closure hcont1 hcont2 hθ

/-- Entry $(n, m)$ of the Jacobian matrix of $\Gamma$ in the cosine basis
$\phi_n(\theta) = \frac{1}{\sqrt{\pi}} \cos(2(n+1)\theta)$:
$$a_{nm}(u) := \langle D\Gamma[u](\phi_n), \phi_m \rangle_{L^2}
  = \int_0^{2\pi} D\Gamma[u](\phi_n)(\theta)\,\phi_m(\theta)\,d\theta.$$ -/
noncomputable def doiJacobianEntry (K : DoiKernel) (u : DoiY) (n m : ℕ) : ℝ :=
  ⟪doiEmbed (doiGammaFDeriv K u (doiBasisY n)), doiEmbed (doiBasisY m)⟫_ℝ

theorem inner_doiGammaFDeriv_doiBasisY_eq (K : DoiKernel) (u : DoiY) (n m : ℕ) :
    ⟪doiGammaFDeriv K u (doiBasisY n), doiBasisY m⟫_ℝ =
      (1 + 4 * (((m : ℝ) + 1) ^ 2)) * doiJacobianEntry K u n m := by
  rw [real_inner_comm, inner_doiBasisY_eq_mul_inner_doiBasisX (doiGammaFDeriv K u (doiBasisY n)) m,
    real_inner_comm, ← doiEmbed_doiBasisY m]
  rfl

/-- Exact Gibbs-measure covariance representation (`main.tex:547–549`) of the Jacobian entry:
$$a_{nm}(u) = k_{m+1} \left(
    \int_0^{2\pi} \cos(2(n+1)\theta)\,d\mu_u \int_0^{2\pi} \cos(2(m+1)\theta)\,d\mu_u
    - \int_0^{2\pi} \cos(2(n+1)\theta)\cos(2(m+1)\theta)\,d\mu_u
  \right).$$ -/
theorem doiJacobianEntry_eq (K : DoiKernel) (u : DoiY) (n m : ℕ) :
    doiJacobianEntry K u n m =
      K.coeff m *
        ((∫ θ, Real.cos (2 * ((n : ℝ) + 1) * θ) ∂(doiGibbsMeasure u)) *
          (∫ θ, Real.cos (2 * ((m : ℝ) + 1) * θ) ∂(doiGibbsMeasure u)) -
          ∫ θ, Real.cos (2 * ((n : ℝ) + 1) * θ) * Real.cos (2 * ((m : ℝ) + 1) * θ)
            ∂(doiGibbsMeasure u)) := by
  have hinner_int : doiJacobianEntry K u n m =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        doiRep (doiGammaFDeriv K u (doiBasisY n)) (proj2pi θ) * doiBasisFn m θ := by
    dsimp only [doiJacobianEntry]
    change ⟪(doiEmbed (doiGammaFDeriv K u (doiBasisY n)) : L2TwoPi),
      (doiEmbed (doiBasisY m) : L2TwoPi)⟫_ℝ = _
    rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      integral_Ioc_eq_integral_Ioo, doiEmbed_doiBasisY]
    refine integral_congr_ae ?_
    filter_upwards [coe_doiEmbed_ae_doiRep (doiGammaFDeriv K u (doiBasisY n)),
      coeFn_doiBasisX m] with θ h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rfl
  let w : ℝ → ℝ := fun θ' ↦ (doiIntCLM (doiExp u))⁻¹ * Real.exp (-doiRep u (proj2pi θ'))
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp
      ((doiRep u).continuous.comp (continuous_projIcc (h := Real.two_pi_pos.le))).neg)
  have hpt : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      doiRep (doiGammaFDeriv K u (doiBasisY n)) (proj2pi θ) * doiBasisFn m θ =
        ((∫ θ' in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ' * w θ') *
          (∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * w θ') -
          ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) *
        doiBasisFn m θ := by
    intro θ hθ
    have hproj_θ : (proj2pi θ : ℝ) = θ :=
      congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le hθ)
    rw [doiRep_doiGammaFDeriv_eq K u (doiBasisY n) (proj2pi θ), hproj_θ]
    have hi1 : (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          doiRep (doiBasisY n) (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ')) =
        ∫ θ' in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ' * w θ' := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ' hθ' ↦ ?_
      rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ'
      have hbn := doiRep_doiBasisY_eq_on_Icc n hθ'
      dsimp only at hbn
      rw [hbn]
      dsimp only [w]; ring
    have hi2 : (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (θ - θ') * Real.exp (-doiRep u (proj2pi θ')) =
        ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * w θ' := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
      dsimp only [w]; ring
    have hi3 : (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (θ - θ') *
            (doiRep (doiBasisY n) (proj2pi θ') * Real.exp (-doiRep u (proj2pi θ'))) =
        ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * (doiBasisFn n θ' * w θ') := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ' hθ' ↦ ?_
      rw [Set.uIcc_of_le Real.two_pi_pos.le] at hθ'
      have hbn := doiRep_doiBasisY_eq_on_Icc n hθ'
      dsimp only at hbn
      rw [hbn]
      dsimp only [w]; ring
    rw [hi1, hi2, hi3]
  rw [hinner_int,
    intervalIntegral.integral_congr fun θ hθ ↦ hpt θ (Set.uIcc_of_le Real.two_pi_pos.le ▸ hθ)]
  let c_n : ℝ := ∫ θ' in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ' * w θ'
  have hfn_cont : Continuous (doiBasisFn n) := continuous_doiBasisFn n
  have hfm_cont : Continuous (doiBasisFn m) := continuous_doiBasisFn m
  have hint_A : IntervalIntegrable
      (fun θ : ℝ ↦ (c_n * ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * w θ') *
        doiBasisFn m θ) volume 0 (2 * Real.pi) := by
    have hc : Continuous fun θ : ℝ ↦
        (c_n * ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * w θ') * doiBasisFn m θ :=
      (continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (K.continuous_eval.comp (continuous_fst.sub continuous_snd) |>.mul
            (hw_cont.comp continuous_snd)) 0 (2 * Real.pi))).mul hfm_cont
    exact hc.intervalIntegrable _ _
  have hint_B : IntervalIntegrable
      (fun θ : ℝ ↦ (∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) *
        doiBasisFn m θ) volume 0 (2 * Real.pi) := by
    have hc : Continuous fun θ : ℝ ↦
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) *
          doiBasisFn m θ :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (K.continuous_eval.comp (continuous_fst.sub continuous_snd) |>.mul
          ((hfn_cont.comp continuous_snd).mul (hw_cont.comp continuous_snd)))
        0 (2 * Real.pi)).mul hfm_cont
    exact hc.intervalIntegrable _ _
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hint_A hint_B]
  let μ := volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))
  have hcomp_prod : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hfub1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (c_n * ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * w θ') * doiBasisFn m θ) =
      c_n * ((Real.sqrt Real.pi * K.coeff m) *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((m : ℝ) + 1) * θ') * w θ') := by
    have hrew : (fun θ : ℝ ↦
        (c_n * ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * w θ') * doiBasisFn m θ) =
        fun θ : ℝ ↦ c_n * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (K.eval (θ - θ') * w θ') * doiBasisFn m θ := by
      ext θ
      rw [mul_assoc]
      exact congrArg (c_n * ·) (intervalIntegral.integral_mul_const _ _).symm
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    change ∫ θ, ∫ θ', (K.eval (θ - θ') * w θ') * doiBasisFn m θ ∂μ ∂μ = _
    have hint1 : Integrable
        (Function.uncurry fun θ θ' : ℝ ↦ (K.eval (θ - θ') * w θ') * doiBasisFn m θ)
        (μ.prod μ) := by
      have hc : Continuous fun p : ℝ × ℝ ↦ (K.eval (p.1 - p.2) * w p.2) * doiBasisFn m p.1 :=
        ((K.continuous_eval.comp (continuous_fst.sub continuous_snd)).mul
          (hw_cont.comp continuous_snd)).mul (hfm_cont.comp continuous_fst)
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact (μ := volume.prod volume) hcomp_prod).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint1]
    have hinner1 : ∀ θ' : ℝ,
        (∫ θ, (K.eval (θ - θ') * w θ') * doiBasisFn m θ ∂μ) =
        ((Real.sqrt Real.pi * K.coeff m) * Real.cos (2 * ((m : ℝ) + 1) * θ')) * w θ' := fun θ' ↦ by
      have heq1 : (fun θ : ℝ ↦ (K.eval (θ - θ') * w θ') * doiBasisFn m θ) =
          fun θ : ℝ ↦ (K.eval (θ - θ') * doiBasisFn m θ) * w θ' := by ext θ; ring
      rw [heq1, MeasureTheory.integral_mul_const]
      congr 1
      dsimp only [μ]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      exact integral_eval_sub_mul_doiBasisFn K m θ'
    simp_rw [hinner1, mul_assoc, MeasureTheory.integral_const_mul]
    rfl
  have hfub2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) *
        doiBasisFn m θ) =
      (Real.sqrt Real.pi * K.coeff m) *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (doiBasisFn n θ' * Real.cos (2 * ((m : ℝ) + 1) * θ')) * w θ' := by
    have hrew : (fun θ : ℝ ↦
        (∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) *
          doiBasisFn m θ) =
        fun θ : ℝ ↦ ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) * doiBasisFn m θ := by
      ext θ; rw [← intervalIntegral.integral_mul_const]
    rw [hrew, intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    simp_rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    change ∫ θ, ∫ θ', (K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) * doiBasisFn m θ ∂μ ∂μ = _
    have hint2 : Integrable
        (Function.uncurry fun θ θ' : ℝ ↦
          (K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) * doiBasisFn m θ)
        (μ.prod μ) := by
      have hc : Continuous fun p : ℝ × ℝ ↦
          (K.eval (p.1 - p.2) * (doiBasisFn n p.2 * w p.2)) * doiBasisFn m p.1 :=
        ((K.continuous_eval.comp (continuous_fst.sub continuous_snd)).mul
          ((hfn_cont.comp continuous_snd).mul (hw_cont.comp continuous_snd))).mul
          (hfm_cont.comp continuous_fst)
      dsimp only [μ]; rw [Measure.prod_restrict]
      exact (hc.continuousOn.integrableOn_compact (μ := volume.prod volume) hcomp_prod).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint2]
    have hinner2 : ∀ θ' : ℝ,
        (∫ θ, (K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) * doiBasisFn m θ ∂μ) =
        (Real.sqrt Real.pi * K.coeff m) *
          ((doiBasisFn n θ' * Real.cos (2 * ((m : ℝ) + 1) * θ')) * w θ') := fun θ' ↦ by
      have heq2 : (fun θ : ℝ ↦ (K.eval (θ - θ') * (doiBasisFn n θ' * w θ')) * doiBasisFn m θ) =
          fun θ : ℝ ↦ (K.eval (θ - θ') * doiBasisFn m θ) * (doiBasisFn n θ' * w θ') := by
        ext θ; ring
      rw [heq2, MeasureTheory.integral_mul_const]
      dsimp only [μ]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_eval_sub_mul_doiBasisFn K m θ']
      ring
    simp_rw [hinner2, MeasureTheory.integral_const_mul]
    rfl
  rw [hfub1, hfub2]
  have hcn_eq : c_n = (1 / Real.sqrt Real.pi) *
      ∫ θ' in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) + 1) * θ') * w θ' := by
    dsimp only [c_n]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ' _ ↦ by rw [doiBasisFn_apply]; ring
  have hprod_eq : (∫ θ' in (0 : ℝ)..(2 * Real.pi),
      (doiBasisFn n θ' * Real.cos (2 * ((m : ℝ) + 1) * θ')) * w θ') =
      (1 / Real.sqrt Real.pi) *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (2 * ((n : ℝ) + 1) * θ') * Real.cos (2 * ((m : ℝ) + 1) * θ')) * w θ' := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ' _ ↦ by rw [doiBasisFn_apply]; ring
  rw [hcn_eq, hprod_eq]
  rw [integral_doiGibbsMeasure_of_continuous u (h := fun θ ↦ Real.cos (2 * ((n : ℝ) + 1) * θ)),
    integral_doiGibbsMeasure_of_continuous u (h := fun θ ↦ Real.cos (2 * ((m : ℝ) + 1) * θ)),
    integral_doiGibbsMeasure_of_continuous u
      (h := fun θ ↦ Real.cos (2 * ((n : ℝ) + 1) * θ) * Real.cos (2 * ((m : ℝ) + 1) * θ))]
  have hg1 : (∫ θ' in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((n : ℝ) + 1) * θ') * w θ') =
      (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Real.cos (2 * ((n : ℝ) + 1) * θ') * Real.exp (-doiRep u (proj2pi θ')) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ' _ ↦ by dsimp [w]; ring
  have hg2 : (∫ θ' in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((m : ℝ) + 1) * θ') * w θ') =
      (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          Real.cos (2 * ((m : ℝ) + 1) * θ') * Real.exp (-doiRep u (proj2pi θ')) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ' _ ↦ by dsimp [w]; ring
  have hg3 : (∫ θ' in (0 : ℝ)..(2 * Real.pi),
      (Real.cos (2 * ((n : ℝ) + 1) * θ') * Real.cos (2 * ((m : ℝ) + 1) * θ')) * w θ') =
      (doiIntCLM (doiExp u))⁻¹ *
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (Real.cos (2 * ((n : ℝ) + 1) * θ') * Real.cos (2 * ((m : ℝ) + 1) * θ')) *
            Real.exp (-doiRep u (proj2pi θ')) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ' _ ↦ by dsimp [w]; ring
  rw [hg1, hg2, hg3]
  have hpi_ne : (Real.sqrt Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  generalize (doiIntCLM (doiExp u))⁻¹ *
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Real.cos (2 * ((n : ℝ) + 1) * θ') * Real.exp (-doiRep u (proj2pi θ')) = A
  generalize (doiIntCLM (doiExp u))⁻¹ *
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      Real.cos (2 * ((m : ℝ) + 1) * θ') * Real.exp (-doiRep u (proj2pi θ')) = B
  generalize (doiIntCLM (doiExp u))⁻¹ *
    ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      (Real.cos (2 * ((n : ℝ) + 1) * θ') * Real.cos (2 * ((m : ℝ) + 1) * θ')) *
        Real.exp (-doiRep u (proj2pi θ')) = C
  field_simp [hpi_ne]

/-- Uniform bound (`main.tex:550`) on the Jacobian entries via Lemma 4.5:
$$|a_{nm}(u)| \le |k_{m+1}|.$$ -/
theorem abs_doiJacobianEntry_le (K : DoiKernel) (u : DoiY) (n m : ℕ) :
    |doiJacobianEntry K u n m| ≤ |K.coeff m| := by
  have : IsProbabilityMeasure (doiGibbsMeasure u) := isProbabilityMeasure_doiGibbsMeasure u
  rw [doiJacobianEntry_eq K u n m, abs_mul]
  have hgr := abs_integral_mul_sub_integral_le (μ := doiGibbsMeasure u)
    (f := fun θ : ℝ ↦ Real.cos (2 * ((n : ℝ) + 1) * θ))
    (g := fun θ : ℝ ↦ Real.cos (2 * ((m : ℝ) + 1) * θ))
    (by fun_prop) (by fun_prop) (M := 1) (N := 1) zero_le_one zero_le_one
    (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
    (ae_of_all _ fun _ ↦ Real.abs_cos_le_one _)
  rw [mul_one] at hgr
  exact (mul_le_mul_of_nonneg_left hgr (abs_nonneg _)).trans_eq (mul_one _)

/-- Diagonal Jacobian matrix at the trivial solution $u \equiv 0$ (`main.tex:562`):
$$a_{nm}(0) = -\frac{k_{n+1}}{2} \delta_{nm}.$$ -/
theorem doiJacobianEntry_zero (K : DoiKernel) (n m : ℕ) :
    doiJacobianEntry K 0 n m = if n = m then -(K.coeff n / 2) else 0 := by
  have hZ0 : doiIntCLM (doiExp 0) = 2 * Real.pi := by
    rw [doiIntCLM_apply]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), doiExp 0 (proj2pi θ) =
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [doiExp_apply]
        have h0 : doiRep (0 : DoiY) = 0 := (doiRepCLM_apply 0).symm.trans (map_zero doiRepCLM)
        simp [h0]
    rw [hcongr]
    simp [sub_zero]
  have hint_cos : ∀ k : ℕ,
      ∫ θ, Real.cos (2 * ((k : ℝ) + 1) * θ) ∂(doiGibbsMeasure 0) = 0 := fun k ↦ by
    rw [integral_doiGibbsMeasure_of_continuous 0]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (2 * ((k : ℝ) + 1) * θ) * Real.exp (-doiRep (0 : DoiY) (proj2pi θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * ((k : ℝ) + 1) * θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        have h0 : doiRep (0 : DoiY) = 0 := (doiRepCLM_apply 0).symm.trans (map_zero doiRepCLM)
        simp [h0]
    rw [hcongr, integral_cos_two_succ_zero, mul_zero]
  have hint_prod :
      (∫ θ, Real.cos (2 * ((n : ℝ) + 1) * θ) * Real.cos (2 * ((m : ℝ) + 1) * θ)
        ∂(doiGibbsMeasure 0)) = if n = m then 1 / 2 else 0 := by
    rw [integral_doiGibbsMeasure_of_continuous 0, hZ0]
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos (2 * ((n : ℝ) + 1) * θ) * Real.cos (2 * ((m : ℝ) + 1) * θ)) *
          Real.exp (-doiRep (0 : DoiY) (proj2pi θ)) =
        Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ * doiBasisFn m θ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have h0 : doiRep (0 : DoiY) = 0 := (doiRepCLM_apply 0).symm.trans (map_zero doiRepCLM)
      simp only [h0, ContinuousMap.zero_apply, neg_zero, Real.exp_zero, mul_one, doiBasisFn_apply]
      have hpi : 0 < Real.pi := Real.pi_pos
      calc
        Real.cos (2 * ((n : ℝ) + 1) * θ) * Real.cos (2 * ((m : ℝ) + 1) * θ)
            = (Real.sqrt Real.pi * Real.sqrt Real.pi) *
                ((1 / Real.sqrt Real.pi * Real.cos (2 * ((n : ℝ) + 1) * θ)) *
                 (1 / Real.sqrt Real.pi * Real.cos (2 * ((m : ℝ) + 1) * θ))) := by
              field_simp [hpi.ne']
        _ = Real.pi *
              ((1 / Real.sqrt Real.pi * Real.cos (2 * ((n : ℝ) + 1) * θ)) *
               (1 / Real.sqrt Real.pi * Real.cos (2 * ((m : ℝ) + 1) * θ))) := by
              rw [Real.mul_self_sqrt hpi.le]
    have hinner : ∫ θ in (0 : ℝ)..(2 * Real.pi), doiBasisFn n θ * doiBasisFn m θ =
        ⟪doiBasisX n, doiBasisX m⟫_ℝ := by
      change _ = ⟪(doiBasisX n : L2TwoPi), (doiBasisX m : L2TwoPi)⟫_ℝ
      rw [L2.inner_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_doiBasisX n, coeFn_doiBasisX m] with θ h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcongr, hinner, inner_doiBasisX_eq]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    split_ifs with hnm
    · field_simp [hpi_ne]
    · simp
  rw [doiJacobianEntry_eq K 0 n m, hint_cos n, hint_cos m, hint_prod]
  split_ifs with hnm
  · subst hnm; ring
  · ring

/-- Exact eigenfunction action of $D\Gamma[0]$ on the cosine basis `doiBasisY n`:
$$D\Gamma[0](\phi_n) = -\frac{k_{n+1}}{2} \phi_n.$$ -/
theorem doiGammaFDeriv_zero_doiBasisY (K : DoiKernel) (n : ℕ) :
    doiGammaFDeriv K 0 (doiBasisY n) = (-(K.coeff n / 2)) • doiBasisY n := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_orthogonal_span doiBasisY dense_span_doiBasisY fun m ↦ ?_
  rw [inner_sub_right, real_inner_comm (doiGammaFDeriv K 0 (doiBasisY n)) (doiBasisY m),
    inner_doiGammaFDeriv_doiBasisY_eq, doiJacobianEntry_zero,
    inner_smul_right, inner_doiBasisY_eq]
  by_cases hnm : n = m
  · subst hnm; simp; ring
  · have hmn : m ≠ n := Ne.symm hnm
    simp [hnm, hmn]

private lemma inner_symm_of_basis_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e : ℕ → H) (hdense : Dense (Submodule.span ℝ (Set.range e) : Set H))
    (A : H →L[ℝ] H)
    (hA : ∀ n m : ℕ, ⟪A (e n), e m⟫_ℝ = ⟪e n, A (e m)⟫_ℝ)
    (u v : H) :
    ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ := by
  have hS_both : ∀ x ∈ Submodule.span ℝ (Set.range e),
      ∀ y ∈ Submodule.span ℝ (Set.range e),
      ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    intro x hx y hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx hy
    obtain ⟨cx, rfl⟩ := hx
    obtain ⟨cy, rfl⟩ := hy
    change ⟪A (∑ n ∈ cx.support, cx n • e n), ∑ m ∈ cy.support, cy m • e m⟫_ℝ =
      ⟪∑ n ∈ cx.support, cx n • e n, A (∑ m ∈ cy.support, cy m • e m)⟫_ℝ
    rw [map_sum, map_sum, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial, hA n m]
    ring
  have h_left_all : ∀ (x : H), ∀ y ∈ Submodule.span ℝ (Set.range e),
      ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
    intro x y hy
    have hcl : IsClosed {w : H | ⟪A w, y⟫_ℝ = ⟪w, A y⟫_ℝ} :=
      isClosed_eq (A.continuous.inner continuous_const) (continuous_id.inner continuous_const)
    have hx_cl : x ∈ closure (Submodule.span ℝ (Set.range e) : Set H) := by
      rw [dense_iff_closure_eq.mp hdense]; trivial
    exact hcl.closure_subset_iff.mpr (fun w hw ↦ hS_both w hw y hy) hx_cl
  have hcl_y : IsClosed {w : H | ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ} :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner A.continuous)
  have hv_cl : v ∈ closure (Submodule.span ℝ (Set.range e) : Set H) := by
    rw [dense_iff_closure_eq.mp hdense]; trivial
  exact hcl_y.closure_subset_iff.mpr (fun w hw ↦ h_left_all u w hw) hv_cl

/-- Symmetry of the linearized operator $D\Gamma[0]$ with respect to the $Y$-inner product. -/
theorem inner_doiGammaFDeriv_zero_symm (K : DoiKernel) (u v : DoiY) :
    ⟪doiGammaFDeriv K 0 u, v⟫_ℝ = ⟪u, doiGammaFDeriv K 0 v⟫_ℝ := by
  refine inner_symm_of_basis_symm doiBasisY dense_span_doiBasisY (doiGammaFDeriv K 0)
    (fun n m ↦ ?_) u v
  rw [doiGammaFDeriv_zero_doiBasisY, doiGammaFDeriv_zero_doiBasisY,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, inner_doiBasisY_eq]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [hnm]

private lemma doiExp_zero_even :
    ∀ θ : ℝ, doiExp 0 (proj2pi (2 * Real.pi - θ)) = doiExp 0 (proj2pi θ) := fun θ ↦ by
  have h0 : doiRep (0 : DoiY) = 0 := (doiRepCLM_apply 0).symm.trans (map_zero doiRepCLM)
  simp [doiExp_apply, h0]

/-- The trivial state $u \equiv 0$ is a fixed point of $\Gamma$: $\Gamma[0] = 0$. -/
theorem doiGammaY_zero (K : DoiKernel) : doiGammaY K 0 = 0 := by
  refine eq_zero_of_forall_mem_orthogonal_span doiBasisY dense_span_doiBasisY fun m ↦ ?_
  rw [inner_doiBasisY_eq_mul_inner_doiBasisX]
  have hx0 : ⟪doiBasisX m, doiEmbed (doiGammaY K 0)⟫_ℝ = 0 := by
    change ⟪(doiBasisX m : L2TwoPi), (doiEmbed (doiGammaY K 0) : L2TwoPi)⟫_ℝ = 0
    rw [L2.inner_def]
    have hcongr : ∫ θ in Ioo 0 (2 * Real.pi),
        inner ℝ ((doiBasisX m : L2TwoPi) θ) ((doiEmbed (doiGammaY K 0) : L2TwoPi) θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          doiBasisFn m θ * ((doiIntCLM (doiExp 0))⁻¹ *
            ∫ θ' in (0 : ℝ)..(2 * Real.pi),
              K.eval (θ - θ') * Real.exp (-doiRep 0 (proj2pi θ'))) := by
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_doiBasisX m, coe_doiEmbed_ae_doiRep (doiGammaY K 0),
        ae_restrict_mem measurableSet_Ioo] with θ h1 h2 hθ
      have hrep_smul : ∀ (c : ℝ) (w : DoiY) (t : Set.Icc (0 : ℝ) (2 * Real.pi)),
          doiRep (c • w) t = c * doiRep w t := fun c w t ↦ by
        simpa only [doiRepCLM_apply, ContinuousMap.smul_apply, smul_eq_mul] using
          congrFun (congrArg DFunLike.coe (doiRepCLM.map_smul c w)) t
      have hproj_θ : ↑(projIcc 0 (2 * Real.pi) Real.two_pi_pos.le θ) = θ :=
        congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le (Ioo_subset_Icc_self hθ))
      rw [h1, h2, doiGammaY_eq_inv_smul_doiConvY, hrep_smul,
        doiRep_doiConvY_of_even K doiExp_zero_even, hproj_θ, RCLike.inner_apply, conj_trivial,
        mul_comm]
      simp_rw [doiExp_apply]
    rw [hcongr]
    have hinner0 : ∀ θ : ℝ,
        ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (θ - θ') * Real.exp (-doiRep 0 (proj2pi θ')) = 0 := by
      intro θ
      have h0 : doiRep (0 : DoiY) = 0 := (doiRepCLM_apply 0).symm.trans (map_zero doiRepCLM)
      have hc : ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          K.eval (θ - θ') * Real.exp (-doiRep 0 (proj2pi θ')) =
          ∫ θ' in (0 : ℝ)..(2 * Real.pi), K.eval (θ' + (-θ)) :=
        intervalIntegral.integral_congr fun θ' _ ↦ by
          simp only [h0, ContinuousMap.zero_apply, neg_zero, Real.exp_zero, mul_one]
          rw [← K.eval_neg, show -(θ - θ') = θ' + (-θ) by ring]
      rw [hc, integral_two_pi_shift_of_periodic K.continuous_eval
        (fun x ↦ by
          rw [show x + 2 * Real.pi = x + Real.pi + Real.pi by ring, K.eval_add_pi, K.eval_add_pi])
        (-θ)]
      have h_eq : (fun t : ℝ ↦ K.eval t) =
          fun t : ℝ ↦ ∑' n : ℕ, K.coeff n * Real.cos (2 * ((n : ℝ) + 1) * t) := by
        funext t; exact K.eval_eq t
      rw [h_eq, intervalIntegral_tsum_two_pi_jac (fun n ↦ by fun_prop)
        (fun n t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_neg (K.coeff_neg n)]
          exact mul_le_of_le_one_right (neg_nonneg.mpr (K.coeff_neg n).le)
            (Real.abs_cos_le_one _))
        K.summable_coeff.neg]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_two_succ_zero, mul_zero]
      exact tsum_zero
    simp_rw [hinner0, mul_zero, intervalIntegral.integral_zero]
  rw [hx0, mul_zero]

end Papers.arxiv_1801_03450
