module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_04809.AuxiliaryError
public import Papers.arxiv_1812_04809.ManufacturedExamples

/-!
# A Priori Error Estimates for the Fully Discrete Enhanced Velocity Scheme

This module completes the main convergence analysis of Amanbek and Wheeler (`arXiv:1812.04809v1`,
Section 3.4 and Section 4):

1. `auxiliary_error_estimate_general`, `auxiliary_error_estimate_backward_euler` (`θ = 1`,
   `r = 1`), and `auxiliary_error_estimate_crank_nicolson` (`θ = 0`, `r = 2`) (Theorem 1,
   Equation `(41)`, lines 465–656):
   `‖E_p^A‖_{l^∞(L^2)}^2 + ‖E_u^A‖_{l^2(L^2)}^2 ≤ C (h^2 + h + Δt^{2r})`.
2. `priori_error_estimate_backward_euler` and `priori_error_estimate_crank_nicolson` (Theorem 2,
   Equation `(47)`, lines 661–684):
   `‖p - p_h‖_{l^∞(L^2)}^2 + ‖u - u_h‖_{l^2(L^2)}^2 ≤ C (h^2 + h + Δt^{2r})`.
3. `example1_priori_error_estimate` and `example2_priori_error_estimate`: concrete instantiations
   of Theorem 2 for the Backward Euler scheme on the four-subdomain non-matching grid
   `fourBlockNonMatchingMesh m hm` for Numerical Examples 1 and 2 (`Section 4`, lines 688–776).

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Section 3.4, lines 465–684, and Section 4,
  lines 688–776).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1812_04809

open FiniteElement PaperLib.FiniteElement

/-! ### 1. Algebraic Energy Step and Gronwall Summation Helpers -/

section EnergyHelpers

private lemma step_energy_algebra
    {dt kmax kmin_sq c_u lhs_t lhs_k rhs_1 rhs_3 rhs_2 dP U eIu_sq strip_rhs rho_sq p_pair : ℝ}
    (hdt : 0 < dt) (hkmax : 0 < kmax)
    (hid : lhs_t + lhs_k = rhs_1 + rhs_3 + rhs_2)
    (ht : (1 / (2 * dt)) * dP ≤ lhs_t)
    (hk : kmax⁻¹ * U ≤ lhs_k)
    (h1 : 2 * rhs_1 ≤ (1 / ((1 / (2 * kmax)) * kmin_sq)) * eIu_sq + (1 / (2 * kmax)) * U)
    (h3 : 2 * rhs_3 ≤ strip_rhs + (1 / (2 * kmax)) * U)
    (h2 : 2 * rhs_2 ≤ rho_sq + 2 * p_pair)
    (hcoeff1 : 1 / ((1 / (2 * kmax)) * kmin_sq) = c_u) :
    dP + kmax⁻¹ * U * dt ≤
      c_u * eIu_sq * dt + strip_rhs * dt + rho_sq * dt + 2 * dt * p_pair := by
  have h1' : 2 * rhs_1 ≤ c_u * eIu_sq + (1 / (2 * kmax)) * U := by rwa [hcoeff1] at h1
  have hmul : 2 * dt * (lhs_t + lhs_k) = dt * (2 * rhs_1 + 2 * rhs_3 + 2 * rhs_2) := by
    rw [hid]
    ring
  have hdt_lhs : 2 * dt * lhs_t ≥ dP := by
    have h := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * dt)
    have hsimp : 2 * dt * ((1 / (2 * dt)) * dP) = dP := by
      field_simp [hdt.ne']
    linarith
  have hk_lhs : 2 * dt * lhs_k ≥ 2 * dt * (kmax⁻¹ * U) :=
    mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2 * dt)
  have hrhs_sum : dt * (2 * rhs_1 + 2 * rhs_3 + 2 * rhs_2) ≤
      dt * (c_u * eIu_sq + strip_rhs + rho_sq + 2 * p_pair +
        (1 / (2 * kmax) + 1 / (2 * kmax)) * U) := by
    refine mul_le_mul_of_nonneg_left ?_ hdt.le
    linarith
  have hhalf : (1 / (2 * kmax) + 1 / (2 * kmax)) * U = kmax⁻¹ * U := by
    field_simp [hkmax.ne']
    ring
  rw [hhalf] at hrhs_sum
  linarith

private lemma sum_adj_norm_sq_le {E : Type*} [Norm E] (dt : ℝ) (hdt : 0 ≤ dt)
    (e : ℕ → E) (m : ℕ) :
    2 * dt * ∑ k ∈ Finset.range m, (‖e (k + 1)‖ ^ 2 + ‖e k‖ ^ 2) ≤
      4 * dt * ‖e m‖ ^ 2 + 4 * dt * ∑ k ∈ Finset.range m, ‖e k‖ ^ 2 := by
  have hstrong : ∀ k : ℕ,
      2 * dt * ∑ j ∈ Finset.range k, (‖e (j + 1)‖ ^ 2 + ‖e j‖ ^ 2) ≤
        2 * dt * ‖e k‖ ^ 2 + 4 * dt * ∑ j ∈ Finset.range k, ‖e j‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      positivity
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      generalize hS : ∑ j ∈ Finset.range k, ‖e j‖ ^ 2 = S at ih ⊢
      calc 2 * dt * (∑ j ∈ Finset.range k, (‖e (j + 1)‖ ^ 2 + ‖e j‖ ^ 2) +
            (‖e (k + 1)‖ ^ 2 + ‖e k‖ ^ 2))
          = 2 * dt * ∑ j ∈ Finset.range k, (‖e (j + 1)‖ ^ 2 + ‖e j‖ ^ 2) +
              (2 * dt * ‖e (k + 1)‖ ^ 2 + 2 * dt * ‖e k‖ ^ 2) := by ring
        _ ≤ (2 * dt * ‖e k‖ ^ 2 + 4 * dt * S) +
              (2 * dt * ‖e (k + 1)‖ ^ 2 + 2 * dt * ‖e k‖ ^ 2) :=
            add_le_add_left ih _
        _ = 2 * dt * ‖e (k + 1)‖ ^ 2 + 4 * dt * (S + ‖e k‖ ^ 2) := by ring
  have h0 : 0 ≤ 2 * dt * ‖e m‖ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hdt) (sq_nonneg _)
  calc 2 * dt * ∑ k ∈ Finset.range m, (‖e (k + 1)‖ ^ 2 + ‖e k‖ ^ 2)
      ≤ 2 * dt * ‖e m‖ ^ 2 + 4 * dt * ∑ k ∈ Finset.range m, ‖e k‖ ^ 2 := hstrong m
    _ ≤ (2 * dt * ‖e m‖ ^ 2 + 4 * dt * ∑ k ∈ Finset.range m, ‖e k‖ ^ 2) +
          2 * dt * ‖e m‖ ^ 2 := le_add_of_nonneg_right h0
    _ = 4 * dt * ‖e m‖ ^ 2 + 4 * dt * ∑ k ∈ Finset.range m, ‖e k‖ ^ 2 := by ring

private lemma trapezoidal_deriv_bound {f : ℝ → ℝ} {a b M₃ : ℝ} (hab : a < b)
    (hf : ContDiff ℝ 3 f) (hM₃ : ∀ t ∈ Ioo a b, |iteratedDeriv 3 f t| ≤ M₃) :
    |(f b - f a) / (b - a) - ((1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a)| ≤
      (1 / 6 : ℝ) * M₃ * (b - a) ^ 2 := by
  set m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hcn := taylor_truncation_crank_nicolson hab hf.contDiffOn hM₃
  have hg_cd : ContDiff ℝ 2 (deriv f) := by
    have h1 : ContDiff ℝ ((2 : ℕ) + 1) f := hf
    exact (contDiff_succ_iff_deriv.mp h1).2.2
  have hg_hi : ContDiffOn ℝ (1 + 1 : ℕ) (deriv f) (uIcc m b) := hg_cd.contDiffOn
  have hg_lo : ContDiffOn ℝ (1 + 1 : ℕ) (deriv f) (uIcc m a) := hg_cd.contDiffOn
  obtain ⟨ξ₁, hξ₁, hrem₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hmb.ne hg_hi
  obtain ⟨ξ₂, hξ₂, hrem₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv ham.ne' hg_lo
  rw [uIoo_of_le hmb.le] at hξ₁
  rw [uIoo_of_ge ham.le] at hξ₂
  have hξ₁_ab : ξ₁ ∈ Ioo a b := ⟨ham.trans hξ₁.1, hξ₁.2⟩
  have hξ₂_ab : ξ₂ ∈ Ioo a b := ⟨hξ₂.1, hξ₂.2.trans hmb⟩
  rw [uIcc_of_le hmb.le, taylorWithinEval_succ, taylor_within_zero_eval] at hrem₁
  rw [uIcc_of_ge ham.le, taylorWithinEval_succ, taylor_within_zero_eval] at hrem₂
  have hd₁ : derivWithin (deriv f) (Icc m b) m = iteratedDeriv 2 f m := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact ((hg_cd.differentiable (by norm_num) m).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hmb m (left_mem_Icc.mpr hmb.le))
  have hd₂ : derivWithin (deriv f) (Icc a m) m = iteratedDeriv 2 f m := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact ((hg_cd.differentiable (by norm_num) m).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc ham m (right_mem_Icc.mpr ham.le))
  norm_num [iteratedDerivWithin_one, hd₁, hd₂, Nat.factorial] at hrem₁ hrem₂
  have hstep_b : b - m = (b - a) / 2 := by dsimp [m]; ring
  have hstep_a : a - m = -((b - a) / 2) := by dsimp [m]; ring
  rw [hstep_b] at hrem₁
  rw [hstep_a] at hrem₂
  have hid2_m : iteratedDeriv 2 f m = deriv (deriv f) m := by
    rw [iteratedDeriv_succ', iteratedDeriv_one]
  have hid3 : ∀ t, iteratedDeriv 3 f t = deriv (deriv (deriv f)) t := fun t ↦ by
    rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero] at hrem₁ hrem₂
  rw [← hid2_m, ← hid3] at hrem₁ hrem₂
  have hrem₁' : deriv f b - (deriv f m + (b - a) / 2 * iteratedDeriv 2 f m) =
      iteratedDeriv 3 f ξ₁ * (b - a) ^ 2 / 8 := by
    rw [hrem₁]; ring
  have hrem₂' : deriv f a - (deriv f m + -((b - a) / 2) * iteratedDeriv 2 f m) =
      iteratedDeriv 3 f ξ₂ * (b - a) ^ 2 / 8 := by
    rw [hrem₂]; ring
  have htrap : (1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a - deriv f m =
      (iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂) * (b - a) ^ 2 / 16 := by
    linarith
  have hM₁ := hM₃ ξ₁ hξ₁_ab
  have hM₂ := hM₃ ξ₂ hξ₂_ab
  have htri_M : |iteratedDeriv 3 f ξ₁ + iteratedDeriv 3 f ξ₂| ≤ 2 * M₃ := by
    linarith [abs_add_le (iteratedDeriv 3 f ξ₁) (iteratedDeriv 3 f ξ₂)]
  have htrap_abs : |(1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a - deriv f m| ≤
      (1 / 8 : ℝ) * M₃ * (b - a) ^ 2 := by
    rw [htrap, abs_div, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hba2 : 0 ≤ (b - a) ^ 2 := sq_nonneg _
    nlinarith
  have hsplit : (f b - f a) / (b - a) - ((1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a) =
      ((f b - f a) / (b - a) - deriv f m) -
        ((1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a - deriv f m) := by ring
  rw [hsplit]
  have hsub_le := abs_sub_le ((f b - f a) / (b - a) - deriv f m) 0
    ((1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a - deriv f m)
  simp only [sub_zero, zero_sub, abs_neg] at hsub_le
  change |(f b - f a) / (b - a) - deriv f m -
      ((1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a - deriv f m)| ≤
    |(f b - f a) / (b - a) - deriv f m| +
      |(1 / 2 : ℝ) * deriv f b + (1 / 2 : ℝ) * deriv f a - deriv f m| at hsub_le
  dsimp [m] at htrap_abs
  linarith

end EnergyHelpers

/-! ### 2. Time-Truncation Residual `L^2(Ω)` Bounds (Eq. `(33)`) -/

section TimeTruncationBounds

variable {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
  {K : PermeabilityTensor n Ω} {T : ℝ}

private lemma domain_volume_ne_top (mesh : EnhancedMesh n Ω) :
    volume (Ω : Set (Vec n)) ≠ ⊤ := by
  have hset : {a | ¬(a ∈ (Ω : Set (Vec n)) →
        a ∈ ⋃ T_el : mesh.Elem, ((mesh.cell T_el).openSet : Set (Vec n)))} =
      (Ω : Set (Vec n)) \ ⋃ T_el : mesh.Elem, ((mesh.cell T_el).openSet : Set (Vec n)) := by
    ext x
    simp [not_imp]
  have hae : ∀ᵐ x ∂volume,
      x ∈ (Ω : Set (Vec n)) →
        x ∈ ⋃ T_el : mesh.Elem, ((mesh.cell T_el).openSet : Set (Vec n)) := by
    rw [ae_iff, hset]
    exact mesh.cover_ae
  have hsub : volume (Ω : Set (Vec n)) ≤
      volume (⋃ T_el : mesh.Elem, ((mesh.cell T_el).openSet : Set (Vec n))) :=
    measure_mono_ae hae
  have hlt : volume (⋃ T_el : mesh.Elem, ((mesh.cell T_el).openSet : Set (Vec n))) < ⊤ :=
    (measure_iUnion_fintype_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun T_el _ ↦ (mesh.cell T_el).volume_openSet_ne_top.lt_top)
  exact (hsub.trans_lt hlt).ne

private lemma l2_norm_sq_le_of_ae_bound (mesh : EnhancedMesh n Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))))
    {B : ℝ} (hae : ∀ᵐ x ∂volume.restrict (Ω : Set (Vec n)), |f x| ≤ B) :
    ‖f‖ ^ 2 ≤ B ^ 2 * volume.real (Ω : Set (Vec n)) := by
  have hnorm : ‖f‖ ^ 2 = ∫ x in (Ω : Set (Vec n)), f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hint_sq : IntegrableOn (fun x ↦ f x ^ 2) (Ω : Set (Vec n)) volume :=
    (Lp.memLp f).norm.integrable_sq.congr
      (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hae_sq : ∀ᵐ x ∂volume.restrict (Ω : Set (Vec n)), f x ^ 2 ≤ B ^ 2 := by
    filter_upwards [hae] with x hx
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [hnorm]
  calc ∫ x in (Ω : Set (Vec n)), f x ^ 2
      ≤ ∫ _x in (Ω : Set (Vec n)), B ^ 2 :=
        integral_mono_ae hint_sq (integrableOn_const (hs := domain_volume_ne_top mesh)) hae_sq
    _ = B ^ 2 * volume.real (Ω : Set (Vec n)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- `L^2(Ω)` time-truncation residual bound for Backward Euler (`θ = 1`, `arXiv:1812.04809v1`,
Equation `(33)`): `∑_{k=0}^{N-1} ‖ρ^{p, k, 1}‖_{L^2(Ω)}^2 Δt ≤ ¼ T |Ω| M_{p, tt}^2 Δt^2`. -/
theorem timeTruncation_sum_sq_backward_euler (prob : StrongTransientProblem mesh K T)
    (hT : 0 < T) (N : ℕ) (hN : 0 < N) {Mpt : ℝ}
    (hp_smooth : ∀ x ∈ (Ω : Set (Vec n)), ContDiff ℝ 2 (fun s ↦ prob.p s x))
    (hp_bound : ∀ x ∈ (Ω : Set (Vec n)), ∀ t ∈ Ioo 0 T,
      |iteratedDeriv 2 (fun s ↦ prob.p s x) t| ≤ Mpt) :
    (∑ k ∈ Finset.range N,
      (if hk : k < N then
        ‖ThetaDiscreteScheme.timeTruncationResidual
          (prob := prob) (hT := hT) (θ := 1) (N := N) (hN := hN) hk‖ ^ 2
      else 0) * timeStep T N) ≤
      (1 / 4 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2 * timeStep T N ^ 2 := by
  have hT0 := hT.le
  have hdt0 := timeStep_nonneg hT0 N
  have hstep_le : ∀ k < N, ∀ hk : k < N,
      ‖ThetaDiscreteScheme.timeTruncationResidual
          (prob := prob) (hT := hT) (θ := 1) (N := N) (hN := hN) hk‖ ^ 2 ≤
        ((1 / 2 : ℝ) * Mpt * timeStep T N) ^ 2 * volume.real (Ω : Set (Vec n)) := by
    intro k _ hk
    refine l2_norm_sq_le_of_ae_bound mesh _ ?_
    have hae_mem : ∀ᵐ x ∂volume.restrict (Ω : Set (Vec n)), x ∈ (Ω : Set (Vec n)) :=
      ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [ThetaDiscreteScheme.timeTruncationResidual_ae_eq
        (prob := prob) (hT := hT) (N := N) (hN := hN) (θ := 1) hk, hae_mem] with x hx hxΩ
    rw [hx]
    have hab : timeNode T N k < timeNode T N (k + 1) := timeNode_lt_succ hT hN k
    have hsub_dt : timeNode T N (k + 1) - timeNode T N k = timeStep T N := by
      rw [timeNode_succ]; ring
    have hIoo_sub : Ioo (timeNode T N k) (timeNode T N (k + 1)) ⊆ Ioo 0 T := by
      intro t ht
      have hk0 := timeNode_mem_Icc hT.le hN hk.le
      have hk1 := timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)
      exact ⟨lt_of_le_of_lt hk0.1 ht.1, lt_of_lt_of_le ht.2 hk1.2⟩
    have htay := taylor_truncation_backward_euler hab (hp_smooth x hxΩ).contDiffOn
      (fun t ht ↦ hp_bound x hxΩ t (hIoo_sub ht))
    have hdw : derivWithin (fun s ↦ prob.p s x) (Icc (timeNode T N k) (timeNode T N (k + 1)))
        (timeNode T N (k + 1)) = deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) :=
      ((hp_smooth x hxΩ).differentiable (by norm_num) _).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hab _ (right_mem_Icc.mpr hab.le))
    rw [hdw, hsub_dt] at htay
    have hsimp : (prob.p (timeNode T N (k + 1)) x - prob.p (timeNode T N k) x) / timeStep T N -
        ((1 / 2 : ℝ) * (1 + 1) * deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
          (1 / 2 : ℝ) * (1 - 1) * deriv (fun s ↦ prob.p s x) (timeNode T N k)) =
        (prob.p (timeNode T N (k + 1)) x - prob.p (timeNode T N k) x) / timeStep T N -
          deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) := by ring
    rw [hsimp]
    exact htay
  have hsum_dt : ∑ _k ∈ Finset.range N, timeStep T N = T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact timeNode_last hN
  calc (∑ k ∈ Finset.range N,
        (if hk : k < N then
          ‖ThetaDiscreteScheme.timeTruncationResidual
            (prob := prob) (hT := hT) (θ := 1) (N := N) (hN := hN) hk‖ ^ 2
        else 0) * timeStep T N)
      ≤ ∑ _k ∈ Finset.range N,
          (((1 / 2 : ℝ) * Mpt * timeStep T N) ^ 2 * volume.real (Ω : Set (Vec n))) *
            timeStep T N := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [dite_eq_left hk']
        exact mul_le_mul_of_nonneg_right (hstep_le k hk' hk') hdt0
    _ = (((1 / 2 : ℝ) * Mpt * timeStep T N) ^ 2 * volume.real (Ω : Set (Vec n))) *
          ∑ _k ∈ Finset.range N, timeStep T N := (Finset.mul_sum _ _ _).symm
    _ = (1 / 4 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2 * timeStep T N ^ 2 := by
        rw [hsum_dt]; ring

/-- `L^2(Ω)` time-truncation residual bound for Crank–Nicolson (`θ = 0`, `arXiv:1812.04809v1`,
Equation `(33)`): `∑_{k=0}^{N-1} ‖ρ^{p, k, 0}‖_{L^2(Ω)}^2 Δt ≤ (1/36) T |Ω| M_{p, ttt}^2 Δt^4`. -/
theorem timeTruncation_sum_sq_crank_nicolson (prob : StrongTransientProblem mesh K T)
    (hT : 0 < T) (N : ℕ) (hN : 0 < N) {Mpt : ℝ}
    (hp_smooth : ∀ x ∈ (Ω : Set (Vec n)), ContDiff ℝ 3 (fun s ↦ prob.p s x))
    (hp_bound : ∀ x ∈ (Ω : Set (Vec n)), ∀ t ∈ Ioo 0 T,
      |iteratedDeriv 3 (fun s ↦ prob.p s x) t| ≤ Mpt) :
    (∑ k ∈ Finset.range N,
      (if hk : k < N then
        ‖ThetaDiscreteScheme.timeTruncationResidual
          (prob := prob) (hT := hT) (θ := 0) (N := N) (hN := hN) hk‖ ^ 2
      else 0) * timeStep T N) ≤
      (1 / 36 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2 * timeStep T N ^ 4 := by
  have hT0 := hT.le
  have hdt0 := timeStep_nonneg hT0 N
  have hstep_le : ∀ k < N, ∀ hk : k < N,
      ‖ThetaDiscreteScheme.timeTruncationResidual
          (prob := prob) (hT := hT) (θ := 0) (N := N) (hN := hN) hk‖ ^ 2 ≤
        ((1 / 6 : ℝ) * Mpt * timeStep T N ^ 2) ^ 2 * volume.real (Ω : Set (Vec n)) := by
    intro k _ hk
    refine l2_norm_sq_le_of_ae_bound mesh _ ?_
    have hae_mem : ∀ᵐ x ∂volume.restrict (Ω : Set (Vec n)), x ∈ (Ω : Set (Vec n)) :=
      ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [ThetaDiscreteScheme.timeTruncationResidual_ae_eq
        (prob := prob) (hT := hT) (N := N) (hN := hN) (θ := 0) hk, hae_mem] with x hx hxΩ
    rw [hx]
    have hab : timeNode T N k < timeNode T N (k + 1) := timeNode_lt_succ hT hN k
    have hsub_dt : timeNode T N (k + 1) - timeNode T N k = timeStep T N := by
      rw [timeNode_succ]; ring
    have hIoo_sub : Ioo (timeNode T N k) (timeNode T N (k + 1)) ⊆ Ioo 0 T := by
      intro t ht
      have hk0 := timeNode_mem_Icc hT.le hN hk.le
      have hk1 := timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)
      exact ⟨lt_of_le_of_lt hk0.1 ht.1, lt_of_lt_of_le ht.2 hk1.2⟩
    have htay := trapezoidal_deriv_bound hab (hp_smooth x hxΩ)
      (fun t ht ↦ hp_bound x hxΩ t (hIoo_sub ht))
    rw [hsub_dt] at htay
    have hsimp : (prob.p (timeNode T N (k + 1)) x - prob.p (timeNode T N k) x) / timeStep T N -
        ((1 / 2 : ℝ) * (1 + 0) * deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
          (1 / 2 : ℝ) * (1 - 0) * deriv (fun s ↦ prob.p s x) (timeNode T N k)) =
        (prob.p (timeNode T N (k + 1)) x - prob.p (timeNode T N k) x) / timeStep T N -
          ((1 / 2 : ℝ) * deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
            (1 / 2 : ℝ) * deriv (fun s ↦ prob.p s x) (timeNode T N k)) := by ring
    rw [hsimp]
    exact htay
  have hsum_dt : ∑ _k ∈ Finset.range N, timeStep T N = T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact timeNode_last hN
  calc (∑ k ∈ Finset.range N,
        (if hk : k < N then
          ‖ThetaDiscreteScheme.timeTruncationResidual
            (prob := prob) (hT := hT) (θ := 0) (N := N) (hN := hN) hk‖ ^ 2
        else 0) * timeStep T N)
      ≤ ∑ _k ∈ Finset.range N,
          (((1 / 6 : ℝ) * Mpt * timeStep T N ^ 2) ^ 2 * volume.real (Ω : Set (Vec n))) *
            timeStep T N := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        rw [dite_eq_left hk']
        exact mul_le_mul_of_nonneg_right (hstep_le k hk' hk') hdt0
    _ = (((1 / 6 : ℝ) * Mpt * timeStep T N ^ 2) ^ 2 * volume.real (Ω : Set (Vec n))) *
          ∑ _k ∈ Finset.range N, timeStep T N := (Finset.mul_sum _ _ _).symm
    _ = (1 / 36 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2 * timeStep T N ^ 4 := by
        rw [hsum_dt]; ring

end TimeTruncationBounds

/-! ### 3. Auxiliary Error Estimate (Theorem 1, Eq. `(41)`) -/

namespace ThetaDiscreteScheme

variable {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
  {K : PermeabilityTensor n Ω} {T : ℝ} {prob : StrongTransientProblem mesh K T}
  {hT : 0 < T} {θ : ℝ} {N : ℕ} {hN : 0 < N}
  (scheme : ThetaDiscreteScheme prob hT θ N hN)

/-- Stepwise energy inequality combining Equations `(44)` and `(45)`, coercivity of `K⁻¹`, and the
bounds on `𝕋₁`, `𝕋₂`, and `𝕋₃` with `ε = 1 / (2 k_{max})`. -/
theorem step_energy_bound {γ σ Mp : ℝ} (hqu : mesh.IsQuasiUniform γ σ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    {k : ℕ} (hk : k < N) :
    (‖scheme.errAuxP (k + 1)‖ ^ 2 - ‖scheme.errAuxP k‖ ^ 2) +
      K.kMax⁻¹ * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N ≤
      ((2 * K.kMax) / K.kMin ^ 2) *
          ‖thetaEval θ (fun j ↦
            if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
            else 0) k‖ ^ 2 * timeStep T N +
        (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) *
          mesh.interfaceStripMeasure * Mp ^ 2 * timeStep T N +
        ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2 *
          timeStep T N +
        2 * timeStep T N * (‖scheme.errAuxP (k + 1)‖ ^ 2 + ‖scheme.errAuxP k‖ ^ 2) := by
  have heps : 0 < 1 / (2 * K.kMax) := one_div_pos.mpr (mul_pos (by norm_num) K.kMax_pos)
  have hcoeff1 : 1 / ((1 / (2 * K.kMax)) * K.kMin ^ 2) = (2 * K.kMax) / K.kMin ^ 2 := by
    field_simp [K.kMax_pos.ne', K.kMin_pos.ne']
  have h3 := scheme.bound_T3_step hqu heps hθ0 hθ1 hMp hk
  have h3_coeff : ((48 * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) / (1 / (2 * K.kMax))) *
        mesh.interfaceStripMeasure * Mp ^ 2 =
      (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) *
        mesh.interfaceStripMeasure * Mp ^ 2 := by
    field_simp [K.kMax_pos.ne']
    ring
  rw [h3_coeff] at h3
  have h1 : 2 * -⟪K.kInvOp (thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k), thetaEval θ scheme.errAuxU k⟫_ℝ ≤
      (1 / ((1 / (2 * K.kMax)) * K.kMin ^ 2)) *
        ‖thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k‖ ^ 2 +
      (1 / (2 * K.kMax)) * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 := by
    convert bound_T1_step (K := K) heps _ _ using 1
    ring
  exact step_energy_algebra (timeStep_pos hT hN) K.kMax_pos
    (scheme.error_energy_identity hk)
    (discrete_time_diff_inner_ge hθ0 (timeStep_pos hT hN) scheme.errAuxP k)
    (K.coercive_kInvOp (thetaEval θ scheme.errAuxU k))
    h1
    h3
    (bound_T2_step hθ0 hθ1 _ scheme.errAuxP k)
    hcoeff1

/-- Auxiliary error estimate (`arXiv:1812.04809v1`, Theorem 1, Eq. `(41)`, general
`θ ∈ [0, 1]`): for `4 Δt ≤ 1 / 2` and `|Ω^*| ≤ C_* h`,
`‖E_p^A‖_{l^∞(L^2)}^2 + ‖E_u^A‖_{l^2(L^2)}^2 ≤ C (h^2 + h + ∑_{k=0}^{N-1} ‖ρ^{p, k, θ}‖^2 Δt)`. -/
theorem auxiliary_error_estimate_general {γ σ Cstrip Mp Mu : ℝ}
    (hqu : mesh.IsQuasiUniform γ σ) (hCstrip : 0 ≤ Cstrip)
    (hstrip : mesh.interfaceStripMeasure ≤ Cstrip * mesh.meshSize)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsmall : 4 * timeStep T N ≤ 1 / 2)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (fun z ↦ prob.u (timeNode T N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2) :
    linfL2NormSq N scheme.errAuxP + l2L2NormSq θ T N scheme.errAuxU ≤
      (1 + K.kMax) * 2 * Real.exp (8 * T) *
        ((((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 +
          ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
            mesh.meshSize +
          ∑ k ∈ Finset.range N,
            (if hk : k < N then
              ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2
            else 0) * timeStep T N) := by
  have hdt := timeStep_pos hT hN
  have hT0 := hT.le
  have hk1_pos := K.kMax_pos.le
  have hk2_pos := K.kMin_pos.le
  have hm_pos := mesh.meshSize_pos.le
  set B : ℝ :=
    (((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 +
      ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
        mesh.meshSize +
      ∑ k ∈ Finset.range N,
        (if hk : k < N then
          ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2
        else 0) * timeStep T N
  have hB_nonneg : 0 ≤ B := by
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N,
        (if hk : k < N then
          ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2
        else 0) * timeStep T N :=
      Finset.sum_nonneg fun k _ ↦ by
        split_ifs <;> positivity
    dsimp only [B]
    positivity
  have hsum_dt : ∑ _k ∈ Finset.range N, timeStep T N = T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact timeNode_last hN
  have heIu_sum : ((2 * K.kMax) / K.kMin ^ 2) *
      ∑ k ∈ Finset.range N,
        ‖thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k‖ ^ 2 * timeStep T N ≤
      (((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 := by
    have hpt : ∀ k ∈ Finset.range N,
        ‖thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k‖ ^ 2 ≤ 64 * Mu ^ 2 * mesh.meshSize ^ 2 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk'
      have hk0 : k ≤ N := hk'.le
      have hth := thetaEval_norm_sq_le hθ0 hθ1 (fun j ↦
        if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k
      simp only [dite_eq_left hk1, dite_eq_left hk0] at hth
      have hb1 : ‖prob.errInterpU (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN hk1)‖ ^ 2 ≤
          16 * mesh.meshSize ^ 2 * Mu ^ 2 := by
        rw [StrongTransientProblem.errInterpU_def, StrongTransientProblem.piStarU_def]
        exact (piStar_sub_norm_sq_le mesh
            (prob.u_piecewiseC1 (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN hk1))).trans
          (mul_le_mul_of_nonneg_left (hMu (k + 1) hk1) (by positivity))
      have hb0 : ‖prob.errInterpU (timeNode T N k) (timeNode_mem_Icc hT.le hN hk0)‖ ^ 2 ≤
          16 * mesh.meshSize ^ 2 * Mu ^ 2 := by
        rw [StrongTransientProblem.errInterpU_def, StrongTransientProblem.piStarU_def]
        exact (piStar_sub_norm_sq_le mesh
            (prob.u_piecewiseC1 (timeNode T N k) (timeNode_mem_Icc hT.le hN hk0))).trans
          (mul_le_mul_of_nonneg_left (hMu k hk0) (by positivity))
      linarith
    have hsum_u : ∑ k ∈ Finset.range N,
        ‖thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k‖ ^ 2 * timeStep T N ≤ (64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 := by
      calc ∑ k ∈ Finset.range N,
            ‖thetaEval θ (fun j ↦
              if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
              else 0) k‖ ^ 2 * timeStep T N
          ≤ ∑ _k ∈ Finset.range N, (64 * Mu ^ 2 * mesh.meshSize ^ 2) * timeStep T N :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hpt k hk) hdt.le
        _ = (64 * Mu ^ 2 * mesh.meshSize ^ 2) * ∑ _k ∈ Finset.range N, timeStep T N :=
            (Finset.mul_sum _ _ _).symm
        _ = (64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 := by rw [hsum_dt]; ring
    calc ((2 * K.kMax) / K.kMin ^ 2) *
          ∑ k ∈ Finset.range N,
            ‖thetaEval θ (fun j ↦
              if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
              else 0) k‖ ^ 2 * timeStep T N
        ≤ ((2 * K.kMax) / K.kMin ^ 2) * ((64 * Mu ^ 2 * T) * mesh.meshSize ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_u (by positivity)
      _ = (((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 := by ring
  have hstrip_sum : ∑ _k ∈ Finset.range N,
      (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) *
        mesh.interfaceStripMeasure * Mp ^ 2 * timeStep T N ≤
      ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
        mesh.meshSize := by
    rw [← Finset.mul_sum, hsum_dt]
    have hcoeff_nn : 0 ≤ 96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) := by positivity
    calc 96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) *
          mesh.interfaceStripMeasure * Mp ^ 2 * T
        = (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * Mp ^ 2 * T) *
            mesh.interfaceStripMeasure := by ring
      _ ≤ (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1) * Mp ^ 2 * T) *
            (Cstrip * mesh.meshSize) :=
          mul_le_mul_of_nonneg_left hstrip (by positivity)
      _ = ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
            mesh.meshSize := by ring
  have hrec : ∀ m ≤ N,
      ‖scheme.errAuxP m‖ ^ 2 +
        K.kMax⁻¹ * ∑ k ∈ Finset.range m, ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N ≤
        B + 4 * timeStep T N * ‖scheme.errAuxP m‖ ^ 2 +
          4 * timeStep T N * ∑ k ∈ Finset.range m, ‖scheme.errAuxP k‖ ^ 2 := by
    intro m hm
    have hsum_m : ∑ k ∈ Finset.range m,
          ((‖scheme.errAuxP (k + 1)‖ ^ 2 - ‖scheme.errAuxP k‖ ^ 2) +
            K.kMax⁻¹ * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N) ≤
        ∑ k ∈ Finset.range m,
          (((2 * K.kMax) / K.kMin ^ 2) *
              ‖thetaEval θ (fun j ↦
                if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
                else 0) k‖ ^ 2 * timeStep T N +
            (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) *
              mesh.interfaceStripMeasure * Mp ^ 2 * timeStep T N +
            (if hk : k < N then
              ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2
            else 0) * timeStep T N +
            2 * timeStep T N * (‖scheme.errAuxP (k + 1)‖ ^ 2 + ‖scheme.errAuxP k‖ ^ 2)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
      rw [dite_eq_left hkN]
      exact scheme.step_energy_bound hqu hθ0 hθ1 hMp hkN
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun j ↦ ‖scheme.errAuxP j‖ ^ 2) m,
      scheme.errAuxP_zero, norm_zero, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at hsum_m
    simp only [sq, mul_zero, sub_zero] at hsum_m
    simp only [← sq] at hsum_m
    have hpull_kmax : ∑ k ∈ Finset.range m,
          K.kMax⁻¹ * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N =
        K.kMax⁻¹ * ∑ k ∈ Finset.range m, ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N := by
      simp_rw [mul_assoc]
      exact (Finset.mul_sum _ _ _).symm
    have hpull_u : ∑ k ∈ Finset.range m,
          ((2 * K.kMax) / K.kMin ^ 2) *
            ‖thetaEval θ (fun j ↦
              if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
              else 0) k‖ ^ 2 * timeStep T N =
        ((2 * K.kMax) / K.kMin ^ 2) *
          ∑ k ∈ Finset.range m,
            ‖thetaEval θ (fun j ↦
              if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
              else 0) k‖ ^ 2 * timeStep T N := by
      simp_rw [mul_assoc]
      exact (Finset.mul_sum _ _ _).symm
    have hpull_p : ∑ k ∈ Finset.range m,
          2 * timeStep T N * (‖scheme.errAuxP (k + 1)‖ ^ 2 + ‖scheme.errAuxP k‖ ^ 2) =
        2 * timeStep T N *
          ∑ k ∈ Finset.range m, (‖scheme.errAuxP (k + 1)‖ ^ 2 + ‖scheme.errAuxP k‖ ^ 2) :=
      (Finset.mul_sum _ _ _).symm
    rw [hpull_kmax, hpull_u, hpull_p] at hsum_m
    have hmono1 : ∑ k ∈ Finset.range m,
          ‖thetaEval θ (fun j ↦
            if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
            else 0) k‖ ^ 2 * timeStep T N ≤
        ∑ k ∈ Finset.range N,
          ‖thetaEval θ (fun j ↦
            if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
            else 0) k‖ ^ 2 * timeStep T N :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦
        mul_nonneg (sq_nonneg _) hdt.le
    have hstrip_nn : 0 ≤ mesh.interfaceStripMeasure := by
      rw [EnhancedMesh.interfaceStripMeasure_def]
      exact Finset.sum_nonneg fun T_el _ ↦ (mesh.cell T_el).measure_pos.le
    have hmono2 : ∑ _k ∈ Finset.range m,
          (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) *
            mesh.interfaceStripMeasure * Mp ^ 2 * timeStep T N ≤
        ∑ _k ∈ Finset.range N,
          (96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) *
            mesh.interfaceStripMeasure * Mp ^ 2 * timeStep T N :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ by positivity
    have hmono3 : ∑ k ∈ Finset.range m,
          (if hk : k < N then
            ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2
          else 0) * timeStep T N ≤
        ∑ k ∈ Finset.range N,
          (if hk : k < N then
            ‖timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk‖ ^ 2
          else 0) * timeStep T N :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) fun _ _ _ ↦ by
        split_ifs
        · exact mul_nonneg (sq_nonneg _) hdt.le
        · exact mul_nonneg le_rfl hdt.le
    have hadj := sum_adj_norm_sq_le (timeStep T N) hdt.le scheme.errAuxP m
    have hmu1 := mul_le_mul_of_nonneg_left hmono1 (by positivity : 0 ≤ (2 * K.kMax) / K.kMin ^ 2)
    dsimp only [B]
    linarith
  have hgron := discrete_gronwall_le
    (a := fun m ↦ ‖scheme.errAuxP m‖ ^ 2)
    (S := fun m ↦
      K.kMax⁻¹ * ∑ k ∈ Finset.range m, ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N)
    (fun _ _ ↦ sq_nonneg _)
    (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr K.kMax_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) hdt.le))
    hB_nonneg (by norm_num) hdt hsmall hrec
  have hexp_le : ∀ m ≤ N, 2 * B * Real.exp (2 * 4 * (m : ℝ) * timeStep T N) ≤
      2 * B * Real.exp (8 * T) := by
    intro m hm
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hm_le : (m : ℝ) * timeStep T N ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hdt.le).trans_eq (timeNode_last hN)
    linarith
  have hp_linf : linfL2NormSq N scheme.errAuxP ≤ 2 * B * Real.exp (8 * T) := by
    refine linfL2NormSq_le _ fun m hm ↦ ?_
    have hm_gron := (hgron m hm).trans (hexp_le m hm)
    have hSm_nn : 0 ≤ 2 * (K.kMax⁻¹ *
        ∑ k ∈ Finset.range m, ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N) :=
      mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr K.kMax_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) hdt.le))
    linarith
  have hu_l2 : l2L2NormSq θ T N scheme.errAuxU ≤ K.kMax * (2 * B * Real.exp (8 * T)) := by
    have hN_gron := (hgron N le_rfl).trans (hexp_le N le_rfl)
    have hmul := mul_le_mul_of_nonneg_left hN_gron K.kMax_pos.le
    have hsimp : K.kMax * (‖scheme.errAuxP N‖ ^ 2 +
          2 * (K.kMax⁻¹ *
            ∑ k ∈ Finset.range N, ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N)) =
        K.kMax * ‖scheme.errAuxP N‖ ^ 2 + 2 * l2L2NormSq θ T N scheme.errAuxU := by
      rw [l2L2NormSq_def]
      have hcomm : ∑ k ∈ Finset.range N, ‖thetaEval θ scheme.errAuxU k‖ ^ 2 * timeStep T N =
          ∑ k ∈ Finset.range N, timeStep T N * ‖thetaEval θ scheme.errAuxU k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]
      field_simp [K.kMax_pos.ne']
    rw [hsimp] at hmul
    have hpN_nn : 0 ≤ K.kMax * ‖scheme.errAuxP N‖ ^ 2 := mul_nonneg K.kMax_pos.le (sq_nonneg _)
    have hu_nn : 0 ≤ l2L2NormSq θ T N scheme.errAuxU := l2L2NormSq_nonneg θ hT.le N _
    linarith
  have hcomb : linfL2NormSq N scheme.errAuxP + l2L2NormSq θ T N scheme.errAuxU ≤
      (1 + K.kMax) * (2 * B * Real.exp (8 * T)) := by linarith
  calc linfL2NormSq N scheme.errAuxP + l2L2NormSq θ T N scheme.errAuxU
      ≤ (1 + K.kMax) * (2 * B * Real.exp (8 * T)) := hcomb
    _ = (1 + K.kMax) * 2 * Real.exp (8 * T) * B := by ring

/-- Auxiliary error estimate (`arXiv:1812.04809v1`, Theorem 1, Eq. `(41)`, Backward Euler
`θ = 1`, `r = 1`): `‖E_p^A‖_{l^∞(L^2)}^2 + ‖E_u^A‖_{l^2(L^2)}^2 ≤ C (h^2 + h + Δt^2)`. -/
theorem auxiliary_error_estimate_backward_euler {γ σ Cstrip Mp Mu Mpt : ℝ}
    (scheme : ThetaDiscreteScheme prob hT 1 N hN)
    (hqu : mesh.IsQuasiUniform γ σ) (hCstrip : 0 ≤ Cstrip)
    (hstrip : mesh.interfaceStripMeasure ≤ Cstrip * mesh.meshSize)
    (hsmall : 4 * timeStep T N ≤ 1 / 2)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (fun z ↦ prob.u (timeNode T N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2)
    (hp_smooth : ∀ x ∈ (Ω : Set (Vec n)), ContDiff ℝ 2 (fun s ↦ prob.p s x))
    (hp_bound : ∀ x ∈ (Ω : Set (Vec n)), ∀ t ∈ Ioo 0 T,
      |iteratedDeriv 2 (fun s ↦ prob.p s x) t| ≤ Mpt) :
    linfL2NormSq N scheme.errAuxP + l2L2NormSq 1 T N scheme.errAuxU ≤
      (1 + K.kMax) * 2 * Real.exp (8 * T) *
        ((((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 +
          ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
            mesh.meshSize +
          ((1 / 4 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2) * timeStep T N ^ 2) := by
  have hk1_pos := K.kMax_pos.le
  refine (scheme.auxiliary_error_estimate_general hqu hCstrip hstrip
    zero_le_one le_rfl hsmall hMp hMu).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  gcongr
  exact timeTruncation_sum_sq_backward_euler prob hT N hN hp_smooth hp_bound

/-- Auxiliary error estimate (`arXiv:1812.04809v1`, Theorem 1, Eq. `(41)`, Crank–Nicolson
`θ = 0`, `r = 2`): `‖E_p^A‖_{l^∞(L^2)}^2 + ‖E_u^A‖_{l^2(L^2)}^2 ≤ C (h^2 + h + Δt^4)`. -/
theorem auxiliary_error_estimate_crank_nicolson {γ σ Cstrip Mp Mu Mpt : ℝ}
    (scheme : ThetaDiscreteScheme prob hT 0 N hN)
    (hqu : mesh.IsQuasiUniform γ σ) (hCstrip : 0 ≤ Cstrip)
    (hstrip : mesh.interfaceStripMeasure ≤ Cstrip * mesh.meshSize)
    (hsmall : 4 * timeStep T N ≤ 1 / 2)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (fun z ↦ prob.u (timeNode T N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2)
    (hp_smooth : ∀ x ∈ (Ω : Set (Vec n)), ContDiff ℝ 3 (fun s ↦ prob.p s x))
    (hp_bound : ∀ x ∈ (Ω : Set (Vec n)), ∀ t ∈ Ioo 0 T,
      |iteratedDeriv 3 (fun s ↦ prob.p s x) t| ≤ Mpt) :
    linfL2NormSq N scheme.errAuxP + l2L2NormSq 0 T N scheme.errAuxU ≤
      (1 + K.kMax) * 2 * Real.exp (8 * T) *
        ((((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 +
          ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
            mesh.meshSize +
          ((1 / 36 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2) * timeStep T N ^ 4) := by
  have hk1_pos := K.kMax_pos.le
  refine (scheme.auxiliary_error_estimate_general hqu hCstrip hstrip
    le_rfl zero_le_one hsmall hMp hMu).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  gcongr
  exact timeTruncation_sum_sq_crank_nicolson prob hT N hN hp_smooth hp_bound

end ThetaDiscreteScheme

/-! ### 4. Main A Priori Error Estimate (Theorem 2, Eq. `(47)`, lines 661–684) -/

section MainErrorEstimate

variable {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
  {K : PermeabilityTensor n Ω} {T : ℝ} {prob : StrongTransientProblem mesh K T}
  {hT : 0 < T} {θ : ℝ} {N : ℕ} {hN : 0 < N}

private lemma interpolation_total_error_sq_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {MpGlobal Mu : ℝ}
    (hMpG : ∀ j ≤ N,
      ∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ MpGlobal ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (fun z ↦ prob.u (timeNode T N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2) :
    linfL2NormSq N (fun j ↦
        if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) +
      l2L2NormSq θ T N (fun j ↦
        if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) ≤
      (MpGlobal ^ 2 + 64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 := by
  have hp_linf : linfL2NormSq N (fun j ↦
        if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) ≤ MpGlobal ^ 2 * mesh.meshSize ^ 2 := by
    refine linfL2NormSq_le _ fun j hj ↦ ?_
    have htj := timeNode_mem_Icc hT.le hN hj
    simp only [dite_eq_left hj]
    rw [StrongTransientProblem.errInterpP_def, StrongTransientProblem.pHat_def,
      StrongTransientProblem.pL2_def]
    calc ‖(prob.p_piecewiseC1 (timeNode T N j) htj).memLp.toLp (prob.p (timeNode T N j)) -
            pressureProjVal mesh
              ((prob.p_piecewiseC1 (timeNode T N j) htj).memLp.toLp
                (prob.p (timeNode T N j)))‖ ^ 2
        ≤ mesh.meshSize ^ 2 * ∑ i : Fin (n + 1),
            ∫ x in (Ω : Set (Vec n)),
              (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 :=
          pressureProjVal_sub_norm_sq_le mesh (prob.p_piecewiseC1 (timeNode T N j) htj)
      _ ≤ mesh.meshSize ^ 2 * MpGlobal ^ 2 :=
          mul_le_mul_of_nonneg_left (hMpG j hj) (sq_nonneg _)
      _ = MpGlobal ^ 2 * mesh.meshSize ^ 2 := by ring
  have hsum_dt : ∑ _k ∈ Finset.range N, timeStep T N = T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact timeNode_last hN
  have hu_l2 : l2L2NormSq θ T N (fun j ↦
        if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) ≤ (64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 := by
    rw [l2L2NormSq_def]
    have hpt : ∀ k ∈ Finset.range N,
        ‖thetaEval θ (fun j ↦
          if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
          else 0) k‖ ^ 2 ≤ 64 * Mu ^ 2 * mesh.meshSize ^ 2 := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk'
      have hk0 : k ≤ N := hk'.le
      have hth := thetaEval_norm_sq_le hθ0 hθ1 (fun j ↦
        if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) k
      simp only [dite_eq_left hk1, dite_eq_left hk0] at hth
      have hb1 : ‖prob.errInterpU (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN hk1)‖ ^ 2 ≤
          16 * mesh.meshSize ^ 2 * Mu ^ 2 := by
        rw [StrongTransientProblem.errInterpU_def, StrongTransientProblem.piStarU_def]
        exact (piStar_sub_norm_sq_le mesh
            (prob.u_piecewiseC1 (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN hk1))).trans
          (mul_le_mul_of_nonneg_left (hMu (k + 1) hk1) (by positivity))
      have hb0 : ‖prob.errInterpU (timeNode T N k) (timeNode_mem_Icc hT.le hN hk0)‖ ^ 2 ≤
          16 * mesh.meshSize ^ 2 * Mu ^ 2 := by
        rw [StrongTransientProblem.errInterpU_def, StrongTransientProblem.piStarU_def]
        exact (piStar_sub_norm_sq_le mesh
            (prob.u_piecewiseC1 (timeNode T N k) (timeNode_mem_Icc hT.le hN hk0))).trans
          (mul_le_mul_of_nonneg_left (hMu k hk0) (by positivity))
      linarith
    calc ∑ k ∈ Finset.range N,
          ‖thetaEval θ (fun j ↦
            if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
            else 0) k‖ ^ 2 * timeStep T N
        ≤ ∑ _k ∈ Finset.range N, (64 * Mu ^ 2 * mesh.meshSize ^ 2) * timeStep T N :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_right (hpt k hk) (timeStep_nonneg hT.le N)
      _ = (64 * Mu ^ 2 * mesh.meshSize ^ 2) * ∑ _k ∈ Finset.range N, timeStep T N :=
          (Finset.mul_sum _ _ _).symm
      _ = (64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 := by rw [hsum_dt]; ring
  linarith

/-- Total a priori error estimate (`arXiv:1812.04809v1`, Theorem 2, Eq. `(47)`, lines 661–684,
Backward Euler `θ = 1`, `r = 1`):
`‖p - p_h‖_{l^∞(L^2)}^2 + ‖u - u_h‖_{l^2(L^2)}^2 ≤ C (h^2 + h + Δt^2)`. -/
theorem priori_error_estimate_backward_euler {γ σ Cstrip Mp MpGlobal Mu Mpt : ℝ}
    (scheme : ThetaDiscreteScheme prob hT 1 N hN)
    (hqu : mesh.IsQuasiUniform γ σ) (hCstrip : 0 ≤ Cstrip)
    (hstrip : mesh.interfaceStripMeasure ≤ Cstrip * mesh.meshSize)
    (hsmall : 4 * timeStep T N ≤ 1 / 2)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMpG : ∀ j ≤ N,
      ∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ MpGlobal ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (fun z ↦ prob.u (timeNode T N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2)
    (hp_smooth : ∀ x ∈ (Ω : Set (Vec n)), ContDiff ℝ 2 (fun s ↦ prob.p s x))
    (hp_bound : ∀ x ∈ (Ω : Set (Vec n)), ∀ t ∈ Ioo 0 T,
      |iteratedDeriv 2 (fun s ↦ prob.p s x) t| ≤ Mpt) :
    linfL2NormSq N (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.ph j
        else 0) +
      l2L2NormSq 1 T N (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.uh j
        else 0) ≤
      2 * (MpGlobal ^ 2 + 64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 +
        2 * ((1 + K.kMax) * 2 * Real.exp (8 * T) *
          ((((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 +
            ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
              mesh.meshSize +
            ((1 / 4 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2) * timeStep T N ^ 2)) := by
  have hp_eq : (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.ph j
        else 0) =
      fun j ↦
        (if hj : j ≤ N then
          prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) + scheme.errAuxP j := by
    funext j
    by_cases hj : j ≤ N
    · simp only [hj, ↓reduceDIte, scheme.errAuxP_eq hj]
      rw [StrongTransientProblem.errInterpP_def]
      exact (sub_add_sub_cancel _ _ _).symm
    · simp only [hj, ↓reduceDIte, scheme.errAuxP_eq_zero_of_gt hj, add_zero]
  have hu_eq : (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.uh j
        else 0) =
      fun j ↦
        (if hj : j ≤ N then
          prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) + (if _ : j ≤ N then scheme.errAuxU j else 0) := by
    funext j
    by_cases hj : j ≤ N
    · simp only [hj, ↓reduceDIte, scheme.errAuxU_eq j]
      rw [StrongTransientProblem.errInterpU_def]
      exact (sub_add_sub_cancel _ _ _).symm
    · simp only [hj, ↓reduceDIte, add_zero]
  have hu_aux_eq : l2L2NormSq 1 T N (fun j ↦ if _ : j ≤ N then scheme.errAuxU j else 0) =
      l2L2NormSq 1 T N scheme.errAuxU := by
    rw [l2L2NormSq_def, l2L2NormSq_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [thetaEval_def, thetaEval_def, dite_eq_left (Nat.succ_le_of_lt hk'),
      dite_eq_left hk'.le]
  rw [hp_eq, hu_eq]
  have hp_tri := linfL2NormSq_add_le N (fun j ↦
    if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0)
    scheme.errAuxP
  have hu_tri := l2L2NormSq_add_le 1 hT.le N (fun j ↦
    if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0)
    (fun j ↦ if _ : j ≤ N then scheme.errAuxU j else 0)
  rw [hu_aux_eq] at hu_tri
  have hinterp := interpolation_total_error_sq_le (prob := prob) (hT := hT) (N := N) (hN := hN)
    zero_le_one le_rfl hMpG hMu
  have haux := scheme.auxiliary_error_estimate_backward_euler hqu hCstrip hstrip hsmall
    hMp hMu hp_smooth hp_bound
  linarith

/-- Total a priori error estimate (`arXiv:1812.04809v1`, Theorem 2, Eq. `(47)`, lines 661–684,
Crank–Nicolson `θ = 0`, `r = 2`):
`‖p - p_h‖_{l^∞(L^2)}^2 + ‖u - u_h‖_{l^2(L^2)}^2 ≤ C (h^2 + h + Δt^4)`. -/
theorem priori_error_estimate_crank_nicolson {γ σ Cstrip Mp MpGlobal Mu Mpt : ℝ}
    (scheme : ThetaDiscreteScheme prob hT 0 N hN)
    (hqu : mesh.IsQuasiUniform γ σ) (hCstrip : 0 ≤ Cstrip)
    (hstrip : mesh.interfaceStripMeasure ≤ Cstrip * mesh.meshSize)
    (hsmall : 4 * timeStep T N ≤ 1 / 2)
    (hMp : ∀ j ≤ N, ∀ x ∈ mesh.interfaceStrip,
      ∑ i : Fin (n + 1),
        (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMpG : ∀ j ≤ N,
      ∑ i : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (prob.p (timeNode T N j)) x (EuclideanSpace.single i 1)) ^ 2 ≤ MpGlobal ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin (n + 1), ∑ l : Fin (n + 1),
        ∫ x in (Ω : Set (Vec n)),
          (fderiv ℝ (fun z ↦ prob.u (timeNode T N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2)
    (hp_smooth : ∀ x ∈ (Ω : Set (Vec n)), ContDiff ℝ 3 (fun s ↦ prob.p s x))
    (hp_bound : ∀ x ∈ (Ω : Set (Vec n)), ∀ t ∈ Ioo 0 T,
      |iteratedDeriv 3 (fun s ↦ prob.p s x) t| ≤ Mpt) :
    linfL2NormSq N (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.ph j
        else 0) +
      l2L2NormSq 0 T N (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.uh j
        else 0) ≤
      2 * (MpGlobal ^ 2 + 64 * Mu ^ 2 * T) * mesh.meshSize ^ 2 +
        2 * ((1 + K.kMax) * 2 * Real.exp (8 * T) *
          ((((2 * K.kMax) / K.kMin ^ 2) * (64 * Mu ^ 2 * T)) * mesh.meshSize ^ 2 +
            ((96 * K.kMax * (n + 1 : ℝ) * (σ ^ 2 + 1) * (γ ^ 2 + 1)) * (Cstrip * Mp ^ 2 * T)) *
              mesh.meshSize +
            ((1 / 36 : ℝ) * T * volume.real (Ω : Set (Vec n)) * Mpt ^ 2) * timeStep T N ^ 4)) := by
  have hp_eq : (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.ph j
        else 0) =
      fun j ↦
        (if hj : j ≤ N then
          prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) + scheme.errAuxP j := by
    funext j
    by_cases hj : j ≤ N
    · simp only [hj, ↓reduceDIte, scheme.errAuxP_eq hj]
      rw [StrongTransientProblem.errInterpP_def]
      exact (sub_add_sub_cancel _ _ _).symm
    · simp only [hj, ↓reduceDIte, scheme.errAuxP_eq_zero_of_gt hj, add_zero]
  have hu_eq : (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) - scheme.uh j
        else 0) =
      fun j ↦
        (if hj : j ≤ N then
          prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)
        else 0) + (if _ : j ≤ N then scheme.errAuxU j else 0) := by
    funext j
    by_cases hj : j ≤ N
    · simp only [hj, ↓reduceDIte, scheme.errAuxU_eq j]
      rw [StrongTransientProblem.errInterpU_def]
      exact (sub_add_sub_cancel _ _ _).symm
    · simp only [hj, ↓reduceDIte, add_zero]
  have hu_aux_eq : l2L2NormSq 0 T N (fun j ↦ if _ : j ≤ N then scheme.errAuxU j else 0) =
      l2L2NormSq 0 T N scheme.errAuxU := by
    rw [l2L2NormSq_def, l2L2NormSq_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [thetaEval_def, thetaEval_def, dite_eq_left (Nat.succ_le_of_lt hk'),
      dite_eq_left hk'.le]
  rw [hp_eq, hu_eq]
  have hp_tri := linfL2NormSq_add_le N (fun j ↦
    if hj : j ≤ N then prob.errInterpP (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0)
    scheme.errAuxP
  have hu_tri := l2L2NormSq_add_le 0 hT.le N (fun j ↦
    if hj : j ≤ N then prob.errInterpU (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0)
    (fun j ↦ if _ : j ≤ N then scheme.errAuxU j else 0)
  rw [hu_aux_eq] at hu_tri
  have hinterp := interpolation_total_error_sq_le (prob := prob) (hT := hT) (N := N) (hN := hN)
    le_rfl zero_le_one hMpG hMu
  have haux := scheme.auxiliary_error_estimate_crank_nicolson hqu hCstrip hstrip hsmall
    hMp hMu hp_smooth hp_bound
  linarith

end MainErrorEstimate

/-! ### 5. Application to Numerical Examples 1 and 2 (`Section 4`, `lines 688–776`) -/

section NumericalExamplesConvergence

/-- Concrete Backward Euler convergence bound for Numerical Example 1 (`arXiv:1812.04809v1`,
Section 4.1, lines 694–738): `p(x, y, t) = t x (1 - x) y (1 - y)` on `(0, 1)^2 × [0, 0.1]`
(`T = 1/10`) discretized on the four-subdomain non-matching grid `fourBlockNonMatchingMesh m hm`.
Because `p` is affine in `t`, the Backward Euler time-truncation residual vanishes identically
(`M_{p, tt} = 0`), leaving purely spatial `O(h^2 + h)` convergence. -/
theorem example1_priori_error_estimate (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : 0 < N)
    {Mp MpGlobal Mu : ℝ}
    (scheme : ThetaDiscreteScheme (example1StrongProblem m hm) (by norm_num) 1 N hN)
    (hMp : ∀ j ≤ N, ∀ x ∈ (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).interfaceStrip,
      ∑ i : Fin 2,
        (fderiv ℝ (example1Pressure (timeNode (1 / 10 : ℝ) N j)) x
          (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMpG : ∀ j ≤ N,
      ∑ i : Fin 2,
        ∫ x in (unitSquare : Set (Vec 1)),
          (fderiv ℝ (example1Pressure (timeNode (1 / 10 : ℝ) N j)) x
            (EuclideanSpace.single i 1)) ^ 2 ≤ MpGlobal ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin 2, ∑ l : Fin 2,
        ∫ x in (unitSquare : Set (Vec 1)),
          (fderiv ℝ (fun z ↦ example1Velocity (timeNode (1 / 10 : ℝ) N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2) :
    linfL2NormSq N (fun j ↦
        if hj : j ≤ N then
          (example1StrongProblem m hm).pL2 (timeNode (1 / 10 : ℝ) N j)
            (timeNode_mem_Icc (by norm_num) hN hj) - scheme.ph j
        else 0) +
      l2L2NormSq 1 (1 / 10 : ℝ) N (fun j ↦
        if hj : j ≤ N then
          (example1StrongProblem m hm).uL2 (timeNode (1 / 10 : ℝ) N j)
            (timeNode_mem_Icc (by norm_num) hN hj) - scheme.uh j
        else 0) ≤
      2 * (MpGlobal ^ 2 + 64 * Mu ^ 2 * (1 / 10 : ℝ)) *
          (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).meshSize ^ 2 +
        2 * ((1 + (PermeabilityTensor.identity 1 unitSquare).kMax) * 2 *
          Real.exp (8 * (1 / 10 : ℝ)) *
            ((((2 * (PermeabilityTensor.identity 1 unitSquare).kMax) /
                (PermeabilityTensor.identity 1 unitSquare).kMin ^ 2) *
              (64 * Mu ^ 2 * (1 / 10 : ℝ))) *
              (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).meshSize ^ 2 +
            ((96 * (PermeabilityTensor.identity 1 unitSquare).kMax *
                2 * (2 ^ 2 + 1) * (1 ^ 2 + 1)) *
              (2 * Mp ^ 2 * (1 / 10 : ℝ))) *
              (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).meshSize)) := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hsmall : 4 * timeStep (1 / 10 : ℝ) N ≤ 1 / 2 := by
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    calc 4 * timeStep (1 / 10 : ℝ) N = 4 * ((1 / 10 : ℝ) / N) := rfl
      _ ≤ 4 * ((1 / 10 : ℝ) / 1) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hp_smooth : ∀ x ∈ (unitSquare : Set (Vec 1)),
      ContDiff ℝ 2 (fun s ↦ example1Pressure s x) := by
    intro x _
    simp_rw [example1Pressure_def]
    fun_prop
  have hp_bound : ∀ x ∈ (unitSquare : Set (Vec 1)), ∀ t ∈ Ioo 0 (1 / 10 : ℝ),
      |iteratedDeriv 2 (fun s ↦ example1Pressure s x) t| ≤ 0 := by
    intro x _ t _
    have hlin : (fun s ↦ example1Pressure s x) =
        fun s ↦ (x 0 * (1 - x 0) * x 1 * (1 - x 1)) * s := by
      ext s; rw [example1Pressure_def]; ring
    rw [hlin, iteratedDeriv_succ', iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦ (x 0 * (1 - x 0) * x 1 * (1 - x 1)) * s) =
        fun _ ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1) := by
      ext s; simp
    rw [hd1, deriv_const, abs_zero]
  have hmain := priori_error_estimate_backward_euler scheme
    (fourBlockNonMatchingMesh_isQuasiUniform hm0) (by norm_num : (0 : ℝ) ≤ 2)
    (fourBlockNonMatchingMesh_interfaceStripMeasure_le hm0) hsmall
    hMp hMpG hMu hp_smooth hp_bound
  norm_num at hmain ⊢
  linarith

/-- Concrete Backward Euler convergence bound for Numerical Example 2 (`arXiv:1812.04809v1`,
Section 4.2, lines 740–776): `p(x, y, t) = e^t sin(2π x) sin(2π y)` on `(0, 1)^2 × [0, 2]`
(`T = 2`) discretized on `fourBlockNonMatchingMesh m hm` with `N ≥ 16` (`4 Δt = 8 / N ≤ 1 / 2`).
Because `|∂_t^2 p(x, y, t)| = e^t |sin(2π x) sin(2π y)| ≤ e^2` on `(0, 2)`, Theorem 2 gives explicit
`O(h^2 + h + Δt^2)` convergence with `M_{p, tt} = e^2`. -/
theorem example2_priori_error_estimate (m : ℕ) (hm : 1 ≤ m) (N : ℕ) (hN : 16 ≤ N)
    {Mp MpGlobal Mu : ℝ}
    (scheme : ThetaDiscreteScheme (example2StrongProblem m hm) (by norm_num) 1 N (by omega))
    (hMp : ∀ j ≤ N, ∀ x ∈ (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).interfaceStrip,
      ∑ i : Fin 2,
        (fderiv ℝ (example2Pressure (timeNode 2 N j)) x
          (EuclideanSpace.single i 1)) ^ 2 ≤ Mp ^ 2)
    (hMpG : ∀ j ≤ N,
      ∑ i : Fin 2,
        ∫ x in (unitSquare : Set (Vec 1)),
          (fderiv ℝ (example2Pressure (timeNode 2 N j)) x
            (EuclideanSpace.single i 1)) ^ 2 ≤ MpGlobal ^ 2)
    (hMu : ∀ j ≤ N,
      ∑ i : Fin 2, ∑ l : Fin 2,
        ∫ x in (unitSquare : Set (Vec 1)),
          (fderiv ℝ (fun z ↦ example2Velocity (timeNode 2 N j) z i) x
            (EuclideanSpace.single l 1)) ^ 2 ≤ Mu ^ 2) :
    linfL2NormSq N (fun j ↦
        if hj : j ≤ N then
          (example2StrongProblem m hm).pL2 (timeNode 2 N j)
            (timeNode_mem_Icc (by norm_num) (by omega) hj) - scheme.ph j
        else 0) +
      l2L2NormSq 1 2 N (fun j ↦
        if hj : j ≤ N then
          (example2StrongProblem m hm).uL2 (timeNode 2 N j)
            (timeNode_mem_Icc (by norm_num) (by omega) hj) - scheme.uh j
        else 0) ≤
      2 * (MpGlobal ^ 2 + 64 * Mu ^ 2 * 2) *
          (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).meshSize ^ 2 +
        2 * ((1 + (PermeabilityTensor.identity 1 unitSquare).kMax) * 2 *
          Real.exp (8 * 2) *
            ((((2 * (PermeabilityTensor.identity 1 unitSquare).kMax) /
                (PermeabilityTensor.identity 1 unitSquare).kMin ^ 2) *
              (64 * Mu ^ 2 * 2)) *
              (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).meshSize ^ 2 +
            ((96 * (PermeabilityTensor.identity 1 unitSquare).kMax *
                2 * (2 ^ 2 + 1) * (1 ^ 2 + 1)) *
              (2 * Mp ^ 2 * 2)) *
              (fourBlockNonMatchingMesh m (Nat.zero_lt_of_lt hm)).meshSize +
            ((1 / 4 : ℝ) * 2 * volume.real (unitSquare : Set (Vec 1)) * Real.exp 2 ^ 2) *
              timeStep 2 N ^ 2)) := by
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm
  have hN0 : 0 < N := by omega
  have hsmall : 4 * timeStep 2 N ≤ 1 / 2 := by
    have hN16 : (16 : ℝ) ≤ N := Nat.cast_le.mpr hN
    calc 4 * timeStep 2 N = 4 * (2 / (N : ℝ)) := rfl
      _ ≤ 4 * (2 / 16) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have hp_smooth : ∀ x ∈ (unitSquare : Set (Vec 1)),
      ContDiff ℝ 2 (fun s ↦ example2Pressure s x) := by
    intro x _
    simp_rw [example2Pressure_def]
    fun_prop
  have hp_bound : ∀ x ∈ (unitSquare : Set (Vec 1)), ∀ t ∈ Ioo 0 2,
      |iteratedDeriv 2 (fun s ↦ example2Pressure s x) t| ≤ Real.exp 2 := by
    intro x _ t ht
    have hexp : (fun s ↦ example2Pressure s x) =
        fun s ↦ Real.exp s * (Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)) := by
      ext s; rw [example2Pressure_def]; ring
    rw [hexp, iteratedDeriv_succ', iteratedDeriv_one]
    have hd1 : deriv (fun s : ℝ ↦
          Real.exp s * (Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1))) =
        fun s ↦ Real.exp s * (Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1)) := by
      ext s
      exact ((Real.hasDerivAt_exp s).mul_const _).deriv
    rw [hd1, hd1, abs_mul, Real.abs_exp, abs_mul]
    have hs0 : |Real.sin (2 * Real.pi * x 0)| ≤ 1 := Real.abs_sin_le_one _
    have hs1 : |Real.sin (2 * Real.pi * x 1)| ≤ 1 := Real.abs_sin_le_one _
    have hexp_le : Real.exp t ≤ Real.exp 2 := Real.exp_le_exp.mpr ht.2.le
    have hprod_le : |Real.sin (2 * Real.pi * x 0)| * |Real.sin (2 * Real.pi * x 1)| ≤ 1 := by
      nlinarith [abs_nonneg (Real.sin (2 * Real.pi * x 0)),
        abs_nonneg (Real.sin (2 * Real.pi * x 1))]
    nlinarith [Real.exp_pos t]
  have hmain := priori_error_estimate_backward_euler scheme
    (fourBlockNonMatchingMesh_isQuasiUniform hm0) (by norm_num : (0 : ℝ) ≤ 2)
    (fourBlockNonMatchingMesh_interfaceStripMeasure_le hm0) hsmall
    hMp hMpG hMu hp_smooth hp_bound
  norm_num at hmain ⊢
  linarith

end NumericalExamplesConvergence

end Papers.arxiv_1812_04809
