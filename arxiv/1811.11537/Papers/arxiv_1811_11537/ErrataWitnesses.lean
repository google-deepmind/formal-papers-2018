module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Yuan, Guozhong Xiu, Bao Shi,
   "Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo
   Derivatives", arXiv:1811.11537 (v1), https://arxiv.org/abs/1811.11537v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1811_11537.ArbitraryOrder
public import Papers.arxiv_1811_11537.OrderOneTwo
public import Papers.arxiv_1811_11537.OrderZeroOne

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

Constructs concrete non-degenerate intended-domain witnesses jointly satisfying all hypotheses of
the equivalence theorems in Sections 3, 4, and 5 of Jian Yuan, Guozhong Xiu, and Bao Shi,
*Equivalence of the Initialized Riemann-Liouville Derivatives and the Initialized Caputo
Derivatives* (`arXiv:1811.11537v1`), and proves formal counterexamples on genuine carriers for
each mathematical statement discrepancy documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_1811_11537.witnessHistory`, `Papers.arxiv_1811_11537.witnessSignal`,
  `Papers.arxiv_1811_11537.intended_domain_nonvacuity_arbitrary_order`: smooth non-vanishing
  history-and-signal family $(f_{\mathrm{in}}(\tau), f(t)) = ((\tau + a)^n, (t + a)^n)$ jointly
  satisfying all regularity, boundary-vanishing, interface-matching, and exponential-growth
  hypotheses for every integer ceiling $n \ge 1$ and $a > 0$, with strictly positive fractional
  derivatives on $(0, \infty)$.
- `Papers.arxiv_1811_11537.erratum1_literal_minus_exponent_not_integrable`: counterexample to
  the literal $e^{-\omega\tau}$ sign in Lemma 2 and the initial-state equations, showing divergence
  of $\omega \mapsto \mu_\alpha(\omega) e^{-\omega t} z_{\mathrm{lit}}(\omega, 0)$ on $(0, \infty)$
  for $0 < t < a$.
- `Papers.arxiv_1811_11537.erratum2_nonzero_left_boundary_breaks_equivalence`: counterexample
  showing that omitting the starting-time vanishing condition $f_{\mathrm{in}}(-a) = 0$ makes
  ${}_0^{RL} D_t^\alpha f(t) \neq {}_0^C D_t^\alpha f(t)$.
- `Papers.arxiv_1811_11537.erratum2_interface_jump_breaks_equivalence`: counterexample showing
  that omitting the interface continuity condition $f_{\mathrm{in}}(0) = f(0)$ makes
  ${}_0^{RL} D_t^\alpha f(t) \neq {}_0^C D_t^\alpha f(t)$.
- `Papers.arxiv_1811_11537.erratum3_not_integrableOn_diffusiveKernel`: counterexample to
  splitting the convergent combined $\omega$-integrals for $\alpha > 1$, showing that
  $\omega \mapsto \mu_\beta(\omega)$ is not integrable on $(0, \infty)$ for $0 < \beta < 1$.
- `Papers.arxiv_1811_11537.erratum4_no_alpha_between_n_and_pred`: witness for the reversed
  order-interval typo $n < \alpha < n - 1$ at the start of Section 5.1.
- `Papers.arxiv_1811_11537.erratum5_second_deriv_zRL_typo_disproof`: counterexample on a smooth
  quadratic signal disproving the literal $+ f''(t)$ term in $\partial_t^2 z_{RL}(\omega, t)$ in
  favor of $+ f'(t)$.

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- Lemma 2 (line 95), Eqs. (4), (11), (25), (38):
  `erratum1_literal_minus_exponent_not_integrable`.
- Eqs. (15), (19), (27), (31), (40), (45):
  `erratum2_nonzero_left_boundary_breaks_equivalence`,
  `erratum2_interface_jump_breaks_equivalence`,
  `intended_domain_nonvacuity_arbitrary_order`.
- Eqs. (23), (29), (35), (42) (lines 243–245, 288–290, 361–362, 415–416):
  `erratum3_not_integrableOn_diffusiveKernel`.
- §5.1 line 304: `erratum4_no_alpha_between_n_and_pred`.
- §5.1 lines 340, 354: `erratum5_second_deriv_zRL_typo_disproof`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context on each item verified here.
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Non-Degenerate Intended-Domain Witness Family -/

/-- Smooth degree-$n$ history function $f_{\mathrm{in}}(\tau) = (\tau + a)^n$ vanishing to order
$n$ at the starting time $\tau = -a$. -/
def witnessHistory (n : ℕ) (a τ : ℝ) : ℝ :=
  (τ + a) ^ n

/-- Smooth degree-$n$ post-initialization signal $f(t) = (t + a)^n$ matching `witnessHistory` to
all orders at $t = 0$. -/
def witnessSignal (n : ℕ) (a t : ℝ) : ℝ :=
  (t + a) ^ n

/-- Definitional unfolding of `witnessHistory`. -/
lemma witnessHistory_def (n : ℕ) (a τ : ℝ) : witnessHistory n a τ = (τ + a) ^ n := by
  rw [witnessHistory]

/-- Definitional unfolding of `witnessSignal`. -/
lemma witnessSignal_def (n : ℕ) (a t : ℝ) : witnessSignal n a t = (t + a) ^ n := by
  rw [witnessSignal]

private lemma hasDerivAt_add_pow (m : ℕ) (a x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u + a) ^ m) ((m : ℝ) * (x + a) ^ (m - 1)) x := by
  induction m with
  | zero =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | succ m ih =>
    have hd1 : HasDerivAt (fun u : ℝ ↦ u + a) 1 x := by
      simpa using (hasDerivAt_id x).add_const a
    have hfun : (fun u : ℝ ↦ (u + a) ^ (m + 1)) =
        fun u ↦ (u + a) ^ m * (u + a) := funext fun u ↦ pow_succ (u + a) m
    rw [hfun]
    cases m with
    | zero =>
      simpa using hd1
    | succ r =>
      convert ih.fun_mul hd1 using 1
      simp only [Nat.add_sub_cancel]
      have hpow : (x + a) ^ r * (x + a) = (x + a) ^ (r + 1) := (pow_succ (x + a) r).symm
      push_cast
      linear_combination ((r : ℝ) + 1) * hpow.symm

private lemma iteratedDeriv_add_pow (n k : ℕ) (a x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ (u + a) ^ n) x =
      (Nat.descFactorial n k : ℝ) * (x + a) ^ (n - k) := by
  induction k generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun u : ℝ ↦ (u + a) ^ n) =
        fun u ↦ (Nat.descFactorial n k : ℝ) * (u + a) ^ (n - k) from funext ih]
    rcases le_or_gt (k + 1) n with hkn | hgt
    · rw [((hasDerivAt_add_pow (n - k) a x).const_mul (Nat.descFactorial n k : ℝ)).deriv,
        Nat.descFactorial_succ, Nat.cast_mul, show n - (k + 1) = n - k - 1 by omega]
      ring
    · have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [hsub0, deriv_const']

private lemma descFactorial_le_factorial (n k : ℕ) : Nat.descFactorial n k ≤ n.factorial := by
  induction k with
  | zero =>
    exact Nat.factorial_pos n
  | succ k _ =>
    rw [Nat.descFactorial_succ]
    rcases le_or_gt (k + 1) n with hle | hgt
    · have heq := Nat.factorial_mul_descFactorial hle
      have hpos : 0 < (n - (k + 1)).factorial := Nat.factorial_pos _
      calc (n - k) * n.descFactorial k = n.descFactorial (k + 1) :=
            (Nat.descFactorial_succ n k).symm
        _ = 1 * n.descFactorial (k + 1) := (one_mul _).symm
        _ ≤ (n - (k + 1)).factorial * n.descFactorial (k + 1) :=
            Nat.mul_le_mul_right _ hpos
        _ = n.factorial := heq
    · have hzero : n - k = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hzero, zero_mul]
      exact Nat.zero_le _

private lemma witnessSignal_iteratedDeriv_exp_bound (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ k ≤ n, ∀ t ≥ 0,
      |iteratedDeriv k (witnessSignal n a) t| ≤
        ((n.factorial : ℝ) * (a + 1) ^ n) * Real.exp ((n : ℝ) * t) := by
  intro k _ t ht
  have hfun : witnessSignal n a = fun u : ℝ ↦ (u + a) ^ n := funext (witnessSignal_def n a)
  rw [hfun, iteratedDeriv_add_pow]
  have hta_nn : 0 ≤ t + a := by linarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hta_nn _)]
  have hdesc : (Nat.descFactorial n k : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast descFactorial_le_factorial n k
  have hbase : t + a ≤ (a + 1) * Real.exp t := by
    have hexp : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have ha_mul : 0 ≤ a * (Real.exp t - 1) :=
      mul_nonneg ha (sub_nonneg.mpr (Real.one_le_exp ht))
    nlinarith
  have hpow1 : (t + a) ^ (n - k) ≤ ((a + 1) * Real.exp t) ^ (n - k) :=
    pow_le_pow_left₀ hta_nn hbase _
  have hpow2 : ((a + 1) * Real.exp t) ^ (n - k) ≤ (a + 1) ^ n * Real.exp ((n : ℝ) * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have ha1 : 1 ≤ a + 1 := by linarith
    have h1 : (a + 1) ^ (n - k) ≤ (a + 1) ^ n := pow_le_pow_right₀ ha1 (Nat.sub_le n k)
    have h2 : Real.exp ((↑(n - k) : ℝ) * t) ≤ Real.exp ((n : ℝ) * t) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ ht)
      exact_mod_cast Nat.sub_le n k
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  calc (Nat.descFactorial n k : ℝ) * (t + a) ^ (n - k)
      ≤ (n.factorial : ℝ) * ((a + 1) ^ n * Real.exp ((n : ℝ) * t)) :=
        mul_le_mul hdesc (hpow1.trans hpow2) (pow_nonneg hta_nn _) (Nat.cast_nonneg _)
    _ = ((n.factorial : ℝ) * (a + 1) ^ n) * Real.exp ((n : ℝ) * t) := by ring

/-- Intended-domain joint non-vacuity witness for arbitrary order $n - 1 < \alpha < n$ ($n \ge 1$)
and $a > 0$: the smooth polynomial pair `(witnessHistory n a, witnessSignal n a)` jointly satisfies
every hypothesis of `initializedRLDerivOrder_eq_initializedCaputoDerivOrder`, has strictly positive
history on $(-a, 0]$, and yields equal, strictly positive initialized Riemann–Liouville and Caputo
fractional derivatives for all $t > 0$. -/
theorem intended_domain_nonvacuity_arbitrary_order {n : ℕ} {α a t : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 < a) (ht : 0 < t) :
    let f_in := witnessHistory n a
    let f := witnessSignal n a
    let C := (n.factorial : ℝ) * (a + 1) ^ n
    let c := (n : ℝ)
    ContDiff ℝ n f_in ∧
      ContDiff ℝ n f ∧
      (∀ k < n, iteratedDeriv k f_in (-a) = 0) ∧
      (∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0) ∧
      (∀ k ≤ n, ∀ τ ≥ 0, |iteratedDeriv k f τ| ≤ C * Real.exp (c * τ)) ∧
      0 < f_in 0 ∧
      initializedRLDerivOrder n α a f_in f t =
        initializedCaputoDerivOrder n α a f_in f t ∧
      0 < initializedRLDerivOrder n α a f_in f t := by
  dsimp only
  have h_hist_eq : witnessHistory n a = fun u : ℝ ↦ (u + a) ^ n := funext (witnessHistory_def n a)
  have h_sig_eq : witnessSignal n a = fun u : ℝ ↦ (u + a) ^ n := funext (witnessSignal_def n a)
  have hcd_poly : ContDiff ℝ n (fun u : ℝ ↦ (u + a) ^ n) :=
    (contDiff_id.add contDiff_const).pow n
  have hcd_in : ContDiff ℝ n (witnessHistory n a) := h_hist_eq ▸ hcd_poly
  have hcd_sig : ContDiff ℝ n (witnessSignal n a) := h_sig_eq ▸ hcd_poly
  have hleft : ∀ k < n, iteratedDeriv k (witnessHistory n a) (-a) = 0 := by
    intro k hk
    rw [h_hist_eq, iteratedDeriv_add_pow, neg_add_cancel, zero_pow (by omega), mul_zero]
  have hmatch : ∀ k < n,
      iteratedDeriv k (witnessHistory n a) 0 = iteratedDeriv k (witnessSignal n a) 0 := by
    intro k _
    rw [h_hist_eq, h_sig_eq]
  have hbound := witnessSignal_iteratedDeriv_exp_bound n ha.le
  have heq := initializedRLDerivOrder_eq_initializedCaputoDerivOrder hα_lo hα_hi ha.le
    hcd_in hcd_sig hleft hmatch hbound t ht
  have hf0_pos : 0 < witnessHistory n a 0 := by
    rw [witnessHistory_def, zero_add]
    exact pow_pos ha n
  have hderiv_pos :
      0 < initializedRLDerivOrder n α a (witnessHistory n a) (witnessSignal n a) t := by
    rw [heq, initializedCaputoDerivOrder_def, h_hist_eq, h_sig_eq]
    have hnth : iteratedDeriv n (fun u : ℝ ↦ (u + a) ^ n) = fun _ ↦ (n.factorial : ℝ) := by
      ext u
      rw [iteratedDeriv_add_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
    rw [hnth, initializedRLIntegral_def, riemannLiouvilleIntegral_def, initFunc_def]
    have hβ0 : 0 < (n : ℝ) - α := by linarith
    have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hgam_pos : 0 < Real.Gamma ((n : ℝ) - α) := Real.Gamma_pos_of_pos hβ0
    have hinit_nn : 0 ≤ ∫ τ in Ioo (-a) 0,
        ((t - τ) ^ (((n : ℝ) - α) - 1) / Real.Gamma ((n : ℝ) - α)) * (n.factorial : ℝ) := by
      refine setIntegral_nonneg measurableSet_Ioo fun τ hτ ↦ ?_
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith [hτ.2]) _) hgam_pos.le)
        hfac_pos.le
    have hrl_pos : 0 < ∫ τ in Ioo 0 t,
        ((t - τ) ^ (((n : ℝ) - α) - 1) / Real.Gamma ((n : ℝ) - α)) • (n.factorial : ℝ) := by
      have hrew : ∫ τ in Ioo 0 t,
            ((t - τ) ^ (((n : ℝ) - α) - 1) / Real.Gamma ((n : ℝ) - α)) • (n.factorial : ℝ) =
          riemannLiouvilleIntegral ((n : ℝ) - α) 0 (fun _ : ℝ ↦ (n.factorial : ℝ)) t := by
        rw [riemannLiouvilleIntegral_def]
      rw [hrew, riemannLiouvilleIntegral_const hβ0 ht.le, sub_zero, smul_eq_mul]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos ht _)
        (Real.Gamma_pos_of_pos (by linarith))) hfac_pos
    linarith
  exact ⟨hcd_in, hcd_sig, hleft, hmatch, hbound, hf0_pos, heq, hderiv_pos⟩

/-! ### Source Discrepancy Counterexamples on Genuine Carriers -/

/-- Non-integrability of the diffusive weight: for $0 < \beta < 1$, $\mu_\beta(\omega)$ is not
integrable on $(0, \infty)$, demonstrating that the convergent combined integrals for $\alpha > 1$
cannot be split into separate integrals whenever $f(0) \neq 0$. -/
theorem erratum3_not_integrableOn_diffusiveKernel {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ IntegrableOn (diffusiveKernel β) (Ioi 0) := by
  intro hint
  have hsin : 0 < Real.sin (β * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hc_ne : Real.sin (β * Real.pi) / Real.pi ≠ 0 := (div_pos hsin Real.pi_pos).ne'
  have hrpow : IntegrableOn (fun ω : ℝ ↦ ω ^ (-β)) (Ioi 1) := by
    have h1 := (hint.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul
      (Real.sin (β * Real.pi) / Real.pi)⁻¹
    refine IntegrableOn.congr_fun h1 (fun ω _ ↦ ?_) measurableSet_Ioi
    rw [diffusiveKernel_def, inv_mul_cancel_left₀ hc_ne]
  have hnot : ¬ IntegrableOn (fun ω : ℝ ↦ ω ^ (-β)) (Ioi 1) := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]
    linarith
  exact hnot hrpow

/-- Counterexample to the literal printed sign $e^{-\omega\tau}$ in the distributed initial state
$z_{\mathrm{lit}}(\omega, 0) = \int_{-a}^0 e^{-\omega\tau} f_{\mathrm{in}}(\tau)\,\mathrm{d}\tau$:
even for the smooth history $f_{\mathrm{in}}(\tau) = \tau + a$ vanishing at $\tau = -a$ and zero
future forcing $f = 0$, the diffusive integrand $\omega \mapsto \mu_\alpha(\omega) e^{-\omega t}
z_{\mathrm{lit}}(\omega, 0)$ fails to be integrable on $(0, \infty)$ for every $0 < \alpha < 1$
and $0 < t < a$. -/
theorem erratum1_literal_minus_exponent_not_integrable {α a t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht0 : 0 < t) (hta : t < a) :
    ¬ IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel α ω *
        (Real.exp (-ω * t) * ∫ τ in (-a)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a)))
      (Ioi 0) := by
  intro hint
  let δ : ℝ := (a - t) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hint1 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel α ω *
        (Real.exp (-ω * t) * ∫ τ in (-a)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a)))
      (Ioi 1) := hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hdom : IntegrableOn (fun ω : ℝ ↦ (δ ^ 2 / 2) * diffusiveKernel α ω) (Ioi 1) := by
    have hmeas : AEStronglyMeasurable (fun ω : ℝ ↦ (δ ^ 2 / 2) * diffusiveKernel α ω)
        (volume.restrict (Ioi 1)) :=
      (((continuousOn_diffusiveKernel α).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi).const_mul _
    refine hint1.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω1 : 1 < ω)
    have hω0 : 0 < ω := lt_trans zero_lt_one hω1
    have hμ_nn : 0 ≤ diffusiveKernel α ω := diffusiveKernel_nonneg hα0 hα1 hω0
    have hf_cont : Continuous (fun τ : ℝ ↦ Real.exp (-ω * τ) * (τ + a)) := by fun_prop
    have h_split : (∫ τ in (-a)..(-a + δ), Real.exp (-ω * τ) * (τ + a)) +
          (∫ τ in (-a + δ)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a)) =
        ∫ τ in (-a)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    have h_tail_nn : 0 ≤ ∫ τ in (-a + δ)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a) := by
      refine intervalIntegral.integral_nonneg (by dsimp [δ]; linarith) fun τ hτ ↦ ?_
      exact mul_nonneg (Real.exp_pos _).le (by dsimp [δ] at hτ; linarith [hτ.1])
    have h_head_ge :
        Real.exp (ω * (a - δ)) * (δ ^ 2 / 2) ≤
          ∫ τ in (-a)..(-a + δ), Real.exp (-ω * τ) * (τ + a) := by
      have hmono : ∫ τ in (-a)..(-a + δ), Real.exp (ω * (a - δ)) * (τ + a) ≤
          ∫ τ in (-a)..(-a + δ), Real.exp (-ω * τ) * (τ + a) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (hf_cont.intervalIntegrable _ _) fun τ hτ ↦ ?_
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by linarith [hτ.1])
        nlinarith [hτ.2]
      have hderiv : ∀ τ ∈ uIcc (-a) (-a + δ),
          HasDerivAt (fun x : ℝ ↦ Real.exp (ω * (a - δ)) * ((x + a) ^ 2 / 2))
            (Real.exp (ω * (a - δ)) * (τ + a)) τ := by
        intro τ _
        have hd1 : HasDerivAt (fun x : ℝ ↦ x + a) 1 τ := by
          simpa using (hasDerivAt_id τ).add_const a
        have hd2 : HasDerivAt (fun x : ℝ ↦ (x + a) ^ 2 / 2) (τ + a) τ := by
          convert (hd1.pow 2).div_const 2 using 1
          ring
        exact hd2.const_mul _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)] at hmono
      simpa [neg_add_cancel] using hmono
    have h_int_ge : Real.exp (ω * (a - δ)) * (δ ^ 2 / 2) ≤
        ∫ τ in (-a)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a) := by linarith
    have hexp_prod : Real.exp (-ω * t) * Real.exp (ω * (a - δ)) = Real.exp (ω * δ) := by
      rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
    have hexp_ge_one : 1 ≤ Real.exp (ω * δ) := Real.one_le_exp (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hμ_nn)]
    calc (δ ^ 2 / 2) * diffusiveKernel α ω
        ≤ (Real.exp (ω * δ) * (δ ^ 2 / 2)) * diffusiveKernel α ω := by
          refine mul_le_mul_of_nonneg_right ?_ hμ_nn
          nlinarith [sq_nonneg δ]
      _ = diffusiveKernel α ω * (Real.exp (-ω * t) * (Real.exp (ω * (a - δ)) * (δ ^ 2 / 2))) := by
          rw [← hexp_prod]; ring
      _ ≤ diffusiveKernel α ω *
            (Real.exp (-ω * t) * ∫ τ in (-a)..(0 : ℝ), Real.exp (-ω * τ) * (τ + a)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_int_ge (Real.exp_pos _).le) hμ_nn
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  have hrpow : IntegrableOn (fun ω : ℝ ↦ ω ^ (-α)) (Ioi 1) := by
    have h1 := hdom.const_mul ((δ ^ 2 / 2) * (Real.sin (α * Real.pi) / Real.pi))⁻¹
    refine IntegrableOn.congr_fun h1 (fun ω _ ↦ ?_) measurableSet_Ioi
    rw [diffusiveKernel_def]
    field_simp [hδ_pos.ne', hsin.ne', Real.pi_pos.ne']
  have hnot : ¬ IntegrableOn (fun ω : ℝ ↦ ω ^ (-α)) (Ioi 1) := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]
    linarith
  exact hnot hrpow

/-- Counterexample to omitting the starting-time boundary condition $f_{\mathrm{in}}(-a) = 0$:
for the constant smooth functions $f_{\mathrm{in}}(\tau) = 1$ and $f(t) = 1$ (which satisfy
$f_{\mathrm{in}}, f \in C^n(\mathbb{R})$, $f_{\mathrm{in}}^{(k)}(0) = f^{(k)}(0)$ for all $k$, and
boundedness, while $f_{\mathrm{in}}(-a) = 1 \neq 0$), the initialized Riemann–Liouville and
initialized Caputo derivatives of order $n - 1 < \alpha < n$ ($n \ge 1$) disagree for every
$a \ge 0$ and $t > 0$. -/
theorem erratum2_nonzero_left_boundary_breaks_equivalence {n : ℕ} (hn : 1 ≤ n)
    {α a t : ℝ} (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t) :
    initializedRLDerivOrder n α a (fun _ ↦ 1) (fun _ ↦ 1) t ≠
      initializedCaputoDerivOrder n α a (fun _ ↦ 1) (fun _ ↦ 1) t := by
  have hdef := initializedRLDerivOrder_eq_caputo_add_boundary_defect_same hn hα_lo hα_hi ha ht
    (f := fun _ ↦ (1 : ℝ)) contDiff_const
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ'] at hdef
  have hconst_deriv : ∀ k : ℕ, iteratedDeriv (k + 1) (fun _ : ℝ ↦ (1 : ℝ)) = 0 := by
    intro k
    induction k with
    | zero =>
      ext x
      simp [iteratedDeriv_one, deriv_const]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      simp
  have hrest : ∑ k ∈ Finset.range m,
      (t + a) ^ ((↑(k + 1) : ℝ) - α) / Real.Gamma ((↑(k + 1) : ℝ) + 1 - α) *
        iteratedDeriv (k + 1) (fun _ : ℝ ↦ (1 : ℝ)) (-a) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hconst_deriv k]
    simp
  simp only [Nat.cast_zero, zero_sub, zero_add, iteratedDeriv_zero, mul_one, hrest] at hdef
  have hterm_ne : (t + a) ^ (-α) / Real.Gamma (1 - α) ≠ 0 := by
    have hpow_pos : 0 < (t + a) ^ (-α) := Real.rpow_pos_of_pos (by linarith) _
    have hgam_ne : Real.Gamma (1 - α) ≠ 0 := by
      refine Real.Gamma_ne_zero fun k ↦ ?_
      have hk : (1 - α) + (k : ℝ) ≠ 0 := by
        by_cases hkm : k = m
        · subst hkm
          push_cast at hα_lo hα_hi
          linarith
        · rcases lt_or_gt_of_ne hkm with hlt | hgt
          · have hlt' : k + 1 ≤ m := hlt
            have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt'
            push_cast at hα_lo hα_hi
            linarith
          · have hgt' : m + 1 ≤ k := hgt
            have hge : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt'
            push_cast at hα_lo hα_hi
            linarith
      intro heq
      exact hk (by linarith)
    exact div_ne_zero hpow_pos.ne' hgam_ne
  intro heq
  exact hterm_ne (by linarith)

/-- Counterexample to omitting the initial-time interface continuity condition
$f_{\mathrm{in}}(0) = f(0)$: for $f_{\mathrm{in}} = 0$ (which vanishes identically on $[-a, 0]$,
satisfying $f_{\mathrm{in}}(-a) = 0$) and $f(t) = 1$ ($f(0) = 1 \neq f_{\mathrm{in}}(0)$), the
initialized Riemann–Liouville and initialized Caputo derivatives of order $0 < \alpha < 1$ satisfy
${}_0^{RL} D_t^\alpha f(t) = t^{-\alpha} / \Gamma(1 - \alpha) > 0$ whereas
${}_0^C D_t^\alpha f(t) = 0$ for every $a \in \mathbb{R}$ and $t > 0$. -/
theorem erratum2_interface_jump_breaks_equivalence {α t : ℝ} (a : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    initializedRLDeriv α a (fun _ ↦ 0) (fun _ ↦ 1) t ≠
      initializedCaputoDeriv α a (fun _ ↦ 0) (fun _ ↦ 1) t := by
  have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = 0 := deriv_const' 0
  have hd1 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := deriv_const' 1
  have hcap : initializedCaputoDeriv α a (fun _ ↦ 0) (fun _ ↦ 1) t = 0 := by
    rw [initializedCaputoDeriv_def, hd0, hd1, initializedRLIntegral_def, initFunc_def]
    simp
  have hrl_eq : initializedRLDeriv α a (fun _ ↦ 0) (fun _ ↦ 1) t =
      initializedRLDeriv α 0 (fun _ ↦ 1) (fun _ ↦ 1) t := by
    rw [initializedRLDeriv_def, initializedRLDeriv_def]
    congr 1
    ext u
    rw [initializedRLIntegral_def, initializedRLIntegral_def, initFunc_zero_right, add_zero,
      initFunc_def]
    simp
  have hrl_val : initializedRLDeriv α 0 (fun _ ↦ 1) (fun _ ↦ 1) t =
      t ^ (-α) / Real.Gamma (1 - α) := by
    rw [← initializedRLDerivOrder_one,
      initializedRLDerivOrder_eq_caputo_add_boundary_defect_same le_rfl
        (by norm_num; exact hα0) (by norm_num; exact hα1) le_rfl ht contDiff_const,
      initializedCaputoDerivOrder_one, initializedCaputoDeriv_def, hd1,
      initializedRLIntegral_def, initFunc_zero_right]
    simp
  rw [hrl_eq, hrl_val, hcap]
  exact (div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos (by linarith))).ne'

/-- Witness for the reversed order-interval typo $n < \alpha < n - 1$ at the beginning of
Section 5.1: no real order $\alpha$ satisfies $(n : \mathbb{R}) < \alpha$ and
$\alpha < (n : \mathbb{R}) - 1$. -/
theorem erratum4_no_alpha_between_n_and_pred (n : ℕ) (α : ℝ) :
    ¬ ((n : ℝ) < α ∧ α < (n : ℝ) - 1) := by
  rintro ⟨h1, h2⟩
  linarith

/-- Counterexample to the literal $+ f''(t)$ typo in the second-order ODE derivative formula for
$z_{RL}(\omega, t)$: on the smooth quadratic signal $f(t) = t^2$, at $t = 0$ one has $f'(0) = 0$
while $f''(0) = 2$, so $\partial_t^2 z_{RL}(\omega, 0) \neq \omega^2 z_{RL}(\omega, 0) -
\omega f(0) + f''(0)$. -/
theorem erratum5_second_deriv_zRL_typo_disproof (a ω : ℝ) (f_in : ℝ → ℝ) :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    iteratedDeriv 2 (initDiffusiveState a f_in f ω) 0 ≠
      ω ^ 2 * initDiffusiveState a f_in f ω 0 - ω * f 0 + iteratedDeriv 2 f 0 := by
  dsimp only
  intro h
  have hcd : ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦ t ^ 2) := contDiff_id.pow 2
  have htrue := iteratedDeriv_initDiffusiveState_ode (n := 2) (k := 2) le_rfl
    (a := a) (f_in := f_in) hcd ω 0
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htrue
  simp only [Nat.reduceSub, pow_one, pow_zero, one_mul, iteratedDeriv_zero,
    iteratedDeriv_one] at htrue
  have heq : (fun t : ℝ ↦ t ^ 2) = fun t ↦ (t + 0) ^ 2 := by ext t; ring
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by
    rw [ ← iteratedDeriv_one, heq, iteratedDeriv_add_pow]
    norm_num
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 := by
    rw [heq, iteratedDeriv_add_pow]
    norm_num
  rw [hd1] at htrue
  rw [hd2] at h
  linarith

end Papers.arxiv_1811_11537
