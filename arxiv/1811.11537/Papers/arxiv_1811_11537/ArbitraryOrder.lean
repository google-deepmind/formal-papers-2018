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

public import Papers.arxiv_1811_11537.DiffusiveFubini

/-!
# Equivalence of Initialized Riemann–Liouville and Caputo Derivatives of Arbitrary Order

Formalizes Section 5 (Eqs. (32)–(45)) of Jian Yuan, Guozhong Xiu, and Bao Shi, *Equivalence of
the Initialized Riemann-Liouville Derivatives and the Initialized Caputo Derivatives*
(`arXiv:1811.11537v1`), establishing the equivalence of the initialized Riemann–Liouville
derivative ${}_0^{RL} D_t^\alpha f(t)$ and the initialized Caputo derivative
${}_0^C D_t^\alpha f(t)$ for arbitrary order $n - 1 < \alpha < n$ ($n \ge 1$) via their
frequency-distributed diffusive representations and Laplace transforms, together with canonical
carrier corollaries on `MeasureTheory.riemannLiouvilleDerivOrder` and
`MeasureTheory.caputoDerivOrder`.

## Main declarations

- `Papers.arxiv_1811_11537.deltaOne`, `Papers.arxiv_1811_11537.deltaTwo`,
  `Papers.arxiv_1811_11537.deltaOne_eq_deltaTwo`
- `Papers.arxiv_1811_11537.rl_diffusive_model_arbitrary`,
  `Papers.arxiv_1811_11537.rl_laplace_eq33`,
  `Papers.arxiv_1811_11537.rl_laplace_eq34`,
  `Papers.arxiv_1811_11537.rl_laplace_eq35_combined`
- `Papers.arxiv_1811_11537.caputo_diffusive_model_arbitrary`,
  `Papers.arxiv_1811_11537.caputo_laplace_eq41`,
  `Papers.arxiv_1811_11537.caputo_laplace_eq42_combined`
- `Papers.arxiv_1811_11537.laplace_initializedRLDerivOrder_eq_caputo`,
  `Papers.arxiv_1811_11537.initializedRLDerivOrder_eq_initializedCaputoDerivOrder`
- `Papers.arxiv_1811_11537.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite`,
  `Papers.arxiv_1811_11537.initializedRLDerivOrder_eq_initializedCaputoDerivOrder_of_contDiff`,
  `Papers.arxiv_1811_11537.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite_of_contDiff`,
  `Papers.arxiv_1811_11537.initializedRLDerivOrder_eq_caputo_add_boundary_defect_same`

## Source correspondence

`main.tex` (`arXiv:1811.11537v1`):
- §5.1 Eq. (32) (lines 312–314): `rl_diffusive_model_arbitrary`.
- §5.1 Eq. (33) (lines 317–325): `rl_laplace_eq33`.
- §5.1 Eq. (34) (lines 329–337): `rl_laplace_eq34`.
- §5.1 Eq. (35) (lines 349–364): `rl_laplace_eq35_combined`.
- §5.1 Eq. (36) (lines 366–371): `deltaOne`, `deltaOne_one`, `deltaOne_two`.
- §5.2 Eqs. (37)–(38) (lines 377–386): `caputo_diffusive_model_arbitrary`.
- §5.2 Eq. (41) (lines 403–409): `caputo_laplace_eq41`.
- §5.2 Eq. (42) (lines 411–418): `caputo_laplace_eq42_combined`.
- §5.2 Eq. (43) and line 424 (lines 420–424): `deltaTwo`, `deltaTwo_one`, `deltaTwo_two`,
  `deltaOne_eq_deltaTwo`.
- §5.2 Eq. (44) (lines 425–427): `laplace_initializedRLDerivOrder_eq_caputo`.
- §5.2 Eq. (45) (lines 429–432): `initializedRLDerivOrder_eq_initializedCaputoDerivOrder`.

## Formalization Notes

In `arXiv:1811.11537v1`, §5.1 prints the reversed inequality $n < \alpha < n - 1$ (line 304;
repaired here to $n - 1 < \alpha < n$), prints $\mu_{2-\alpha}$ instead of $\mu_{n-\alpha}$
(line 326), writes $+f''(t)$ instead of $+f'(t)$ in the second-order derivative of $z_{RL}$
(lines 340, 354), prints a positive sign on $\Delta_1$ at line 360 before restoring the negative
sign at line 362, writes $Z_{RL}(\omega, 0)$ instead of $z_{RL}(\omega, 0)$ at line 407, and
splits the convergent $\omega$-integrals in Eqs. (35) and (42) into individually divergent pieces
for $n \ge 2$ (repaired here as combined convergent integrals); see `README.md#formalization-notes`.
-/

public section

open Filter LaplaceTransform MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1811_11537

/-! ### Algebraic Polynomials $\Delta_1$ and $\Delta_2$ -/

/-- Algebraic boundary-derivative polynomial $\Delta_1$ arising from the arbitrary-order
initialized Riemann–Liouville Laplace transform:
$\Delta_1(n, f, \omega, s) = \sum_{k=0}^{n-2}
\left(\sum_{r=0}^{n-2-k} (-\omega)^r s^{n-2-k-r}\right) f^{(k)}(0)$. -/
noncomputable def deltaOne (n : ℕ) (f : ℝ → ℝ) (ω s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1),
    (∑ r ∈ Finset.range (n - 1 - k), (-ω) ^ r * s ^ (n - 2 - k - r)) * iteratedDeriv k f 0

/-- Definitional unfolding of `deltaOne`. -/
lemma deltaOne_def (n : ℕ) (f : ℝ → ℝ) (ω s : ℝ) :
    deltaOne n f ω s =
      ∑ k ∈ Finset.range (n - 1),
        (∑ r ∈ Finset.range (n - 1 - k), (-ω) ^ r * s ^ (n - 2 - k - r)) *
          iteratedDeriv k f 0 := by
  rw [deltaOne]

/-- At order $n = 1$, the boundary-derivative polynomial $\Delta_1$ vanishes identically. -/
@[simp] theorem deltaOne_one (f : ℝ → ℝ) (ω s : ℝ) : deltaOne 1 f ω s = 0 := by
  rw [deltaOne_def]
  simp

/-- At order $n = 2$, $\Delta_1$ reduces to $f(0)$. -/
theorem deltaOne_two (f : ℝ → ℝ) (ω s : ℝ) : deltaOne 2 f ω s = f 0 := by
  rw [deltaOne_def]
  simp [iteratedDeriv_zero]

/-- Algebraic boundary-derivative rational expression $\Delta_2$ arising from the arbitrary-order
initialized Caputo Laplace transform:
$\Delta_2(n, f, \omega, s) = \sum_{k=0}^{n-2}
\frac{s^{n-1-k} - (-\omega)^{n-1-k}}{s + \omega} f^{(k)}(0)$. -/
noncomputable def deltaTwo (n : ℕ) (f : ℝ → ℝ) (ω s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n - 1),
    ((s ^ (n - 1 - k) - (-ω) ^ (n - 1 - k)) / (s + ω)) * iteratedDeriv k f 0

/-- Definitional unfolding of `deltaTwo`. -/
lemma deltaTwo_def (n : ℕ) (f : ℝ → ℝ) (ω s : ℝ) :
    deltaTwo n f ω s =
      ∑ k ∈ Finset.range (n - 1),
        ((s ^ (n - 1 - k) - (-ω) ^ (n - 1 - k)) / (s + ω)) * iteratedDeriv k f 0 := by
  rw [deltaTwo]

/-- At order $n = 1$, the boundary-derivative expression $\Delta_2$ vanishes identically. -/
@[simp] theorem deltaTwo_one (f : ℝ → ℝ) (ω s : ℝ) : deltaTwo 1 f ω s = 0 := by
  rw [deltaTwo_def]
  simp

/-- At order $n = 2$, $\Delta_2$ reduces to $f(0)$ whenever $s + \omega \ne 0$. -/
theorem deltaTwo_two (f : ℝ → ℝ) {ω s : ℝ} (hsw : s + ω ≠ 0) : deltaTwo 2 f ω s = f 0 := by
  rw [deltaTwo_def]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_one,
    sub_neg_eq_add, iteratedDeriv_zero, div_self hsw, one_mul]

/-- Finite alternating geometric-sum identity
$(s + \omega) \sum_{r=0}^{m-1} (-\omega)^r s^{m-1-r} = s^m - (-\omega)^m$. -/
private lemma add_mul_geom_sum_neg (ω s : ℝ) (m : ℕ) :
    (s + ω) * ∑ r ∈ Finset.range m, (-ω) ^ r * s ^ (m - 1 - r) = s ^ m - (-ω) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hpull : ∑ r ∈ Finset.range m, (-ω) ^ r * s ^ (m - r) =
        s * ∑ r ∈ Finset.range m, (-ω) ^ r * s ^ (m - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr' : r < m := Finset.mem_range.mp hr
      have hexp : m - r = (m - 1 - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hpull, mul_add, ← mul_assoc, mul_comm (s + ω) s, mul_assoc, ih, pow_succ, pow_succ]
    ring

/-- Algebraic equivalence $\Delta_1(n, f, \omega, s) = \Delta_2(n, f, \omega, s)$ whenever
$s + \omega \ne 0$. -/
theorem deltaOne_eq_deltaTwo (n : ℕ) (f : ℝ → ℝ) {ω s : ℝ} (hsw : s + ω ≠ 0) :
    deltaOne n f ω s = deltaTwo n f ω s := by
  rw [deltaOne_def, deltaTwo_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [eq_div_iff hsw, mul_comm]
  have hgeom := add_mul_geom_sum_neg ω s (n - 1 - k)
  refine Eq.trans ?_ hgeom
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hexp : n - 2 - k - r = n - 1 - k - 1 - r := by omega
  rw [hexp]

/-! ### Private Algebraic and Integrability Helpers -/

private lemma sum_range_sum_range_eq_deltaOne (n : ℕ) (f : ℝ → ℝ) (ω s : ℝ) :
    ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) * ∑ k ∈ Finset.range j, (-ω) ^ (j - 1 - k) * iteratedDeriv k f 0 =
      deltaOne n f ω s := by
  induction n with
  | zero =>
    rw [deltaOne_def]
    simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [deltaOne_one]
      simp
    | succ m =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      have hhead : ∑ j ∈ Finset.range (m + 1),
            s ^ (m + 1 - j) *
              ∑ k ∈ Finset.range j, (-ω) ^ (j - 1 - k) * iteratedDeriv k f 0 =
          s * deltaOne (m + 1) f ω s := by
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < m + 1 := Finset.mem_range.mp hj
        have hexp : m + 1 - j = (m + 1 - 1 - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hhead, deltaOne_def, deltaOne_def]
      simp only [Nat.add_sub_cancel]
      have hsplit : ∑ k ∈ Finset.range (m + 1),
            (∑ r ∈ Finset.range (m + 1 - k), (-ω) ^ r * s ^ (m + 2 - 2 - k - r)) *
              iteratedDeriv k f 0 =
          (∑ k ∈ Finset.range (m + 1),
            s * ((∑ r ∈ Finset.range (m - k), (-ω) ^ r * s ^ (m + 1 - 2 - k - r)) *
              iteratedDeriv k f 0)) +
          ∑ k ∈ Finset.range (m + 1), (-ω) ^ (m - k) * iteratedDeriv k f 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < m + 1 := Finset.mem_range.mp hk
        have hlen : m + 1 - k = (m - k) + 1 := by omega
        rw [hlen, Finset.sum_range_succ]
        have hlast : m + 2 - 2 - k - (m - k) = 0 := by omega
        rw [hlast, pow_zero, mul_one, add_mul]
        congr 1
        have hinner : ∑ r ∈ Finset.range (m - k), (-ω) ^ r * s ^ (m + 2 - 2 - k - r) =
            s * ∑ r ∈ Finset.range (m - k), (-ω) ^ r * s ^ (m + 1 - 2 - k - r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr' : r < m - k := Finset.mem_range.mp hr
          have hexp : m + 2 - 2 - k - r = (m + 1 - 2 - k - r) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hinner, mul_assoc]
      have hdrop : ∑ k ∈ Finset.range (m + 1),
            s * ((∑ r ∈ Finset.range (m - k), (-ω) ^ r * s ^ (m + 1 - 2 - k - r)) *
              iteratedDeriv k f 0) =
          s * ∑ k ∈ Finset.range m,
            (∑ r ∈ Finset.range (m - k), (-ω) ^ r * s ^ (m + 1 - 2 - k - r)) *
              iteratedDeriv k f 0 := by
        rw [Finset.sum_range_succ, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
          zero_mul, mul_zero, add_zero, Finset.mul_sum]
      rw [hsplit, hdrop]

private lemma rl_laplace_pointwise_identity (n : ℕ) (f : ℝ → ℝ) {ω s z₀ : ℝ}
    (hsw : s + ω ≠ 0) :
    s ^ n * (z₀ / (s + ω)) -
        ∑ j ∈ Finset.range n,
          s ^ (n - 1 - j) *
            ((-ω) ^ j * z₀ + ∑ k ∈ Finset.range j, (-ω) ^ (j - 1 - k) * iteratedDeriv k f 0) =
      (-ω) ^ n * z₀ / (s + ω) - deltaOne n f ω s := by
  have hsum_split : ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) *
          ((-ω) ^ j * z₀ + ∑ k ∈ Finset.range j, (-ω) ^ (j - 1 - k) * iteratedDeriv k f 0) =
      (∑ j ∈ Finset.range n, (-ω) ^ j * s ^ (n - 1 - j)) * z₀ + deltaOne n f ω s := by
    rw [← sum_range_sum_range_eq_deltaOne n f ω s, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hgeom : ∑ j ∈ Finset.range n, (-ω) ^ j * s ^ (n - 1 - j) =
      (s ^ n - (-ω) ^ n) / (s + ω) := by
    rw [eq_div_iff hsw, mul_comm]
    exact add_mul_geom_sum_neg ω s n
  rw [hsum_split, hgeom]
  field_simp [hsw]
  ring

private lemma pow_mul_rpow_neg_sub {n : ℕ} {α s : ℝ} (hs : 0 < s) :
    s ^ n * s ^ (-((n : ℝ) - α)) = s ^ α := by
  rw [← Real.rpow_natCast s n, ← Real.rpow_add hs]
  congr 1
  ring

private lemma integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add
    {β a s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (hs : 0 < s)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-a) 0)) :
    IntegrableOn (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω))
      (Ioi 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hcont_z0 : Continuous (fun ω : ℝ ↦ initDiffusiveState0 a g ω) := by
    simpa only [initDiffusiveState_zero] using
      continuous_initDiffusiveState_omega (t := 0) (f := fun _ ↦ 0) ha hg continuous_const
  have hcont : ContinuousOn
      (fun ω : ℝ ↦ diffusiveKernel β ω * initDiffusiveState0 a g ω / (s + ω)) (Ioi 0) :=
    ((continuousOn_diffusiveKernel β).mul hcont_z0.continuousOn).div
      (continuousOn_const.add continuousOn_id) (fun ω hω ↦ by linarith [mem_Ioi.mp hω])
  have hdom : IntegrableOn (fun ω : ℝ ↦ (M₀ * a) * (diffusiveKernel β ω / (s + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs).const_mul (M₀ * a)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω (hω : 0 < ω)
  have hμ_nn : 0 ≤ diffusiveKernel β ω := diffusiveKernel_nonneg hβ0 hβ1 hω
  have hsω : 0 < s + ω := by linarith
  have hbound : |initDiffusiveState0 a g ω| ≤ M₀ * a :=
    (abs_initDiffusiveState0_le ha hM₀ hω hg
      fun τ hτ ↦ (hM τ hτ).trans (le_max_left _ _)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hM₀)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hμ_nn, abs_of_pos hsω,
    show (M₀ * a) * (diffusiveKernel β ω / (s + ω)) =
      diffusiveKernel β ω * (M₀ * a) / (s + ω) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hμ_nn) hsω.le

/-! ### Initialized Riemann–Liouville Diffusive Model and Laplace Transform -/

/-- Diffusive model of the arbitrary-order initialized Riemann–Liouville derivative: for
$n - 1 < \alpha < n$, $a \ge 0$, and $t > 0$,
${}_0^{RL} D_t^\alpha f(t) = \frac{\mathrm{d}^n}{\mathrm{d}t^n}
\int_0^\infty \mu_{n - \alpha}(\omega) z_{RL}(\omega, t)\,\mathrm{d}\omega$. -/
theorem rl_diffusive_model_arbitrary {n : ℕ} {α a t : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn f_in (Icc (-a) 0)) (hf : ContinuousOn f (Ici 0)) :
    initializedRLDerivOrder n α a f_in f t =
      iteratedDeriv n
        (fun u ↦ ∫ ω in Ioi (0 : ℝ),
          diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState a f_in f ω u) t := by
  rw [initializedRLDerivOrder_def]
  refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha hu hf_in
    (hf.mono Icc_subset_Ici_self)

/-- Laplace transform of the arbitrary-order initialized Riemann–Liouville derivative expressed
through the frequency-distributed state transform and boundary derivatives at $t = 0$. -/
theorem rl_laplace_eq33 {n : ℕ} {α a C c s : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder n α a f_in f) s =
      s ^ n * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s) -
      ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) * ∫ ω in Ioi (0 : ℝ),
          diffusiveKernel ((n : ℝ) - α) ω * iteratedDeriv j (initDiffusiveState a f_in f ω) 0 := by
  have hβ0 : 0 < (n : ℝ) - α := by linarith
  have hβ1 : (n : ℝ) - α < 1 := by linarith
  have hfun : initializedRLDerivOrder n α a f_in f =
      iteratedDeriv n (initializedRLIntegral ((n : ℝ) - α) a f_in f) :=
    funext (initializedRLDerivOrder_def n α a f_in f)
  rw [hfun]
  have hint : ∀ k ≤ n, IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s * t) *
        iteratedDeriv k (initializedRLIntegral ((n : ℝ) - α) a f_in f) t) (Ioi 0) := by
    intro k hk
    have hd := integrableOn_exp_neg_mul_diffusiveIntegral hβ0 hβ1 ha hs
      (hf_in.continuous_iteratedDeriv k (by exact_mod_cast hk)).continuousOn
      (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)) (hbound k hk)
    refine IntegrableOn.congr_fun hd (fun t ht ↦ ?_) measurableSet_Ioi
    rw [iteratedDeriv_initializedRLIntegral_eq_diffusive hk hβ0 hβ1 ha ht hf_in hf h_left h_match]
  have hderiv := realLaplaceTransform_iteratedDeriv_of_tendsto n
    (fun j ↦ ∫ ω in Ioi (0 : ℝ),
      diffusiveKernel ((n : ℝ) - α) ω * iteratedDeriv j (initDiffusiveState a f_in f ω) 0)
    (fun k hk t ht ↦ differentiableAt_iteratedDeriv_initializedRLIntegral hk hβ0 hβ1 ha ht
      hf_in hf h_left h_match)
    (fun k hk ↦ tendsto_iteratedDeriv_initializedRLIntegral_zero hk.le hβ0 hβ1 ha
      hf_in hf h_left h_match)
    hint
  rw [hderiv]
  have hlap0 : realLaplaceTransform (initializedRLIntegral ((n : ℝ) - α) a f_in f) s =
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω *
          realLaplaceTransform (initDiffusiveState a f_in f ω) s := by
    rw [realLaplaceTransform_congr_Ioi
      (fun t ht ↦ lemma2_init_diffusive_repr_state hβ0 hβ1 ha ht hf_in.continuous.continuousOn
        hf.continuous.continuousOn)]
    exact realLaplaceTransform_diffusiveIntegral hβ0 hβ1 ha hs hf_in.continuous.continuousOn
      hf.continuous (by simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le n))
  rw [hlap0]

/-- Substitution of the diffusive-state Laplace transform and Stieltjes spectral identity into
the arbitrary-order initialized Riemann–Liouville Laplace transform. -/
theorem rl_laplace_eq34 {n : ℕ} {α a C c s : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder n α a f_in f) s =
      s ^ α * realLaplaceTransform f s +
      s ^ n * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) -
      ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) * ∫ ω in Ioi (0 : ℝ),
          diffusiveKernel ((n : ℝ) - α) ω * iteratedDeriv j (initDiffusiveState a f_in f ω) 0 := by
  have hβ0 : 0 < (n : ℝ) - α := by linarith
  have hβ1 : (n : ℝ) - α < 1 := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hf_bound : ∀ t ≥ 0, |f t| ≤ C * Real.exp (c * t) := by
    simpa only [iteratedDeriv_zero] using hbound 0 (Nat.zero_le n)
  rw [rl_laplace_eq33 hα_lo hα_hi ha hs hf_in hf h_left h_match hbound]
  have hint_z0 : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω))
      (Ioi 0) :=
    integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add hβ0 hβ1 ha hs_pos
      hf_in.continuous.continuousOn
  have hint_f : IntegrableOn
      (fun ω : ℝ ↦ (diffusiveKernel ((n : ℝ) - α) ω / (s + ω)) * realLaplaceTransform f s)
      (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).mul_const (realLaplaceTransform f s)
  have hsplit : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω * realLaplaceTransform (initDiffusiveState a f_in f ω) s =
      (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) +
      (∫ ω in Ioi (0 : ℝ),
        (diffusiveKernel ((n : ℝ) - α) ω / (s + ω)) * realLaplaceTransform f s) := by
    rw [← integral_add hint_z0 hint_f]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ ?_
    rw [realLaplaceTransform_initDiffusiveState hs hω hf.continuous hf_bound]
    ring
  rw [hsplit, integral_mul_const, integral_diffusiveKernel_div_add hβ0 hβ1 hs_pos, mul_add,
    ← mul_assoc, pow_mul_rpow_neg_sub hs_pos]
  ring

/-- Combined convergent diffusive integral form of the arbitrary-order initialized
Riemann–Liouville Laplace transform, matching the polynomial $\Delta_1$. -/
theorem rl_laplace_eq35_combined {n : ℕ} {α a C c s : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder n α a f_in f) s =
      s ^ α * realLaplaceTransform f s +
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω *
          ((-ω) ^ n * initDiffusiveState0 a f_in ω / (s + ω) - deltaOne n f ω s) := by
  have hβ0 : 0 < (n : ℝ) - α := by linarith
  have hβ1 : (n : ℝ) - α < 1 := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  rw [rl_laplace_eq34 hα_lo hα_hi ha hs hf_in hf h_left h_match hbound, add_sub_assoc]
  congr 1
  have hint_head : IntegrableOn
      (fun ω : ℝ ↦
        s ^ n * (diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω)))
      (Ioi 0) :=
    (integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add hβ0 hβ1 ha hs_pos
      hf_in.continuous.continuousOn).const_mul (s ^ n)
  have hint_j : ∀ j ∈ Finset.range n, IntegrableOn
      (fun ω : ℝ ↦ s ^ (n - 1 - j) *
        (diffusiveKernel ((n : ℝ) - α) ω *
          iteratedDeriv j (initDiffusiveState a f_in f ω) 0)) (Ioi 0) := by
    intro j hj
    have hjn : j ≤ n := (Finset.mem_range.mp hj).le
    have hbase := integrableOn_diffusiveKernel_mul_initDiffusiveState hβ0 hβ1 ha le_rfl
      (hf_in.continuous_iteratedDeriv j (by exact_mod_cast hjn)).continuousOn
      (hf.continuous_iteratedDeriv j (by exact_mod_cast hjn))
    have hshifted : IntegrableOn
        (fun ω : ℝ ↦ diffusiveKernel ((n : ℝ) - α) ω *
          iteratedDeriv j (initDiffusiveState a f_in f ω) 0) (Ioi 0) :=
      IntegrableOn.congr_fun hbase
        (fun ω _ ↦ by
          rw [iteratedDeriv_initDiffusiveState_eq_shift hjn a ω 0 hf_in hf h_left h_match])
        measurableSet_Ioi
    exact hshifted.const_mul (s ^ (n - 1 - j))
  have hpull_head : s ^ n * (∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) =
      ∫ ω in Ioi (0 : ℝ),
        s ^ n * (diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) :=
    (integral_const_mul _ _).symm
  have hpull_sum : ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) * ∫ ω in Ioi (0 : ℝ),
          diffusiveKernel ((n : ℝ) - α) ω * iteratedDeriv j (initDiffusiveState a f_in f ω) 0 =
      ∫ ω in Ioi (0 : ℝ), ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) *
          (diffusiveKernel ((n : ℝ) - α) ω *
            iteratedDeriv j (initDiffusiveState a f_in f ω) 0) := by
    rw [integral_finsetSum (Finset.range n) hint_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (integral_const_mul _ _).symm
  rw [hpull_head, hpull_sum, ← integral_sub hint_head (integrable_finsetSum _ hint_j)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
  have hsw : s + ω ≠ 0 := by linarith
  have hsum_ode : ∑ j ∈ Finset.range n,
        s ^ (n - 1 - j) *
          (diffusiveKernel ((n : ℝ) - α) ω *
            iteratedDeriv j (initDiffusiveState a f_in f ω) 0) =
      diffusiveKernel ((n : ℝ) - α) ω *
        ∑ j ∈ Finset.range n,
          s ^ (n - 1 - j) *
            ((-ω) ^ j * initDiffusiveState0 a f_in ω +
              ∑ k ∈ Finset.range j, (-ω) ^ (j - 1 - k) * iteratedDeriv k f 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [iteratedDeriv_initDiffusiveState_ode (Finset.mem_range.mp hj).le hf ω 0,
      initDiffusiveState_zero]
    ring
  rw [hsum_ode,
    show s ^ n * (diffusiveKernel ((n : ℝ) - α) ω * initDiffusiveState0 a f_in ω / (s + ω)) =
      diffusiveKernel ((n : ℝ) - α) ω * (s ^ n * (initDiffusiveState0 a f_in ω / (s + ω)))
      by ring,
    ← mul_sub, rl_laplace_pointwise_identity n f hsw]

/-! ### Initialized Caputo Diffusive Model and Laplace Transform -/

/-- Diffusive model of the arbitrary-order initialized Caputo derivative: for
$n - 1 < \alpha < n$, $a \ge 0$, and $t > 0$,
${}_0^C D_t^\alpha f(t) =
\int_0^\infty \mu_{n - \alpha}(\omega) z_C(\omega, t)\,\mathrm{d}\omega$. -/
theorem caputo_diffusive_model_arbitrary {n : ℕ} {α a t : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContinuousOn (iteratedDeriv n f_in) (Icc (-a) 0))
    (hf : ContinuousOn (iteratedDeriv n f) (Icc 0 t)) :
    initializedCaputoDerivOrder n α a f_in f t =
      ∫ ω in Ioi (0 : ℝ), diffusiveKernel ((n : ℝ) - α) ω *
        initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω t := by
  rw [initializedCaputoDerivOrder_def]
  exact lemma2_init_diffusive_repr_state (by linarith) (by linarith) ha ht hf_in hf

/-- Laplace transform of the arbitrary-order Caputo frequency-distributed state after $n$-fold
integration by parts of its distributed initial condition, cancelling the $(n - 1)$-st boundary
derivative term. -/
theorem caputo_laplace_eq41 {n : ℕ} {a C c s ω : ℝ}
    (hs : max c 0 < s) (hω : 0 < ω) {f_in f : ℝ → ℝ}
    (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω) s =
      (s ^ n * realLaplaceTransform f s +
        (∑ k ∈ Finset.range (n - 1),
          ((-ω) ^ (n - 1 - k) - s ^ (n - 1 - k)) * iteratedDeriv k f 0) +
        (-ω) ^ n * initDiffusiveState0 a f_in ω) / (s + ω) := by
  rw [realLaplaceTransform_caputoDiffusiveState hs hω hf hbound,
    initDiffusiveState0_iteratedDeriv_ibp le_rfl a ω hf_in h_left h_match]
  congr 1
  have hdiff : (∑ k ∈ Finset.range n, (-ω) ^ (n - 1 - k) * iteratedDeriv k f 0) -
        (∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0) =
      ∑ k ∈ Finset.range (n - 1),
        ((-ω) ^ (n - 1 - k) - s ^ (n - 1 - k)) * iteratedDeriv k f 0 := by
    rw [← Finset.sum_sub_distrib]
    have hcomb : ∑ k ∈ Finset.range n,
          ((-ω) ^ (n - 1 - k) * iteratedDeriv k f 0 - s ^ (n - 1 - k) * iteratedDeriv k f 0) =
        ∑ k ∈ Finset.range n, ((-ω) ^ (n - 1 - k) - s ^ (n - 1 - k)) * iteratedDeriv k f 0 :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb]
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, pow_zero,
        sub_self, zero_mul, add_zero]
  linarith

/-- Combined convergent diffusive integral form of the arbitrary-order initialized Caputo
Laplace transform, matching the rational expression $\Delta_2$. -/
theorem caputo_laplace_eq42_combined {n : ℕ} {α a C c s : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedCaputoDerivOrder n α a f_in f) s =
      s ^ α * realLaplaceTransform f s +
      ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω *
          ((-ω) ^ n * initDiffusiveState0 a f_in ω / (s + ω) - deltaTwo n f ω s) := by
  have hβ0 : 0 < (n : ℝ) - α := by linarith
  have hβ1 : (n : ℝ) - α < 1 := by linarith
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  have hf_in_n : ContinuousOn (iteratedDeriv n f_in) (Icc (-a) 0) :=
    (hf_in.continuous_iteratedDeriv n le_rfl).continuousOn
  have hf_n : Continuous (iteratedDeriv n f) := hf.continuous_iteratedDeriv n le_rfl
  rw [realLaplaceTransform_congr_Ioi
      (fun t ht ↦ caputo_diffusive_model_arbitrary hα_lo hα_hi ha ht hf_in_n hf_n.continuousOn),
    realLaplaceTransform_diffusiveIntegral hβ0 hβ1 ha hs hf_in_n hf_n (hbound n le_rfl)]
  have hpt : ∀ ω > 0,
      diffusiveKernel ((n : ℝ) - α) ω *
          realLaplaceTransform
            (initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω) s =
        (s ^ n * realLaplaceTransform f s) * (diffusiveKernel ((n : ℝ) - α) ω / (s + ω)) +
        diffusiveKernel ((n : ℝ) - α) ω *
          ((-ω) ^ n * initDiffusiveState0 a f_in ω / (s + ω) - deltaTwo n f ω s) := by
    intro ω hω
    rw [caputo_laplace_eq41 hs hω hf_in hf h_left h_match hbound, deltaTwo_def]
    have hdelta : ∑ k ∈ Finset.range (n - 1),
          ((s ^ (n - 1 - k) - (-ω) ^ (n - 1 - k)) / (s + ω)) * iteratedDeriv k f 0 =
        -(∑ k ∈ Finset.range (n - 1),
          ((-ω) ^ (n - 1 - k) - s ^ (n - 1 - k)) * iteratedDeriv k f 0) / (s + ω) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hdelta]
    ring
  have hint_lead : IntegrableOn
      (fun ω : ℝ ↦ (s ^ n * realLaplaceTransform f s) *
        (diffusiveKernel ((n : ℝ) - α) ω / (s + ω))) (Ioi 0) :=
    (integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).const_mul _
  have hint_rem : IntegrableOn
      (fun ω : ℝ ↦ diffusiveKernel ((n : ℝ) - α) ω *
        ((-ω) ^ n * initDiffusiveState0 a f_in ω / (s + ω) - deltaTwo n f ω s)) (Ioi 0) := by
    have hdom : IntegrableOn
        (fun ω : ℝ ↦
          diffusiveKernel ((n : ℝ) - α) ω *
            initDiffusiveState0 a (iteratedDeriv n f_in) ω / (s + ω) -
          (∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0) *
            (diffusiveKernel ((n : ℝ) - α) ω / (s + ω))) (Ioi 0) :=
      (integrableOn_diffusiveKernel_mul_initDiffusiveState0_div_add hβ0 hβ1 ha hs_pos hf_in_n).sub
        ((integrableOn_diffusiveKernel_div_add hβ0 hβ1 hs_pos).const_mul _)
    refine IntegrableOn.congr_fun hdom (fun ω (hω : 0 < ω) ↦ ?_) measurableSet_Ioi
    have h1 := hpt ω hω
    have h2 : diffusiveKernel ((n : ℝ) - α) ω *
          realLaplaceTransform
            (initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω) s =
        (s ^ n * realLaplaceTransform f s) * (diffusiveKernel ((n : ℝ) - α) ω / (s + ω)) +
        (diffusiveKernel ((n : ℝ) - α) ω *
          initDiffusiveState0 a (iteratedDeriv n f_in) ω / (s + ω) -
        (∑ k ∈ Finset.range n, s ^ (n - 1 - k) * iteratedDeriv k f 0) *
          (diffusiveKernel ((n : ℝ) - α) ω / (s + ω))) := by
      rw [realLaplaceTransform_caputoDiffusiveState hs hω hf hbound]
      ring
    linarith
  have hsplit : ∫ ω in Ioi (0 : ℝ),
        diffusiveKernel ((n : ℝ) - α) ω *
          realLaplaceTransform
            (initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω) s =
      (∫ ω in Ioi (0 : ℝ),
        (s ^ n * realLaplaceTransform f s) * (diffusiveKernel ((n : ℝ) - α) ω / (s + ω))) +
      (∫ ω in Ioi (0 : ℝ), diffusiveKernel ((n : ℝ) - α) ω *
        ((-ω) ^ n * initDiffusiveState0 a f_in ω / (s + ω) - deltaTwo n f ω s)) := by
    rw [← integral_add hint_lead hint_rem]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω hω ↦ hpt ω hω
  rw [hsplit, integral_const_mul, integral_diffusiveKernel_div_add hβ0 hβ1 hs_pos,
    mul_right_comm, pow_mul_rpow_neg_sub hs_pos]

/-! ### Arbitrary-Order Equivalence Theorem and Canonical Carrier Corollaries -/

/-- Equality of the real Laplace transforms of the arbitrary-order initialized Riemann–Liouville
and Caputo derivatives for all $s > \max(c, 0)$. -/
theorem laplace_initializedRLDerivOrder_eq_caputo {n : ℕ} {α a C c s : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (hs : max c 0 < s)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    realLaplaceTransform (initializedRLDerivOrder n α a f_in f) s =
      realLaplaceTransform (initializedCaputoDerivOrder n α a f_in f) s := by
  have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right c 0) hs
  rw [rl_laplace_eq35_combined hα_lo hα_hi ha hs hf_in hf h_left h_match hbound,
    caputo_laplace_eq42_combined hα_lo hα_hi ha hs hf_in hf h_left h_match hbound]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ ?_
  rw [deltaOne_eq_deltaTwo n f (by linarith)]

/-- Equivalence of the initialized Riemann–Liouville derivative and the initialized Caputo
derivative for arbitrary order $n - 1 < \alpha < n$, deduced by Lerch uniqueness of the real
Laplace transform from `laplace_initializedRLDerivOrder_eq_caputo`. -/
theorem initializedRLDerivOrder_eq_initializedCaputoDerivOrder {n : ℕ} {α a C c : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ t ≥ 0, |iteratedDeriv k f t| ≤ C * Real.exp (c * t)) :
    ∀ t > 0, initializedRLDerivOrder n α a f_in f t =
      initializedCaputoDerivOrder n α a f_in f t := by
  have hβ0 : 0 < (n : ℝ) - α := by linarith
  have hβ1 : (n : ℝ) - α < 1 := by linarith
  have hf_in_n : ContinuousOn (iteratedDeriv n f_in) (Icc (-a) 0) :=
    (hf_in.continuous_iteratedDeriv n le_rfl).continuousOn
  have hf_n : Continuous (iteratedDeriv n f) := hf.continuous_iteratedDeriv n le_rfl
  let s₀ : ℝ := max c 0 + 1
  have hs₀ : max c 0 < s₀ := by dsimp [s₀]; linarith
  have hcont_diff : ContinuousOn
      (fun t : ℝ ↦ ∫ ω in Ioi (0 : ℝ), diffusiveKernel ((n : ℝ) - α) ω *
        initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω t) (Ioi 0) :=
    (continuousOn_diffusiveIntegral hβ0 hβ1 ha hf_in_n hf_n).mono Ioi_subset_Ici_self
  have hint_diff : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) *
        ∫ ω in Ioi (0 : ℝ), diffusiveKernel ((n : ℝ) - α) ω *
          initDiffusiveState a (iteratedDeriv n f_in) (iteratedDeriv n f) ω t) (Ioi 0) :=
    integrableOn_exp_neg_mul_diffusiveIntegral hβ0 hβ1 ha hs₀ hf_in_n hf_n (hbound n le_rfl)
  have hrl_cont : ContinuousOn (initializedRLDerivOrder n α a f_in f) (Ioi 0) :=
    hcont_diff.congr fun t ht ↦ by
      rw [initializedRLDerivOrder_def]
      exact iteratedDeriv_initializedRLIntegral_eq_diffusive le_rfl hβ0 hβ1 ha ht hf_in hf
        h_left h_match
  have hcap_cont : ContinuousOn (initializedCaputoDerivOrder n α a f_in f) (Ioi 0) :=
    hcont_diff.congr fun t ht ↦
      caputo_diffusive_model_arbitrary hα_lo hα_hi ha ht hf_in_n hf_n.continuousOn
  have hrl_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * initializedRLDerivOrder n α a f_in f t) (Ioi 0) :=
    IntegrableOn.congr_fun hint_diff
      (fun t ht ↦ by
        rw [initializedRLDerivOrder_def,
          iteratedDeriv_initializedRLIntegral_eq_diffusive le_rfl hβ0 hβ1 ha ht hf_in hf
            h_left h_match])
      measurableSet_Ioi
  have hcap_int : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-s₀ * t) * initializedCaputoDerivOrder n α a f_in f t) (Ioi 0) :=
    IntegrableOn.congr_fun hint_diff
      (fun t ht ↦ by
        rw [caputo_diffusive_model_arbitrary hα_lo hα_hi ha ht hf_in_n hf_n.continuousOn])
      measurableSet_Ioi
  have heq := eqOn_of_realLaplaceTransform_eq hrl_cont hcap_cont hrl_int hcap_int
    (fun s hs ↦ laplace_initializedRLDerivOrder_eq_caputo hα_lo hα_hi ha (lt_of_lt_of_le hs₀ hs)
      hf_in hf h_left h_match hbound)
  exact fun t ht ↦ heq ht

/-- Canonical-carrier corollary: under the arbitrary-order matching and exponential growth
conditions, the canonical left-sided `MeasureTheory.riemannLiouvilleDerivOrder` and
`MeasureTheory.caputoDerivOrder` of `compositeHistory a f_in f` anchored at $-a$ agree for all
$t > 0$. -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite {n : ℕ} {α a C c t : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0)
    (hbound : ∀ k ≤ n, ∀ τ ≥ 0, |iteratedDeriv k f τ| ≤ C * Real.exp (c * τ)) :
    riemannLiouvilleDerivOrder n α (-a) (compositeHistory a f_in f) t =
      caputoDerivOrder n α (-a) (compositeHistory a f_in f) t := by
  rw [← initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite hα_hi ha ht
      hf_in.continuous.continuousOn hf.continuous.continuousOn,
    ← initializedCaputoDerivOrder_eq_caputoDerivOrder_composite hα_hi ha ht
      (hf_in.continuous_iteratedDeriv n le_rfl).continuousOn
      (hf.continuous_iteratedDeriv n le_rfl).continuousOn]
  exact initializedRLDerivOrder_eq_initializedCaputoDerivOrder hα_lo hα_hi ha hf_in hf
    h_left h_match hbound t ht

/-- Pointwise equivalence of the arbitrary-order initialized Riemann–Liouville and Caputo
derivatives without an exponential growth hypothesis, obtained directly by differentiating under
the diffusive integral sign. -/
theorem initializedRLDerivOrder_eq_initializedCaputoDerivOrder_of_contDiff {n : ℕ} {α a : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0) :
    ∀ t > 0, initializedRLDerivOrder n α a f_in f t =
      initializedCaputoDerivOrder n α a f_in f t := by
  intro t ht
  rw [initializedRLDerivOrder_def,
    iteratedDeriv_initializedRLIntegral_eq_diffusive le_rfl (by linarith) (by linarith) ha ht
      hf_in hf h_left h_match,
    ← caputo_diffusive_model_arbitrary hα_lo hα_hi ha ht
      (hf_in.continuous_iteratedDeriv n le_rfl).continuousOn
      (hf.continuous_iteratedDeriv n le_rfl).continuousOn]

/-- Canonical-carrier equivalence of left-sided `MeasureTheory.riemannLiouvilleDerivOrder` and
`MeasureTheory.caputoDerivOrder` on `compositeHistory a f_in f` without an exponential growth
hypothesis. -/
theorem riemannLiouvilleDerivOrder_eq_caputoDerivOrder_composite_of_contDiff {n : ℕ} {α a t : ℝ}
    (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t)
    {f_in f : ℝ → ℝ} (hf_in : ContDiff ℝ n f_in) (hf : ContDiff ℝ n f)
    (h_left : ∀ k < n, iteratedDeriv k f_in (-a) = 0)
    (h_match : ∀ k < n, iteratedDeriv k f_in 0 = iteratedDeriv k f 0) :
    riemannLiouvilleDerivOrder n α (-a) (compositeHistory a f_in f) t =
      caputoDerivOrder n α (-a) (compositeHistory a f_in f) t := by
  rw [← initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite hα_hi ha ht
      hf_in.continuous.continuousOn hf.continuous.continuousOn,
    ← initializedCaputoDerivOrder_eq_caputoDerivOrder_composite hα_hi ha ht
      (hf_in.continuous_iteratedDeriv n le_rfl).continuousOn
      (hf.continuous_iteratedDeriv n le_rfl).continuousOn]
  exact initializedRLDerivOrder_eq_initializedCaputoDerivOrder_of_contDiff hα_lo hα_hi ha
    hf_in hf h_left h_match t ht

/-- Exact boundary-defect formula when $f_{\mathrm{in}} = f \in C^n(\mathbb{R})$ without assuming
vanishing boundary derivatives at $-a$: the difference between the initialized Riemann–Liouville
and Caputo derivatives is the canonical power-law boundary defect at $-a$. -/
theorem initializedRLDerivOrder_eq_caputo_add_boundary_defect_same {n : ℕ} (hn : 1 ≤ n)
    {α a t : ℝ} (hα_lo : (n : ℝ) - 1 < α) (hα_hi : α < (n : ℝ)) (ha : 0 ≤ a) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : ContDiff ℝ n f) :
    initializedRLDerivOrder n α a f f t =
      initializedCaputoDerivOrder n α a f f t +
        ∑ k ∈ Finset.range n,
          (t + a) ^ ((k : ℝ) - α) / Real.Gamma ((k : ℝ) + 1 - α) * iteratedDeriv k f (-a) := by
  have hcomp : ∀ τ, -a < τ → compositeHistory a f f τ = f τ := fun τ hτ ↦ by
    rw [compositeHistory_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hτ.le), ite_self]
  rw [initializedRLDerivOrder_eq_riemannLiouvilleDerivOrder_composite hα_hi ha ht
      hf.continuous.continuousOn hf.continuous.continuousOn,
    initializedCaputoDerivOrder_eq_caputoDerivOrder_composite hα_hi ha ht
      (hf.continuous_iteratedDeriv n le_rfl).continuousOn
      (hf.continuous_iteratedDeriv n le_rfl).continuousOn,
    riemannLiouvilleDerivOrder_congr (b := t + 1) ⟨by linarith, by linarith⟩
      (fun τ hτ ↦ hcomp τ hτ.1),
    caputoDerivOrder_congr (fun τ hτ ↦ hcomp τ hτ.1),
    riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hα_lo hα_hi (by linarith) hf]
  simp only [sub_neg_eq_add, smul_eq_mul]

end Papers.arxiv_1811_11537
