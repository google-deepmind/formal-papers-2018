module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Moser, "Jacob's ladders and new
   synergetic formula generating infinite set of $\zeta$-cooperative three-parametric
   invariants", arXiv:1810.01697 (v1), https://arxiv.org/abs/1810.01697. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.CriticalLineMoments.ZetaFactorization
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Core Definitions, Normalization Asymptotics, and Disconnected Sets

This module defines Moser's normalization factor $\omega(t)$ and $\tilde{Z}^2(t)$ from
eq. `(1.3)`, the weight families $f_1(t) = \sin^2 t$, $f_2(t) = \cos^2 t$, and
$\bar{f}_\Delta(t) = (t - \pi L)^\Delta$, the associated critical-line factorization points
$\alpha_r^{1, k_1}, \alpha_r^{2, k_2}, \alpha_r^{\Delta, k}, \beta_r^k$, and the disconnected set
$\Delta(\pi L, U, \bar{k})$ of eq. `(1.5)`. It derives the `(1.3)` asymptotic
$\omega(t) = \{1 + \mathcal{O}(\log\log t / \log t)\}\log t$ and establishes the component
separation and prime-counting asymptotics `(1.5)`–`(1.6)`.

## Main declarations

- `Papers.arxiv_1810_01697.omega`, `Papers.arxiv_1810_01697.tildeZ`,
  `Papers.arxiv_1810_01697.tildeZSq`: Moser's $\omega(t)$, $\tilde{Z}(t)$, and $\tilde{Z}^2(t)$.
- `Papers.arxiv_1810_01697.sinSqWeight`, `Papers.arxiv_1810_01697.cosSqWeight`,
  `Papers.arxiv_1810_01697.shiftedPowWeight`: the generating weights `(2.1)`, `(2.5)`, `(3.1)`.
- `Papers.arxiv_1810_01697.alpha1`, `Papers.arxiv_1810_01697.alpha2`,
  `Papers.arxiv_1810_01697.alphaPow`, `Papers.arxiv_1810_01697.betaPt`: factorization nodes.
- `Papers.arxiv_1810_01697.disconnectedComponent`, `Papers.arxiv_1810_01697.disconnectedSet`:
  the disconnected union $\Delta(\pi L, U, \bar{k})$ of eq. `(1.5)`.
- `Papers.arxiv_1810_01697.omega_asymptotic_logLog`: asymptotic `(1.3)` for $\omega(t)$.
- `Papers.arxiv_1810_01697.disconnectedSet_gap_isEquivalent_primeCounting`,
  `Papers.arxiv_1810_01697.disconnectedSet_gap_isEquivalent_div_log`,
  `Papers.arxiv_1810_01697.tendsto_disconnectedSet_gap_atTop`: eq. `(1.6)`.

## Source correspondence

- `main.tex` (`arXiv:1810.01697v1`, eqs. `(1.3)`, `(1.5)`, `(1.6)`, `(2.1)`, `(2.4)`, `(2.5)`,
  `(2.8)`, `(3.1)`, `(3.4)`).

## Formalization notes

None in the definitions and `(1.3)`–`(1.6)` infrastructure; statement discrepancies for `(1.1)`,
`(1.7)`, `(2.6)`, `(5.4)`, and `(6.1)` are handled in later modules and `README.md`
(`## Formalization Notes`).
-/

public section

open Asymptotics Complex Filter MeasureTheory Real RiemannZeta Set Topology

namespace Papers.arxiv_1810_01697

/-! ### 1. Core Definitions and API Lemmas -/

/-- Moser's logarithmic normalization factor
$\omega_\mu(t) = 2 F_\mu'(2 \varphi_1(t))$ appearing in $\varphi_1'(t) = \tilde{Z}_\mu^2(t)$
and eq. `(1.3)`. -/
noncomputable def omega (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * deriv (zetaCutoffLaplace μ) (2 * jacobsLadder μ t)

/-- Definitional expansion of `omega`. -/
theorem omega_def (μ : ℝ → ℝ) (t : ℝ) :
    omega μ t = 2 * deriv (zetaCutoffLaplace μ) (2 * jacobsLadder μ t) := by
  rfl

/-- Pointwise evaluation of `omega`. -/
@[simp]
theorem omega_apply (μ : ℝ → ℝ) (t : ℝ) :
    omega μ t = 2 * deriv (zetaCutoffLaplace μ) (2 * jacobsLadder μ t) := by
  rfl

/-- Moser's normalized Hardy function $\tilde{Z}_\mu(t) = Z(t) / \sqrt{\omega_\mu(t)}$. -/
noncomputable def tildeZ (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  hardyZ t / Real.sqrt (omega μ t)

/-- Definitional expansion of `tildeZ`. -/
theorem tildeZ_def (μ : ℝ → ℝ) (t : ℝ) :
    tildeZ μ t = hardyZ t / Real.sqrt (omega μ t) := by
  rfl

/-- Pointwise evaluation of `tildeZ`. -/
@[simp]
theorem tildeZ_apply (μ : ℝ → ℝ) (t : ℝ) :
    tildeZ μ t = hardyZ t / Real.sqrt (omega μ t) := by
  rfl

/-- Moser's normalized critical-line square
$\tilde{Z}_\mu^2(t) = \lvert \zeta(1/2 + it) \rvert^2 / \omega_\mu(t)$ of eq. `(1.3)`. -/
noncomputable def tildeZSq (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / omega μ t

/-- Definitional expansion of `tildeZSq`. -/
theorem tildeZSq_def (μ : ℝ → ℝ) (t : ℝ) :
    tildeZSq μ t = ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / omega μ t := by
  rfl

/-- Pointwise evaluation of `tildeZSq`. -/
@[simp]
theorem tildeZSq_apply (μ : ℝ → ℝ) (t : ℝ) :
    tildeZSq μ t = ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 / omega μ t := by
  rfl

/-- Compatibility between `tildeZSq` and `(tildeZ) ^ 2` whenever `0 < omega μ t`. -/
theorem tildeZSq_eq_tildeZ_sq {μ : ℝ → ℝ} {t : ℝ} (hω : 0 < omega μ t) :
    tildeZSq μ t = (tildeZ μ t) ^ 2 := by
  rw [tildeZSq_apply, tildeZ_apply, div_pow, Real.sq_sqrt hω.le,
    norm_riemannZeta_half_add_mul_I_sq_eq_hardyZ_sq]

/-- Compatibility between `tildeZSq` and `|tildeZ| ^ 2` whenever `0 < omega μ t`. -/
theorem tildeZSq_eq_abs_tildeZ_sq {μ : ℝ → ℝ} {t : ℝ} (hω : 0 < omega μ t) :
    tildeZSq μ t = |tildeZ μ t| ^ 2 := by
  rw [sq_abs, tildeZSq_eq_tildeZ_sq hω]

/-- Nonnegativity of `tildeZSq` whenever `0 ≤ omega μ t`. -/
theorem tildeZSq_nonneg {μ : ℝ → ℝ} {t : ℝ} (hω : 0 ≤ omega μ t) :
    0 ≤ tildeZSq μ t := by
  rw [tildeZSq_apply]
  exact div_nonneg (sq_nonneg _) hω

/-- Weight function $f_1(t) = \sin^2 t$ of eq. `(2.1)`. -/
noncomputable def sinSqWeight (t : ℝ) : ℝ :=
  (Real.sin t) ^ 2

/-- Definitional expansion of `sinSqWeight`. -/
theorem sinSqWeight_def : sinSqWeight = fun t : ℝ ↦ (Real.sin t) ^ 2 := by
  rfl

/-- Pointwise evaluation of `sinSqWeight`. -/
@[simp]
theorem sinSqWeight_apply (t : ℝ) : sinSqWeight t = (Real.sin t) ^ 2 := by
  rfl

/-- Weight function $f_2(t) = \cos^2 t$ of eq. `(2.5)`. -/
noncomputable def cosSqWeight (t : ℝ) : ℝ :=
  (Real.cos t) ^ 2

/-- Definitional expansion of `cosSqWeight`. -/
theorem cosSqWeight_def : cosSqWeight = fun t : ℝ ↦ (Real.cos t) ^ 2 := by
  rfl

/-- Pointwise evaluation of `cosSqWeight`. -/
@[simp]
theorem cosSqWeight_apply (t : ℝ) : cosSqWeight t = (Real.cos t) ^ 2 := by
  rfl

/-- Shifted power weight $\bar{f}_\Delta(t) = (t - T)^\Delta$ of eq. `(3.1)`. -/
noncomputable def shiftedPowWeight (T Δ t : ℝ) : ℝ :=
  (t - T) ^ Δ

/-- Definitional expansion of `shiftedPowWeight`. -/
theorem shiftedPowWeight_def (T Δ : ℝ) :
    shiftedPowWeight T Δ = fun t : ℝ ↦ (t - T) ^ Δ := by
  rfl

/-- Pointwise evaluation of `shiftedPowWeight`. -/
@[simp]
theorem shiftedPowWeight_apply (T Δ t : ℝ) :
    shiftedPowWeight T Δ t = (t - T) ^ Δ := by
  rfl

/-- Numerator point $\alpha_r^{1, k_1} = \alpha_r(U, \pi L, k_1; \sin^2)$ of eq. `(2.4)`. -/
noncomputable def alpha1 (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) : ℝ :=
  zetaFactorizationAlpha μ U (Real.pi * L) k r sinSqWeight

/-- Definitional expansion of `alpha1`. -/
theorem alpha1_def (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) :
    alpha1 μ U L k r = zetaFactorizationAlpha μ U (Real.pi * L) k r sinSqWeight := by
  rfl

/-- Pointwise evaluation of `alpha1`. -/
@[simp]
theorem alpha1_apply (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) :
    alpha1 μ U L k r = zetaFactorizationAlpha μ U (Real.pi * L) k r sinSqWeight := by
  rfl

/-- Numerator point $\alpha_r^{2, k_2} = \alpha_r(U, \pi L, k_2; \cos^2)$ of eq. `(2.8)`. -/
noncomputable def alpha2 (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) : ℝ :=
  zetaFactorizationAlpha μ U (Real.pi * L) k r cosSqWeight

/-- Definitional expansion of `alpha2`. -/
theorem alpha2_def (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) :
    alpha2 μ U L k r = zetaFactorizationAlpha μ U (Real.pi * L) k r cosSqWeight := by
  rfl

/-- Pointwise evaluation of `alpha2`. -/
@[simp]
theorem alpha2_apply (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) :
    alpha2 μ U L k r = zetaFactorizationAlpha μ U (Real.pi * L) k r cosSqWeight := by
  rfl

/-- Numerator point $\alpha_r^{\Delta, k} = \alpha_r(U, \pi L, k; \bar{f}_\Delta)$ of eq. `(3.4)`.
-/
noncomputable def alphaPow (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) (Δ : ℝ) : ℝ :=
  zetaFactorizationAlpha μ U (Real.pi * L) k r (shiftedPowWeight (Real.pi * L) Δ)

/-- Definitional expansion of `alphaPow`. -/
theorem alphaPow_def (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) (Δ : ℝ) :
    alphaPow μ U L k r Δ =
      zetaFactorizationAlpha μ U (Real.pi * L) k r (shiftedPowWeight (Real.pi * L) Δ) := by
  rfl

/-- Pointwise evaluation of `alphaPow`. -/
@[simp]
theorem alphaPow_apply (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) (Δ : ℝ) :
    alphaPow μ U L k r Δ =
      zetaFactorizationAlpha μ U (Real.pi * L) k r (shiftedPowWeight (Real.pi * L) Δ) := by
  rfl

/-- Common denominator point $\beta_r^k = \beta_r(U, \pi L, k)$ of eqs. `(2.4)`, `(2.8)`, `(3.4)`.
-/
noncomputable def betaPt (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) : ℝ :=
  zetaFactorizationBeta μ U (Real.pi * L) k r

/-- Definitional expansion of `betaPt`. -/
theorem betaPt_def (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) :
    betaPt μ U L k r = zetaFactorizationBeta μ U (Real.pi * L) k r := by
  rfl

/-- Pointwise evaluation of `betaPt`. -/
@[simp]
theorem betaPt_apply (μ : ℝ → ℝ) (U : ℝ) (L k r : ℕ) :
    betaPt μ U L k r = zetaFactorizationBeta μ U (Real.pi * L) k r := by
  rfl

/-- The $r$-th reverse-iterated interval
$[\overset{r}{\wideparen{\pi L}}, \overset{r}{\wideparen{\pi L + U}}]$ in eq. `(1.5)`. -/
noncomputable def disconnectedComponent (μ : ℝ → ℝ) (L : ℕ) (U : ℝ) (r : ℕ) : Set ℝ :=
  Set.Icc (jacobsLadderRevIter μ r (Real.pi * L)) (jacobsLadderRevIter μ r (Real.pi * L + U))

/-- Definitional expansion of `disconnectedComponent`. -/
theorem disconnectedComponent_def (μ : ℝ → ℝ) (L : ℕ) (U : ℝ) (r : ℕ) :
    disconnectedComponent μ L U r =
      Set.Icc (jacobsLadderRevIter μ r (Real.pi * L))
        (jacobsLadderRevIter μ r (Real.pi * L + U)) := by
  rfl

/-- The $\zeta$-disconnected union $\Delta(\pi L, U, \bar{k})$ of eq. `(1.5)`. -/
noncomputable def disconnectedSet (μ : ℝ → ℝ) (L : ℕ) (U : ℝ) (kBar : ℕ) : Set ℝ :=
  ⋃ r ∈ Finset.range (kBar + 1), disconnectedComponent μ L U r

/-- Definitional expansion of `disconnectedSet`. -/
theorem disconnectedSet_def (μ : ℝ → ℝ) (L : ℕ) (U : ℝ) (kBar : ℕ) :
    disconnectedSet μ L U kBar =
      ⋃ r ∈ Finset.range (kBar + 1), disconnectedComponent μ L U r := by
  rfl

/-- Membership in `disconnectedSet`. -/
@[simp]
theorem mem_disconnectedSet {μ : ℝ → ℝ} {L : ℕ} {U : ℝ} {kBar : ℕ} {x : ℝ} :
    x ∈ disconnectedSet μ L U kBar ↔
      ∃ r : ℕ, r ≤ kBar ∧ x ∈ disconnectedComponent μ L U r := by
  simp only [disconnectedSet_def, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]

/-! ### 2. Asymptotics of $\omega(t)$ in Eq. (1.3) -/

/-- Bounded remainder $\omega_\mu(t) - \log t = \mathcal{O}(1)$ as $t \to \infty$. -/
theorem omega_sub_log_isBigO_one {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    (fun t : ℝ ↦ omega μ t - Real.log t) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  have h2phi : Tendsto (fun t : ℝ ↦ 2 * jacobsLadder μ t) atTop atTop :=
    (tendsto_jacobsLadder_atTop hμ).const_mul_atTop two_pos
  have hderiv := (two_mul_deriv_zetaCutoffLaplace_sub_log_isBigO_one hμ).comp_tendsto h2phi
  have hderiv' : (fun t : ℝ ↦ omega μ t - Real.log (jacobsLadder μ t)) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
    refine hderiv.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards with t
    dsimp only [Function.comp_apply]
    rw [omega_apply, mul_div_cancel_left₀ _ two_ne_zero]
  have hlog : (fun t : ℝ ↦ Real.log (jacobsLadder μ t) - Real.log t) =O[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
    have hbd := (jacobsLadder_isEquivalent_id hμ).isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log 2, ?_⟩
    filter_upwards [hbd, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
    rw [Real.norm_eq_abs, id_eq, Real.norm_of_nonneg ht_pos.le] at ht
    dsimp only [Pi.sub_apply, id_eq] at ht
    have hlo : (1 / 2 : ℝ) * t ≤ jacobsLadder μ t := by linarith [(abs_le.mp ht).1]
    have hhi : jacobsLadder μ t ≤ (3 / 2 : ℝ) * t := by linarith [(abs_le.mp ht).2]
    have hφ_pos : 0 < jacobsLadder μ t := by linarith
    have h1 : Real.log t - Real.log 2 ≤ Real.log (jacobsLadder μ t) := by
      have h := Real.log_le_log (by positivity) hlo
      rwa [Real.log_mul (by positivity) ht_pos.ne', one_div, Real.log_inv,
        neg_add_eq_sub] at h
    have h2 : Real.log (jacobsLadder μ t) ≤ Real.log t + Real.log 2 := by
      have h := Real.log_le_log hφ_pos (by linarith : jacobsLadder μ t ≤ 2 * t)
      rwa [Real.log_mul two_ne_zero ht_pos.ne', add_comm] at h
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  refine (hderiv'.add hlog).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards with t
  ring

/-- First-order equivalence $\omega_\mu(t) \sim \log t$ as $t \to \infty$. -/
theorem omega_isEquivalent_log {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    omega μ ~[atTop] Real.log := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] Real.log :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop))
  exact (omega_sub_log_isBigO_one hμ).trans_isLittleO h1

/-- Eventual strict positivity of $\omega_\mu(t)$ as $t \to \infty$. -/
theorem eventually_omega_pos {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    ∀ᶠ t : ℝ in atTop, 0 < omega μ t := by
  have htend : Tendsto (omega μ) atTop atTop :=
    (omega_isEquivalent_log hμ).symm.tendsto_atTop Real.tendsto_log_atTop
  exact htend.eventually_gt_atTop 0

/-- Asymptotic expansion `(1.3)`:
$\omega_\mu(t) = \left\{1 + \mathcal{O}\left(\frac{\log\log t}{\log t}\right)\right\} \log t$. -/
theorem omega_asymptotic_logLog {μ : ℝ → ℝ} (hμ : IsAdmissibleLadderCutoff μ) :
    ∃ η : ℝ → ℝ,
      (η =O[atTop] fun t : ℝ ↦ Real.log (Real.log t) / Real.log t) ∧
      ∀ᶠ t : ℝ in atTop, omega μ t = (1 + η t) * Real.log t := by
  let η : ℝ → ℝ := fun t ↦ omega μ t / Real.log t - 1
  refine ⟨η, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := (omega_sub_log_isBigO_one hμ).bound
    rw [Asymptotics.isBigO_iff]
    refine ⟨max C 0, ?_⟩
    filter_upwards [hC, eventually_ge_atTop (Real.exp (Real.exp 1))] with t ht htexp
    have hlog_ge : Real.exp 1 ≤ Real.log t := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_le_log (Real.exp_pos _) htexp
    have hlog_pos : 0 < Real.log t := (Real.exp_pos 1).trans_le hlog_ge
    have hloglog : 1 ≤ Real.log (Real.log t) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hlog_ge
    rw [Real.norm_eq_abs, norm_one, mul_one] at ht
    have hη : |η t| ≤ max C 0 / Real.log t := by
      dsimp only [η]
      rw [div_sub_one hlog_pos.ne', abs_div, abs_of_pos hlog_pos]
      exact div_le_div_of_nonneg_right (ht.trans (le_max_left C 0)) hlog_pos.le
    have hmul : max C 0 / Real.log t ≤ max C 0 * (Real.log (Real.log t) / Real.log t) := by
      have h1 := mul_le_mul_of_nonneg_left hloglog
        (div_nonneg (le_max_right C 0) hlog_pos.le)
      calc
        max C 0 / Real.log t = (max C 0 / Real.log t) * 1 := (mul_one _).symm
        _ ≤ (max C 0 / Real.log t) * Real.log (Real.log t) := h1
        _ = max C 0 * (Real.log (Real.log t) / Real.log t) := by ring
    rw [Real.norm_eq_abs,
      Real.norm_of_nonneg (div_nonneg (zero_le_one.trans hloglog) hlog_pos.le)]
    exact hη.trans hmul
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with t hlog
    dsimp only [η]
    field_simp [hlog.ne']
    ring

/-! ### 3. Disconnected Set Separation and Asymptotics in Eq. (1.6) -/

/-- Divergence $x / \log x \to \infty$ as $x \to \infty$. -/
theorem tendsto_div_log_atTop :
    Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ ↦ (Real.log x / x)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h1, ?_⟩
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx))
  exact hinv.congr' (by filter_upwards with x; simp)

/-- Exact set-distance identity between consecutive components of $\Delta(\pi L, U, \bar{k})$
whenever $\overset{r}{\wideparen{\pi L}} \le \overset{r}{\wideparen{\pi L + U}} <
\overset{r+1}{\wideparen{\pi L}} \le \overset{r+1}{\wideparen{\pi L + U}}$:
$$\rho\left([\overset{r}{\wideparen{\pi L}}, \overset{r}{\wideparen{\pi L + U}}];
  [\overset{r+1}{\wideparen{\pi L}}, \overset{r+1}{\wideparen{\pi L + U}}]\right)
  = \overset{r+1}{\wideparen{\pi L}} - \overset{r}{\wideparen{\pi L + U}}.$$ -/
theorem disconnectedComponent_gap_eq_sInf {μ : ℝ → ℝ} {L r : ℕ} {U : ℝ}
    (hle₁ : jacobsLadderRevIter μ r (Real.pi * L) ≤ jacobsLadderRevIter μ r (Real.pi * L + U))
    (hgap : jacobsLadderRevIter μ r (Real.pi * L + U) <
      jacobsLadderRevIter μ (r + 1) (Real.pi * L))
    (hle₂ : jacobsLadderRevIter μ (r + 1) (Real.pi * L) ≤
      jacobsLadderRevIter μ (r + 1) (Real.pi * L + U)) :
    sInf { d : ℝ | ∃ x ∈ disconnectedComponent μ L U r,
        ∃ y ∈ disconnectedComponent μ L U (r + 1), d = |x - y| } =
      jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
        jacobsLadderRevIter μ r (Real.pi * L + U) := by
  let S : Set ℝ := { d : ℝ | ∃ x ∈ disconnectedComponent μ L U r,
    ∃ y ∈ disconnectedComponent μ L U (r + 1), d = |x - y| }
  have hmem : (jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
      jacobsLadderRevIter μ r (Real.pi * L + U)) ∈ S := by
    refine ⟨jacobsLadderRevIter μ r (Real.pi * L + U), ⟨hle₁, le_rfl⟩,
      jacobsLadderRevIter μ (r + 1) (Real.pi * L), ⟨le_rfl, hle₂⟩, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgap.le)]
  have hlb : ∀ d ∈ S,
      jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
        jacobsLadderRevIter μ r (Real.pi * L + U) ≤ d := by
    rintro d ⟨x, hx, y, hy, rfl⟩
    have hx' : x ≤ jacobsLadderRevIter μ r (Real.pi * L + U) := hx.2
    have hy' : jacobsLadderRevIter μ (r + 1) (Real.pi * L) ≤ y := hy.1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  exact le_antisymm (csInf_le ⟨0, by rintro d ⟨_, _, _, _, rfl⟩; exact abs_nonneg _⟩ hmem)
    (le_csInf ⟨_, hmem⟩ hlb)

/-- Prime-counting asymptotic `(1.6)` for the gap between consecutive components:
$$\overset{r+1}{\wideparen{\pi L}} - \overset{r}{\wideparen{\pi L + U}}
  \sim (1 - \gamma)\pi(\lfloor \pi L \rfloor) \qquad (L \to \infty).$$ -/
theorem disconnectedSet_gap_isEquivalent_primeCounting {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) (U : ℝ) (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun L : ℕ ↦ jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
        jacobsLadderRevIter μ r (Real.pi * L + U)) ~[atTop]
      fun L : ℕ ↦ (1 - Real.eulerMascheroniConstant) *
        (Nat.primeCounting ⌊Real.pi * L⌋₊ : ℝ) := by
  have hU_nn : ∀ᶠ _ : ℝ in atTop, 0 ≤ U := Eventually.of_forall fun _ ↦ hU.1.le
  have hU_lo : (fun _ : ℝ ↦ U) =o[atTop] fun T : ℝ ↦ T / Real.log T :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_div_log_atTop))
  have htend_piL : Tendsto (fun L : ℕ ↦ Real.pi * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  exact (jacobsLadderRevIter_gap_isEquivalent_primeCounting hμ r hU_nn hU_lo).comp_tendsto
    htend_piL

/-- Logarithmic asymptotic `(1.6)` for the gap between consecutive components:
$$\overset{r+1}{\wideparen{\pi L}} - \overset{r}{\wideparen{\pi L + U}}
  \sim \pi (1 - \gamma) \frac{L}{\log L} \qquad (L \to \infty).$$ -/
theorem disconnectedSet_gap_isEquivalent_div_log {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) (U : ℝ) (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    (fun L : ℕ ↦ jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
        jacobsLadderRevIter μ r (Real.pi * L + U)) ~[atTop]
      fun L : ℕ ↦ Real.pi * (1 - Real.eulerMascheroniConstant) * ((L : ℝ) / Real.log L) := by
  have hU_nn : ∀ᶠ _ : ℝ in atTop, 0 ≤ U := Eventually.of_forall fun _ ↦ hU.1.le
  have hU_lo : (fun _ : ℝ ↦ U) =o[atTop] fun T : ℝ ↦ T / Real.log T :=
    isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_div_log_atTop))
  have htend_piL : Tendsto (fun L : ℕ ↦ Real.pi * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  have h_piL := (jacobsLadderRevIter_gap_isEquivalent_div_log hμ r hU_nn hU_lo).comp_tendsto
    htend_piL
  have h_log : (fun L : ℕ ↦ Real.log (Real.pi * (L : ℝ))) ~[atTop]
      fun L : ℕ ↦ Real.log (L : ℝ) := by
    have hconst : (fun _ : ℕ ↦ Real.log Real.pi) =o[atTop] fun L : ℕ ↦ Real.log (L : ℝ) :=
      isLittleO_const_left.mpr (Or.inr
        (tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
    rw [Asymptotics.IsEquivalent]
    refine hconst.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    dsimp only [Pi.sub_apply]
    rw [Real.log_mul Real.pi_ne_zero hL_pos.ne']
    ring
  have h_rhs : (fun L : ℕ ↦ (1 - Real.eulerMascheroniConstant) *
        ((Real.pi * (L : ℝ)) / Real.log (Real.pi * (L : ℝ)))) ~[atTop]
      fun L : ℕ ↦ Real.pi * (1 - Real.eulerMascheroniConstant) * ((L : ℝ) / Real.log L) := by
    have h1 : (fun L : ℕ ↦ (Real.pi * (L : ℝ)) / Real.log (Real.pi * (L : ℝ))) ~[atTop]
        fun L : ℕ ↦ Real.pi * ((L : ℝ) / Real.log L) := by
      have hdiv := (IsEquivalent.refl (u := fun L : ℕ ↦ Real.pi * (L : ℝ))).div h_log
      refine hdiv.congr_right ?_
      filter_upwards with L
      dsimp only [Pi.div_apply]
      ring
    have hc := (IsEquivalent.refl (u := fun _ : ℕ ↦ 1 - Real.eulerMascheroniConstant)).mul h1
    refine hc.congr_right ?_
    filter_upwards with L
    dsimp only [Pi.mul_apply]
    ring
  exact h_piL.trans h_rhs

/-- Divergence of the consecutive-component distance in eq. `(1.6)` as $L \to \infty$. -/
theorem tendsto_disconnectedSet_gap_atTop {μ : ℝ → ℝ}
    (hμ : IsAdmissibleLadderCutoff μ) (r : ℕ) (U : ℝ) (hU : U ∈ Set.Ioo 0 (Real.pi / 2)) :
    Tendsto (fun L : ℕ ↦ jacobsLadderRevIter μ (r + 1) (Real.pi * L) -
        jacobsLadderRevIter μ r (Real.pi * L + U))
      atTop atTop := by
  have heqv := disconnectedSet_gap_isEquivalent_div_log hμ r U hU
  have h1γ : 0 < 1 - Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hc_pos : 0 < Real.pi * (1 - Real.eulerMascheroniConstant) :=
    mul_pos Real.pi_pos h1γ
  have hdiv_tend : Tendsto (fun L : ℕ ↦ (L : ℝ) / Real.log (L : ℝ)) atTop atTop :=
    tendsto_div_log_atTop.comp tendsto_natCast_atTop_atTop
  exact heqv.symm.tendsto_atTop (hdiv_tend.const_mul_atTop hc_pos)

end Papers.arxiv_1810_01697
