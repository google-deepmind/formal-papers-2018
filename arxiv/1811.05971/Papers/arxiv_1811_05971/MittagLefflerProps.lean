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
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
public import PaperLib.Analysis.Complex.ExponentialType.OrderType
public import PaperLib.Analysis.Complex.HadamardOrderTwo

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Properties of the Mittag-Leffler Function (`arXiv:1811.05971`, Section 2)

Formalizes the Section 2 background lemmas on the two-parameter Mittag-Leffler function
$E_{\alpha,\beta}(z)$ from Rundell--Yamamoto (`pot_paper.tex`, lines 186--228):

* `orderType` (`orderType_def`, `orderType_one_eq_exponentialType`): order-$\rho$ type of an
  entire function $f : \mathbb{C} \to \mathbb{C}$.
* Lemma 2.1 (`lem_mlf_entire`, `mittagLeffler_entire`, `mittagLeffler_orderLE`,
  `mittagLeffler_entireOrder_eq`, `mittagLeffler_growthOrder_eq`,
  `mittagLeffler_orderType_eq_one`): for $\alpha > 0$ and $\beta \in \mathbb{R}$,
  $E_{\alpha,\beta}$ is entire of growth order $1/\alpha$ and order-$(1/\alpha)$ type $1$.
* Lemma 2.2:
  - `not_eqn_ML_recur1`: counterexample refuting the literal factor $\alpha \lambda$ in
    Equation (4) (`pot_paper.tex:205`).
  - `eqn_ML_recur1_repaired`, `eqn_ML_recur1_deriv_repaired`, `eqn_ML_recur1_rpow`: corrected
    derivative identity with $\alpha / \lambda$ and the $t^\alpha$ power-kernel variant used in
    integration by parts (`pot_paper.tex:288`).
  - `eqn_ML_recur2_real`, `eqn_ML_recur2`: fractional power-kernel recurrence (Equation (5),
    `pot_paper.tex:207-211`) in both real and complex parameters.
  - `not_eqn_ML_recur3`, `eqn_ML_recur3_repaired`, `eqn_ML_recur3_deriv_repaired`: counterexample
    and corrected derivative identity removing the spurious numerator factor $a$ in Equation (6)
    (`pot_paper.tex:213-217`).
* Lemma 2.3 (`lem_mlf_asymptotic`, Equation (7)): Poincaré large-argument asymptotic expansion
  along the negative real axis for $\alpha \in (0, 1]$ and $\beta \in \mathbb{R}$
  (`pot_paper.tex:220-228`).

All declarations live in `namespace Papers.arxiv_1811_05971` and rely only on standard Lean
axioms.
-/

public section

open Filter Metric Set Topology Asymptotics Bornology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1811_05971

/-! ### 1. Order-`ρ` type of a complex function -/

/-- The type of a complex function $f : \mathbb{C} \to \mathbb{C}$ with respect to order
$\rho \in \mathbb{R}$, valued in $\mathbb{R}_{\ge 0}^\infty$:
$\limsup_{r \to \infty} \log(\max(1, M_f(r))) / r^\rho$, where $M_f(r) = \sup_{|z|=r} |f(z)|$. -/
noncomputable def orderType (f : ℂ → ℂ) (ρ : ℝ) : ℝ≥0∞ :=
  Filter.limsup
    (fun r : ℝ ↦ ENNReal.ofReal (Real.log (max 1 (Complex.circleMaxNorm f 0 r)) / r ^ ρ))
    Filter.atTop

/-- Definitional unfolding of `orderType`. -/
theorem orderType_def (f : ℂ → ℂ) (ρ : ℝ) :
    orderType f ρ =
      Filter.limsup
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (max 1 (Complex.circleMaxNorm f 0 r)) / r ^ ρ))
        Filter.atTop := by
  rfl

/-- Pointwise equal complex functions have the same order-`ρ` type. -/
theorem orderType_congr {f g : ℂ → ℂ} (h : ∀ z, f z = g z) (ρ : ℝ) :
    orderType f ρ = orderType g ρ :=
  congrArg (fun fn ↦ orderType fn ρ) (funext h)

/-- Order-`1` type agrees with `Complex.exponentialType`. -/
@[simp]
theorem orderType_one_eq_exponentialType (f : ℂ → ℂ) :
    orderType f 1 = PaperLib.Complex.exponentialType f := by
  rw [orderType_def, PaperLib.Complex.exponentialType_def]
  simp_rw [Real.rpow_one]

/-! ### 2. Entireness, growth order, and type of `Complex.mittagLeffler` -/

private lemma ennreal_le_ofReal_of_forall_gt {a : ℝ≥0∞} {τ : ℝ}
    (h : ∀ ε > 0, a ≤ ENNReal.ofReal (τ + ε)) : a ≤ ENNReal.ofReal τ := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  by_cases hbt : b = ⊤
  · subst hbt; exact le_top
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (bot_le.trans_lt hb).ne' hbt
    have hlt : τ < b.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hb_pos).mp ((ENNReal.ofReal_toReal hbt).symm ▸ hb)
    have hle := h (b.toReal - τ) (sub_pos.mpr hlt)
    rwa [add_sub_cancel, ENNReal.ofReal_toReal hbt] at hle

private lemma ofReal_le_of_forall_gt_sub {a : ℝ≥0∞} {τ : ℝ}
    (h : ∀ ε > 0, ENNReal.ofReal (τ - ε) ≤ a) : ENNReal.ofReal τ ≤ a := by
  by_cases hτ : τ ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hτ]; exact bot_le
  · push Not at hτ
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : 0 < min (ε : ℝ) (τ / 2) := lt_min hε.gt (half_pos hτ)
    have h1 := h (min (ε : ℝ) (τ / 2)) hε'
    have h2 : ENNReal.ofReal τ ≤ ENNReal.ofReal (τ - min (ε : ℝ) (τ / 2)) + ε := by
      calc ENNReal.ofReal τ
          = ENNReal.ofReal ((τ - min (ε : ℝ) (τ / 2)) + min (ε : ℝ) (τ / 2)) := by
              congr 1; ring
        _ ≤ ENNReal.ofReal (τ - min (ε : ℝ) (τ / 2)) +
              ENNReal.ofReal (min (ε : ℝ) (τ / 2)) :=
            ENNReal.ofReal_add_le
        _ ≤ ENNReal.ofReal (τ - min (ε : ℝ) (τ / 2)) + ε := by
            gcongr
            exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_coe_nnreal)
    exact h2.trans (by gcongr)

private lemma limsup_ofReal_le_of_eventually_le {α : Type*} {l : Filter α} {u : α → ℝ} {a : ℝ}
    (h : ∀ᶠ x in l, u x ≤ a) :
    Filter.limsup (fun x ↦ ENNReal.ofReal (u x)) l ≤ ENNReal.ofReal a :=
  Filter.limsup_le_of_le (by isBoundedDefault) (h.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)

private lemma ofReal_le_limsup_of_eventually_ge {u : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ r : ℝ in atTop, a ≤ u r) :
    ENNReal.ofReal a ≤ Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop :=
  Filter.le_limsup_of_frequently_le (h.frequently.mono fun _ hr ↦ ENNReal.ofReal_le_ofReal hr)
    (by isBoundedDefault)

private lemma circleMaxNorm_le_of_forall_norm_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 ≤ r)
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) : Complex.circleMaxNorm f 0 r ≤ M := by
  rw [Complex.circleMaxNorm_def]
  exact csSup_le ((NormedSpace.sphere_nonempty.mpr hr).image _)
    (by rintro _ ⟨z, hz, rfl⟩; exact hM z hz)

private lemma mittagLeffler_upper_bound {α : ℝ} (hα : 0 < α) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ,
      ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) z‖ ≤ C * Real.exp ((1 + ε) * ‖z‖ ^ (1 / α)) := by
  have hα_pos_c : (0 : ℝ) < ((α : ℂ)).re := by simpa using hα
  have hcont : ContinuousAt (fun t : ℝ ↦ (1 + t) ^ (1 / α) + t) 0 := by
    refine ContinuousAt.add ?_ continuousAt_id
    refine ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) ?_
    left; norm_num
  have hlt_at0 : (1 + (0 : ℝ)) ^ (1 / α) + 0 < 1 + ε := by simpa using hε
  have hcont_ev : ∀ᶠ t : ℝ in 𝓝 0, (1 + t) ^ (1 / α) + t < 1 + ε :=
    hcont.tendsto.eventually (gt_mem_nhds hlt_at0)
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp hcont_ev
  let δ : ℝ := min 1 (r₀ / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hr₀)
  have hδ_ineq : (1 + δ) ^ (1 / α) + δ < 1 + ε := by
    refine hr₀_ball (y := δ) ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact (min_le_right 1 (r₀ / 2)).trans_lt (half_lt_self hr₀)
  let q : ℝ := Real.sqrt (1 + δ)
  have h1δ_gt : 1 < 1 + δ := by linarith
  have hq_gt : 1 < q := by
    nlinarith [Real.sqrt_nonneg (1 + δ), Real.sq_sqrt (show 0 ≤ 1 + δ by positivity)]
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  have hq_sq : q ^ 2 = 1 + δ := Real.sq_sqrt (by positivity)
  have hqinv_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
  have hqinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt
  let c : ℝ := Real.log q / α
  have hc : 0 < c := div_pos (Real.log_pos hq_gt) hα
  let cβ : ℝ := δ / ((|β| + 1) * (1 + δ) ^ (1 / α))
  have hcβ : 0 < cβ := by positivity
  let N₀ : ℕ := Nat.ceil ((9 - β) / α)
  have hN₀_ge : ∀ n : ℕ, N₀ ≤ n → (9 : ℝ) ≤ α * (n : ℝ) + β := by
    intro n hn
    have h1 : (9 - β) / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 := (div_le_iff₀ hα).mp h1
    linarith [mul_comm (n : ℝ) α]
  have hexp2_lt9 : Real.exp 2 < 9 := by
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ < 2.7182818286 * 2.7182818286 :=
          mul_lt_mul' Real.exp_one_lt_d9.le Real.exp_one_lt_d9 (Real.exp_pos _).le (by norm_num)
      _ < 9 := by norm_num
  let Cexp : ℝ := max 0
    (-1 / 2 - Real.log (2 * c) / 2 + β * c - Real.log (2 * π) / 2 + 1 + |β| * |Real.log cβ|)
  have hCexp_nn : 0 ≤ Cexp := le_max_left _ _
  have htail_term : ∀ (r : ℝ), 0 ≤ r → ∀ (n : ℕ), N₀ ≤ n →
      (q⁻¹) ^ n * ((1 + δ) * r) ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ ≤
        Real.exp (Cexp + (1 + ε) * r ^ (1 / α)) := by
    intro r hr n hn
    let u : ℝ := α * (n : ℝ) + β
    have hu9 : 9 ≤ u := hN₀_ge n hn
    have hu_pos : 0 < u := by linarith
    have hs_eq : (α : ℂ) * (n : ℂ) + (β : ℂ) = (u : ℂ) := by dsimp [u]; push_cast; rfl
    rw [hs_eq]
    have hs_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have harg : |(u : ℂ).arg| ≤ π - π / 2 := by
      rw [Complex.arg_ofReal_of_nonneg hu_pos.le, abs_zero]
      linarith [Real.pi_pos]
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (u : ℂ)) (δ := π / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg hs_ne
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.norm_real, Real.norm_of_nonneg hu_pos.le] at hst
    have herr : 2 / u ≤ 1 := div_le_one_of_le₀ (by linarith) hu_pos.le
    have hlogG : (u - 1 / 2) * Real.log u - u + Real.log (2 * π) / 2 - 1 ≤
        Real.log ‖Complex.Gamma (u : ℂ)‖ := by
      linarith [(abs_le.mp hst).1]
    have hlogu2 : 2 ≤ Real.log u := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) (hexp2_lt9.le.trans hu9)
    have hlogG_pos : 0 < Real.log ‖Complex.Gamma (u : ℂ)‖ := by
      have hlog2pi : 0 ≤ Real.log (2 * π) / 2 :=
        div_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi])) zero_le_two
      have hprod : 2 * (u - 1 / 2) ≤ (u - 1 / 2) * Real.log u := by
        nlinarith [mul_le_mul_of_nonneg_right hlogu2 (show 0 ≤ u - 1 / 2 by linarith)]
      linarith
    have hG_pos : 0 < ‖Complex.Gamma (u : ℂ)‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hu_pos))
    have hG_ge1 : 1 ≤ ‖Complex.Gamma (u : ℂ)‖ := by
      rw [← Real.exp_log hG_pos]
      exact Real.one_le_exp hlogG_pos.le
    let S : ℝ := (1 + δ) * r
    have hS_nn : 0 ≤ S := by positivity
    by_cases hS1 : S ≤ 1
    · have hq_le1 : (q⁻¹) ^ n ≤ 1 := pow_le_one₀ hqinv_pos.le hqinv_lt.le
      have hS_le1 : S ^ n ≤ 1 := pow_le_one₀ hS_nn hS1
      have hnum : (q⁻¹) ^ n * S ^ n ≤ 1 := by
        calc (q⁻¹) ^ n * S ^ n ≤ 1 * S ^ n :=
              mul_le_mul_of_nonneg_right hq_le1 (pow_nonneg hS_nn n)
          _ ≤ 1 := by linarith
      calc (q⁻¹) ^ n * S ^ n / ‖Complex.Gamma (u : ℂ)‖
          ≤ 1 / 1 := div_le_div₀ zero_le_one hnum zero_lt_one hG_ge1
        _ = 1 := div_one 1
        _ ≤ Real.exp (Cexp + (1 + ε) * r ^ (1 / α)) :=
            Real.one_le_exp (add_nonneg hCexp_nn (mul_nonneg (by linarith) (Real.rpow_nonneg hr _)))
    · push Not at hS1
      have hS_pos : 0 < S := zero_lt_one.trans hS1
      let R : ℝ := S ^ (1 / α)
      have hR_gt1 : 1 < R := Real.one_lt_rpow hS1 (by positivity)
      have hR_pos : 0 < R := zero_lt_one.trans hR_gt1
      have hlogR_pos : 0 < Real.log R := Real.log_pos hR_gt1
      have hR_pow_α : R ^ α = S := by
        dsimp [R]
        rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hα.ne', Real.rpow_one]
      have hlogS : Real.log S = α * Real.log R := by
        rw [← hR_pow_α, Real.log_rpow hR_pos]
      have hn_eq : (n : ℝ) = (u - β) / α := by dsimp [u]; field_simp [hα.ne']; ring
      have hterm_pos : 0 < (q⁻¹) ^ n * S ^ n / ‖Complex.Gamma (u : ℂ)‖ := by positivity
      rw [← Real.exp_log hterm_pos]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_div (by positivity) hG_pos.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_inv]
      have h_main1 : u * (Real.log R - Real.log u + 1) ≤ R := by
        have hdiv_log : Real.log R - Real.log u = Real.log (R / u) :=
          (Real.log_div hR_pos.ne' hu_pos.ne').symm
        have hstep : Real.log (R / u) + 1 ≤ R / u := by
          linarith [Real.log_le_sub_one_of_pos (div_pos hR_pos hu_pos)]
        calc u * (Real.log R - Real.log u + 1)
            = u * (Real.log (R / u) + 1) := by rw [hdiv_log]
          _ ≤ u * (R / u) := mul_le_mul_of_nonneg_left hstep hu_pos.le
          _ = R := mul_div_cancel₀ R hu_pos.ne'
      have h_main2 : (1 / 2 : ℝ) * Real.log u - c * u ≤ -1 / 2 - Real.log (2 * c) / 2 := by
        have hcu : Real.log (2 * c * u) ≤ 2 * c * u - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hlu : Real.log (2 * c * u) = Real.log (2 * c) + Real.log u :=
          Real.log_mul (by positivity) hu_pos.ne'
        linarith
      have h_main3 : -β * Real.log R ≤ δ * r ^ (1 / α) + |β| * |Real.log cβ| := by
        have hβR : -β * Real.log R ≤ |β| * Real.log R := by
          have h1 : -β ≤ |β| := neg_le_abs β
          nlinarith
        have hlogR_bd : Real.log R ≤ cβ * R - 1 - Real.log cβ := by
          have h1 : Real.log (cβ * R) ≤ cβ * R - 1 :=
            Real.log_le_sub_one_of_pos (mul_pos hcβ hR_pos)
          rw [Real.log_mul hcβ.ne' hR_pos.ne'] at h1
          linarith
        have hcβR : |β| * (cβ * R) ≤ δ * r ^ (1 / α) := by
          have hR_split : R = (1 + δ) ^ (1 / α) * r ^ (1 / α) :=
            Real.mul_rpow (by positivity) hr
          rw [hR_split]
          have hcoef : |β| * cβ * (1 + δ) ^ (1 / α) ≤ δ := by
            dsimp [cβ]
            have h1 : (1 + δ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
            field_simp [h1]
            linarith
          calc |β| * (cβ * ((1 + δ) ^ (1 / α) * r ^ (1 / α)))
              = (|β| * cβ * (1 + δ) ^ (1 / α)) * r ^ (1 / α) := by ring
            _ ≤ δ * r ^ (1 / α) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr _)
        have hneg_cβ : |β| * (-Real.log cβ) ≤ |β| * |Real.log cβ| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) (abs_nonneg β)
        calc -β * Real.log R ≤ |β| * Real.log R := hβR
          _ ≤ |β| * (cβ * R - 1 - Real.log cβ) := mul_le_mul_of_nonneg_left hlogR_bd (abs_nonneg β)
          _ = |β| * (cβ * R) - |β| + |β| * (-Real.log cβ) := by ring
          _ ≤ δ * r ^ (1 / α) - 0 + |β| * |Real.log cβ| := by linarith [abs_nonneg β]
          _ = δ * r ^ (1 / α) + |β| * |Real.log cβ| := by ring
      have h_R_plus_δ : R + δ * r ^ (1 / α) ≤ (1 + ε) * r ^ (1 / α) := by
        have hR_split : R = (1 + δ) ^ (1 / α) * r ^ (1 / α) := Real.mul_rpow (by positivity) hr
        rw [hR_split, ← add_mul]
        exact mul_le_mul_of_nonneg_right hδ_ineq.le (Real.rpow_nonneg hr _)
      have h_qterm : (n : ℝ) * (-Real.log q) = -c * u + β * c := by
        rw [hn_eq]; dsimp [c]; field_simp [hα.ne']; ring
      have h_Sterm : (n : ℝ) * Real.log S = u * Real.log R - β * Real.log R := by
        rw [hn_eq, hlogS]; field_simp [hα.ne']
      have h_Cexp : -1 / 2 - Real.log (2 * c) / 2 + β * c - Real.log (2 * π) / 2 + 1 +
          |β| * |Real.log cβ| ≤ Cexp := le_max_right _ _
      linarith
  let Sgeom : ℝ := (1 - q⁻¹)⁻¹
  have hsum_qinv : HasSum (fun n : ℕ ↦ (q⁻¹) ^ n) Sgeom :=
    hasSum_geometric_of_lt_one hqinv_pos.le hqinv_lt
  let M : ℕ := Nat.ceil (α * N₀)
  have hM_ge : α * (N₀ : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
  let K_pre : ℝ := ∑ n ∈ Finset.range N₀, ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖⁻¹
  let A_pre : ℝ := K_pre * (2 + (M.factorial : ℝ) / (1 + ε) ^ M)
  let C : ℝ := A_pre + Sgeom * Real.exp Cexp
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ A_pre := by
      have : 0 ≤ K_pre := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
      positivity
    have h2 : 0 < Sgeom * Real.exp Cexp := by
      have : 0 < Sgeom := inv_pos.mpr (sub_pos.mpr hqinv_lt)
      positivity
    linarith
  refine ⟨C, hC_pos, fun z ↦ ?_⟩
  let r : ℝ := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hsum_ml := Complex.hasSum_mittagLeffler hα_pos_c (β : ℂ) z
  have hsum_norm := Complex.summable_norm_mittagLeffler_term hα_pos_c (β : ℂ) z
  have hnorm_le_tsum : ‖Complex.mittagLeffler (α : ℂ) (β : ℂ) z‖ ≤
      ∑' n : ℕ, r ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ := by
    rw [← hsum_ml.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum_norm).trans_eq ?_
    congr 1; ext n; rw [norm_div, norm_pow]
  have hsum_maj : Summable fun n : ℕ ↦ r ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ :=
    Complex.summable_pow_div_norm_Gamma hα_pos_c (β : ℂ) hr
  rw [← hsum_maj.sum_add_tsum_nat_add N₀] at hnorm_le_tsum
  have h_pow_bound : ∀ n ∈ Finset.range N₀,
      r ^ n ≤ (2 + (M.factorial : ℝ) / (1 + ε) ^ M) * Real.exp ((1 + ε) * r ^ (1 / α)) := by
    intro n hn
    have hn_lt : n < N₀ := Finset.mem_range.mp hn
    have hrn_le : r ^ n ≤ 1 + r ^ N₀ := by
      rcases le_or_gt r 1 with hr1 | hr1
      · exact (pow_le_one₀ hr hr1).trans (by linarith [pow_nonneg hr N₀])
      · exact (pow_le_pow_right₀ hr1.le hn_lt.le).trans (by linarith)
    let y : ℝ := r ^ (1 / α)
    have hy_nn : 0 ≤ y := Real.rpow_nonneg hr _
    have hrN₀ : r ^ N₀ ≤ 1 + y ^ M := by
      have hr_eq : r = y ^ α := by
        dsimp [y]; rw [← Real.rpow_mul hr, one_div_mul_cancel hα.ne', Real.rpow_one]
      rw [← Real.rpow_natCast r N₀, hr_eq, ← Real.rpow_mul hy_nn]
      rcases le_or_gt y 1 with hy1 | hy1
      · exact (Real.rpow_le_one hy_nn hy1 (by positivity)).trans (by linarith [pow_nonneg hy_nn M])
      · exact (Real.rpow_le_rpow_of_exponent_le hy1.le hM_ge).trans
          (by rw [Real.rpow_natCast]; linarith)
    have hyM : y ^ M ≤ ((M.factorial : ℝ) / (1 + ε) ^ M) * Real.exp ((1 + ε) * y) := by
      have hexp := Real.pow_div_factorial_le_exp ((1 + ε) * y) (by positivity) M
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)] at hexp
      have hpow_pos : 0 < (1 + ε) ^ M := by positivity
      calc y ^ M = ((1 + ε) ^ M * y ^ M) / (1 + ε) ^ M := by field_simp [hpow_pos.ne']
        _ ≤ (Real.exp ((1 + ε) * y) * (M.factorial : ℝ)) / (1 + ε) ^ M := by gcongr
        _ = ((M.factorial : ℝ) / (1 + ε) ^ M) * Real.exp ((1 + ε) * y) := by ring
    have h1_le : 1 ≤ Real.exp ((1 + ε) * y) := Real.one_le_exp (by positivity)
    nlinarith
  have h_pre_le : ∑ n ∈ Finset.range N₀, r ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ ≤
      A_pre * Real.exp ((1 + ε) * r ^ (1 / α)) := by
    have h1 : ∑ n ∈ Finset.range N₀, r ^ n / ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖ ≤
        ∑ n ∈ Finset.range N₀, ‖Complex.Gamma ((α : ℂ) * n + (β : ℂ))‖⁻¹ *
          ((2 + (M.factorial : ℝ) / (1 + ε) ^ M) * Real.exp ((1 + ε) * r ^ (1 / α))) :=
      Finset.sum_le_sum fun n hn ↦ (div_eq_inv_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (h_pow_bound n hn) (inv_nonneg.mpr (norm_nonneg _)))
    exact h1.trans_eq (by rw [← Finset.sum_mul]; dsimp [A_pre, K_pre]; ring)
  have h_tail_le : (∑' n : ℕ, r ^ (n + N₀) / ‖Complex.Gamma ((α : ℂ) * ↑(n + N₀) + (β : ℂ))‖) ≤
      Sgeom * Real.exp Cexp * Real.exp ((1 + ε) * r ^ (1 / α)) := by
    have h_summ_tail : Summable fun n : ℕ ↦
        r ^ (n + N₀) / ‖Complex.Gamma ((α : ℂ) * ↑(n + N₀) + (β : ℂ))‖ :=
      hsum_maj.comp_injective (add_left_injective N₀)
    have h_summ_rhs : Summable fun n : ℕ ↦
        (q⁻¹) ^ n * Real.exp (Cexp + (1 + ε) * r ^ (1 / α)) :=
      hsum_qinv.summable.mul_right _
    have hterm_n : ∀ n : ℕ,
        r ^ (n + N₀) / ‖Complex.Gamma ((α : ℂ) * ↑(n + N₀) + (β : ℂ))‖ ≤
          (q⁻¹) ^ n * Real.exp (Cexp + (1 + ε) * r ^ (1 / α)) := by
      intro n
      have hid : r ^ (n + N₀) =
          (q⁻¹) ^ (n + N₀) * ((q⁻¹) ^ (n + N₀) * ((1 + δ) * r) ^ (n + N₀)) := by
        rw [← mul_pow, ← mul_pow, ← hq_sq]
        have hq0 : q ≠ 0 := hq_pos.ne'
        rw [show q⁻¹ * (q⁻¹ * (q ^ 2 * r)) = r by field_simp [hq0]]
      rw [hid, mul_div_assoc]
      have hbd := htail_term r hr (n + N₀) (Nat.le_add_left N₀ n)
      have hq_mono : (q⁻¹) ^ (n + N₀) ≤ (q⁻¹) ^ n :=
        pow_le_pow_of_le_one hqinv_pos.le hqinv_lt.le (Nat.le_add_right n N₀)
      exact mul_le_mul hq_mono hbd (by positivity) (by positivity)
    exact (h_summ_tail.tsum_le_tsum hterm_n h_summ_rhs).trans_eq (by
      rw [tsum_mul_right, hsum_qinv.tsum_eq, Real.exp_add]; ring)
  exact (hnorm_le_tsum.trans (add_le_add h_pre_le h_tail_le)).trans_eq (by dsimp [C]; ring)

private lemma mittagLeffler_lower_bound {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C₁ C₂ : ℝ, ∀ᶠ r : ℝ in atTop,
      (1 / 2 : ℝ) * Real.exp (r ^ (1 / α) - C₁ * Real.log r - C₂) ≤
        Real.mittagLeffler α β r := by
  let N₀ : ℕ := Nat.ceil ((2 - β) / α)
  have hN₀_ge : ∀ n : ℕ, N₀ ≤ n → 2 ≤ α * (n : ℝ) + β := by
    intro n hn
    have h1 : (2 - β) / α ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have h2 := (div_le_iff₀ hα).mp h1
    linarith [mul_comm (n : ℝ) α]
  let P₀ : ℝ := ∑ k ∈ Finset.range N₀, |Real.Gamma (α * (k : ℝ) + β)|⁻¹
  have hP₀_nn : 0 ≤ P₀ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
  let C₁ : ℝ := |β| / α
  let C₂ : ℝ := α + Real.log (2 * π) / 2 + 1
  refine ⟨C₁, C₂, ?_⟩
  have h_rpow_top : Tendsto (fun r : ℝ ↦ r ^ (1 / α)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have h_log_o : Real.log =o[atTop] (fun r : ℝ ↦ r ^ (1 / α)) :=
    isLittleO_log_rpow_atTop (by positivity)
  let c₀ : ℝ := (N₀ : ℝ) + C₁ + 1
  have hc₀ : 0 < c₀ := by positivity
  have h_log_ev : ∀ᶠ r : ℝ in atTop, Real.log r ≤ (1 / (2 * c₀)) * r ^ (1 / α) := by
    have hb := h_log_o.bound (by positivity : 0 < 1 / (2 * c₀))
    filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with r hr hr1
    rw [Real.norm_of_nonneg (Real.log_nonneg hr1),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) _)] at hr
    exact hr
  have h_const_ev : ∀ᶠ r : ℝ in atTop,
      Real.log (2 * (P₀ + 1)) + C₂ ≤ (1 / 2 : ℝ) * r ^ (1 / α) :=
    (h_rpow_top.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  have h_n₀_ev : ∀ᶠ r : ℝ in atTop, (N₀ : ℝ) ≤ (r ^ (1 / α) - β) / α := by
    filter_upwards [h_rpow_top.eventually_ge_atTop (α * (N₀ : ℝ) + β)] with r hr
    rw [le_div_iff₀ hα]; linarith
  have h_R2_ev : ∀ᶠ r : ℝ in atTop, α + 2 ≤ r ^ (1 / α) :=
    h_rpow_top.eventually_ge_atTop (α + 2)
  filter_upwards [eventually_gt_atTop (1 : ℝ), h_log_ev, h_const_ev, h_n₀_ev, h_R2_ev] with
    r hr1 hr_log hr_const hr_n₀ hr_R2
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  let R : ℝ := r ^ (1 / α)
  have hR1 : 1 < R := Real.one_lt_rpow hr1 (by positivity)
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  let n : ℕ := Nat.floor ((R - β) / α)
  have hn_ge : N₀ ≤ n := Nat.le_floor hr_n₀
  let u : ℝ := α * (n : ℝ) + β
  have hu_gt : R - α < u := by
    have h1 : (R - β) / α < (n : ℝ) + 1 := Nat.lt_floor_add_one ((R - β) / α)
    have h2 : R - β < ((n : ℝ) + 1) * α := (div_lt_iff₀ hα).mp h1
    dsimp [u]; linarith [mul_add (n : ℝ) 1 α, mul_comm (n : ℝ) α]
  have hu_le : u ≤ R := by
    have h1 : (n : ℝ) ≤ (R - β) / α :=
      Nat.floor_le (le_trans (Nat.cast_nonneg N₀) hr_n₀)
    have h2 := (le_div_iff₀ hα).mp h1
    dsimp [u]; linarith [mul_comm (n : ℝ) α]
  have hu2 : 2 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hu1 : 1 < u := by linarith
  have hs_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have harg : |(u : ℂ).arg| ≤ π - π / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hu_pos.le, abs_zero]
    linarith [Real.pi_pos]
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (u : ℂ)) (δ := π / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg hs_ne
  simp only [Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, Complex.Gamma_ofReal, Complex.norm_real,
    Real.norm_of_nonneg hu_pos.le, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hu_pos).le] at hst
  have herr : 2 / u ≤ 1 := div_le_one_of_le₀ hu2 hu_pos.le
  have hlogG_le : Real.log (Real.Gamma u) ≤
      (u - 1 / 2) * Real.log u - u + Real.log (2 * π) / 2 + 1 := by
    linarith [(abs_le.mp hst).2]
  have hlogr : Real.log r = α * Real.log R := by
    have hr_eq : R ^ α = r := by
      dsimp [R]; rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    rw [← hr_eq, Real.log_rpow hR_pos]
  have hlogR : Real.log R = (1 / α) * Real.log r := by
    rw [hlogr]; field_simp [hα.ne']
  have hn_eq : (n : ℝ) = (u - β) / α := by dsimp [u]; field_simp [hα.ne']; ring
  have h_term_pos : 0 < r ^ n / Real.Gamma u :=
    div_pos (pow_pos hr_pos n) (Real.Gamma_pos_of_pos hu_pos)
  have h_term_ge : Real.exp (R - C₁ * Real.log r - C₂) ≤ r ^ n / Real.Gamma u := by
    rw [← Real.exp_log h_term_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [Real.log_div (pow_pos hr_pos n).ne' (Real.Gamma_pos_of_pos hu_pos).ne', Real.log_pow]
    have h1 : (n : ℝ) * Real.log r = u * Real.log R - β * Real.log R := by
      rw [hn_eq, hlogr]; field_simp [hα.ne']
    have h2 : u * (Real.log R - Real.log u + 1) ≥ u := by
      have hlog_le : Real.log u ≤ Real.log R := Real.log_le_log hu_pos hu_le
      nlinarith
    have h3 : (1 / 2 : ℝ) * Real.log u ≥ 0 :=
      mul_nonneg (by positivity) (Real.log_nonneg hu1.le)
    have h4 : -β * Real.log R ≥ -C₁ * Real.log r := by
      rw [hlogR]
      have hR_nn : 0 ≤ Real.log r := Real.log_nonneg hr1.le
      have hβ : -|β| ≤ -β := neg_le_neg (le_abs_self β)
      calc -C₁ * Real.log r = (-|β|) * ((1 / α) * Real.log r) := by dsimp [C₁]; ring
        _ ≤ -β * ((1 / α) * Real.log r) :=
            mul_le_mul_of_nonneg_right hβ (mul_nonneg (by positivity) hR_nn)
    dsimp [C₂] at *
    linarith
  have hsum := (Real.hasSum_mittagLeffler hα β r).summable
  have hsplit := hsum.sum_add_tsum_nat_add N₀
  have htail_ge : r ^ n / Real.Gamma u ≤
      ∑' k : ℕ, r ^ (k + N₀) / Real.Gamma (α * ↑(k + N₀) + β) := by
    have h_summ_tail : Summable fun k : ℕ ↦
        r ^ (k + N₀) / Real.Gamma (α * ↑(k + N₀) + β) :=
      hsum.comp_injective (add_left_injective N₀)
    have hnn_tail : ∀ k : ℕ, 0 ≤ r ^ (k + N₀) / Real.Gamma (α * ↑(k + N₀) + β) := fun k ↦
      div_nonneg (pow_nonneg hr_pos.le _) (Real.Gamma_pos_of_pos (by
        have := hN₀_ge (k + N₀) (Nat.le_add_left N₀ k); linarith)).le
    have h_at : r ^ ((n - N₀) + N₀) / Real.Gamma (α * ↑((n - N₀) + N₀) + β) =
        r ^ n / Real.Gamma u := by
      rw [Nat.sub_add_cancel hn_ge]
    rw [← h_at]
    exact h_summ_tail.le_tsum (n - N₀) (fun k _ ↦ hnn_tail k)
  have hpre_bd : |∑ k ∈ Finset.range N₀, r ^ k / Real.Gamma (α * (k : ℝ) + β)| ≤ P₀ * r ^ N₀ := by
    calc |∑ k ∈ Finset.range N₀, r ^ k / Real.Gamma (α * (k : ℝ) + β)|
        ≤ ∑ k ∈ Finset.range N₀, |r ^ k / Real.Gamma (α * (k : ℝ) + β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N₀, |Real.Gamma (α * (k : ℝ) + β)|⁻¹ * r ^ N₀ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_div, abs_of_pos (pow_pos hr_pos k), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hr1.le (Finset.mem_range.mp hk).le) (inv_nonneg.mpr (abs_nonneg _))
      _ = P₀ * r ^ N₀ := by rw [← Finset.sum_mul]
  have hpre_small : P₀ * r ^ N₀ ≤ (1 / 2 : ℝ) * Real.exp (R - C₁ * Real.log r - C₂) := by
    have h_log_bd : Real.log (P₀ + 1) + (N₀ : ℝ) * Real.log r ≤
        R - C₁ * Real.log r - C₂ - Real.log 2 := by
      have h1 : Real.log (P₀ + 1) + Real.log 2 = Real.log (2 * (P₀ + 1)) := by
        rw [Real.log_mul two_ne_zero (by positivity)]; ring
      have h2 : ((N₀ : ℝ) + C₁) * Real.log r ≤ c₀ * Real.log r :=
        mul_le_mul_of_nonneg_right (by dsimp [c₀]; linarith) (Real.log_nonneg hr1.le)
      have h3 : c₀ * Real.log r ≤ (1 / 2 : ℝ) * R := by
        calc c₀ * Real.log r ≤ c₀ * ((1 / (2 * c₀)) * R) :=
              mul_le_mul_of_nonneg_left hr_log hc₀.le
          _ = (1 / 2 : ℝ) * R := by field_simp [hc₀.ne']
      linarith
    have hexp_bd : (P₀ + 1) * r ^ N₀ ≤ (1 / 2 : ℝ) * Real.exp (R - C₁ * Real.log r - C₂) := by
      have hlhs : (P₀ + 1) * r ^ N₀ = Real.exp (Real.log (P₀ + 1) + (N₀ : ℝ) * Real.log r) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ← Real.rpow_natCast,
          Real.rpow_def_of_pos hr_pos, mul_comm (Real.log r) (N₀ : ℝ)]
      have hrhs : (1 / 2 : ℝ) * Real.exp (R - C₁ * Real.log r - C₂) =
          Real.exp (R - C₁ * Real.log r - C₂ - Real.log 2) := by
        have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
          rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
        rw [hhalf, ← Real.exp_add]; congr 1; ring
      rw [hlhs, hrhs]
      exact Real.exp_le_exp.mpr h_log_bd
    have hP0_lt : P₀ * r ^ N₀ ≤ (P₀ + 1) * r ^ N₀ :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le N₀)
    exact hP0_lt.trans hexp_bd
  have hpre_ge := (abs_le.mp hpre_bd).1
  rw [← (Real.hasSum_mittagLeffler hα β r).tsum_eq, ← hsplit]
  dsimp [R] at h_term_ge hpre_small
  linarith

/-- For $\alpha > 0$ and $\beta \in \mathbb{R}$, $E_{\alpha,\beta}$ is entire on $\mathbb{C}$. -/
theorem mittagLeffler_entire {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Differentiable ℂ (Complex.mittagLeffler (α : ℂ) (β : ℂ)) :=
  Complex.differentiable_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (β : ℂ)

/-- For $\alpha > 0$ and $\beta \in \mathbb{R}$, $E_{\alpha,\beta}$ has finite order at most
$1/\alpha$ in the sense of `TauCeti.OrderLE`. -/
theorem mittagLeffler_orderLE {α : ℝ} (hα : 0 < α) (β : ℝ) :
    TauCeti.OrderLE (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (1 / α) := by
  obtain ⟨C, hC, hbd⟩ := mittagLeffler_upper_bound hα β zero_lt_one
  rw [TauCeti.orderLE_def]
  intro A' hA'
  have h1 : (Complex.mittagLeffler (α : ℂ) (β : ℂ)) =O[cobounded ℂ]
      fun z : ℂ ↦ Real.exp (2 * ‖z‖ ^ (1 / α)) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [one_add_one_eq_two] using hbd z
  exact h1.trans (TauCeti.isBigO_exp_mul_norm_rpow 2 hA')

/-- For $\alpha > 0$ and $\beta \in \mathbb{R}$, `Complex.entireOrder` of $E_{\alpha,\beta}$
equals $1/\alpha$. -/
theorem mittagLeffler_entireOrder_eq {α : ℝ} (hα : 0 < α) (β : ℝ) :
    PaperLib.Complex.entireOrder (Complex.mittagLeffler (α : ℂ) (β : ℂ)) =
      ENNReal.ofReal (1 / α) := by
  refine le_antisymm ?_ ?_
  · exact PaperLib.Complex.entireOrder_le_of_orderLE (by positivity) (mittagLeffler_orderLE hα β)
  · refine ofReal_le_of_forall_gt_sub fun ε hε ↦ ?_
    rw [PaperLib.Complex.entireOrder_def]
    refine ofReal_le_limsup_of_eventually_ge ?_
    obtain ⟨C₁, C₂, hlow⟩ := mittagLeffler_lower_bound hα β
    have hf_cont : Continuous (Complex.mittagLeffler (α : ℂ) (β : ℂ)) :=
      (mittagLeffler_entire hα β).continuous
    have h_log_o : Real.log =o[atTop] (fun r : ℝ ↦ r ^ (1 / α)) :=
      isLittleO_log_rpow_atTop (by positivity)
    have h_rpow_top : Tendsto (fun r : ℝ ↦ r ^ (1 / α)) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    have h_rpow_gt : ∀ᶠ r : ℝ in atTop,
        2 * (|C₁| * Real.log r + |C₂| + Real.log 2) ≤ r ^ (1 / α) := by
      have hb := h_log_o.bound (by positivity : 0 < 1 / (4 * (|C₁| + 1)))
      have hconst := h_rpow_top.eventually_ge_atTop (4 * (|C₂| + Real.log 2))
      filter_upwards [hb, hconst, eventually_ge_atTop (1 : ℝ)] with r hr hr_c hr1
      rw [Real.norm_of_nonneg (Real.log_nonneg hr1),
        Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr1) _)] at hr
      have h1 : |C₁| * Real.log r ≤ (1 / 4 : ℝ) * r ^ (1 / α) := by
        calc |C₁| * Real.log r ≤ (|C₁| + 1) * ((1 / (4 * (|C₁| + 1))) * r ^ (1 / α)) :=
              mul_le_mul (by linarith) hr (Real.log_nonneg hr1) (by positivity)
          _ = (1 / 4 : ℝ) * r ^ (1 / α) := by field_simp [(by positivity : |C₁| + 1 ≠ 0)]
      linarith
    have h_half_ge1 : ∀ᶠ r : ℝ in atTop, (1 : ℝ) ≤ (1 / 2 : ℝ) * r ^ (1 / α) :=
      (h_rpow_top.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2)).eventually_ge_atTop 1
    have h_eps_ev : ∀ᶠ r : ℝ in atTop, Real.log (1 / 2) / Real.log r ≥ -ε := by
      have ht := tendsto_const_nhds (x := Real.log (1 / 2)).div_atTop Real.tendsto_log_atTop
      exact (ht.eventually (lt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    filter_upwards [hlow, h_rpow_gt, h_half_ge1, h_eps_ev, eventually_gt_atTop (1 : ℝ)] with
      r hr_low hr_dom hr_half hr_eps hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hlogr_pos : 0 < Real.log r := Real.log_pos hr1
    have hr_in : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hM_ge : Real.mittagLeffler α β r ≤
        Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r := by
      have h1 := Complex.norm_le_circleMaxNorm hf_cont.continuousOn hr_in
      rw [← Complex.ofReal_mittagLeffler, Complex.norm_real] at h1
      exact (le_abs_self _).trans h1
    have h_exp_ge : Real.exp ((1 / 2 : ℝ) * r ^ (1 / α)) ≤
        (1 / 2 : ℝ) * Real.exp (r ^ (1 / α) - C₁ * Real.log r - C₂) := by
      have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
      nth_rw 2 [hhalf]
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hC1 : C₁ * Real.log r ≤ |C₁| * Real.log r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hr1.le)
      have hC2 : C₂ ≤ |C₂| := le_abs_self _
      linarith
    have h_inner_ge : (1 / 2 : ℝ) * r ^ (1 / α) ≤
        Real.log (max 1 (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)) := by
      rw [← Real.log_exp ((1 / 2 : ℝ) * r ^ (1 / α))]
      refine Real.log_le_log (Real.exp_pos _) ?_
      exact (h_exp_ge.trans (hr_low.trans hM_ge)).trans (le_max_right _ _)
    have h_outer_ge : Real.log (1 / 2 : ℝ) + (1 / α) * Real.log r ≤
        Real.log (max 1 (Real.log (max 1
          (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)))) := by
      have hpos_half : 0 < (1 / 2 : ℝ) * r ^ (1 / α) := by positivity
      calc Real.log (1 / 2 : ℝ) + (1 / α) * Real.log r
          = Real.log ((1 / 2 : ℝ) * r ^ (1 / α)) := by
            rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hr_pos _).ne',
              Real.log_rpow hr_pos]
        _ ≤ Real.log (max 1 (Real.log (max 1
              (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)))) :=
            Real.log_le_log hpos_half (h_inner_ge.trans (le_max_right _ _))
    calc 1 / α - ε ≤ 1 / α + Real.log (1 / 2 : ℝ) / Real.log r := by linarith
      _ = (Real.log (1 / 2 : ℝ) + (1 / α) * Real.log r) / Real.log r := by
          rw [add_div, mul_div_cancel_right₀ _ hlogr_pos.ne']; ring
      _ ≤ Real.log (max 1 (Real.log (max 1
            (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)))) / Real.log r :=
          div_le_div_of_nonneg_right h_outer_ge hlogr_pos.le

/-- For $\alpha > 0$ and $\beta \in \mathbb{R}$, `Complex.growthOrder` of $E_{\alpha,\beta}$
equals $1/\alpha$. -/
theorem mittagLeffler_growthOrder_eq {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Complex.growthOrder (Complex.mittagLeffler (α : ℂ) (β : ℂ)) = 1 / α := by
  refine le_antisymm (Complex.growthOrder_le_of_orderLE (by positivity)
    (mittagLeffler_orderLE hα β)) ?_
  rw [Complex.growthOrder_def]
  refine le_csInf ⟨1 / α, by positivity, mittagLeffler_orderLE hα β⟩ ?_
  rintro A ⟨hA0, hA⟩
  have h1 := PaperLib.Complex.entireOrder_le_of_orderLE hA0 hA
  rw [mittagLeffler_entireOrder_eq hα β] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

/-- For $\alpha > 0$ and $\beta \in \mathbb{R}$, the order-$(1/\alpha)$ type of $E_{\alpha,\beta}$
equals $1$. -/
theorem mittagLeffler_orderType_eq_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    orderType (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (1 / α) = 1 := by
  have hf_cont : Continuous (Complex.mittagLeffler (α : ℂ) (β : ℂ)) :=
    (mittagLeffler_entire hα β).continuous
  have h_rpow_top : Tendsto (fun r : ℝ ↦ r ^ (1 / α)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.ofReal_one]
    refine ennreal_le_ofReal_of_forall_gt fun ε hε ↦ ?_
    obtain ⟨C, hC, hbd⟩ := mittagLeffler_upper_bound hα β (half_pos hε)
    rw [orderType_def]
    refine limsup_ofReal_le_of_eventually_le ?_
    have hev_eps : ∀ᶠ r : ℝ in atTop, Real.log (max 1 C) / r ^ (1 / α) ≤ ε / 2 :=
      ((tendsto_const_nhds.div_atTop h_rpow_top).eventually
        (gt_mem_nhds (half_pos hε))).mono fun _ hr ↦ hr.le
    filter_upwards [hev_eps, eventually_gt_atTop (0 : ℝ)] with r hre hr_pos
    have hrpow_pos : 0 < r ^ (1 / α) := Real.rpow_pos_of_pos hr_pos _
    have hM : Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r ≤
        C * Real.exp ((1 + ε / 2) * r ^ (1 / α)) :=
      circleMaxNorm_le_of_forall_norm_le hr_pos.le fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        exact hz ▸ hbd z
    have hmax : max 1 (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r) ≤
        max 1 C * Real.exp ((1 + ε / 2) * r ^ (1 / α)) :=
      max_le (one_le_mul_of_one_le_of_one_le (le_max_left 1 C)
          (Real.one_le_exp (mul_nonneg (by positivity) hrpow_pos.le)))
        (hM.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.exp_pos _).le))
    have hlog : Real.log (max 1
        (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)) ≤
        Real.log (max 1 C) + (1 + ε / 2) * r ^ (1 / α) := by
      calc Real.log (max 1
            (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r))
          ≤ Real.log (max 1 C * Real.exp ((1 + ε / 2) * r ^ (1 / α))) :=
            Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
        _ = Real.log (max 1 C) + (1 + ε / 2) * r ^ (1 / α) := by
            rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (le_max_left 1 C)).ne'
              (Real.exp_pos _).ne', Real.log_exp]
    calc Real.log (max 1 (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)) /
            r ^ (1 / α)
        ≤ (Real.log (max 1 C) + (1 + ε / 2) * r ^ (1 / α)) / r ^ (1 / α) :=
          div_le_div_of_nonneg_right hlog hrpow_pos.le
      _ = Real.log (max 1 C) / r ^ (1 / α) + (1 + ε / 2) := by
          rw [add_div, mul_div_cancel_right₀ _ hrpow_pos.ne']
      _ ≤ 1 + ε := by linarith
  · rw [← ENNReal.ofReal_one]
    refine ofReal_le_of_forall_gt_sub fun ε hε ↦ ?_
    rw [orderType_def]
    refine ofReal_le_limsup_of_eventually_ge ?_
    obtain ⟨C₁, C₂, hlow⟩ := mittagLeffler_lower_bound hα β
    have h_log_o : Real.log =o[atTop] (fun r : ℝ ↦ r ^ (1 / α)) :=
      isLittleO_log_rpow_atTop (by positivity)
    have hev_C1 : ∀ᶠ r : ℝ in atTop, |C₁| * Real.log r / r ^ (1 / α) ≤ ε / 2 := by
      have hb := h_log_o.bound (by positivity : 0 < (ε / 2) / (|C₁| + 1))
      filter_upwards [hb, eventually_ge_atTop (1 : ℝ)] with r hr hr1
      have hr_pos : 0 < r := zero_lt_one.trans_le hr1
      have hrpow_pos : 0 < r ^ (1 / α) := Real.rpow_pos_of_pos hr_pos _
      rw [Real.norm_of_nonneg (Real.log_nonneg hr1),
        Real.norm_of_nonneg hrpow_pos.le] at hr
      rw [div_le_iff₀ hrpow_pos]
      calc |C₁| * Real.log r
          ≤ (|C₁| + 1) * (((ε / 2) / (|C₁| + 1)) * r ^ (1 / α)) :=
            mul_le_mul (by linarith) hr (Real.log_nonneg hr1) (by positivity)
        _ = (ε / 2) * r ^ (1 / α) := by field_simp [(by positivity : |C₁| + 1 ≠ 0)]
    have hev_C2 : ∀ᶠ r : ℝ in atTop, (C₂ + Real.log 2) / r ^ (1 / α) ≤ ε / 2 :=
      ((tendsto_const_nhds.div_atTop h_rpow_top).eventually
        (gt_mem_nhds (half_pos hε))).mono fun _ hr ↦ hr.le
    filter_upwards [hlow, hev_C1, hev_C2, eventually_gt_atTop (1 : ℝ)] with
      r hr_low hr_C1 hr_C2 hr1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hrpow_pos : 0 < r ^ (1 / α) := Real.rpow_pos_of_pos hr_pos _
    have hr_in : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have hM_ge : Real.mittagLeffler α β r ≤
        Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r := by
      have h1 := Complex.norm_le_circleMaxNorm hf_cont.continuousOn hr_in
      rw [← Complex.ofReal_mittagLeffler, Complex.norm_real] at h1
      exact (le_abs_self _).trans h1
    have h_exp_ge : Real.exp (r ^ (1 / α) - C₁ * Real.log r - C₂ - Real.log 2) ≤
        max 1 (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r) := by
      have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
        rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
      have h_eq : Real.exp (r ^ (1 / α) - C₁ * Real.log r - C₂ - Real.log 2) =
          (1 / 2 : ℝ) * Real.exp (r ^ (1 / α) - C₁ * Real.log r - C₂) := by
        rw [hhalf, ← Real.exp_add]; congr 1; ring
      rw [h_eq]
      exact (hr_low.trans hM_ge).trans (le_max_right _ _)
    have hlog_ge : r ^ (1 / α) - C₁ * Real.log r - C₂ - Real.log 2 ≤
        Real.log (max 1 (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)) := by
      rw [← Real.log_exp (r ^ (1 / α) - C₁ * Real.log r - C₂ - Real.log 2)]
      exact Real.log_le_log (Real.exp_pos _) h_exp_ge
    have hC1_le : C₁ * Real.log r / r ^ (1 / α) ≤ |C₁| * Real.log r / r ^ (1 / α) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.log_nonneg hr1.le)) hrpow_pos.le
    calc 1 - ε ≤ 1 - (C₁ * Real.log r / r ^ (1 / α)) - (C₂ + Real.log 2) / r ^ (1 / α) := by
          linarith
      _ = (r ^ (1 / α) - C₁ * Real.log r - C₂ - Real.log 2) / r ^ (1 / α) := by
          field_simp [hrpow_pos.ne']; ring
      _ ≤ Real.log (max 1 (Complex.circleMaxNorm (Complex.mittagLeffler (α : ℂ) (β : ℂ)) 0 r)) /
            r ^ (1 / α) :=
          div_le_div_of_nonneg_right hlog_ge hrpow_pos.le

/-- Lemma 2.1 (`pot_paper.tex:197-200`): for $\alpha > 0$ and $\beta \in \mathbb{R}$,
$E_{\alpha,\beta}$ is entire of order $1/\alpha$ and order-$(1/\alpha)$ type $1$. -/
theorem lem_mlf_entire {α : ℝ} (hα : 0 < α) (β : ℝ) :
    Differentiable ℂ (Complex.mittagLeffler (α : ℂ) (β : ℂ)) ∧
      TauCeti.OrderLE (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (1 / α) ∧
      PaperLib.Complex.entireOrder (Complex.mittagLeffler (α : ℂ) (β : ℂ)) =
        ENNReal.ofReal (1 / α) ∧
      Complex.growthOrder (Complex.mittagLeffler (α : ℂ) (β : ℂ)) = 1 / α ∧
      orderType (Complex.mittagLeffler (α : ℂ) (β : ℂ)) (1 / α) = 1 :=
  ⟨mittagLeffler_entire hα β, mittagLeffler_orderLE hα β, mittagLeffler_entireOrder_eq hα β,
    mittagLeffler_growthOrder_eq hα β, mittagLeffler_orderType_eq_one hα β⟩

/-! ### 3. Differential recurrences and repairs (Lemma 2.2) -/

/-- Counterexample refuting the literal factor $\alpha \lambda$ in Lemma 2.2, Equation (4): at
$\alpha = 1$, $x = 1$, $\lambda = 2$, the left-hand side is $-4 \mathrm{e}^{-2}$ whereas the
right-hand side is $-\mathrm{e}^{-2}$. -/
theorem not_eqn_ML_recur1 :
    ¬ (∀ α : ℝ, 0 < α → α ≤ 1 → ∀ x > 0, ∀ lam > 0,
      α * lam * deriv (fun s ↦ Real.mittagLefflerOne α (-lam * s)) x =
        -Real.mittagLeffler α α (-lam * x)) := by
  intro h
  have h1 := h 1 zero_lt_one le_rfl 1 zero_lt_one 2 zero_lt_two
  have hfun : (fun s : ℝ ↦ Real.mittagLefflerOne 1 (-2 * s)) = fun s : ℝ ↦ Real.exp (-2 * s) :=
    funext fun s ↦ Real.mittagLefflerOne_one (-2 * s)
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * 1)) 1 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-2 : ℝ) * s) (-2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ)
    simpa [mul_comm] using hlin.exp
  rw [hfun, hd.deriv, Real.mittagLeffler_one_one] at h1
  norm_num at h1
  linarith [Real.exp_pos (-2 : ℝ)]

/-- Unconditional derivative of $s \mapsto E_\alpha(-\lambda s)$ for $\alpha > 0$ and
$\lambda \in \mathbb{R}$. -/
theorem hasDerivAt_mittagLefflerOne_neg_mul {α : ℝ} (hα : 0 < α) (lam x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s))
      (-lam / α * Real.mittagLeffler α α (-lam * x)) x := by
  have hc : (α : ℂ) * Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 ((-lam * x : ℝ) : ℂ) =
      Complex.mittagLeffler (α : ℂ) (α : ℂ) ((-lam * x : ℝ) : ℂ) := by
    have hαc : (0 : ℝ) < (α : ℂ).re := by simpa using hα
    by_cases hz : ((-lam * x : ℝ) : ℂ) = 0
    · rw [hz, Complex.prabhakar_zero, Complex.mittagLeffler_zero]
      exact (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (α : ℂ)).symm.trans
        (by simp)
    · have h1 := Complex.sub_one_mul_prabhakar_add hαc 1 1 ((-lam * x : ℝ) : ℂ)
      have h2 := Complex.mul_mittagLeffler_add_left hαc 0 ((-lam * x : ℝ) : ℂ)
      simp only [sub_self, zero_mul, zero_add, mul_one, one_add_one_eq_two, add_zero,
        Complex.Gamma_zero, inv_zero, sub_zero, Complex.prabhakar_one_gamma] at h1 h2
      have hmul : ((-lam * x : ℝ) : ℂ) *
          ((α : ℂ) * Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 ((-lam * x : ℝ) : ℂ)) =
          ((-lam * x : ℝ) : ℂ) * Complex.mittagLeffler (α : ℂ) (α : ℂ) ((-lam * x : ℝ) : ℂ) := by
        calc ((-lam * x : ℝ) : ℂ) *
              ((α : ℂ) * Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 ((-lam * x : ℝ) : ℂ))
            = (α : ℂ) * ((-lam * x : ℝ) : ℂ) *
                Complex.prabhakar (α : ℂ) ((α : ℂ) + 1) 2 ((-lam * x : ℝ) : ℂ) := by ring
          _ = Complex.mittagLeffler (α : ℂ) 0 ((-lam * x : ℝ) : ℂ) := h1
          _ = ((-lam * x : ℝ) : ℂ) *
                Complex.mittagLeffler (α : ℂ) (α : ℂ) ((-lam * x : ℝ) : ℂ) := h2.symm
      exact mul_left_cancel₀ hz hmul
  have hr : α * Real.prabhakar α (α + 1) 2 (-lam * x) = Real.mittagLeffler α α (-lam * x) := by
    apply Complex.ofReal_injective
    simpa [Real.prabhakar_def, Real.mittagLeffler_def] using
      congrArg (fun w : ℂ ↦ (w.re : ℂ)) hc
  have hd_outer : HasDerivAt (Real.mittagLefflerOne α)
      (Real.prabhakar α (α + 1) 2 (-lam * x)) (-lam * x) :=
    Real.hasDerivAt_mittagLeffler hα 1 (-lam * x)
  have hd_inner : HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) x := by
    simpa using (hasDerivAt_id x).const_mul (-lam)
  refine (hd_outer.comp x hd_inner).congr_deriv ?_
  have hpr : Real.prabhakar α (α + 1) 2 (-lam * x) = α⁻¹ * Real.mittagLeffler α α (-lam * x) := by
    rw [← hr]; field_simp [hα.ne']
  rw [hpr]; ring

/-- Lemma 2.2, Equation (4) (`pot_paper.tex:204-205`): corrected form of the first Mittag-Leffler
derivative identity (with $\alpha / \lambda$ in place of $\alpha \lambda$). -/
theorem eqn_ML_recur1_repaired {α : ℝ} (hα : 0 < α) {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s))
      (-lam / α * Real.mittagLeffler α α (-lam * x)) x ∧
      (α / lam) * deriv (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s)) x =
        -Real.mittagLeffler α α (-lam * x) := by
  have hd := hasDerivAt_mittagLefflerOne_neg_mul hα lam x
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  field_simp [hα.ne', hlam]

/-- Repaired derivative identity `(α / lam) * deriv ... = -Real.mittagLeffler α α (-lam * x)`
for Lemma 2.2, Equation (4). -/
theorem eqn_ML_recur1_deriv_repaired {α : ℝ} (hα : 0 < α) {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    (α / lam) * deriv (fun s : ℝ ↦ Real.mittagLefflerOne α (-lam * s)) x =
      -Real.mittagLeffler α α (-lam * x) :=
  (eqn_ML_recur1_repaired hα hlam x).2

/-- Fractional power-kernel derivative $\frac{\mathrm{d}}{\mathrm{d}s} E_\alpha(-\lambda s^\alpha)
= -\lambda s^{\alpha - 1} E_{\alpha,\alpha}(-\lambda s^\alpha)$ on $(0, \infty)$. -/
theorem eqn_ML_recur1_rpow {α : ℝ} (hα : 0 < α) (lam : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ Real.mittagLefflerOne α (-lam * t ^ α))
      (-lam * s ^ (α - 1) * Real.mittagLeffler α α (-lam * s ^ α)) s :=
  Real.hasDerivAt_mittagLefflerOne_mul_rpow hα (-lam) hs

/-- Lemma 2.2, Equation (5) (real case):
$\frac{\mathrm{d}}{\mathrm{d}x} \bigl(x^{\beta - 1} E_{\alpha,\beta}(\lambda x^\alpha)\bigr) =
x^{\beta - 2} E_{\alpha,\beta-1}(\lambda x^\alpha)$ for $\alpha > 0$, $\beta > 1$,
$\lambda \in \mathbb{R}$, and $x > 0$. -/
theorem eqn_ML_recur2_real {α : ℝ} (hα : 0 < α) (β lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ (β - 1) * Real.mittagLeffler α β (lam * t ^ α))
      (x ^ (β - 2) * Real.mittagLeffler α (β - 1) (lam * x ^ α)) x := by
  have hd := Real.hasDerivAt_rpow_mul_prabhakar hα β 1 lam hx
  simpa only [Real.prabhakar_one_gamma] using hd

/-- Lemma 2.2, Equation (5) (`pot_paper.tex:207-211`): complex-parameter fractional power-kernel
recurrence $\frac{\mathrm{d}}{\mathrm{d}x} \bigl(x^{\beta - 1} E_{\alpha,\beta}(\lambda
x^\alpha)\bigr) = x^{\beta - 2} E_{\alpha,\beta-1}(\lambda x^\alpha)$ for
$\mathrm{Re}(\alpha) > 0$, $\beta \in \mathbb{C}$ (in particular $\mathrm{Re}(\beta) > 1$),
$\lambda \in \mathbb{R}$, and $x > 0$. -/
theorem eqn_ML_recur2 {α : ℂ} (hα : 0 < α.re) (β : ℂ) (lam : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ (t : ℂ) ^ (β - 1) * Complex.mittagLeffler α β ((lam : ℂ) * (t : ℂ) ^ α))
      ((x : ℂ) ^ (β - 2) * Complex.mittagLeffler α (β - 1) ((lam : ℂ) * (x : ℂ) ^ α)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hd_pow1 :
      HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (β - 1)) ((β - 1) * (x : ℂ) ^ (β - 1 - 1)) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).cpow_const hslit).comp_ofReal
  have hd_in : HasDerivAt (fun t : ℝ ↦ (lam : ℂ) * (t : ℂ) ^ α)
      ((lam : ℂ) * (α * (x : ℂ) ^ (α - 1))) x := by
    simpa using (((hasDerivAt_id (x : ℂ)).cpow_const hslit).comp_ofReal).const_mul (lam : ℂ)
  have hd_ml : HasDerivAt (fun t : ℝ ↦ Complex.mittagLeffler α β ((lam : ℂ) * (t : ℂ) ^ α))
      (Complex.prabhakar α (α + β) 2 ((lam : ℂ) * (x : ℂ) ^ α) *
        ((lam : ℂ) * (α * (x : ℂ) ^ (α - 1)))) x :=
    (Complex.hasDerivAt_mittagLeffler hα β _).comp x hd_in
  refine (hd_pow1.mul hd_ml).congr_deriv ?_
  have hpow1 : (x : ℂ) ^ (β - 1 - 1) = (x : ℂ) ^ (β - 2) := by congr 1; ring
  have hpow2 : (x : ℂ) ^ (β - 1) * (x : ℂ) ^ (α - 1) = (x : ℂ) ^ (β - 2) * (x : ℂ) ^ α := by
    rw [← Complex.cpow_add _ _ hx_ne, ← Complex.cpow_add _ _ hx_ne]
    congr 1; ring
  have hsub := Complex.sub_one_mul_prabhakar_add hα β 1 ((lam : ℂ) * (x : ℂ) ^ α)
  simp only [mul_one, one_add_one_eq_two, Complex.prabhakar_one_gamma] at hsub
  rw [hpow1, ← hsub]
  linear_combination
    (lam : ℂ) * α * Complex.prabhakar α (α + β) 2 ((lam : ℂ) * (x : ℂ) ^ α) * hpow2

/-- Counterexample refuting the spurious numerator factor $a$ in Lemma 2.2, Equation (6): at
$\alpha = 1$, $\beta = 1$, $a = 2$, $z = 1$, the derivative is $2 \mathrm{e}^2$ whereas the
claimed right-hand side is $4 \mathrm{e}^2$. -/
theorem not_eqn_ML_recur3 :
    ¬ (∀ α β : ℂ, 0 < α.re → 0 < β.re → ∀ a : ℝ, ∀ z : ℂ, z ≠ 0 →
      deriv (fun w ↦ Complex.mittagLeffler α β ((a : ℂ) * w)) z =
        (a : ℂ) / (α * z) * (Complex.mittagLeffler α (β - 1) ((a : ℂ) * z) -
          (β - 1) * Complex.mittagLeffler α β ((a : ℂ) * z))) := by
  intro h
  have h1 := h 1 1 (by simp) (by simp) 2 1 one_ne_zero
  have hfun : (fun w : ℂ ↦ Complex.mittagLeffler 1 1 (((2 : ℝ) : ℂ) * w)) =
      fun w : ℂ ↦ Complex.exp (2 * w) := by
    ext w; rw [Complex.mittagLeffler_one_one]; push_cast; rfl
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * w)) (2 * Complex.exp (2 * 1)) 1 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) 2 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_mul (2 : ℂ)
    simpa [mul_comm] using hlin.cexp
  have hml0 : Complex.mittagLeffler 1 0 2 = 2 * Complex.exp 2 := by
    have hs := Complex.mul_mittagLeffler_add_left (α := 1) (by simp) 0 2
    simpa [add_zero, Complex.Gamma_zero, inv_zero, sub_zero, Complex.mittagLeffler_one_one] using
      hs.symm
  rw [hfun, hd.deriv] at h1
  simp only [Complex.ofReal_ofNat, mul_one, sub_self, zero_mul, sub_zero, div_one, hml0]
    at h1
  have hdiff : (2 : ℂ) * Complex.exp 2 = 0 := by linear_combination -h1
  exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero 2) hdiff

/-- Lemma 2.2, Equation (6) (`pot_paper.tex:213-217`): corrected form of the third Mittag-Leffler
derivative identity (removing the spurious factor $a$ from the numerator of $1/(\alpha z)$). -/
theorem eqn_ML_recur3_repaired {α β : ℂ} (hα : 0 < α.re) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun w ↦ Complex.mittagLeffler α β ((a : ℂ) * w))
      (1 / (α * z) * (Complex.mittagLeffler α (β - 1) ((a : ℂ) * z) -
        (β - 1) * Complex.mittagLeffler α β ((a : ℂ) * z))) z := by
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hlin : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w) (a : ℂ) z := by
    simpa using (hasDerivAt_id z).const_mul (a : ℂ)
  have hd := (Complex.hasDerivAt_mittagLeffler hα β ((a : ℂ) * z)).comp z hlin
  refine hd.congr_deriv ?_
  have hsub := Complex.sub_one_mul_prabhakar_add hα β 1 ((a : ℂ) * z)
  simp only [mul_one, one_add_one_eq_two, Complex.prabhakar_one_gamma] at hsub
  have hmul : α * z * (Complex.prabhakar α (α + β) 2 ((a : ℂ) * z) * (a : ℂ)) =
      Complex.mittagLeffler α (β - 1) ((a : ℂ) * z) -
        (β - 1) * Complex.mittagLeffler α β ((a : ℂ) * z) := by
    linear_combination hsub
  field_simp [hα_ne, hz]
  linear_combination hmul

/-- Repaired `deriv` form of Lemma 2.2, Equation (6). -/
theorem eqn_ML_recur3_deriv_repaired {α β : ℂ} (hα : 0 < α.re) (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w ↦ Complex.mittagLeffler α β ((a : ℂ) * w)) z =
      1 / (α * z) * (Complex.mittagLeffler α (β - 1) ((a : ℂ) * z) -
        (β - 1) * Complex.mittagLeffler α β ((a : ℂ) * z)) :=
  (eqn_ML_recur3_repaired hα a hz).deriv

/-! ### 4. Large-argument asymptotic expansion along the negative real axis -/

/-- Lemma 2.3, Equation (7) (`pot_paper.tex:220-228`): Poincaré asymptotic expansion of
$E_{\alpha,\beta}(-z)$ as $z \to +\infty$ for $\alpha \in (0, 1]$, $\beta \in \mathbb{R}$, and
$N \in \mathbb{N}$, together with the uniform remainder bound for all $z > 0$. -/
theorem lem_mlf_asymptotic {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (β : ℝ) (N : ℕ) :
    ((fun z : ℝ ↦ Real.mittagLeffler α β (-z) -
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) / Real.Gamma (β - α * k) / z ^ k) =O[atTop]
        fun z : ℝ ↦ (z ^ (N + 1))⁻¹) ∧
      ∃ C > 0, ∀ z : ℝ, 0 < z →
        |Real.mittagLeffler α β (-z) -
          ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) / Real.Gamma (β - α * k) / z ^ k| ≤
          C / z ^ (N + 1) := by
  obtain ⟨C, hC, hbd⟩ :=
    Real.exists_abs_mittagLeffler_neg_sub_sum_le_div_pow hα0 (by linarith) β N
  have hsum_eq : ∀ z : ℝ, 0 < z →
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) / Real.Gamma (β - α * k) / z ^ k) =
        ∑ k ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ (k + 1) * (Real.Gamma (β - α * k))⁻¹ * z ^ (-(k : ℝ)) := by
    intro z hz
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hsign : (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ (k + 1) := by
      have hk_eq : k + 1 = (k - 1) + 2 := by omega
      rw [hk_eq, pow_add]; norm_num
    rw [hsign, Real.rpow_neg hz.le, Real.rpow_natCast, div_eq_mul_inv, div_eq_mul_inv]
  have hunif : ∃ C > 0, ∀ z : ℝ, 0 < z →
      |Real.mittagLeffler α β (-z) -
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℝ) ^ (k - 1) / Real.Gamma (β - α * k) / z ^ k| ≤
        C / z ^ (N + 1) := by
    refine ⟨C, hC, fun z hz ↦ ?_⟩
    rw [hsum_eq z hz]
    exact hbd z hz
  refine ⟨?_, hunif⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hz (N + 1))),
    ← div_eq_mul_inv, hsum_eq z hz]
  exact hbd z hz

end Papers.arxiv_1811_05971
