module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: R. Kargar and J. Sokół, "On starlike functions related
with the convex conic domain", arXiv:1811.10294 (v1),
https://arxiv.org/abs/1811.10294. Original paper copyright (c) 2018 the
authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Papers.arxiv_1811_10294.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Generalized Bessel, Hypergeometric, and Hadamard Convolution Functions

This module formalizes the special functions and Hadamard convolution construction from Section 3
(lines 322–384) of R. Kargar and J. Sokół, *On starlike functions related with the convex conic
domain* (`arXiv:1811.10294v1`, dated 2018-11-26):

* The generalized Bessel function of the first kind $w_{d, e, \delta}$
  (`Papers.arxiv_1811_10294.genBesselW`), modeled via the regularized hypergeometric function
  ${}_0\tilde{F}_1$ (`Complex.regularizedHGFun`), together with Porwal–Dixit's entire normalized
  transformation $\mathcal{U}_{d, e, \delta}$ (`Papers.arxiv_1811_10294.normGenBesselU`), its
  power series expansion (`Papers.arxiv_1811_10294.hasSum_normGenBesselU`), Taylor coefficients
  (`Papers.arxiv_1811_10294.taylorCoeffZero_normGenBesselU`), and algebraic transformation from
  $w_{d, e, \delta}$ (`Papers.arxiv_1811_10294.normGenBesselU_eq_transform_genBesselW`).
* Unit-disc differentiability, Taylor coefficient identification, and Gauss summation at $z = 1$
  for `ordinaryHypergeometric`
  (`Papers.arxiv_1811_10294.differentiableOn_ordinaryHypergeometric_ball`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_ordinaryHypergeometric`,
  `Papers.arxiv_1811_10294.ordinaryHypergeometric_at_one_sum_eq`,
  `Papers.arxiv_1811_10294.ordinaryHypergeometric_one_eq`,
  `Papers.arxiv_1811_10294.not_summable_ordinaryHypergeometricCoefficient_three_one_one`).
* The $p$-th order hypergeometric–Bessel Hadamard convolution function
  $\mathcal{I}_{c, d}^{a, b}(p, e, \delta)(z) =
  z^p (F(a, b; c; \cdot) * \mathcal{U}_{d, e, \delta})(z)$
  (`Papers.arxiv_1811_10294.hypergeomBesselConvOp`, written informally with
  `: \mathcal{A}_p \to \mathcal{A}_p` on line 369 for a fixed parameter-indexed analytic function
  in $z$), its unit-disc analyticity, power series expansion, Taylor coefficients, membership in
  `Papers.arxiv_1811_10294.IsNormalizedAnalyticOfOrder p`, and absolute summability and explicit
  Pochhammer reduction of its weighted tail coefficient series.

## Main declarations

* `Papers.arxiv_1811_10294.genBesselW`, `Papers.arxiv_1811_10294.hasSum_genBesselW`: the
  generalized Bessel function $w_{d, e, \delta}$ and its series representation on
  $\mathbb{C} \setminus \{0\}$.
* `Papers.arxiv_1811_10294.normGenBesselU`, `Papers.arxiv_1811_10294.normGenBesselU_zero`,
  `Papers.arxiv_1811_10294.analyticOnNhd_normGenBesselU`,
  `Papers.arxiv_1811_10294.differentiableOn_normGenBesselU_univ`,
  `Papers.arxiv_1811_10294.hasSum_normGenBesselU`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_normGenBesselU`,
  `Papers.arxiv_1811_10294.normGenBesselU_eq_transform_genBesselW`: Porwal–Dixit's entire
  normalized generalized Bessel function $\mathcal{U}_{d, e, \delta}$.
* `Papers.arxiv_1811_10294.differentiableOn_ordinaryHypergeometric_ball`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_ordinaryHypergeometric`,
  `Papers.arxiv_1811_10294.ordinaryHypergeometric_at_one_sum_eq`,
  `Papers.arxiv_1811_10294.ordinaryHypergeometric_one_eq`,
  `Papers.arxiv_1811_10294.not_summable_ordinaryHypergeometricCoefficient_three_one_one`:
  unit-disc Taylor and $z = 1$ Gauss summation bridges for `ordinaryHypergeometric`.
* `Papers.arxiv_1811_10294.hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.hypergeomBesselConvOp_one_eq`,
  `Papers.arxiv_1811_10294.analyticOnNhd_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.differentiableOn_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.hasSum_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.hasSum_hypergeomBesselConvOp_tail`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_hypergeomBesselConvOp_lt`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_hypergeomBesselConvOp_self`,
  `Papers.arxiv_1811_10294.taylorCoeffZero_hypergeomBesselConvOp_add`,
  `Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_hypergeomBesselConvOp`,
  `Papers.arxiv_1811_10294.isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_of_re_pos`:
  the convolution function $\mathcal{I}_{c, d}^{a, b}(p, e, \delta)$ and its normalized series.
* `Papers.arxiv_1811_10294.norm_taylorCoeffZero_hypergeomBesselConvOp_add`,
  `Papers.arxiv_1811_10294.summable_hypergeomBesselConvOp_weighted`,
  `Papers.arxiv_1811_10294.summable_hypergeomBesselConvOp_pochhammer_weighted`,
  `Papers.arxiv_1811_10294.tsum_hypergeomBesselConvOp_weighted_eq`:
  explicit Pochhammer norm formula and summability of the weighted tail coefficient series.

## Source correspondence

In `main.tex` (`arXiv:1811.10294v1`, Section 3, lines 322–384):

* Lines 325–352 ($w_{d,e,\delta}$, $\mathcal{U}_{d,e,\delta}$, and Eq. (3.1)): `genBesselW`,
  `hasSum_genBesselW`, `normGenBesselU`, `normGenBesselU_zero`, `analyticOnNhd_normGenBesselU`,
  `differentiableOn_normGenBesselU_univ`, `hasSum_normGenBesselU`,
  `taylorCoeffZero_normGenBesselU`, `normGenBesselU_eq_transform_genBesselW`,
  `normGenBesselU_zero_delta`.
* Lines 354–366 (Eq. (3.2) and Gauss summation at $z = 1$):
  `differentiableOn_ordinaryHypergeometric_ball`, `taylorCoeffZero_ordinaryHypergeometric`,
  `ordinaryHypergeometric_at_one_sum_eq`, `ordinaryHypergeometric_one_eq`,
  `not_summable_ordinaryHypergeometricCoefficient_three_one_one`.
* Lines 367–383 ($\mathcal{I}_{c,d}^{a,b}(p, e, \delta)$ and $\mathcal{I}_{c,d}^{a,b}(e, \delta)$):
  `hypergeomBesselConvOp`, `hypergeomBesselConvOp_one_eq`,
  `analyticOnNhd_hypergeomBesselConvOp`, `differentiableOn_hypergeomBesselConvOp`,
  `hasSum_hypergeomBesselConvOp`, `hasSum_hypergeomBesselConvOp_tail`,
  `taylorCoeffZero_hypergeomBesselConvOp_lt`, `taylorCoeffZero_hypergeomBesselConvOp_self`,
  `taylorCoeffZero_hypergeomBesselConvOp_add`,
  `isNormalizedAnalyticOfOrder_hypergeomBesselConvOp`,
  `isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_of_re_pos`,
  `hypergeomBesselConvOp_zero_delta_eq`,
  `not_isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_pole`,
  `norm_taylorCoeffZero_hypergeomBesselConvOp_add`,
  `summable_hypergeomBesselConvOp_weighted`,
  `summable_hypergeomBesselConvOp_pochhammer_weighted`,
  `tsum_hypergeomBesselConvOp_weighted_eq`.

## Formalization notes

* In `main.tex` (`arXiv:1811.10294v1`) line 361, the inline convergence condition
  $\mathrm{Re}(a - b - c) > 0$ for $F(a, b; c; 1)$ is a typographical slip for the Gauss
  convergence condition $\mathrm{Re}(c - a - b) > 0$ stated in the displayed formula on line 365
  (`ordinaryHypergeometric_at_one_sum_eq`, refuted for $\mathrm{Re}(a-b-c) > 0$ by
  `not_summable_ordinaryHypergeometricCoefficient_three_one_one`). See `README.md`
  (`## Formalization Notes`).
-/

public section
noncomputable section

open Complex Filter Metric Polynomial Set Topology
open scoped Nat

namespace Papers.arxiv_1811_10294

/-! ### Private Pochhammer and complex-power helpers -/

private lemma ascPochhammer_eval_ne_zero_of_ne_neg_nat {w : ℂ}
    (hw : ∀ n : ℕ, w ≠ -(n : ℂ)) (k : ℕ) :
    (ascPochhammer ℂ k).eval w ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨j, -, hj⟩
  exact hw j (by linear_combination hj)

private lemma ascPochhammer_eval_ofReal (x : ℝ) (m : ℕ) :
    (ascPochhammer ℂ m).eval (x : ℂ) = (((ascPochhammer ℝ m).eval x : ℝ) : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    push_cast
    ring

private lemma ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 < (ascPochhammer ℝ m).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

/-! ### Generalized Bessel $w_{d, e, \delta}$ and normalized $\mathcal{U}_{d, e, \delta}$ -/

/-- The generalized Bessel function of the first kind $w_{d, e, \delta}(z)$ of complex order `d`,
modeled via the regularized hypergeometric function ${}_0\tilde{F}_1$:
`(z / 2) ^ d * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * (z / 2) ^ 2)`. -/
@[expose] def genBesselW (d e δ z : ℂ) : ℂ :=
  (z / 2) ^ d * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * (z / 2) ^ 2)

theorem genBesselW_def (d e δ : ℂ) :
    genBesselW d e δ =
      fun z ↦ (z / 2) ^ d * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * (z / 2) ^ 2) := rfl

theorem genBesselW_apply (d e δ z : ℂ) :
    genBesselW d e δ z =
      (z / 2) ^ d * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * (z / 2) ^ 2) := rfl

/-- Power-series representation of `genBesselW` away from the branch point `z = 0`:
$w_{d, e, \delta}(z) = \sum_{k=0}^\infty \frac{(-1)^k \delta^k}{k! \, \Gamma(d + k + (e + 1)/2)}
(z / 2)^{2k + d}$. -/
theorem hasSum_genBesselW (d e δ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ ↦
        (-1 : ℂ) ^ k * δ ^ k / (k ! * Gamma (d + k + (e + 1) / 2)) *
          (z / 2) ^ (2 * (k : ℂ) + d))
      (genBesselW d e δ z) := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hreg := (hasSum_regularizedHGFun (a := 0) (b := {d + (e + 1) / 2}) (by simp)
    (-δ * (z / 2) ^ 2)).mul_left ((z / 2) ^ d)
  rw [← genBesselW_apply] at hreg
  refine hreg.congr_fun fun k ↦ ?_
  have hcpow : (z / 2) ^ (2 * (k : ℂ) + d) = ((z / 2) ^ 2) ^ k * (z / 2) ^ d := by
    rw [cpow_add _ _ hw, show (2 : ℂ) * (k : ℂ) = ((2 * k : ℕ) : ℂ) by push_cast; rfl,
      cpow_natCast, pow_mul]
  have hneg : (-δ * (z / 2) ^ 2) ^ k = (-1 : ℂ) ^ k * δ ^ k * ((z / 2) ^ 2) ^ k := by
    rw [show -δ * (z / 2) ^ 2 = (-1 : ℂ) * δ * (z / 2) ^ 2 by ring, mul_pow, mul_pow]
  rw [regularizedHGFunCoeff_zero_singleton, hcpow, hneg,
    show d + (e + 1) / 2 + (k : ℂ) = d + k + (e + 1) / 2 by ring, div_eq_mul_inv]
  ring

/-- Porwal–Dixit's entire normalized generalized Bessel function $\mathcal{U}_{d, e, \delta}(z)$,
defined across all of `ℂ` via the regularized hypergeometric function ${}_0\tilde{F}_1$:
`Gamma (d + (e + 1) / 2) * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * z / 4)`. -/
@[expose] def normGenBesselU (d e δ z : ℂ) : ℂ :=
  Gamma (d + (e + 1) / 2) * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * z / 4)

theorem normGenBesselU_def (d e δ : ℂ) :
    normGenBesselU d e δ =
      fun z ↦ Gamma (d + (e + 1) / 2) * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * z / 4) := rfl

theorem normGenBesselU_apply (d e δ z : ℂ) :
    normGenBesselU d e δ z =
      Gamma (d + (e + 1) / 2) * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * z / 4) := rfl

/-- At `z = 0`, `normGenBesselU d e δ 0 = 1` whenever `d + (e + 1) / 2` avoids nonpositive
integers. -/
@[simp] theorem normGenBesselU_zero {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) :
    normGenBesselU d e δ 0 = 1 := by
  rw [normGenBesselU_apply, mul_zero, zero_div, regularizedHGFun_zero,
    regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero, Nat.cast_one, one_mul,
    Nat.cast_zero, add_zero]
  exact mul_inv_cancel₀ (Gamma_ne_zero hu)

/-- At `δ = 0`, `normGenBesselU d e 0 z = 1` for every `z : ℂ` whenever `d + (e + 1) / 2` avoids
nonpositive integers. -/
theorem normGenBesselU_zero_delta {d e : ℂ} (z : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) :
    normGenBesselU d e 0 z = 1 := by
  rw [normGenBesselU_apply, neg_zero, zero_mul, zero_div]
  simpa [normGenBesselU_apply] using normGenBesselU_zero (0 : ℂ) hu

/-- `normGenBesselU d e δ` is analytic on all of `ℂ` (`Set.univ`) for all parameters `d, e, δ`. -/
theorem analyticOnNhd_normGenBesselU (d e δ : ℂ) :
    AnalyticOnNhd ℂ (normGenBesselU d e δ) Set.univ := by
  intro z _
  rw [normGenBesselU_def]
  fun_prop

/-- `normGenBesselU d e δ` is complex differentiable on `Set.univ` for all parameters `d, e, δ`. -/
theorem differentiableOn_normGenBesselU_univ (d e δ : ℂ) :
    DifferentiableOn ℂ (normGenBesselU d e δ) Set.univ :=
  (analyticOnNhd_normGenBesselU d e δ).differentiableOn

private lemma hasSum_normGenBesselU_raw (d e δ z : ℂ) :
    HasSum (fun k : ℕ ↦
        (Gamma (d + (e + 1) / 2) * regularizedHGFunCoeff 0 {d + (e + 1) / 2} k *
          (-δ / 4) ^ k) * z ^ k)
      (normGenBesselU d e δ z) := by
  have h := (hasSum_regularizedHGFun (a := 0) (b := {d + (e + 1) / 2}) (by simp)
    (-δ * z / 4)).mul_left (Gamma (d + (e + 1) / 2))
  rw [← normGenBesselU_apply] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show -δ * z / 4 = (-δ / 4) * z by ring, mul_pow]
  ring

private lemma taylorCoeffZero_normGenBesselU_raw (d e δ : ℂ) (k : ℕ) :
    taylorCoeffZero (normGenBesselU d e δ) k =
      Gamma (d + (e + 1) / 2) * regularizedHGFunCoeff 0 {d + (e + 1) / 2} k * (-δ / 4) ^ k :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_normGenBesselU_raw d e δ z) k

/-- Entire Pochhammer power-series expansion of `normGenBesselU` when `d + (e + 1) / 2` avoids
nonpositive integers:
$\mathcal{U}_{d, e, \delta}(z) = \sum_{k=0}^\infty \frac{(-1)^k (\delta/4)^k}{(d + (e+1)/2)_k \, k!}
z^k$. -/
theorem hasSum_normGenBesselU {d e : ℂ} (δ z : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ ↦
        (-1 : ℂ) ^ k * (δ / 4) ^ k /
          (Polynomial.eval (d + (e + 1) / 2) (ascPochhammer ℂ k) * (k ! : ℂ)) * z ^ k)
      (normGenBesselU d e δ z) := by
  let u : ℂ := d + (e + 1) / 2
  have hGu : Gamma u ≠ 0 := Gamma_ne_zero hu
  refine (hasSum_normGenBesselU_raw d e δ z).congr_fun fun k ↦ ?_
  have hGuk : Gamma (u + k) = (ascPochhammer ℂ k).eval u * Gamma u :=
    (div_eq_iff hGu).mp (Gamma_add_nat_div_Gamma_eq u hu)
  have hpoch : (ascPochhammer ℂ k).eval u ≠ 0 := ascPochhammer_eval_ne_zero_of_ne_neg_nat hu k
  have hfac : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  change (-1 : ℂ) ^ k * (δ / 4) ^ k / ((ascPochhammer ℂ k).eval u * (k ! : ℂ)) * z ^ k =
    (Gamma u * regularizedHGFunCoeff 0 {u} k * (-δ / 4) ^ k) * z ^ k
  rw [regularizedHGFunCoeff_zero_singleton, hGuk,
    show -δ / 4 = (-1 : ℂ) * (δ / 4) by ring, mul_pow]
  field_simp [hGu, hpoch, hfac]

/-- The `k`-th Taylor coefficient at `0` of `normGenBesselU d e δ` when `d + (e + 1) / 2` avoids
nonpositive integers. -/
theorem taylorCoeffZero_normGenBesselU {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) (k : ℕ) :
    taylorCoeffZero (normGenBesselU d e δ) k =
      (-1 : ℂ) ^ k * (δ / 4) ^ k /
        (Polynomial.eval (d + (e + 1) / 2) (ascPochhammer ℂ k) * (k ! : ℂ)) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun z _ ↦ hasSum_normGenBesselU δ z hu) k

/-- Porwal–Dixit's transformation relating `genBesselW` and `normGenBesselU` for every `z ≠ 0`
(in particular on `Complex.slitPlane`):
$2^d \Gamma(d + (e + 1)/2) z^{-d/2} w_{d, e, \delta}(z^{1/2}) = \mathcal{U}_{d, e, \delta}(z)$. -/
theorem normGenBesselU_eq_transform_genBesselW (d e δ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (2 : ℂ) ^ d * Gamma (d + (e + 1) / 2) * z ^ (-d / 2) *
        genBesselW d e δ (z ^ (1 / 2 : ℂ)) =
      normGenBesselU d e δ z := by
  have hsq : -δ * (z ^ (1 / 2 : ℂ) / 2) ^ 2 = -δ * z / 4 := by
    rw [div_pow, sq (z ^ (1 / 2 : ℂ)), ← cpow_add _ _ hz,
      show (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 by norm_num, cpow_one]
    ring
  have hquot_exp : z ^ (1 / 2 : ℂ) / 2 = exp (log z / 2 - log 2) := by
    calc z ^ (1 / 2 : ℂ) / 2
        = exp (log z / 2) / exp (log 2) := by
            rw [cpow_def_of_ne_zero hz (1 / 2 : ℂ), ← div_eq_mul_one_div, exp_log two_ne_zero]
      _ = exp (log z / 2 - log 2) := (exp_sub _ _).symm
  have him : (log z / 2 - log 2).im = z.arg / 2 := by
    simp [div_eq_mul_inv, log_im]
  have hlog_quot : log (z ^ (1 / 2 : ℂ) / 2) = log z / 2 - log 2 := by
    rw [hquot_exp]
    refine log_exp ?_ ?_
    · rw [him]; linarith [neg_pi_lt_arg z, Real.pi_pos]
    · rw [him]; linarith [arg_le_pi z, Real.pi_pos]
  have hquot_ne : z ^ (1 / 2 : ℂ) / 2 ≠ 0 := by
    rw [hquot_exp]
    exact exp_ne_zero _
  have hpref : (2 : ℂ) ^ d * z ^ (-d / 2) * (z ^ (1 / 2 : ℂ) / 2) ^ d = 1 := by
    rw [cpow_def_of_ne_zero two_ne_zero d, cpow_def_of_ne_zero hz (-d / 2),
      cpow_def_of_ne_zero hquot_ne d, hlog_quot, ← exp_add, ← exp_add,
      show log 2 * d + log z * (-d / 2) + (log z / 2 - log 2) * d = 0 by ring, exp_zero]
  rw [genBesselW_apply, normGenBesselU_apply, hsq]
  linear_combination
    Gamma (d + (e + 1) / 2) * regularizedHGFun 0 {d + (e + 1) / 2} (-δ * z / 4) * hpref

/-! ### Unit-disc Taylor and $z = 1$ Gauss summation bridges for `ordinaryHypergeometric` -/

/-- Gauss's hypergeometric function `ordinaryHypergeometric a b c` is complex differentiable on
`Metric.ball (0 : ℂ) 1` for all parameters `a, b, c : ℂ`. -/
theorem differentiableOn_ordinaryHypergeometric_ball (a b c : ℂ) :
    DifferentiableOn ℂ (ordinaryHypergeometric a b c : ℂ → ℂ) (Metric.ball (0 : ℂ) 1) :=
  (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).differentiableOn

/-- The `k`-th Taylor coefficient at `0` of `ordinaryHypergeometric a b c` equals
`ordinaryHypergeometricCoefficient a b c k`. -/
theorem taylorCoeffZero_ordinaryHypergeometric (a b c : ℂ) (k : ℕ) :
    taylorCoeffZero (ordinaryHypergeometric a b c) k =
      ordinaryHypergeometricCoefficient a b c k :=
  taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_ordinaryHypergeometric a b c (mem_ball_zero_iff.mp hz)) k

/-- Gauss's summation formula at `z = 1` in `HasSum` form: when `∀ n : ℕ, c + n ≠ 0` and
`0 < (c - a - b).re`, `ordinaryHypergeometricCoefficient a b c` sums to
`Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))`. -/
theorem ordinaryHypergeometric_at_one_sum_eq {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    HasSum (ordinaryHypergeometricCoefficient a b c)
      (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) :=
  hasSum_ordinaryHypergeometricCoefficient hc hcab

/-- Evaluation of `ordinaryHypergeometric a b c 1` via Gauss's summation formula when
`∀ n : ℕ, c + n ≠ 0` and `0 < (c - a - b).re`. -/
theorem ordinaryHypergeometric_one_eq {a b c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hcab : 0 < (c - a - b).re) :
    ordinaryHypergeometric a b c (1 : ℂ) =
      Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have heq := congrFun (ordinaryHypergeometric_eq_tsum (𝔸 := ℂ) a b c) 1
  simp only [one_pow, smul_eq_mul, mul_one] at heq
  exact heq.trans (tsum_ordinaryHypergeometricCoefficient hc hcab)

/-- Divergence witness showing that `0 < (a - b - c).re` does not imply convergence of the Gauss
hypergeometric series at `z = 1`: at `(a, b, c) = (3, 1, 1)`, `∀ n : ℕ, (1 : ℂ) + n ≠ 0` and
`0 < ((3 : ℂ) - 1 - 1).re`, yet `ordinaryHypergeometricCoefficient 3 1 1` is not summable. -/
theorem not_summable_ordinaryHypergeometricCoefficient_three_one_one :
    (∀ n : ℕ, (1 : ℂ) + n ≠ 0) ∧ 0 < ((3 : ℂ) - 1 - 1).re ∧
      ¬ Summable (ordinaryHypergeometricCoefficient (3 : ℂ) 1 1) := by
  have hc : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre : ((1 : ℂ) + n).re = 0 := by rw [h]; simp
    simp only [add_re, one_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨hc, by norm_num, fun hs ↦ ?_⟩
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ ‖ordinaryHypergeometricCoefficient (3 : ℂ) 1 1 n‖ := by
    intro n
    have h1_le_3 : (ascPochhammer ℝ n).eval 1 ≤ (ascPochhammer ℝ n).eval 3 := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        exact mul_le_mul ih (by linarith) (by positivity)
          (ascPochhammer_eval_pos (by norm_num) m).le
    have h1_pos : 0 < (ascPochhammer ℝ n).eval 1 := ascPochhammer_eval_pos zero_lt_one n
    have h3_pos : 0 < (ascPochhammer ℝ n).eval 3 := ascPochhammer_eval_pos (by norm_num) n
    have hfac_eq : (ascPochhammer ℝ n).eval 1 = (n ! : ℝ) := by simp [ascPochhammer_eval_one]
    simp only [ordinaryHypergeometricCoefficient, norm_mul, norm_inv, norm_natCast,
      show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num,
      ascPochhammer_eval_ofReal, Complex.norm_real, Real.norm_of_nonneg h1_pos.le,
      Real.norm_of_nonneg h3_pos.le]
    rw [hfac_eq]
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [mul_inv_cancel_right₀ hfn, inv_mul_eq_div, one_le_div (by positivity), ← hfac_eq]
    exact h1_le_3
  have hlt := (tendsto_order.mp hs.norm.tendsto_atTop_zero).2 1 zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
  linarith [hge N, hN N le_rfl]

/-! ### Hypergeometric–Bessel Hadamard convolution function $\mathcal{I}_{c, d}^{a, b}$ -/

/-- The $p$-th order hypergeometric–Bessel Hadamard convolution function
$\mathcal{I}_{c, d}^{a, b}(p, e, \delta)(z) =
z^p (F(a, b; c; \cdot) * \mathcal{U}_{d, e, \delta})(z)$. -/
@[expose] def hypergeomBesselConvOp (a b c : ℂ) (p : ℕ) (d e δ z : ℂ) : ℂ :=
  z ^ p * hadamardProd (ordinaryHypergeometric a b c) (normGenBesselU d e δ) z

theorem hypergeomBesselConvOp_def (a b c : ℂ) (p : ℕ) (d e δ : ℂ) :
    hypergeomBesselConvOp a b c p d e δ =
      fun z ↦ z ^ p * hadamardProd (ordinaryHypergeometric a b c) (normGenBesselU d e δ) z := rfl

@[simp, grind =] theorem hypergeomBesselConvOp_apply (a b c : ℂ) (p : ℕ) (d e δ z : ℂ) :
    hypergeomBesselConvOp a b c p d e δ z =
      z ^ p * hadamardProd (ordinaryHypergeometric a b c) (normGenBesselU d e δ) z := rfl

/-- At `p = 1`, `hypergeomBesselConvOp a b c 1 d e δ z` is
`z * hadamardProd (ordinaryHypergeometric a b c) (normGenBesselU d e δ) z`. -/
theorem hypergeomBesselConvOp_one_eq (a b c d e δ z : ℂ) :
    hypergeomBesselConvOp a b c 1 d e δ z =
      z * hadamardProd (ordinaryHypergeometric a b c) (normGenBesselU d e δ) z := by
  simp

/-- `hypergeomBesselConvOp a b c p d e δ` is analytic on `Metric.ball (0 : ℂ) 1` for all
parameters. -/
theorem analyticOnNhd_hypergeomBesselConvOp (a b c : ℂ) (p : ℕ) (d e δ : ℂ) :
    AnalyticOnNhd ℂ (hypergeomBesselConvOp a b c p d e δ) (Metric.ball 0 1) := by
  have had := analyticOnNhd_hadamardProd (differentiableOn_ordinaryHypergeometric_ball a b c)
    ((differentiableOn_normGenBesselU_univ d e δ).mono (Set.subset_univ _))
  exact fun z hz ↦ (analyticAt_id.pow p).mul (had z hz)

/-- `hypergeomBesselConvOp a b c p d e δ` is complex differentiable on `Metric.ball (0 : ℂ) 1`
for all parameters. -/
theorem differentiableOn_hypergeomBesselConvOp (a b c : ℂ) (p : ℕ) (d e δ : ℂ) :
    DifferentiableOn ℂ (hypergeomBesselConvOp a b c p d e δ) (Metric.ball 0 1) :=
  (analyticOnNhd_hypergeomBesselConvOp a b c p d e δ).differentiableOn

private lemma hasSum_hypergeomBesselConvOp_hadamard (a b c : ℂ) (p : ℕ) (d e δ : ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦
        (taylorCoeffZero (ordinaryHypergeometric a b c) m *
          taylorCoeffZero (normGenBesselU d e δ) m) * z ^ (p + m))
      (hypergeomBesselConvOp a b c p d e δ z) := by
  have h := (hasSum_hadamardProd (differentiableOn_ordinaryHypergeometric_ball a b c)
    ((differentiableOn_normGenBesselU_univ d e δ).mono (Set.subset_univ _)) hz).mul_left (z ^ p)
  rw [← hypergeomBesselConvOp_apply] at h
  refine h.congr_fun fun m ↦ ?_
  rw [pow_add]
  ring

private lemma taylorCoeffZero_hypergeomBesselConvOp_split (a b c : ℂ) (p : ℕ) (d e δ : ℂ)
    (k : ℕ) :
    taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) k =
      if k < p then 0
      else taylorCoeffZero (ordinaryHypergeometric a b c) (k - p) *
        taylorCoeffZero (normGenBesselU d e δ) (k - p) := by
  let coeff : ℕ → ℂ := fun n ↦
    if n < p then 0
    else taylorCoeffZero (ordinaryHypergeometric a b c) (n - p) *
      taylorCoeffZero (normGenBesselU d e δ) (n - p)
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := coeff) (fun z hz ↦ ?_) k
  rw [← hasSum_nat_add_iff' p]
  have hinit : ∑ i ∈ Finset.range p, coeff i * z ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [coeff, Finset.mem_range.mp hi]
  rw [hinit, sub_zero]
  refine (hasSum_hypergeomBesselConvOp_hadamard a b c p d e δ hz).congr_fun fun m ↦ ?_
  have hnot : ¬ p + m < p := by omega
  simp only [coeff, Nat.add_comm m p, hnot, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Power-series expansion of `hypergeomBesselConvOp` on `Metric.ball (0 : ℂ) 1` when
`d + (e + 1) / 2` avoids nonpositive integers. -/
theorem hasSum_hypergeomBesselConvOp (a b c : ℂ) (p : ℕ) {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦
        (-1 : ℂ) ^ m *
          (Polynomial.eval a (ascPochhammer ℂ m) * Polynomial.eval b (ascPochhammer ℂ m) *
            (δ / 4) ^ m) /
          (Polynomial.eval c (ascPochhammer ℂ m) *
            Polynomial.eval (d + (e + 1) / 2) (ascPochhammer ℂ m) * ((m ! : ℂ) ^ 2)) *
          z ^ (p + m))
      (hypergeomBesselConvOp a b c p d e δ z) := by
  refine (hasSum_hypergeomBesselConvOp_hadamard a b c p d e δ hz).congr_fun fun m ↦ ?_
  rw [taylorCoeffZero_ordinaryHypergeometric, taylorCoeffZero_normGenBesselU δ hu]
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv, sq, mul_inv]
  ring

/-- Vanishing of the `k`-th Taylor coefficient at `0` of `hypergeomBesselConvOp` for `k < p`. -/
theorem taylorCoeffZero_hypergeomBesselConvOp_lt (a b c : ℂ) {p : ℕ} (d e δ : ℂ) {k : ℕ}
    (hk : k < p) :
    taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) k = 0 := by
  rw [taylorCoeffZero_hypergeomBesselConvOp_split]
  simp only [hk, ↓reduceIte]

/-- Unit `p`-th Taylor coefficient at `0` of `hypergeomBesselConvOp` when `d + (e + 1) / 2` avoids
nonpositive integers. -/
theorem taylorCoeffZero_hypergeomBesselConvOp_self (a b c : ℂ) (p : ℕ) {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) :
    taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) p = 1 := by
  rw [taylorCoeffZero_hypergeomBesselConvOp_split]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, taylorCoeffZero_zero, ordinaryHypergeometric_zero,
    normGenBesselU_zero δ hu, one_mul]

/-- Explicit Pochhammer formula for the `(p + m)`-th Taylor coefficient at `0` of
`hypergeomBesselConvOp` when `d + (e + 1) / 2` avoids nonpositive integers. -/
theorem taylorCoeffZero_hypergeomBesselConvOp_add (a b c : ℂ) (p : ℕ) {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) (m : ℕ) :
    taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) (p + m) =
      (-1 : ℂ) ^ m *
        (Polynomial.eval a (ascPochhammer ℂ m) * Polynomial.eval b (ascPochhammer ℂ m) *
          (δ / 4) ^ m) /
        (Polynomial.eval c (ascPochhammer ℂ m) *
          Polynomial.eval (d + (e + 1) / 2) (ascPochhammer ℂ m) * ((m ! : ℂ) ^ 2)) := by
  have hnot : ¬ p + m < p := by omega
  rw [taylorCoeffZero_hypergeomBesselConvOp_split]
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [taylorCoeffZero_ordinaryHypergeometric, taylorCoeffZero_normGenBesselU δ hu]
  simp only [ordinaryHypergeometricCoefficient, div_eq_mul_inv, sq, mul_inv]
  ring

/-- `hypergeomBesselConvOp a b c p d e δ` belongs to `IsNormalizedAnalyticOfOrder p` whenever
`d + (e + 1) / 2` avoids nonpositive integers. -/
theorem isNormalizedAnalyticOfOrder_hypergeomBesselConvOp (a b c : ℂ) (p : ℕ) {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) :
    IsNormalizedAnalyticOfOrder p (hypergeomBesselConvOp a b c p d e δ) := by
  rw [isNormalizedAnalyticOfOrder_iff]
  exact ⟨differentiableOn_hypergeomBesselConvOp a b c p d e δ,
    fun _ hk ↦ taylorCoeffZero_hypergeomBesselConvOp_lt a b c d e δ hk,
    taylorCoeffZero_hypergeomBesselConvOp_self a b c p δ hu⟩

/-- Specialization of `isNormalizedAnalyticOfOrder_hypergeomBesselConvOp` to the half-plane
`0 < (d + (e + 1) / 2).re`. -/
theorem isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_of_re_pos (a b c : ℂ) (p : ℕ)
    {d e : ℂ} (δ : ℂ) (hu : 0 < (d + (e + 1) / 2).re) :
    IsNormalizedAnalyticOfOrder p (hypergeomBesselConvOp a b c p d e δ) :=
  isNormalizedAnalyticOfOrder_hypergeomBesselConvOp a b c p δ (ne_neg_natCast_of_re_pos hu)

/-- Tail power-series expansion
$\mathcal{I}_{c, d}^{a, b}(p, e, \delta)(z) - z^p = \sum_{m=0}^\infty (-1)^{m+1} \cdots z^{p+1+m}$
on `Metric.ball (0 : ℂ) 1` when `d + (e + 1) / 2` avoids nonpositive integers. -/
theorem hasSum_hypergeomBesselConvOp_tail (a b c : ℂ) (p : ℕ) {d e : ℂ} (δ : ℂ)
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun m : ℕ ↦
        (-1 : ℂ) ^ (m + 1) *
          (Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1)) * (δ / 4) ^ (m + 1)) /
          (Polynomial.eval c (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval (d + (e + 1) / 2) (ascPochhammer ℂ (m + 1)) *
              (((m + 1)! : ℂ) ^ 2)) *
          z ^ (p + 1 + m))
      (hypergeomBesselConvOp a b c p d e δ z - z ^ p) := by
  have hnorm := isNormalizedAnalyticOfOrder_hypergeomBesselConvOp a b c p δ hu
  refine (hnorm.hasSum_tail hz).congr_fun fun m ↦ ?_
  rw [show p + 1 + m = p + (m + 1) by omega,
    taylorCoeffZero_hypergeomBesselConvOp_add a b c p δ hu (m + 1)]

/-- At `δ = 0` on `Metric.ball (0 : ℂ) 1`, `hypergeomBesselConvOp a b c p d e 0 z = z ^ p`
whenever `d + (e + 1) / 2` avoids nonpositive integers. -/
theorem hypergeomBesselConvOp_zero_delta_eq (a b c : ℂ) (p : ℕ) {d e : ℂ}
    (hu : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hypergeomBesselConvOp a b c p d e 0 z = z ^ p := by
  have htail := hasSum_hypergeomBesselConvOp_tail a b c p 0 hu hz
  have hzero : HasSum (fun _ : ℕ ↦ (0 : ℂ)) (hypergeomBesselConvOp a b c p d e 0 z - z ^ p) :=
    htail.congr_fun fun m ↦ by simp [zero_div]
  exact sub_eq_zero.mp (hzero.unique hasSum_zero)

/-- Sharpness witness for the non-pole hypothesis `∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ)`:
at `d = -1 / 2` and `e = 0` (where `d + (e + 1) / 2 = 0`), `Gamma 0 = 0` forces
`hypergeomBesselConvOp` to vanish identically, so it is not normalized of order `p`. -/
theorem not_isNormalizedAnalyticOfOrder_hypergeomBesselConvOp_pole (a b c : ℂ) (p : ℕ) (δ : ℂ) :
    ¬ IsNormalizedAnalyticOfOrder p (hypergeomBesselConvOp a b c p (-1 / 2) 0 δ) := by
  intro hn
  have hzero : hypergeomBesselConvOp a b c p (-1 / 2) 0 δ = fun _ ↦ 0 := by
    ext z
    have hu0 : (-1 / 2 : ℂ) + (0 + 1) / 2 = 0 := by ring
    have hnorm0 : normGenBesselU (-1 / 2) 0 δ = fun _ ↦ 0 := by
      ext w
      rw [normGenBesselU_apply, hu0, Gamma_zero, zero_mul]
    rw [hypergeomBesselConvOp_apply, hnorm0, hadamardProd_apply]
    simp [taylorCoeffZero_def]
  have htc := hn.taylorCoeffZero_self
  rw [hzero, taylorCoeffZero_def] at htc
  simp at htc

/-! ### Weighted tail summability and real-denominator Pochhammer norm reduction -/

/-- Under `0 < c`, `0 ≤ δ`, `0 < u_r`, and `d + (e + 1) / 2 = u_r`, the norm of the `(p + m)`-th
Taylor coefficient of `hypergeomBesselConvOp a b c p d e δ` reduces to the nonnegative Pochhammer
quotient `‖(a)_m (b)_m‖ (δ / 4)^m / ((c)_m (u_r)_m (m!)^2)`. -/
theorem norm_taylorCoeffZero_hypergeomBesselConvOp_add (a b : ℂ) (p m : ℕ) {c : ℝ} (hc : 0 < c)
    {d e : ℂ} {δ u_r : ℝ} (hδ : 0 ≤ δ) (hu_pos : 0 < u_r)
    (hu_eq : d + (e + 1) / 2 = (u_r : ℂ)) :
    ‖taylorCoeffZero (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) (p + m)‖ =
      ‖Polynomial.eval a (ascPochhammer ℂ m) * Polynomial.eval b (ascPochhammer ℂ m)‖ *
        (δ / 4) ^ m /
        (Polynomial.eval c (ascPochhammer ℝ m) * Polynomial.eval u_r (ascPochhammer ℝ m) *
          ((m ! : ℝ) ^ 2)) := by
  have hu_ne : ∀ n : ℕ, d + (e + 1) / 2 ≠ -(n : ℂ) := by
    rw [hu_eq]
    exact ne_neg_natCast_of_re_pos (by simpa using hu_pos)
  rw [taylorCoeffZero_hypergeomBesselConvOp_add a b (c : ℂ) p (δ : ℂ) hu_ne m, hu_eq]
  change ‖(-1 : ℂ) ^ m *
      ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b * ((δ : ℂ) / 4) ^ m) /
      ((ascPochhammer ℂ m).eval (c : ℂ) * (ascPochhammer ℂ m).eval (u_r : ℂ) *
        ((m ! : ℂ) ^ 2))‖ =
    ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b‖ * (δ / 4) ^ m /
      ((ascPochhammer ℝ m).eval c * (ascPochhammer ℝ m).eval u_r * ((m ! : ℝ) ^ 2))
  have hc_pos : 0 < (ascPochhammer ℝ m).eval c := ascPochhammer_eval_pos hc m
  have hu_m_pos : 0 < (ascPochhammer ℝ m).eval u_r := ascPochhammer_eval_pos hu_pos m
  have hδ4 : 0 ≤ δ / 4 := div_nonneg hδ (by norm_num)
  have hnum : ‖(-1 : ℂ) ^ m *
      ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b * ((δ : ℂ) / 4) ^ m)‖ =
      ‖(ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b‖ * (δ / 4) ^ m := by
    rw [show ((δ : ℂ) / 4) = ((δ / 4 : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ4]
  have hden : ‖(ascPochhammer ℂ m).eval (c : ℂ) * (ascPochhammer ℂ m).eval (u_r : ℂ) *
      ((m ! : ℂ) ^ 2)‖ =
      (ascPochhammer ℝ m).eval c * (ascPochhammer ℝ m).eval u_r * ((m ! : ℝ) ^ 2) := by
    rw [ascPochhammer_eval_ofReal c m, ascPochhammer_eval_ofReal u_r m,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, Real.norm_of_nonneg hu_m_pos.le, norm_pow, norm_natCast]
  rw [norm_div, hnum, hden]

private lemma summable_succ_mul_norm_taylorCoeffZero_hypergeomBesselConvOp
    (a b c : ℂ) (p : ℕ) (d e δ : ℂ) :
    Summable fun n : ℕ ↦
      ((n : ℝ) + 1) * ‖taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) (p + n)‖ := by
  let f : ℂ → ℂ := ordinaryHypergeometric a b c
  let u : ℂ := d + (e + 1) / 2
  have hf_sum : Summable fun k : ℕ ↦ ‖taylorCoeffZero f k * (1 / 2 : ℂ) ^ k‖ :=
    (hasSum_taylorCoeffZero_mul_pow (differentiableOn_ordinaryHypergeometric_ball a b c)
      (by rw [mem_ball_zero_iff]; norm_num)).summable.norm
  let M : ℝ := ∑' k : ℕ, ‖taylorCoeffZero f k * (1 / 2 : ℂ) ^ k‖
  have hf_le : ∀ n : ℕ, ‖taylorCoeffZero f n‖ ≤ M * (2 : ℝ) ^ n := fun n ↦ by
    have hle : ‖taylorCoeffZero f n * (1 / 2 : ℂ) ^ n‖ ≤ M :=
      hf_sum.le_tsum n fun _ _ ↦ norm_nonneg _
    rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat, div_pow, one_pow,
      mul_one_div] at hle
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact (div_le_iff₀ h2pos).mp hle
  have hreg_sum : Summable fun n : ℕ ↦
      M * ‖Gamma u‖ * ‖regularizedHGFunCoeff 0 {u} n * (-δ) ^ n‖ :=
    (summable_norm_regularizedHGFun (a := 0) (b := {u}) (by simp) (-δ)).mul_left (M * ‖Gamma u‖)
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (norm_nonneg _)) (fun n ↦ ?_) hreg_sum
  have hnot : ¬ p + n < p := by omega
  rw [taylorCoeffZero_hypergeomBesselConvOp_split]
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [taylorCoeffZero_normGenBesselU_raw]
  have hn_pow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self one_lt_two)
  have h1 : ((n : ℝ) + 1) * ‖taylorCoeffZero f n‖ ≤ (2 : ℝ) ^ n * (M * (2 : ℝ) ^ n) :=
    mul_le_mul hn_pow (hf_le n) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_ofNat, ← mul_assoc]
  calc ((n : ℝ) + 1) * ‖taylorCoeffZero f n‖ *
        (‖Gamma u‖ * ‖regularizedHGFunCoeff 0 {u} n‖ * (‖δ‖ / 4) ^ n)
      ≤ ((2 : ℝ) ^ n * (M * (2 : ℝ) ^ n)) *
          (‖Gamma u‖ * ‖regularizedHGFunCoeff 0 {u} n‖ * (‖δ‖ / 4) ^ n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = M * ‖Gamma u‖ * (‖regularizedHGFunCoeff 0 {u} n‖ * ‖-δ‖ ^ n) := by
        rw [norm_neg, div_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
        have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2ne]
    _ = M * ‖Gamma u‖ * ‖regularizedHGFunCoeff 0 {u} n * (-δ) ^ n‖ := by
        rw [norm_mul, norm_pow]

/-- For all real weights `α, β : ℝ`, order `p : ℕ`, and complex parameters `a, b, c, d, e, δ : ℂ`,
the weighted tail coefficient series `(p * α + β + (p + 1 + m) * (1 - β)) *
‖taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) (p + 1 + m)‖` is summable. -/
theorem summable_hypergeomBesselConvOp_weighted (α β : ℝ) (a b c : ℂ) (p : ℕ) (d e δ : ℂ) :
    Summable fun m : ℕ ↦
      ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        ‖taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) (p + 1 + m)‖ := by
  let x : ℕ → ℝ := fun m ↦
    ‖taylorCoeffZero (hypergeomBesselConvOp a b c p d e δ) (p + 1 + m)‖
  have hdom : Summable fun m : ℕ ↦ ((m : ℝ) + 2) * x m := by
    have hshift := (summable_nat_add_iff 1).mpr
      (summable_succ_mul_norm_taylorCoeffZero_hypergeomBesselConvOp a b c p d e δ)
    refine hshift.congr fun m ↦ ?_
    dsimp only [x]
    rw [Nat.cast_add, Nat.cast_one, show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
      show p + (m + 1) = p + 1 + m by omega]
  have hs0 : Summable x :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      hdom
  have hs1 : Summable fun m : ℕ ↦ (m : ℝ) * x m :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Nat.cast_nonneg m) (norm_nonneg _))
      (fun m ↦ mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      hdom
  refine ((hs0.mul_left ((p : ℝ) * α + β + ((p : ℝ) + 1) * (1 - β))).add
    (hs1.mul_left (1 - β))).congr fun m ↦ ?_
  dsimp only [x]
  ring

/-- Summability of the explicit Pochhammer weighted tail series under `0 < c`, `0 ≤ δ`, and
`0 < u_r`. -/
theorem summable_hypergeomBesselConvOp_pochhammer_weighted (α β : ℝ) (a b : ℂ) (p : ℕ) {c : ℝ}
    (hc : 0 < c) {δ u_r : ℝ} (hδ : 0 ≤ δ) (hu_pos : 0 < u_r) :
    Summable fun m : ℕ ↦
      ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2))) := by
  have hsum := summable_hypergeomBesselConvOp_weighted α β a b (c : ℂ) p (u_r : ℂ) (-1) (δ : ℂ)
  have hu_eq : (u_r : ℂ) + ((-1 : ℂ) + 1) / 2 = (u_r : ℂ) := by ring
  refine hsum.congr fun m ↦ ?_
  rw [show p + 1 + m = p + (m + 1) by omega,
    norm_taylorCoeffZero_hypergeomBesselConvOp_add a b p (m + 1) hc hδ hu_pos hu_eq]

/-- Equality between the weighted tail coefficient `tsum` of `hypergeomBesselConvOp` and its
explicit Pochhammer `tsum` when `0 < c`, `0 ≤ δ`, `0 < u_r`, and `d + (e + 1) / 2 = u_r`. -/
theorem tsum_hypergeomBesselConvOp_weighted_eq (α β : ℝ) (a b : ℂ) (p : ℕ) {c : ℝ} (hc : 0 < c)
    {d e : ℂ} {δ u_r : ℝ} (hδ : 0 ≤ δ) (hu_pos : 0 < u_r)
    (hu_eq : d + (e + 1) / 2 = (u_r : ℂ)) :
    (∑' m : ℕ, ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        ‖taylorCoeffZero (hypergeomBesselConvOp a b (c : ℂ) p d e (δ : ℂ)) (p + 1 + m)‖) =
      ∑' m : ℕ, ((p : ℝ) * α + β + (p + 1 + m : ℝ) * (1 - β)) *
        (‖Polynomial.eval a (ascPochhammer ℂ (m + 1)) *
            Polynomial.eval b (ascPochhammer ℂ (m + 1))‖ * (δ / 4) ^ (m + 1) /
          (Polynomial.eval c (ascPochhammer ℝ (m + 1)) *
            Polynomial.eval u_r (ascPochhammer ℝ (m + 1)) * (((m + 1)! : ℝ) ^ 2))) := by
  refine tsum_congr fun m ↦ ?_
  rw [show p + 1 + m = p + (m + 1) by omega,
    norm_taylorCoeffZero_hypergeomBesselConvOp_add a b p (m + 1) hc hδ hu_pos hu_eq]

end Papers.arxiv_1811_10294

end
