module

/- Source paper attribution (adapted work):
   Adapted from: Dimiter Prodanov, "Regularized integral representations of the
   reciprocal Gamma function", arXiv:1810.11720 (v1), https://arxiv.org/abs/1810.11720.
   Copyright (c) 2018 Dimiter Prodanov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Preliminaries for Regularized Integral Representations of the Reciprocal Gamma Function

This module develops the preliminary definitions, special-function identities, Taylor remainder
bounds, principal-branch negative-axis power formulas, boundary vanishing limits, and Bochner
integrability results for Dimiter Prodanov, *Regularized integral representations of the
reciprocal $\Gamma$ function* (`arXiv:1810.11720v1`).

The integral and fractional parts $[z]$ and $\{z\} = z - [z]$ of $z \in \mathbb{R}$ are
represented directly by Mathlib's canonical `⌊z⌋` (`Int.floor`) and `Int.fract z` without
redundant aliases.

## Main declarations

- **Euler's infinite product, reflection formula, and local exponent limits**:
  - `Papers.arxiv_1810_11720.Complex.tendsto_eulerProduct_inv_Gamma`,
    `Papers.arxiv_1810_11720.Real.tendsto_eulerProduct_inv_Gamma`: unconditional convergence of
    Euler's product sequence $\prod_{k=0}^{n} (z + k) / (n^z \, n!)$ to $1 / \Gamma(z)$ for all
    $z$.
  - `Papers.arxiv_1810_11720.Complex.inv_Gamma_neg`, `Papers.arxiv_1810_11720.Real.inv_Gamma_neg`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_neg_of_gt_neg_one`: negative-argument reciprocal Gamma
    reflection identity $1 / \Gamma(-z) = -(\sin(\pi z) / \pi) \, \Gamma(z + 1)$.
  - `Papers.arxiv_1810_11720.Real.tendsto_log_exp_mul_rpow_div_log`,
    `Papers.arxiv_1810_11720.Real.tendsto_pow_mul_exp_mul_rpow_neg_zero`: Hölder exponent limit
    $\lim_{\varepsilon \to 0^+} \log(e^\varepsilon \varepsilon^{-z}) / \log \varepsilon = -z$ and
    vanishing limit $\lim_{\varepsilon \to 0^+} \varepsilon^k e^\varepsilon \varepsilon^{-z} = 0$
    for $k > \lfloor z \rfloor$.
- **Falling factorial and Gamma reduction identities**:
  - `Papers.arxiv_1810_11720.Ring.fallingFactorial`: the falling factorial
    $(z)_n = \prod_{k=0}^{n-1} (z - k)$, with its algebraic API and Gamma shift reductions
    (`Gamma_add_natCast`, `Gamma_eq_fallingFactorial_mul_Gamma_fract`,
    `Gamma_add_one_eq_fallingFactorial_mul_Gamma_fract`).
- **Truncated exponential polynomial and calculus**:
  - `Papers.arxiv_1810_11720.Ring.truncExpPoly`: the truncated exponential sum
    $e_n(x) = \sum_{k=0}^{n} x^k / k!$ for $n \in \mathbb{Z}$ with $e_n(x) = 0$ for $n < 0$,
    together with its algebraic, derivative, continuity, and holomorphy API for all
    $n \in \mathbb{Z}$.
- **Taylor remainder bounds, negative-axis powers, boundary limits, and integrability**:
  - `Papers.arxiv_1810_11720.Complex.norm_exp_sub_truncExpPoly_natCast_sub_one_le`,
    `Papers.arxiv_1810_11720.Real.abs_exp_sub_truncExpPoly_natCast_sub_one_le`: global exponential
    Taylor remainder bound $\|e^z - e_{m-1}(z)\| \le e^{\|z\|} \|z\|^m / m!$.
  - `Papers.arxiv_1810_11720.Complex.ofReal_neg_cpow`,
    `Papers.arxiv_1810_11720.Complex.ofReal_cpow_of_neg`,
    `Papers.arxiv_1810_11720.Complex.exp_neg_sub_truncExpPoly_div_cpow`: principal-branch complex
    power identities along the negative real axis.
  - `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_sub_truncExpPoly_int_div_rpow_zero`,
    `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_sub_truncExpPoly_div_rpow_zero`,
    `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_div_rpow_atTop`,
    `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_sub_truncExpPoly_int_div_rpow_atTop`,
    `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_sub_truncExpPoly_div_rpow_atTop`: boundary
    vanishing limits at $0^+$ and $+\infty$.
  - `Papers.arxiv_1810_11720.Real.integrableOn_exp_neg_sub_truncExpPoly_div_rpow`,
    `Papers.arxiv_1810_11720.Real.integrableOn_regRecipGammaIntegrand`,
    `Papers.arxiv_1810_11720.Complex.integrableOn_exp_sub_truncExpPoly_div_cpow_Iio`: Bochner
    integrability of the regularized reciprocal Gamma kernels on $(0, \infty)$ and $(-\infty, 0)$.

## Source correspondence

- `gammarep.tex` (`arXiv:1810.11720v1`):
  - Section 2 (Euler infinite product, lines 161–163):
    `Papers.arxiv_1810_11720.Complex.tendsto_eulerProduct_inv_Gamma`,
    `Papers.arxiv_1810_11720.Real.tendsto_eulerProduct_inv_Gamma`.
  - Section 2, Equation (1) (line 166): `Papers.arxiv_1810_11720.Complex.inv_Gamma_neg`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_neg`,
    `Papers.arxiv_1810_11720.Real.inv_Gamma_neg_of_gt_neg_one`.
  - Section 2 (Hölder exponent and vanishing order at $0^+$, lines 209–216):
    `Papers.arxiv_1810_11720.Real.tendsto_log_exp_mul_rpow_div_log`,
    `Papers.arxiv_1810_11720.Real.tendsto_pow_mul_exp_mul_rpow_neg_zero`.
  - Subsection 2.1, Definition 1 (lines 226–229): Mathlib's `Int.floor` (`⌊z⌋`) and
    `Int.fract`.
  - Subsection 2.1, Definition 2 (lines 235–240): `Papers.arxiv_1810_11720.Ring.fallingFactorial`,
    `Papers.arxiv_1810_11720.Complex.Gamma_add_natCast`,
    `Papers.arxiv_1810_11720.Real.Gamma_add_natCast`,
    `Papers.arxiv_1810_11720.Real.Gamma_eq_fallingFactorial_mul_Gamma_fract`,
    `Papers.arxiv_1810_11720.Real.Gamma_add_one_eq_fallingFactorial_mul_Gamma_fract`.
  - Subsection 2.1, Definition 3 (lines 247–253): `Papers.arxiv_1810_11720.Ring.truncExpPoly` and
    its algebraic and differential API.
  - Section 3 (endpoint limits $L_z = 0$ and $M_z = 0$ and kernel integrability, lines 281–315):
    `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_sub_truncExpPoly_div_rpow_zero`,
    `Papers.arxiv_1810_11720.Real.tendsto_exp_neg_sub_truncExpPoly_div_rpow_atTop`,
    `Papers.arxiv_1810_11720.Real.integrableOn_exp_neg_sub_truncExpPoly_div_rpow`,
    `Papers.arxiv_1810_11720.Real.integrableOn_regRecipGammaIntegrand`,
    `Papers.arxiv_1810_11720.Complex.integrableOn_exp_sub_truncExpPoly_div_cpow_Iio`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_1810_11720

/-! ### Euler's infinite product, reflection formula, and local limits at $0^+$ -/

namespace Complex

/-- Euler's infinite product representation of the reciprocal Gamma function: for every
$z \in \mathbb{C}$ (including non-positive integers where $\Gamma(z)^{-1} = 0$), the sequence
$n \mapsto \prod_{k=0}^{n} (z + k) / (n^z \, n!)$ converges to $\Gamma(z)^{-1}$ as
$n \to \infty$. -/
theorem tendsto_eulerProduct_inv_Gamma (z : ℂ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) / ((n : ℂ) ^ z * (n.factorial : ℂ)))
      Filter.atTop (nhds (Complex.Gamma z)⁻¹) := by
  by_cases hz : ∃ m : ℕ, z = -(m : ℂ)
  · rcases hz with ⟨m, rfl⟩
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hzero : ∏ k ∈ Finset.range (n + 1), (-(m : ℂ) + (k : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) (neg_add_cancel (m : ℂ))
    simp [hzero]
  · push Not at hz
    have hinv := (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero hz)
    refine hinv.congr fun n ↦ ?_
    simp [Complex.GammaSeq, inv_div]

/-- Reflection formula for the complex reciprocal Gamma function at negative arguments: if
$z + 1$ is not a non-positive integer, then
$\Gamma(-z)^{-1} = -(\sin(\pi z) / \pi) \, \Gamma(z + 1)$. -/
theorem inv_Gamma_neg {z : ℂ} (hz : ∀ k : ℕ, z + 1 ≠ -(k : ℂ)) :
    (Complex.Gamma (-z))⁻¹ = -(Complex.sin (Real.pi * z) / Real.pi) * Complex.Gamma (z + 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hsin : Complex.sin (Real.pi * z) = 0
  · rw [hsin, zero_div, neg_zero, zero_mul]
    have hsin' : Complex.sin (z * Real.pi) = 0 := by rwa [mul_comm] at hsin
    obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hsin'
    have hzn : z = (n : ℂ) := mul_right_cancel₀ hpi hn
    cases n with
    | ofNat m =>
      rw [hzn, Int.ofNat_eq_natCast, Int.cast_natCast, Complex.Gamma_neg_nat_eq_zero, inv_zero]
    | negSucc k =>
      exfalso
      apply hz k
      rw [hzn, Int.cast_negSucc]
      push_cast
      ring
  · have hrefl := Complex.Gamma_mul_Gamma_one_sub (-z)
    have h1 : 1 - -z = z + 1 := by ring
    rw [h1, mul_neg, Complex.sin_neg, div_neg] at hrefl
    refine inv_eq_of_mul_eq_one_right ?_
    calc
      Complex.Gamma (-z) * (-(Complex.sin (Real.pi * z) / Real.pi) * Complex.Gamma (z + 1)) =
          -(Complex.sin (Real.pi * z) / Real.pi) * (Complex.Gamma (-z) * Complex.Gamma (z + 1)) :=
        by ring
      _ = -(Complex.sin (Real.pi * z) / Real.pi) * -(Real.pi / Complex.sin (Real.pi * z)) := by
        rw [hrefl]
      _ = 1 := by field_simp

end Complex

namespace Real

/-- Euler's infinite product representation of the real reciprocal Gamma function: for every
$z \in \mathbb{R}$, the sequence $n \mapsto \prod_{k=0}^{n} (z + k) / (n^z \, n!)$ converges to
$\Gamma(z)^{-1}$ as $n \to \infty$. -/
theorem tendsto_eulerProduct_inv_Gamma (z : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (∏ k ∈ Finset.range (n + 1), (z + (k : ℝ))) / ((n : ℝ) ^ z * (n.factorial : ℝ)))
      Filter.atTop (nhds (Real.Gamma z)⁻¹) := by
  by_cases hz : ∃ m : ℕ, z = -(m : ℝ)
  · rcases hz with ⟨m, rfl⟩
    rw [Real.Gamma_neg_nat_eq_zero, inv_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hzero : ∏ k ∈ Finset.range (n + 1), (-(m : ℝ) + (k : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) (neg_add_cancel (m : ℝ))
    simp [hzero]
  · push Not at hz
    have hinv := (Real.GammaSeq_tendsto_Gamma z).inv₀ (Real.Gamma_ne_zero hz)
    refine hinv.congr fun n ↦ ?_
    simp [Real.GammaSeq, inv_div]

/-- Reflection formula for the real reciprocal Gamma function at negative arguments: if $z + 1$
is not a non-positive integer, then $\Gamma(-z)^{-1} = -(\sin(\pi z) / \pi) \, \Gamma(z + 1)$. -/
theorem inv_Gamma_neg {z : ℝ} (hz : ∀ k : ℕ, z + 1 ≠ -(k : ℝ)) :
    (Real.Gamma (-z))⁻¹ = -(Real.sin (Real.pi * z) / Real.pi) * Real.Gamma (z + 1) := by
  have hzc : ∀ k : ℕ, (z : ℂ) + 1 ≠ -(k : ℂ) := by
    intro k hk
    apply hz k
    exact_mod_cast hk
  rw [← Complex.ofReal_inj, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
    ← Complex.Gamma_ofReal, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]
  exact Complex.inv_Gamma_neg hzc

/-- Reflection formula for the real reciprocal Gamma function for all $z > -1$:
$\Gamma(-z)^{-1} = -(\sin(\pi z) / \pi) \, \Gamma(z + 1)$. -/
theorem inv_Gamma_neg_of_gt_neg_one {z : ℝ} (hz : -1 < z) :
    (Real.Gamma (-z))⁻¹ = -(Real.sin (Real.pi * z) / Real.pi) * Real.Gamma (z + 1) :=
  inv_Gamma_neg fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith

/-- Logarithmic slope (Hölder exponent) of $e^\varepsilon \varepsilon^{-z}$ at $0^+$: for every
$z \in \mathbb{R}$, $\lim_{\varepsilon \to 0^+} \log(e^\varepsilon \varepsilon^{-z}) /
\log \varepsilon = -z$. -/
theorem tendsto_log_exp_mul_rpow_div_log (z : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ Real.log (Real.exp ε * ε ^ (-z)) / Real.log ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-z)) := by
  have hdiv :
      Filter.Tendsto (fun ε : ℝ ↦ ε / Real.log ε + -z)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-z)) := by
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlog :
        Filter.Tendsto (fun ε : ℝ ↦ (Real.log ε)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
    simpa [div_eq_mul_inv] using (hid.mul hlog).add_const (-z)
  refine hdiv.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
  filter_upwards [hmem] with ε hε
  have hlog_ne : Real.log ε ≠ 0 := (Real.log_neg hε.1 hε.2).ne
  rw [Real.log_mul (Real.exp_pos ε).ne' (Real.rpow_pos_of_pos hε.1 (-z)).ne', Real.log_exp,
    Real.log_rpow hε.1, add_div, mul_div_cancel_right₀ _ hlog_ne]

/-- For every $z \in \mathbb{R}$ and $k \in \mathbb{N}$ with $\lfloor z \rfloor < k$,
$\lim_{\varepsilon \to 0^+} \varepsilon^k e^\varepsilon \varepsilon^{-z} = 0$. -/
theorem tendsto_pow_mul_exp_mul_rpow_neg_zero {z : ℝ} {k : ℕ} (hk : ⌊z⌋ < (k : ℤ)) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ε ^ k * Real.exp ε * ε ^ (-z))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hk_le : ⌊z⌋ + 1 ≤ (k : ℤ) := hk
  have hz_lt_k : z < (k : ℝ) := by
    have h1 : z < (⌊z⌋ : ℝ) + 1 := Int.lt_floor_add_one z
    have h2 : (⌊z⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_le
    linarith
  have hpos : 0 < (k : ℝ) - z := sub_pos.mpr hz_lt_k
  have hrpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((k : ℝ) - z)) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow hpos.ne'] using
      (Real.continuousAt_rpow_const 0 ((k : ℝ) - z) (Or.inr hpos.le)).tendsto
  have hlim :
      Filter.Tendsto (fun ε : ℝ ↦ Real.exp ε * ε ^ ((k : ℝ) - z))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using
      tendsto_nhdsWithin_of_tendsto_nhds ((Real.continuous_exp.continuousAt.tendsto).mul hrpow)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [sub_eq_add_neg, Real.rpow_add hε, Real.rpow_natCast]
  ring

end Real

/-! ### Falling factorial $(z)_n$ and Gamma reduction identities -/

namespace Ring

section FallingFactorial

variable {R : Type*} [CommRing R]

/-- The falling factorial $(z)_n = \prod_{k=0}^{n-1} (z - k)$ of $z \in R$ of order
$n \in \mathbb{N}$ in a commutative ring $R$. -/
def fallingFactorial (z : R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (z - (k : R))

/-- Unfolded product formula $(z)_n = \prod_{k=0}^{n-1} (z - k)$ for `Ring.fallingFactorial`. -/
theorem fallingFactorial_def (z : R) (n : ℕ) :
    fallingFactorial z n = ∏ k ∈ Finset.range n, (z - (k : R)) := by
  rfl

@[simp, grind =]
theorem fallingFactorial_zero (z : R) : fallingFactorial z 0 = 1 := by
  simp [fallingFactorial]

@[simp high, grind =]
theorem fallingFactorial_one (z : R) : fallingFactorial z 1 = z := by
  simp [fallingFactorial]

@[simp, grind =]
theorem fallingFactorial_succ (z : R) (n : ℕ) :
    fallingFactorial z (n + 1) = fallingFactorial z n * (z - (n : R)) := by
  simp [fallingFactorial, Finset.prod_range_succ]

/-- Left recurrence $(z)_{n+1} = z \, (z - 1)_n$ for the falling factorial. -/
theorem fallingFactorial_succ_left (z : R) (n : ℕ) :
    fallingFactorial z (n + 1) = z * fallingFactorial (z - 1) n := by
  rw [fallingFactorial, fallingFactorial, Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero, mul_comm _ z]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- `Ring.fallingFactorial z n` coincides with evaluating Mathlib's descending Pochhammer
polynomial `descPochhammer R n` at $z$. -/
theorem fallingFactorial_eq_eval_descPochhammer (z : R) (n : ℕ) :
    fallingFactorial z n = (descPochhammer R n).eval z := by
  rw [fallingFactorial_def, descPochhammer_eval_eq_prod_range]

/-- Ring homomorphisms preserve `Ring.fallingFactorial`. -/
theorem map_fallingFactorial {S : Type*} [CommRing S] (f : R →+* S) (z : R) (n : ℕ) :
    f (fallingFactorial z n) = fallingFactorial (f z) n := by
  simp [fallingFactorial]

end FallingFactorial

/-- In an integral domain $R$, the falling factorial $(z)_n$ is nonzero whenever $z \ne k$ for
all $k < n$. -/
theorem fallingFactorial_ne_zero {R : Type*} [CommRing R] [IsDomain R] {z : R} {n : ℕ}
    (hz : ∀ k < n, z ≠ (k : R)) : fallingFactorial z n ≠ 0 := by
  rw [fallingFactorial_def, Finset.prod_ne_zero_iff]
  intro k hk
  exact sub_ne_zero.mpr (hz k (Finset.mem_range.mp hk))

end Ring

namespace Complex

@[simp, grind =]
theorem ofReal_fallingFactorial (z : ℝ) (n : ℕ) :
    ((Ring.fallingFactorial z n : ℝ) : ℂ) = Ring.fallingFactorial (z : ℂ) n :=
  Ring.map_fallingFactorial Complex.ofRealHom z n

/-- Iterated functional equation for the complex Gamma function in terms of the falling
factorial: if $w + k \ne 0$ for all $k < m$, then
$\Gamma(w + m) = (w + m - 1)_m \, \Gamma(w)$. -/
theorem Gamma_add_natCast {w : ℂ} {m : ℕ} (hw : ∀ k : ℕ, k < m → w + (k : ℂ) ≠ 0) :
    Complex.Gamma (w + (m : ℂ)) =
      Ring.fallingFactorial (w + (m : ℂ) - 1) m * Complex.Gamma w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hwm : w + (m : ℂ) ≠ 0 := hw m (Nat.lt_succ_self m)
    have ih' := ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hcast : w + ((m + 1 : ℕ) : ℂ) = (w + (m : ℂ)) + 1 := by push_cast; ring
    rw [hcast, Complex.Gamma_add_one _ hwm, ih', add_sub_cancel_right,
      Ring.fallingFactorial_succ_left, mul_assoc]

end Complex

namespace Real

/-- Iterated functional equation for the real Gamma function in terms of the falling factorial:
if $w + k \ne 0$ for all $k < m$, then $\Gamma(w + m) = (w + m - 1)_m \, \Gamma(w)$. -/
theorem Gamma_add_natCast {w : ℝ} {m : ℕ} (hw : ∀ k : ℕ, k < m → w + (k : ℝ) ≠ 0) :
    Real.Gamma (w + (m : ℝ)) = Ring.fallingFactorial (w + (m : ℝ) - 1) m * Real.Gamma w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hwm : w + (m : ℝ) ≠ 0 := hw m (Nat.lt_succ_self m)
    have ih' := ih fun k hk ↦ hw k (Nat.lt_succ_of_lt hk)
    have hcast : w + ((m + 1 : ℕ) : ℝ) = (w + (m : ℝ)) + 1 := by push_cast; ring
    rw [hcast, Real.Gamma_add_one hwm, ih', add_sub_cancel_right,
      Ring.fallingFactorial_succ_left, mul_assoc]

/-- For every non-integer $z > 0$, $\Gamma(z) = (z - 1)_{\lfloor z \rfloor} \, \Gamma(\{z\})$. -/
theorem Gamma_eq_fallingFactorial_mul_Gamma_fract {z : ℝ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) :
    Real.Gamma z = Ring.fallingFactorial (z - 1) ⌊z⌋.toNat * Real.Gamma (Int.fract z) := by
  have hfloor_nonneg : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr hz_pos.le
  have hcast : ((⌊z⌋.toNat : ℕ) : ℝ) = (⌊z⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hfloor_nonneg
  have hfract_pos : 0 < Int.fract z := by
    refine lt_of_le_of_ne (Int.fract_nonneg z) fun h ↦ hz_int ⌊z⌋ ?_
    have hsub : z - (⌊z⌋ : ℝ) = 0 := h.symm
    linarith
  have hz_eq : Int.fract z + ((⌊z⌋.toNat : ℕ) : ℝ) = z := by
    rw [hcast, Int.fract_add_floor]
  have hw : ∀ k : ℕ, k < ⌊z⌋.toNat → Int.fract z + (k : ℝ) ≠ 0 := by
    intro k _
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hgamma := Real.Gamma_add_natCast (m := ⌊z⌋.toNat) hw
  rwa [hz_eq] at hgamma

/-- For every non-integer $z > 0$,
$\Gamma(z + 1) = (z)_{\lfloor z \rfloor + 1} \, \Gamma(\{z\})$. -/
theorem Gamma_add_one_eq_fallingFactorial_mul_Gamma_fract {z : ℝ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) :
    Real.Gamma (z + 1) =
      Ring.fallingFactorial z (⌊z⌋.toNat + 1) * Real.Gamma (Int.fract z) := by
  rw [Real.Gamma_add_one hz_pos.ne', Gamma_eq_fallingFactorial_mul_Gamma_fract hz_pos hz_int,
    ← mul_assoc, ← Ring.fallingFactorial_succ_left]

end Real

/-! ### Truncated exponential polynomial $e_n(x)$ and its differential calculus -/

namespace Ring

section TruncExpPoly

variable {𝕜 : Type*} [DivisionSemiring 𝕜]

/-- The truncated exponential polynomial sum $e_n(x) = \sum_{k=0}^{n} x^k / k!$ of degree
$n \in \mathbb{Z}$, with the convention $e_n(x) = 0$ for $n < 0$ (in particular
$e_{-1}(x) = 0$). -/
noncomputable def truncExpPoly (n : ℤ) (x : 𝕜) : 𝕜 :=
  ∑ k ∈ Finset.range (n + 1).toNat, x ^ k / (k.factorial : 𝕜)

/-- Unfolded sum formula for `Ring.truncExpPoly`. -/
theorem truncExpPoly_def (n : ℤ) (x : 𝕜) :
    truncExpPoly n x = ∑ k ∈ Finset.range (n + 1).toNat, x ^ k / (k.factorial : 𝕜) := by
  rfl

/-- For a natural number $m \in \mathbb{N}$, $e_m(x) = \sum_{k=0}^{m} x^k / k!$. -/
theorem truncExpPoly_natCast (m : ℕ) (x : 𝕜) :
    truncExpPoly (m : ℤ) x = ∑ k ∈ Finset.range (m + 1), x ^ k / (k.factorial : 𝕜) := by
  rw [truncExpPoly_def]
  have h : ((m : ℤ) + 1).toNat = m + 1 := by omega
  rw [h]

/-- For a natural number $m \in \mathbb{N}$, $e_{m - 1}(x) = \sum_{k=0}^{m - 1} x^k / k!$. -/
theorem truncExpPoly_natCast_sub_one (m : ℕ) (x : 𝕜) :
    truncExpPoly ((m : ℤ) - 1) x = ∑ k ∈ Finset.range m, x ^ k / (k.factorial : 𝕜) := by
  rw [truncExpPoly_def, sub_add_cancel, Int.toNat_natCast]

/-- For a non-negative integer $n \ge 0$, $e_{n - 1}(x) = \sum_{k=0}^{n - 1} x^k / k!$. -/
theorem truncExpPoly_sub_one_of_nonneg {n : ℤ} (hn : 0 ≤ n) (x : 𝕜) :
    truncExpPoly (n - 1) x = ∑ k ∈ Finset.range n.toNat, x ^ k / (k.factorial : 𝕜) := by
  nth_rw 1 [← Int.toNat_of_nonneg hn]
  exact truncExpPoly_natCast_sub_one n.toNat x

@[simp, grind =]
theorem truncExpPoly_neg_one (x : 𝕜) : truncExpPoly (-1) x = 0 := by
  simp [truncExpPoly]

/-- For every negative integer $n < 0$, $e_n(x) = 0$. -/
theorem truncExpPoly_of_neg {n : ℤ} (hn : n < 0) (x : 𝕜) : truncExpPoly n x = 0 := by
  rw [truncExpPoly_def, Int.toNat_of_nonpos (by omega), Finset.range_zero, Finset.sum_empty]

@[simp, grind =]
theorem truncExpPoly_zero (x : 𝕜) : truncExpPoly 0 x = 1 := by
  simp [truncExpPoly]

/-- Degree-one truncated exponential polynomial: $e_1(x) = 1 + x$. -/
theorem truncExpPoly_one (x : 𝕜) : truncExpPoly 1 x = 1 + x := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, truncExpPoly_natCast, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp

/-- At $x = 0$, $e_n(0) = 1$ for every $n \ge 0$. -/
theorem truncExpPoly_zero_right {n : ℤ} (hn : 0 ≤ n) : truncExpPoly n (0 : 𝕜) = 1 := by
  rw [← Int.toNat_of_nonneg hn, truncExpPoly_natCast, Finset.sum_range_succ']
  simp

/-- Step recurrence $e_{n + 1}(x) = e_n(x) + x^{n + 1} / (n + 1)!$ for all $n \ge -1$. -/
theorem truncExpPoly_add_one {n : ℤ} (hn : -1 ≤ n) (x : 𝕜) :
    truncExpPoly (n + 1) x =
      truncExpPoly n x + x ^ (n + 1).toNat / (((n + 1).toNat).factorial : 𝕜) := by
  have htoNat : (n + 1 + 1).toNat = (n + 1).toNat + 1 := by omega
  rw [truncExpPoly_def, truncExpPoly_def, htoNat, Finset.sum_range_succ]

/-- Ring homomorphisms between division semirings preserve `Ring.truncExpPoly`. -/
theorem map_truncExpPoly {𝕝 : Type*} [DivisionSemiring 𝕝] (f : 𝕜 →+* 𝕝)
    (n : ℤ) (x : 𝕜) :
    f (truncExpPoly n x) = truncExpPoly n (f x) := by
  simp [truncExpPoly]

end TruncExpPoly

end Ring

private lemma hasDerivAt_truncExpPoly_aux {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CharZero 𝕜] (n : ℤ) (x : 𝕜) :
    HasDerivAt (Ring.truncExpPoly n) (Ring.truncExpPoly (n - 1) x) x := by
  rcases lt_or_ge n 0 with hn | hn
  · have hfun : Ring.truncExpPoly (𝕜 := 𝕜) n = fun _ ↦ 0 :=
      funext fun y ↦ Ring.truncExpPoly_of_neg hn y
    rw [hfun, Ring.truncExpPoly_of_neg (by omega : n - 1 < 0) x]
    exact hasDerivAt_const x 0
  · lift n to ℕ using hn
    have hfun :
        Ring.truncExpPoly (𝕜 := 𝕜) (n : ℤ) =
          fun y : 𝕜 ↦
            (∑ k ∈ Finset.range n, y ^ (k + 1) / ((k + 1).factorial : 𝕜)) + 1 := by
      ext y
      rw [Ring.truncExpPoly_natCast, Finset.sum_range_succ']
      simp
    rw [hfun, Ring.truncExpPoly_natCast_sub_one]
    have hsum :
        HasDerivAt
          (fun y : 𝕜 ↦ ∑ k ∈ Finset.range n, y ^ (k + 1) / ((k + 1).factorial : 𝕜))
          (∑ k ∈ Finset.range n, x ^ k / (k.factorial : 𝕜)) x := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hd : HasDerivAt (fun y : 𝕜 ↦ y ^ (k + 1) / ((k + 1).factorial : 𝕜))
          (((k + 1 : ℕ) : 𝕜) * x ^ k / ((k + 1).factorial : 𝕜)) x :=
        (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : 𝕜)
      refine hd.congr_deriv ?_
      have hk1 : ((k + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hk1]
    simpa using hsum.add_const (1 : 𝕜)

namespace Real

/-- For every $n \in \mathbb{Z}$ and $x \in \mathbb{R}$, the derivative of $e_n$ at $x$ is
$e_{n - 1}(x)$. -/
theorem hasDerivAt_truncExpPoly (n : ℤ) (x : ℝ) :
    HasDerivAt (Ring.truncExpPoly n) (Ring.truncExpPoly (n - 1) x) x :=
  hasDerivAt_truncExpPoly_aux n x

/-- For every $n \in \mathbb{Z}$ and $x \in \mathbb{R}$, the derivative of
$t \mapsto e^t - e_n(t)$ at $x$ is $e^x - e_{n - 1}(x)$. -/
theorem hasDerivAt_exp_sub_truncExpPoly (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp t - Ring.truncExpPoly n t)
      (Real.exp x - Ring.truncExpPoly (n - 1) x) x :=
  (Real.hasDerivAt_exp x).sub (hasDerivAt_truncExpPoly n x)

/-- For every $n \in \mathbb{Z}$ and $x \in \mathbb{R}$, the derivative of
$t \mapsto e^{-t} - e_n(-t)$ at $x$ is $-(e^{-x} - e_{n - 1}(-x))$. -/
theorem hasDerivAt_exp_neg_sub_truncExpPoly_neg (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t) - Ring.truncExpPoly n (-t))
      (-(Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x))) x := by
  have hd := HasDerivAt.scomp x (hasDerivAt_exp_sub_truncExpPoly n (-x)) (hasDerivAt_neg' x)
  exact hd.congr_deriv (by simp)

/-- For every $n \in \mathbb{Z}$, the real truncated exponential polynomial $e_n$ is
continuous. -/
theorem continuous_truncExpPoly (n : ℤ) : Continuous (Ring.truncExpPoly (𝕜 := ℝ) n) :=
  Differentiable.continuous fun x ↦ (hasDerivAt_truncExpPoly n x).differentiableAt

end Real

namespace Complex

@[simp, grind =]
theorem ofReal_truncExpPoly (n : ℤ) (x : ℝ) :
    ((Ring.truncExpPoly n x : ℝ) : ℂ) = Ring.truncExpPoly n (x : ℂ) :=
  Ring.map_truncExpPoly Complex.ofRealHom n x

/-- For every $n \in \mathbb{Z}$ and $z \in \mathbb{C}$, the complex derivative of $e_n$ at $z$
is $e_{n - 1}(z)$. -/
theorem hasDerivAt_truncExpPoly (n : ℤ) (z : ℂ) :
    HasDerivAt (Ring.truncExpPoly n) (Ring.truncExpPoly (n - 1) z) z :=
  hasDerivAt_truncExpPoly_aux n z

/-- For every $n \in \mathbb{Z}$ and $z \in \mathbb{C}$, the complex derivative of
$w \mapsto e^w - e_n(w)$ at $z$ is $e^z - e_{n - 1}(z)$. -/
theorem hasDerivAt_exp_sub_truncExpPoly (n : ℤ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp w - Ring.truncExpPoly n w)
      (Complex.exp z - Ring.truncExpPoly (n - 1) z) z :=
  (Complex.hasDerivAt_exp z).sub (hasDerivAt_truncExpPoly n z)

/-- For every $n \in \mathbb{Z}$, the complex truncated exponential polynomial $e_n$ is entire. -/
theorem differentiable_truncExpPoly (n : ℤ) :
    Differentiable ℂ (Ring.truncExpPoly (𝕜 := ℂ) n) :=
  fun z ↦ (hasDerivAt_truncExpPoly n z).differentiableAt

end Complex

/-! ### Taylor remainder bounds, negative-axis powers, boundary limits, and integrability -/

private lemma exp_sub_truncExpPoly_le_of_nonneg (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Real.exp r - Ring.truncExpPoly ((m : ℤ) - 1) r ≤
      Real.exp r / (m.factorial : ℝ) * r ^ m := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    let H : ℝ → ℝ := fun t ↦
      Real.exp r / ((m + 1).factorial : ℝ) * t ^ (m + 1) -
        (Real.exp t - Ring.truncExpPoly (m : ℤ) t)
    have hderiv : ∀ t ∈ Icc 0 r,
        HasDerivAt H
          (Real.exp r / (m.factorial : ℝ) * t ^ m -
            (Real.exp t - Ring.truncExpPoly ((m : ℤ) - 1) t)) t := by
      intro t _
      have hd1 :
          HasDerivAt (fun u : ℝ ↦ Real.exp r / ((m + 1).factorial : ℝ) * u ^ (m + 1))
            (Real.exp r / (m.factorial : ℝ) * t ^ m) t := by
        have hd := (hasDerivAt_pow (m + 1) t).const_mul (Real.exp r / ((m + 1).factorial : ℝ))
        refine hd.congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp
      exact hd1.sub (Real.hasDerivAt_exp_sub_truncExpPoly (m : ℤ) t)
    have hmono : MonotoneOn H (Icc 0 r) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 r) ?_
        (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
      · exact ((continuous_const.mul (continuous_pow (m + 1))).sub
          (Real.continuous_exp.sub (Real.continuous_truncExpPoly (m : ℤ)))).continuousOn
      · have ht_mem : t ∈ Icc 0 r := interior_subset ht
        have h1 : Real.exp t - Ring.truncExpPoly ((m : ℤ) - 1) t ≤
            Real.exp t / (m.factorial : ℝ) * t ^ m := ih ht_mem.1
        have h2 : Real.exp t / (m.factorial : ℝ) * t ^ m ≤
            Real.exp r / (m.factorial : ℝ) * t ^ m :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ht_mem.2) (Nat.cast_nonneg _))
            (pow_nonneg ht_mem.1 m)
        linarith
    have h0_le : H 0 ≤ H r := hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr
    have hH0 : H 0 = 0 := by
      simp [H, Ring.truncExpPoly_zero_right (Nat.cast_nonneg m)]
    have hHr :
        0 ≤ Real.exp r / ((m + 1).factorial : ℝ) * r ^ (m + 1) -
          (Real.exp r - Ring.truncExpPoly (((m + 1 : ℕ) : ℤ) - 1) r) := by
      have hm_eq : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
      rw [hm_eq]
      linarith
    linarith

namespace Complex

/-- Global Taylor remainder bound for the complex exponential: for all $m \in \mathbb{N}$ and
$z \in \mathbb{C}$, $\|e^z - e_{m - 1}(z)\| \le (e^{\|z\|} / m!) \, \|z\|^m$. -/
theorem norm_exp_sub_truncExpPoly_natCast_sub_one_le (m : ℕ) (z : ℂ) :
    ‖Complex.exp z - Ring.truncExpPoly ((m : ℤ) - 1) z‖ ≤
      Real.exp ‖z‖ / (m.factorial : ℝ) * ‖z‖ ^ m := by
  rw [Ring.truncExpPoly_natCast_sub_one]
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum z m).trans ?_
  rw [← Ring.truncExpPoly_natCast_sub_one]
  exact exp_sub_truncExpPoly_le_of_nonneg m (norm_nonneg z)

/-- Principal-branch complex power along the negative real ray: for $u > 0$ and
$z \in \mathbb{C}$, $(-u)^z = u^z e^{i \pi z}$. -/
theorem ofReal_neg_cpow {u : ℝ} (hu : 0 < u) (z : ℂ) :
    ((-u : ℝ) : ℂ) ^ z = (u : ℂ) ^ z * Complex.exp (Complex.I * Real.pi * z) := by
  simpa [mul_comm (Real.pi : ℂ) Complex.I] using
    Complex.ofReal_cpow_of_nonpos (neg_nonpos.mpr hu.le) z

/-- Principal-branch complex power for negative real bases: for $x < 0$ and $z \in \mathbb{C}$,
$x^z = (-x)^z e^{i \pi z}$. -/
theorem ofReal_cpow_of_neg {x : ℝ} (hx : x < 0) (z : ℂ) :
    (x : ℂ) ^ z = ((-x : ℝ) : ℂ) ^ z * Complex.exp (Complex.I * Real.pi * z) := by
  simpa [mul_comm (Real.pi : ℂ) Complex.I] using Complex.ofReal_cpow_of_nonpos hx.le z

end Complex

namespace Real

/-- Global Taylor remainder bound for the real exponential: for all $m \in \mathbb{N}$ and
$x \in \mathbb{R}$, $|e^x - e_{m - 1}(x)| \le (e^{|x|} / m!) \, |x|^m$. -/
theorem abs_exp_sub_truncExpPoly_natCast_sub_one_le (m : ℕ) (x : ℝ) :
    |Real.exp x - Ring.truncExpPoly ((m : ℤ) - 1) x| ≤
      Real.exp |x| / (m.factorial : ℝ) * |x| ^ m := by
  have hc := Complex.norm_exp_sub_truncExpPoly_natCast_sub_one_le m (x : ℂ)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_truncExpPoly, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hc
  exact hc

/-- Boundary limit at $0^+$ for integer truncation order $n \ge -1$: whenever $z < n + 1$,
$\lim_{x \to 0^+} (e^{-x} - e_n(-x)) / x^z = 0$. -/
theorem tendsto_exp_neg_sub_truncExpPoly_int_div_rpow_zero {n : ℤ} {z : ℝ} (hn : -1 ≤ n)
    (hz : z < (n : ℝ) + 1) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly n (-x)) / x ^ z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let k : ℕ := (n + 1).toNat
  have hk_int : ((k : ℕ) : ℤ) - 1 = n := by omega
  have hk_real : (k : ℝ) = (n : ℝ) + 1 := by
    have hk_eq : ((k : ℕ) : ℤ) = n + 1 := by omega
    exact_mod_cast hk_eq
  have hpos : 0 < (k : ℝ) - z := by linarith
  have hrpow : Filter.Tendsto (fun x : ℝ ↦ x ^ ((k : ℝ) - z)) (nhds 0) (nhds 0) := by
    simpa [Real.zero_rpow hpos.ne'] using
      (Real.continuousAt_rpow_const 0 ((k : ℝ) - z) (Or.inr hpos.le)).tendsto
  have hmaj :
      Filter.Tendsto (fun x : ℝ ↦ Real.exp x / (k.factorial : ℝ) * x ^ ((k : ℝ) - z))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hexp :
        Filter.Tendsto (fun x : ℝ ↦ Real.exp x / (k.factorial : ℝ)) (nhds 0)
          (nhds (Real.exp 0 / (k.factorial : ℝ))) :=
      (Real.continuous_exp.continuousAt.tendsto).div_const (k.factorial : ℝ)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hexp.mul hrpow)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx z), ← hk_int]
  calc
    |Real.exp (-x) - Ring.truncExpPoly (((k : ℕ) : ℤ) - 1) (-x)| / x ^ z ≤
        (Real.exp |-x| / (k.factorial : ℝ) * |-x| ^ k) / x ^ z :=
      div_le_div_of_nonneg_right (abs_exp_sub_truncExpPoly_natCast_sub_one_le k (-x))
        (Real.rpow_pos_of_pos hx z).le
    _ = Real.exp x / (k.factorial : ℝ) * x ^ ((k : ℝ) - z) := by
      rw [abs_neg, abs_of_pos hx, ← Real.rpow_natCast x k, mul_div_assoc, ← Real.rpow_sub hx]

/-- Boundary limit at $0^+$ for natural truncation order $m \in \mathbb{N}$: whenever
$z < m + 1$, $\lim_{x \to 0^+} (e^{-x} - e_m(-x)) / x^z = 0$. -/
theorem tendsto_exp_neg_sub_truncExpPoly_div_rpow_zero {m : ℕ} {z : ℝ}
    (hz : z < (m : ℝ) + 1) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ z)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_exp_neg_sub_truncExpPoly_int_div_rpow_zero (by omega) (by exact_mod_cast hz)

/-- For every $z \in \mathbb{R}$, $\lim_{x \to +\infty} e^{-x} / x^z = 0$ (corresponding to
truncation order $m = -1$). -/
theorem tendsto_exp_neg_div_rpow_atTop (z : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x) / x ^ z) Filter.atTop (nhds 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-z) 1 one_pos).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [neg_one_mul, Real.rpow_neg hx.le, inv_mul_eq_div]

private lemma tendsto_sum_range_zero {α : Type*} {l : Filter α} {f : ℕ → α → ℝ} (m : ℕ)
    (hf : ∀ k < m, Filter.Tendsto (f k) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ k ∈ Finset.range m, f k x) l (nhds 0) := by
  induction m with
  | zero => simpa using tendsto_const_nhds
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    simpa using (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))

private lemma integrableOn_sum_range {s : Set ℝ} {f : ℕ → ℝ → ℝ}
    (hs : MeasurableSet s) (m : ℕ)
    (hf : ∀ k < m, IntegrableOn (f k) s) :
    IntegrableOn (fun x ↦ ∑ k ∈ Finset.range m, f k x) s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd := (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))
    exact hadd.congr_fun (fun x _ ↦ (Finset.sum_range_succ (fun k ↦ f k x) m).symm) hs

/-- Boundary limit at $+\infty$ for integer truncation order $n \in \mathbb{Z}$: whenever
$n < z$, $\lim_{x \to +\infty} (e^{-x} - e_n(-x)) / x^z = 0$. -/
theorem tendsto_exp_neg_sub_truncExpPoly_int_div_rpow_atTop {n : ℤ} {z : ℝ}
    (hz : (n : ℝ) < z) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly n (-x)) / x ^ z)
      Filter.atTop (nhds 0) := by
  rcases lt_or_ge n 0 with hn | hn
  · refine (tendsto_exp_neg_div_rpow_atTop z).congr fun x ↦ ?_
    rw [Ring.truncExpPoly_of_neg hn (-x), sub_zero]
  · lift n to ℕ using hn
    push_cast at hz
    have hpoly :
        Filter.Tendsto (fun x : ℝ ↦ Ring.truncExpPoly (n : ℤ) (-x) / x ^ z)
          Filter.atTop (nhds 0) := by
      have hsum :
          Filter.Tendsto
            (fun x : ℝ ↦
              ∑ k ∈ Finset.range (n + 1), ((-x) ^ k / (k.factorial : ℝ)) / x ^ z)
            Filter.atTop (nhds 0) := by
        refine tendsto_sum_range_zero (n + 1) fun k hk ↦ ?_
        have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hk
        have hkz : 0 < z - (k : ℝ) := by linarith
        have hterm :
            Filter.Tendsto
              (fun x : ℝ ↦ ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ (-(z - (k : ℝ))))
              Filter.atTop (nhds 0) := by
          simpa using (tendsto_rpow_neg_atTop hkz).const_mul ((-1 : ℝ) ^ k / (k.factorial : ℝ))
        refine hterm.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hxneg : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by
          rw [← mul_pow, neg_one_mul]
        rw [hxneg, neg_sub, Real.rpow_sub hx, Real.rpow_natCast]
        ring
      refine hsum.congr fun x ↦ ?_
      rw [Ring.truncExpPoly_natCast, Finset.sum_div]
    simpa [sub_div] using (tendsto_exp_neg_div_rpow_atTop z).sub hpoly

/-- Boundary limit at $+\infty$ for natural truncation order $m \in \mathbb{N}$: whenever
$m < z$, $\lim_{x \to +\infty} (e^{-x} - e_m(-x)) / x^z = 0$. -/
theorem tendsto_exp_neg_sub_truncExpPoly_div_rpow_atTop {m : ℕ} {z : ℝ} (hz : (m : ℝ) < z) :
    Filter.Tendsto
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (m : ℤ) (-x)) / x ^ z)
      Filter.atTop (nhds 0) :=
  tendsto_exp_neg_sub_truncExpPoly_int_div_rpow_atTop (by exact_mod_cast hz)

/-- Bochner integrability of the regularized reciprocal Gamma kernel
$x \mapsto (e^{-x} - e_{n - 1}(-x)) / x^z$ on $(0, \infty)$ for every integer $n \ge 0$ and
$z \in (n, n + 1)$. -/
theorem integrableOn_exp_neg_sub_truncExpPoly_div_rpow {n : ℤ} {z : ℝ} (hn : 0 ≤ n)
    (hz_lo : (n : ℝ) < z) (hz_hi : z < (n : ℝ) + 1) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (n - 1) (-x)) / x ^ z) (Set.Ioi 0) := by
  lift n to ℕ using hn
  push_cast at hz_lo hz_hi
  have hz_pos : 0 < z := lt_of_le_of_lt (Nat.cast_nonneg n) hz_lo
  have hcont_Ioi :
      ContinuousOn
        (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly ((n : ℤ) - 1) (-x)) / x ^ z)
        (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ ?_ fun x (hx : 0 < x) ↦ (Real.rpow_pos_of_pos hx z).ne'
    · exact (Real.continuous_exp.comp continuous_neg).sub
        ((Real.continuous_truncExpPoly ((n : ℤ) - 1)).comp continuous_neg) |>.continuousOn
    · exact continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have hdom :
        IntegrableOn (fun x : ℝ ↦ (Real.exp 1 / (n.factorial : ℝ)) * x ^ ((n : ℝ) - z))
          (Set.Ioc 0 1) := by
      have hr : -1 < (n : ℝ) - z := by linarith
      have hint : IntegrableOn (fun x : ℝ ↦ x ^ ((n : ℝ) - z)) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' hr)
      exact hint.const_mul (Real.exp 1 / (n.factorial : ℝ))
    refine hdom.mono' (hcont_Ioi.mono Set.Ioc_subset_Ioi_self |>.aestronglyMeasurable
      measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hx.1 z)]
    calc
      |Real.exp (-x) - Ring.truncExpPoly ((n : ℤ) - 1) (-x)| / x ^ z ≤
          (Real.exp |-x| / (n.factorial : ℝ) * |-x| ^ n) / x ^ z :=
        div_le_div_of_nonneg_right (abs_exp_sub_truncExpPoly_natCast_sub_one_le n (-x))
          (Real.rpow_pos_of_pos hx.1 z).le
      _ = (Real.exp x / (n.factorial : ℝ)) * x ^ ((n : ℝ) - z) := by
        rw [abs_neg, abs_of_pos hx.1, ← Real.rpow_natCast x n, mul_div_assoc,
          ← Real.rpow_sub hx.1]
      _ ≤ (Real.exp 1 / (n.factorial : ℝ)) * x ^ ((n : ℝ) - z) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (Nat.cast_nonneg _))
          (Real.rpow_nonneg hx.1.le _)
  · have hexp : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) / x ^ z) (Set.Ioi 1) := by
      refine (integrableOn_exp_neg_Ioi 1).mono' ?_ ?_
      · refine (ContinuousOn.div (Real.continuous_exp.comp continuous_neg).continuousOn ?_
          fun x (hx : 1 < x) ↦ (Real.rpow_pos_of_pos (zero_lt_one.trans hx) z).ne')
            |>.aestronglyMeasurable measurableSet_Ioi
        exact continuousOn_id.rpow_const fun x (hx : 1 < x) ↦ Or.inl (zero_lt_one.trans hx).ne'
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with x (hx : 1 < x)
        have hx0 : 0 < x := zero_lt_one.trans hx
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos (-x)),
          abs_of_pos (Real.rpow_pos_of_pos hx0 z)]
        exact div_le_self (Real.exp_pos (-x)).le (Real.one_le_rpow hx.le hz_pos.le)
    have hpoly :
        IntegrableOn
          (fun x : ℝ ↦ Ring.truncExpPoly ((n : ℤ) - 1) (-x) / x ^ z) (Set.Ioi 1) := by
      have hsum :
          IntegrableOn
            (fun x : ℝ ↦ ∑ k ∈ Finset.range n, ((-x) ^ k / (k.factorial : ℝ)) / x ^ z)
            (Set.Ioi 1) := by
        refine integrableOn_sum_range measurableSet_Ioi n fun k hk ↦ ?_
        have hk_lt : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
        have hkr : (k : ℝ) - z < -1 := by linarith
        have hrpow :
            IntegrableOn
              (fun x : ℝ ↦ ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ ((k : ℝ) - z))
              (Set.Ioi 1) :=
          (integrableOn_Ioi_rpow_of_lt hkr zero_lt_one).const_mul
            ((-1 : ℝ) ^ k / (k.factorial : ℝ))
        refine hrpow.congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
        have hx0 : 0 < x := zero_lt_one.trans hx
        have hxneg : (-x) ^ k = (-1 : ℝ) ^ k * x ^ k := by rw [← mul_pow, neg_one_mul]
        dsimp only
        rw [hxneg, Real.rpow_sub hx0, Real.rpow_natCast]
        ring
      refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      rw [Ring.truncExpPoly_natCast_sub_one, Finset.sum_div]
    exact (hexp.sub hpoly).congr_fun (fun x _ ↦ (sub_div _ _ _).symm) measurableSet_Ioi

/-- Convenience specialization of `Real.integrableOn_exp_neg_sub_truncExpPoly_div_rpow` to
$n = \lfloor z \rfloor$: for every non-integer $z > 0$, the regularized reciprocal Gamma
integrand $x \mapsto (e^{-x} - e_{\lfloor z \rfloor - 1}(-x)) / x^z$ is Bochner integrable on
$(0, \infty)$. -/
theorem integrableOn_regRecipGammaIntegrand {z : ℝ} (hz_pos : 0 < z)
    (hz_int : ∀ m : ℤ, z ≠ m) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ (Real.exp (-x) - Ring.truncExpPoly (⌊z⌋ - 1) (-x)) / x ^ z)
      (Set.Ioi 0) :=
  integrableOn_exp_neg_sub_truncExpPoly_div_rpow
    (Int.floor_nonneg.mpr hz_pos.le)
    (lt_of_le_of_ne (Int.floor_le z) (hz_int ⌊z⌋).symm)
    (Int.lt_floor_add_one z)

end Real

namespace Complex

/-- Algebraic transformation of the complex negative-axis kernel under $x = -u$ ($u > 0$):
$(e^{-u} - e_m(-u)) / (-u)^z = ((e^{-u} - e_m(-u)) / u^z) \, e^{-i \pi z}$. -/
theorem exp_neg_sub_truncExpPoly_div_cpow {u : ℝ} (hu : 0 < u) (m : ℤ) (z : ℝ) :
    (Complex.exp ((-u : ℝ) : ℂ) - Ring.truncExpPoly m ((-u : ℝ) : ℂ)) /
        ((-u : ℝ) : ℂ) ^ (z : ℂ) =
      (((Real.exp (-u) - Ring.truncExpPoly m (-u)) / u ^ z : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * Real.pi * (z : ℂ))) := by
  have hnum :
      Complex.exp ((-u : ℝ) : ℂ) - Ring.truncExpPoly m ((-u : ℝ) : ℂ) =
        ((Real.exp (-u) - Ring.truncExpPoly m (-u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_truncExpPoly]
  have hden :
      ((-u : ℝ) : ℂ) ^ (z : ℂ) =
        ((u ^ z : ℝ) : ℂ) * Complex.exp (Complex.I * Real.pi * (z : ℂ)) := by
    rw [Complex.ofReal_neg_cpow hu (z : ℂ), Complex.ofReal_cpow hu.le z]
  rw [hnum, hden, Complex.ofReal_div, Complex.exp_neg, div_mul_eq_div_div, div_eq_mul_inv]

/-- Bochner integrability of the complex negative-axis kernel
$x \mapsto (e^x - e_{n - 1}(x)) / x^z$ on $(-\infty, 0)$ for every integer $n \ge 0$ and
$z \in (n, n + 1)$. -/
theorem integrableOn_exp_sub_truncExpPoly_div_cpow_Iio {n : ℤ} {z : ℝ} (hn : 0 ≤ n)
    (hz_lo : (n : ℝ) < z) (hz_hi : z < (n : ℝ) + 1) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ ↦
        (Complex.exp x - Ring.truncExpPoly (n - 1) (x : ℂ)) / (x : ℂ) ^ (z : ℂ))
      (Set.Iio 0) := by
  have hg_neg :
      IntegrableOn
        (fun x : ℝ ↦ (Real.exp (- -x) - Ring.truncExpPoly (n - 1) (- -x)) / (-x) ^ z)
        (Set.Iio (0 : ℝ)) := by
    rw [IntegrableOn, ← Measure.map_neg_eq_self (volume : Measure ℝ)]
    change IntegrableOn _ (Set.Iio 0) (Measure.map (Homeomorph.neg ℝ) volume)
    rw [(Homeomorph.neg ℝ).measurableEmbedding.integrableOn_map_iff]
    simpa [Function.comp_def] using
      Real.integrableOn_exp_neg_sub_truncExpPoly_div_rpow hn hz_lo hz_hi
  have hcont :
      ContinuousOn
        (fun x : ℝ ↦
          (Complex.exp x - Ring.truncExpPoly (n - 1) (x : ℂ)) / (x : ℂ) ^ (z : ℂ))
        (Set.Iio 0) := by
    refine ContinuousOn.div ?_ ?_ fun x (hx : x < 0) ↦ ?_
    · exact ((Complex.continuous_exp.comp Complex.continuous_ofReal).sub
        ((Complex.differentiable_truncExpPoly (n - 1)).continuous.comp
          Complex.continuous_ofReal)).continuousOn
    · exact fun x (hx : x < 0) ↦
        (Complex.continuousAt_ofReal_cpow_const x (z : ℂ) (Or.inr hx.ne)).continuousWithinAt
    · have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
      rw [Complex.cpow_def_of_ne_zero hx_ne]
      exact Complex.exp_ne_zero _
  refine (integrable_norm_iff (hcont.aestronglyMeasurable measurableSet_Iio)).mp ?_
  refine IntegrableOn.congr_fun hg_neg.norm (fun x (hx : x < 0) ↦ ?_) measurableSet_Iio
  have hnum :
      Complex.exp (x : ℂ) - Ring.truncExpPoly (n - 1) (x : ℂ) =
        ((Real.exp x - Ring.truncExpPoly (n - 1) x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_truncExpPoly]
  rw [neg_neg, norm_div, hnum, norm_div, Complex.norm_real, Complex.norm_cpow_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hx).le z),
    Real.norm_eq_abs x, abs_of_neg hx]

end Complex

end Papers.arxiv_1810_11720
