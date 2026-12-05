module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom, Olof Sisask, "Logarithmic
   bounds for Roth's theorem via almost-periodicity", arXiv:1810.12791,
   https://arxiv.org/abs/1810.12791, DOI: https://doi.org/10.19086/da.7884. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_12791.BohrSets
public import PaperLib.Analysis.Fourier.ChangSpectrum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chang--Sanders Local Large-Spectrum Lemma on Regular Bohr Sets

Formalizes Section 6, Lemma 6.6 (`\label{lemma:localChang}`, due to Sanders) of Thomas F. Bloom
and Olof Sisask, *"Logarithmic bounds for Roth's theorem via almost-periodicity"*
(`arXiv:1810.12791`, Discrete Analysis 2019:4).

## Main declarations

- `Papers.arxiv_1810_12791.localChang_sanders`
- `Papers.arxiv_1810_12791.not_localChang_unbounded_radius`

## Source correspondence

- `bloomsisask2019.tex` (`arXiv:1810.12791`), Section 6, Lemma 6.6
  (`\label{lemma:localChang}`, lines 595–600): `localChang_sanders`.

## Formalization notes

- In Lemma 6.6 (`\label{lemma:localChang}`, lines 595–600), the source states $\rho' \gg \rho \nu
  \delta^2 / (d^2 \log(2 / \mu_B(X)))$ without repeating the standing chordal radius cap $\rho \le
  2$ from Lemma 4.2 (`\label{lemma:bohrDilateGrowth}`). For $\rho > 2$,
  `not_localChang_unbounded_radius` constructs an explicit counterexample on `ZMod 2` where every
  valid $B'$ has $B'.\mathrm{radius} < 2$ while $\rho \to \infty$; replacing $\rho$ by
  $\min(\rho, 2)$ (and $d$ by $\max(1, d)$ for $d = 0$) restores validity for all $\rho > 0$.
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_1810_12791

/-! ### Section 1: Unit-Circle Radius-Narrowing Bootstrap -/

private lemma cexp_arg_eq_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hz, Complex.ofReal_one, one_mul] at h

private lemma norm_cexp_I_mul_sub_one_eq (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm,
      Complex.norm_exp_ofReal_mul_I]
    simp only [map_one, mul_one, Complex.exp_ofReal_mul_I_re]
    have h1 := Real.cos_two_mul (θ / 2); have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1; rw [mul_pow, sq_abs]; linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg (Real.sin (θ / 2))]

private lemma abs_arg_le_pi_div_two_mul {z : ℂ} (hz : ‖z‖ = 1) :
    |z.arg| ≤ (Real.pi / 2) * ‖z - 1‖ := by
  have harg := Complex.arg_mem_Ioc z; have hpi : 0 < Real.pi := Real.pi_pos
  have hhalf : |z.arg / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨harg.1.le, harg.2⟩) (by norm_num)
  have hjordan : (2 / Real.pi) * |z.arg / 2| ≤ |Real.sin (z.arg / 2)| := by
    rcases le_total 0 (z.arg / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [harg.2]))]
      exact Real.mul_le_sin hpos (by rwa [abs_of_nonneg hpos] at hhalf)
    · have h1 := Real.mul_le_sin (neg_nonneg.mpr hneg) (by rwa [abs_of_nonpos hneg] at hhalf)
      rw [Real.sin_neg] at h1
      rw [abs_of_nonpos hneg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg (by linarith [harg.1]))]
      exact h1
  have hnorm : ‖z - 1‖ = 2 * |Real.sin (z.arg / 2)| := by
    conv_lhs => rw [← cexp_arg_eq_of_norm_one hz]
    exact norm_cexp_I_mul_sub_one_eq z.arg
  have h2 : |z.arg| = 2 * |z.arg / 2| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  rw [h2, hnorm]
  calc 2 * |z.arg / 2| = (Real.pi / 2) * (2 * ((2 / Real.pi) * |z.arg / 2|)) := by field_simp
    _ ≤ (Real.pi / 2) * (2 * |Real.sin (z.arg / 2)|) := by gcongr

private lemma norm_pow_sub_one_le_nsmul {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖z ^ m - 1‖ ≤ (m : ℝ) * ‖z - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hid : z ^ (m + 1) - 1 = z ^ m * (z - 1) + (z ^ m - 1) := by ring
    calc ‖z ^ (m + 1) - 1‖ ≤ ‖z ^ m * (z - 1)‖ + ‖z ^ m - 1‖ := by rw [hid]; exact norm_add_le _ _
      _ = ‖z - 1‖ + ‖z ^ m - 1‖ := by rw [norm_mul, norm_pow, hz, one_pow, one_mul]
      _ ≤ ((m + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; linarith

private lemma norm_sub_one_le_of_forall_pow_le {z : ℂ} (hz : ‖z‖ = 1) {M : ℕ} (hM : 1 ≤ M)
    (hpow : ∀ m : ℕ, 1 ≤ m → m ≤ M → ‖z ^ m - 1‖ ≤ 1 / 2) :
    ‖z - 1‖ ≤ (2 * Real.pi / 3) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : ‖z - 1‖ ≤ 1 / 2 := by simpa using hpow 1 le_rfl hM
  have harg_le : |z.arg| ≤ Real.pi / 4 := (abs_arg_le_pi_div_two_mul hz).trans (by nlinarith)
  have hnorm_le_arg : ‖z - 1‖ ≤ |z.arg| := by
    have hsin : ‖z - 1‖ = 2 * |Real.sin (z.arg / 2)| := by
      conv_lhs => rw [← cexp_arg_eq_of_norm_one hz]
      exact norm_cexp_I_mul_sub_one_eq z.arg
    have habs : |Real.sin (z.arg / 2)| ≤ |z.arg / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs; linarith
  by_cases hsmall : |z.arg| ≤ Real.pi / (3 * (M : ℝ))
  · calc ‖z - 1‖ ≤ |z.arg| := hnorm_le_arg
      _ ≤ Real.pi / (3 * (M : ℝ)) := hsmall
      _ ≤ (2 * Real.pi / 3) / (M : ℝ) := by
          rw [show Real.pi / (3 * (M : ℝ)) = (Real.pi / 3) / (M : ℝ) by ring]; gcongr; linarith
  · push Not at hsmall
    have harg_pos : 0 < |z.arg| := (div_pos hpi (by positivity)).trans hsmall
    let m : ℕ := ⌊Real.pi / (3 * |z.arg|)⌋₊ + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hmM : m ≤ M := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr (by
      rw [div_lt_iff₀ (by positivity)] at hsmall ⊢; linarith))
    have hcast : (m : ℝ) = (⌊Real.pi / (3 * |z.arg|)⌋₊ : ℝ) + 1 := by dsimp [m]; push_cast; ring
    have hm_low : Real.pi / 3 < (m : ℝ) * |z.arg| := by
      have := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (Real.pi / (3 * |z.arg|)))
      rw [hcast]; linarith
    have hm_high : (m : ℝ) * |z.arg| ≤ 2 * Real.pi / 3 := by
      have := (le_div_iff₀ (by positivity)).mp
        (Nat.floor_le (show 0 ≤ Real.pi / (3 * |z.arg|) by positivity))
      rw [hcast]; nlinarith
    have hpow_eq : ‖z ^ m - 1‖ = 2 * |Real.sin ((m : ℝ) * z.arg / 2)| := by
      have hzpow : z ^ m = Complex.exp ((((m : ℝ) * z.arg : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← cexp_arg_eq_of_norm_one hz]
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hzpow]; exact norm_cexp_I_mul_sub_one_eq ((m : ℝ) * z.arg)
    have hsin_ge : 1 / 2 ≤ |Real.sin ((m : ℝ) * z.arg / 2)| := by
      have habs_eq : |(m : ℝ) * z.arg / 2| = (m : ℝ) * |z.arg| / 2 := by
        rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
      have habs_pi : |(m : ℝ) * z.arg / 2| ≤ Real.pi := by
        rw [habs_eq]; linarith
      have hbounds_pi := abs_le.mp habs_pi
      have hsin_abs : |Real.sin ((m : ℝ) * z.arg / 2)| = Real.sin |(m : ℝ) * z.arg / 2| := by
        rcases le_total 0 ((m : ℝ) * z.arg / 2) with hpos | hneg
        · rw [abs_of_nonneg hpos,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos hbounds_pi.2)]
        · rw [abs_of_nonpos hneg,
            abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hneg hbounds_pi.1),
            Real.sin_neg]
      rw [hsin_abs, habs_eq, ← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hcontra := hpow m hm1 hmM; linarith

private lemma exists_regular_narrow_to_nu {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ : BohrSet G} (hρ₁ : 0 < B₁.radius) {S : Finset (AddChar G ℂ)}
    (hhalf : ∀ γ ∈ S, ∀ y ∈ B₁.toFinset, ‖γ y - 1‖ ≤ 1 / 2)
    {ν : ℝ} (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ B' : BohrSet G,
      B'.freq = B₁.freq ∧ B' ≤ B₁ ∧ B'.IsRegular ∧ (ν / 8) * B₁.radius ≤ B'.radius ∧
      ∀ γ ∈ S, ∀ t ∈ B'.toFinset, ‖γ t - 1‖ ≤ ν := by
  have hν0 : 0 < ν := hν.1; have hν1 : ν ≤ 1 := hν.2
  obtain ⟨τ, hτ, hreg⟩ := (B₁.narrow (ν / 4)).exists_regular_narrow
  refine ⟨(B₁.narrow (ν / 4)).narrow τ, rfl,
    ((B₁.narrow (ν / 4)).narrow_le_self hτ.2).trans (B₁.narrow_le_self (by linarith)), hreg, ?_, ?_⟩
  · rw [(B₁.narrow (ν / 4)).narrow_radius_of_nonneg (by linarith [hτ.1]),
      B₁.narrow_radius_of_nonneg (by positivity)]
    nlinarith [hτ.1, show 0 < (ν / 4) * B₁.radius by positivity]
  · intro γ hγ t ht
    let M : ℕ := ⌊4 / ν⌋₊
    have hle4 : (4 : ℝ) ≤ 4 / ν := (le_div_iff₀ hν0).mpr (by nlinarith)
    have h4le : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_floor hle4
    have hM1 : 1 ≤ M := by exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by linarith)
    refine (norm_sub_one_le_of_forall_pow_le (γ.norm_apply t) hM1 fun m hm1 hmM ↦ ?_).trans ?_
    · have hmt : m • t ∈ B₁.toFinset := by
        rw [BohrSet.mem_toFinset_iff]; intro ψ hψ
        rw [BohrSet.mem_toFinset_iff, BohrSet.narrow_freq, BohrSet.narrow_freq,
          (B₁.narrow (ν / 4)).narrow_radius_of_nonneg (by linarith [hτ.1]),
          B₁.narrow_radius_of_nonneg (by positivity)] at ht
        have hm_le : (m : ℝ) ≤ 4 / ν :=
          (Nat.cast_le.mpr hmM).trans (Nat.floor_le (by positivity))
        calc ‖ψ (m • t) - 1‖ = ‖(ψ t) ^ m - 1‖ := by rw [ψ.map_nsmul_eq_pow]
          _ ≤ (m : ℝ) * ‖ψ t - 1‖ := norm_pow_sub_one_le_nsmul (ψ.norm_apply t) m
          _ ≤ (4 / ν) * (τ * ((ν / 4) * B₁.radius)) :=
              mul_le_mul hm_le (ht ψ hψ) (norm_nonneg _) (by positivity)
          _ = τ * B₁.radius := by field_simp
          _ ≤ B₁.radius := by nlinarith [hτ.2, hρ₁]
      simpa [γ.map_nsmul_eq_pow] using hhalf γ hγ (m • t) hmt
    · have hlt : 4 / ν < (M : ℝ) + 1 := Nat.lt_floor_add_one (4 / ν)
      have hM_ge : 16 / (5 * ν) ≤ (M : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; have : 4 < ((M : ℝ) + 1) * ν := (div_lt_iff₀ hν0).mp hlt
        nlinarith
      have hpi : Real.pi ≤ 4 := Real.pi_le_four
      calc (2 * Real.pi / 3) / (M : ℝ) ≤ (2 * Real.pi / 3) / (16 / (5 * ν)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
        _ = (5 * Real.pi / 24) * ν := by field_simp; linarith
        _ ≤ ν := by nlinarith

/-! ### Section 2: Regularity Translation Invariance and Exponential Moment Inequalities -/

private lemma self_le_narrow_one_add {G : Type*} [AddCommGroup G] (B : BohrSet G) {r : ℝ}
    (hr : 0 ≤ r) : B ≤ B.narrow (1 + r) := by
  rw [BohrSet.le_iff, BohrSet.narrow_freq, B.narrow_radius_of_nonneg (by linarith)]
  exact ⟨Finset.Subset.rfl, by nlinarith [B.radius_nonneg]⟩

private lemma exists_pow_re_nonpos_of_half_lt_norm_sub_one {z : ℂ} (hz : ‖z‖ = 1)
    (hgt : 1 / 2 < ‖z - 1‖) :
    ∃ m : ℕ, m ≤ 4 ∧ (z ^ m).re ≤ 0 := by
  have hsub : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, hz]
    simp only [map_one, mul_one]; ring
  have hre_lt : z.re < 7 / 8 := by nlinarith
  have hre_sq : ∀ w : ℂ, ‖w‖ = 1 → (w ^ 2).re = 2 * w.re ^ 2 - 1 := fun w hw ↦ by
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at h1
      nlinarith
    have hsq : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq]
    linarith
  by_cases h1 : z.re ≤ 0
  · exact ⟨1, by omega, by simpa using h1⟩
  · by_cases h2 : (z ^ 2).re ≤ 0
    · exact ⟨2, by omega, h2⟩
    · refine ⟨4, by omega, ?_⟩
      have hz2 := hre_sq z hz
      have hz4 : (z ^ 4).re = 2 * (z ^ 2).re ^ 2 - 1 := by
        rw [show z ^ 4 = (z ^ 2) ^ 2 by ring]
        exact hre_sq (z ^ 2) (by rw [norm_pow, hz, one_pow])
      have hz2_lt : (z ^ 2).re < 17 / 32 := by nlinarith
      nlinarith

private lemma exp_mul_le_cosh_add_sinh_mul (t : ℝ) {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp (t * x) ≤ Real.cosh t + Real.sinh t * x := by
  have hx' := abs_le.mp hx
  have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1 + x) / 2 by linarith) (show 0 ≤ (1 - x) / 2 by linarith) (by ring)
  have hlhs : ((1 + x) / 2) • t + ((1 - x) / 2) • (-t) = t * x := by simp only [smul_eq_mul]; ring
  have hrhs : ((1 + x) / 2) • Real.exp t + ((1 - x) / 2) • Real.exp (-t) =
      Real.cosh t + Real.sinh t * x := by
    rw [Real.cosh_eq, Real.sinh_eq]; simp only [smul_eq_mul]; ring
  rwa [hlhs, hrhs] at hconv

private lemma sinh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]

private lemma sinh_le_three_halves_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sinh t ≤ (3 / 2 : ℝ) * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, Real.exp_zero, zero_add] at hconv
  have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hneg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  rw [Real.sinh_eq]; nlinarith

private lemma abs_symm_re_sub_le {u w z : ℂ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    {r : ℝ} (hr : ‖z - 1‖ ≤ r) :
    |((u * w * z).re + (u * w * star z).re) / 2 - (u * w).re| ≤ r ^ 2 / 2 := by
  have hre : (z - 1).re = -(‖z - 1‖ ^ 2 / 2) := by
    have hsq : ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, hz]
      simp only [map_one, mul_one]; ring
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hid : ((u * w * z).re + (u * w * star z).re) / 2 - (u * w).re =
      (u * w * (((z - 1) + (star z - 1)) / 2)).re := by
    have hring : u * w * (((z - 1) + (star z - 1)) / 2) =
        ((u * w * z + u * w * star z) / 2) - u * w := by ring
    rw [hring]; simp
  have hz_mid : ((z - 1) + (star z - 1)) / 2 = ((-(‖z - 1‖ ^ 2 / 2) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.div_ofNat, Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.star_def, Complex.conj_re, Complex.ofReal_re]
      simp only [Complex.sub_re, Complex.one_re] at hre; linarith
    · simp only [Complex.div_ofNat, Complex.add_im, Complex.sub_im, Complex.one_im,
        Complex.star_def, Complex.conj_im, Complex.ofReal_im]
      ring
  rw [hid, hz_mid]
  calc |(u * w * ((-(‖z - 1‖ ^ 2 / 2) : ℝ) : ℂ)).re|
      ≤ ‖u * w * ((-(‖z - 1‖ ^ 2 / 2) : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ‖u‖ * ‖w‖ * (‖z - 1‖ ^ 2 / 2) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (by positivity)]
    _ ≤ r ^ 2 / 2 := by
        have hsq : ‖z - 1‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - 1)]
        rw [hw, mul_one]; exact (mul_le_of_le_one_left (by positivity) hu).trans (by linarith)

private lemma exp_symm_pair_le {u a₁ a₂ t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : |u| ≤ t / 96) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) :
    (Real.exp u * (Real.cosh t + Real.sinh t * a₁) +
      Real.exp (-u) * (Real.cosh t + Real.sinh t * a₂)) / 2 ≤
    Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * ((a₁ + a₂) / 2)) +
      (3 / 128 : ℝ) * t ^ 2 := by
  let A₁ := Real.cosh t + Real.sinh t * a₁; let A₂ := Real.cosh t + Real.sinh t * a₂
  have hsinh_nn : 0 ≤ Real.sinh t := sinh_nonneg_of_nonneg ht0
  have hsinh_le_cosh : Real.sinh t ≤ Real.cosh t := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have ha₁' := abs_le.mp ha₁; have ha₂' := abs_le.mp ha₂
  have havg_eq : (A₁ + A₂) / 2 = Real.cosh t + Real.sinh t * ((a₁ + a₂) / 2) := by
    dsimp [A₁, A₂]; ring
  have hA_avg : 0 ≤ (A₁ + A₂) / 2 := by rw [havg_eq]; nlinarith
  have hid : (Real.exp u * A₁ + Real.exp (-u) * A₂) / 2 =
      Real.cosh u * ((A₁ + A₂) / 2) + Real.sinh u * ((A₁ - A₂) / 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hcosh_u : Real.cosh u ≤ Real.exp (t ^ 2 / 2) := by
    have habs : |u| ≤ t := hu.trans (by linarith)
    exact (Real.cosh_le_exp_half_sq u).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg u, sq_abs u]))
  have hsinh_u_abs : |Real.sinh u| ≤ t / 64 := by
    have hu1 : |u| ≤ 1 := hu.trans (by linarith)
    have h1 : |Real.sinh u| = Real.sinh |u| := by
      rcases le_total 0 u with hp | hn
      · rw [abs_of_nonneg hp, abs_of_nonneg (sinh_nonneg_of_nonneg hp)]
      · have hsn : Real.sinh u ≤ 0 := by
          have h1 : 0 ≤ Real.sinh (-u) := sinh_nonneg_of_nonneg (neg_nonneg.mpr hn)
          rw [Real.sinh_neg] at h1; linarith
        rw [abs_of_nonpos hn, abs_of_nonpos hsn, Real.sinh_neg]
    rw [h1]; exact (sinh_le_three_halves_mul (abs_nonneg u) hu1).trans (by linarith)
  have hA_diff_abs : |(A₁ - A₂) / 2| ≤ (3 / 2 : ℝ) * t := by
    have hdiff : (A₁ - A₂) / 2 = Real.sinh t * ((a₁ - a₂) / 2) := by dsimp [A₁, A₂]; ring
    rw [hdiff, abs_mul, abs_of_nonneg hsinh_nn]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hsinh_nn).trans
      ((mul_one _).le.trans (sinh_le_three_halves_mul ht0 ht1))
  have hcross : Real.sinh u * ((A₁ - A₂) / 2) ≤ (3 / 128 : ℝ) * t ^ 2 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      calc |Real.sinh u| * |(A₁ - A₂) / 2| ≤ (t / 64) * ((3 / 2 : ℝ) * t) :=
            mul_le_mul hsinh_u_abs hA_diff_abs (abs_nonneg _) (by positivity)
        _ = (3 / 128 : ℝ) * t ^ 2 := by ring)
  rw [hid, ← havg_eq]; nlinarith

private lemma exp_symm_step_factor_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp ((δ / 8) * (δ ^ 2 / 128)) *
      (Real.exp ((δ / 8) ^ 2 / 2) *
        (Real.cosh (δ / 8) + Real.sinh (δ / 8) * (δ / 4)) +
        (3 / 128 : ℝ) * (δ / 8) ^ 2) ≤ Real.exp (7 * δ ^ 2 / 64) := by
  let t : ℝ := δ / 8; have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have h1 : Real.cosh t + Real.sinh t * (δ / 4) ≤ Real.exp ((7 / 2 : ℝ) * t ^ 2) := by
    have ha : Real.cosh t + Real.sinh t * (δ / 4) ≤ Real.exp (t ^ 2 / 2) * (1 + 3 * t ^ 2) := by
      have hge1 : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
      have hcosh := Real.cosh_le_exp_half_sq t; have hsinh := sinh_le_three_halves_mul ht0 ht1
      have hδt : δ / 4 = 2 * t := by dsimp [t]; ring
      rw [hδt]; nlinarith
    have hb : 1 + 3 * t ^ 2 ≤ Real.exp (3 * t ^ 2) := by linarith [Real.add_one_le_exp (3 * t ^ 2)]
    exact ha.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring))
  have h2 : Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * (δ / 4)) +
      (3 / 128 : ℝ) * t ^ 2 ≤ Real.exp (5 * t ^ 2) := by
    have hprod : Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * (δ / 4)) ≤
        Real.exp (4 * t ^ 2) :=
      (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    have hge1 : 1 ≤ Real.exp (4 * t ^ 2) := Real.one_le_exp (by positivity)
    have h3 : 1 + (3 / 128 : ℝ) * t ^ 2 ≤ Real.exp (t ^ 2) := by
      have := Real.add_one_le_exp (t ^ 2); nlinarith [sq_nonneg t]
    exact (by nlinarith : Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * (δ / 4)) +
        (3 / 128 : ℝ) * t ^ 2 ≤ Real.exp (4 * t ^ 2) * (1 + (3 / 128 : ℝ) * t ^ 2)).trans
      ((mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring))
  exact (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)).trans
    ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by dsimp [t]; nlinarith [sq_nonneg δ])))

/-! ### Section 3: Chang--Sanders Local Large-Spectrum Lemma (`lemma:localChang`) -/

private lemma symm_charSum_diff_and_mid_bounds {G : Type*} [AddCommGroup G] [Fintype G]
    (Bj : BohrSet G) {j : ℕ} (γ_seq : Fin j → AddChar G ℂ) (u_seq : Fin j → ℂ)
    (hγ_mem : ∀ i, γ_seq i ∈ Bj.freq) (hu_norm : ∀ i, ‖u_seq i‖ = 1)
    {r s : ℝ} (hr : Bj.radius ≤ r) (hr1 : (j : ℝ) * r ≤ 1 / 96)
    (hr2 : (j : ℝ) * (r ^ 2 / 2) ≤ s) (z : G) {x : G} (hx : x ∈ Bj.toFinset) :
    |((∑ i : Fin j, (u_seq i * γ_seq i (z + x)).re) -
        (∑ i : Fin j, (u_seq i * γ_seq i (z - x)).re)) / 2| ≤ 1 / 96 ∧
      |((∑ i : Fin j, (u_seq i * γ_seq i (z + x)).re) +
        (∑ i : Fin j, (u_seq i * γ_seq i (z - x)).re)) / 2 -
        (∑ i : Fin j, (u_seq i * γ_seq i z).re)| ≤ s := by
  classical
  have hnx : -x ∈ Bj.toFinset := by
    rw [← Bj.neg_toFinset]; exact Finset.mem_neg.mpr (by simpa using hx)
  have hx_rad : ∀ i : Fin j, ‖γ_seq i x - 1‖ ≤ Bj.radius := fun i ↦
    (BohrSet.mem_toFinset_iff.mp hx) (γ_seq i) (hγ_mem i)
  have hnx_rad : ∀ i : Fin j, ‖γ_seq i (-x) - 1‖ ≤ Bj.radius := fun i ↦
    (BohrSet.mem_toFinset_iff.mp hnx) (γ_seq i) (hγ_mem i)
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ?_).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hr1))
    have hsub : (u_seq i * γ_seq i (z + x)).re - (u_seq i * γ_seq i (z - x)).re =
        (u_seq i * γ_seq i z * ((γ_seq i x - 1) - (γ_seq i (-x) - 1))).re := by
      have hring : u_seq i * γ_seq i z * ((γ_seq i x - 1) - (γ_seq i (-x) - 1)) =
          u_seq i * (γ_seq i z * γ_seq i x) - u_seq i * (γ_seq i z * γ_seq i (-x)) := by ring
      have hzx : z - x = z + (-x) := sub_eq_add_neg z x
      rw [hzx, (γ_seq i).map_add_eq_mul, (γ_seq i).map_add_eq_mul, hring]; simp
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : |(u_seq i * γ_seq i z * ((γ_seq i x - 1) - (γ_seq i (-x) - 1))).re| ≤
        ‖(γ_seq i x - 1) - (γ_seq i (-x) - 1)‖ :=
      (Complex.abs_re_le_norm _).trans_eq
        (by rw [norm_mul, norm_mul, hu_norm i, (γ_seq i).norm_apply, one_mul, one_mul])
    have htri := norm_sub_le (γ_seq i x - 1) (γ_seq i (-x) - 1)
    have h1 := hx_rad i; have h2 := hnx_rad i; linarith
  · rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ?_).trans
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact hr2))
    have hadd : u_seq i * γ_seq i (z + x) = u_seq i * γ_seq i z * γ_seq i x := by
      rw [(γ_seq i).map_add_eq_mul]; ring
    have hsub : u_seq i * γ_seq i (z - x) = u_seq i * γ_seq i z * star (γ_seq i x) := by
      have hzx : z - x = z + (-x) := sub_eq_add_neg z x
      rw [hzx, (γ_seq i).map_add_eq_mul, (γ_seq i).map_neg_eq_conj, ← RCLike.star_def]; ring
    rw [hadd, hsub]
    exact abs_symm_re_sub_le (hu_norm i).le ((γ_seq i).norm_apply z) ((γ_seq i).norm_apply x)
      ((hx_rad i).trans hr)

private lemma three_point_exp_step {G : Type*} [AddCommGroup G] [Finite G]
    (g : G → ℝ) (y : G) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hr₁ : ∀ z : G, |(g (z + y) - g (z - y)) / 2| ≤ 1 / 96)
    (hr₂ : ∀ z : G, |(g (z + y) + g (z - y)) / 2 - g z| ≤ δ ^ 2 / 128)
    (u_new : ℂ) (hu : ‖u_new‖ = 1) (γ_new : AddChar G ℂ)
    (hy_re : (γ_new y).re ≤ 0) (z : G) :
    let p : ℝ := 1 / (1 - (γ_new y).re)
    (1 - p) * Real.exp ((δ / 8) * (g z + (u_new * γ_new z).re)) +
      (p / 2) * Real.exp ((δ / 8) * (g (z + y) + (u_new * γ_new (z + y)).re)) +
      (p / 2) * Real.exp ((δ / 8) * (g (z - y) + (u_new * γ_new (z - y)).re)) ≤
    Real.exp (7 * δ ^ 2 / 64) * Real.exp ((δ / 8) * g z) := by
  intro p
  let t : ℝ := δ / 8
  let r₂ : ℝ := δ ^ 2 / 128
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hw_abs : |(γ_new y).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (γ_new.norm_apply y)
  have hw_ge : -1 ≤ (γ_new y).re := (abs_le.mp hw_abs).1
  have hden_pos : 0 < 1 - (γ_new y).re := by linarith
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hden_pos]; linarith
  have hp_orth : (1 - p) + p * (γ_new y).re = 0 := by
    dsimp [p]; field_simp [hden_pos.ne']; ring
  let a₀ : ℝ := (u_new * γ_new z).re
  let a₁ : ℝ := (u_new * γ_new (z + y)).re
  let a₂ : ℝ := (u_new * γ_new (z - y)).re
  have ha₀ : |a₀| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu, γ_new.norm_apply]; norm_num)
  have ha₁ : |a₁| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu, γ_new.norm_apply]; norm_num)
  have ha₂ : |a₂| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hu, γ_new.norm_apply]; norm_num)
  have ha_mid : (a₁ + a₂) / 2 = (γ_new y).re * a₀ := by
    have hadd : u_new * γ_new (z + y) = u_new * γ_new z * γ_new y := by
      rw [γ_new.map_add_eq_mul]; ring
    have hsub : u_new * γ_new (z - y) = u_new * γ_new z * star (γ_new y) := by
      rw [sub_eq_add_neg, γ_new.map_add_eq_mul, γ_new.map_neg_eq_conj, ← RCLike.star_def]; ring
    dsimp [a₀, a₁, a₂]
    rw [hadd, hsub]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hF0 : Real.exp (t * (g z + a₀)) ≤
      Real.exp (t * r₂) * Real.exp (t * g z) *
        (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2) := by
    have h1 : Real.exp (t * (g z + a₀)) ≤
        Real.exp (t * g z) * (Real.cosh t + Real.sinh t * a₀) := by
      rw [mul_add, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_mul_le_cosh_add_sinh_mul t ha₀) (Real.exp_nonneg _)
    have hca₀_nn : 0 ≤ Real.cosh t + Real.sinh t * a₀ :=
      (Real.exp_pos (t * a₀)).le.trans (exp_mul_le_cosh_add_sinh_mul t ha₀)
    have hge_r₂ : 1 ≤ Real.exp (t * r₂) := Real.one_le_exp (by positivity)
    have hge_t2 : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
    have hstep1 : Real.cosh t + Real.sinh t * a₀ ≤
        Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2 := by
      nlinarith [sq_nonneg t]
    have hstep2 : Real.exp (t * g z) * (Real.cosh t + Real.sinh t * a₀) ≤
        Real.exp (t * g z) *
          (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2) :=
      mul_le_mul_of_nonneg_left hstep1 (Real.exp_nonneg _)
    have hrhs_nn : 0 ≤ Real.exp (t * g z) *
        (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2) :=
      mul_nonneg (Real.exp_nonneg _) (by linarith)
    calc Real.exp (t * (g z + a₀))
        ≤ Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2) :=
          h1.trans hstep2
      _ ≤ Real.exp (t * r₂) * (Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2)) :=
          le_mul_of_one_le_left hrhs_nn hge_r₂
      _ = Real.exp (t * r₂) * Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2) := by
          ring
  have hFsym : (Real.exp (t * (g (z + y) + a₁)) + Real.exp (t * (g (z - y) + a₂))) / 2 ≤
      Real.exp (t * r₂) * Real.exp (t * g z) *
        (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * ((a₁ + a₂) / 2)) +
          (3 / 128 : ℝ) * t ^ 2) := by
    let m := (g (z + y) + g (z - y)) / 2
    let d := (g (z + y) - g (z - y)) / 2
    have hm_le : m ≤ g z + r₂ := by have := abs_le.mp (hr₂ z); dsimp [m, r₂]; linarith
    have hd_abs : |d| ≤ 1 / 96 := hr₁ z
    have hm_exp : Real.exp (t * m) ≤ Real.exp (t * r₂) * Real.exp (t * g z) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 : Real.exp (t * (g (z + y) + a₁)) ≤
        Real.exp (t * m) * (Real.exp (t * d) * (Real.cosh t + Real.sinh t * a₁)) := by
      have hg1 : g (z + y) = m + d := by dsimp [m, d]; ring
      rw [hg1, show t * (m + d + a₁) = t * m + (t * d + t * a₁) by ring, Real.exp_add, Real.exp_add]
      gcongr; exact exp_mul_le_cosh_add_sinh_mul t ha₁
    have h2 : Real.exp (t * (g (z - y) + a₂)) ≤
        Real.exp (t * m) * (Real.exp (-(t * d)) * (Real.cosh t + Real.sinh t * a₂)) := by
      have hg2 : g (z - y) = m - d := by dsimp [m, d]; ring
      rw [hg2, show t * (m - d + a₂) = t * m + (-(t * d) + t * a₂) by ring,
        Real.exp_add, Real.exp_add]
      gcongr; exact exp_mul_le_cosh_add_sinh_mul t ha₂
    have hpair := exp_symm_pair_le ht0 ht1
      (show |t * d| ≤ t / 96 by rw [abs_mul, abs_of_nonneg ht0]; nlinarith) ha₁ ha₂
    have hmid_nn : 0 ≤ (Real.exp (t * d) * (Real.cosh t + Real.sinh t * a₁) +
        Real.exp (-(t * d)) * (Real.cosh t + Real.sinh t * a₂)) / 2 := by
      have hc1 := (Real.exp_pos _).le.trans (exp_mul_le_cosh_add_sinh_mul t ha₁)
      have hc2 := (Real.exp_pos _).le.trans (exp_mul_le_cosh_add_sinh_mul t ha₂)
      positivity
    calc (Real.exp (t * (g (z + y) + a₁)) + Real.exp (t * (g (z - y) + a₂))) / 2
        ≤ Real.exp (t * m) * ((Real.exp (t * d) * (Real.cosh t + Real.sinh t * a₁) +
            Real.exp (-(t * d)) * (Real.cosh t + Real.sinh t * a₂)) / 2) := by linarith
      _ ≤ Real.exp (t * r₂) * Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * ((a₁ + a₂) / 2)) +
              (3 / 128 : ℝ) * t ^ 2) := mul_le_mul hm_exp hpair hmid_nn (by positivity)
  have hcomb : (1 - p) * Real.exp (t * (g z + a₀)) +
      (p / 2) * Real.exp (t * (g (z + y) + a₁)) +
      (p / 2) * Real.exp (t * (g (z - y) + a₂)) ≤
      Real.exp (t * r₂) *
        (Real.exp (t ^ 2 / 2) * Real.cosh t + (3 / 128 : ℝ) * t ^ 2) *
        Real.exp (t * g z) := by
    have hlin_orth : (1 - p) * a₀ + p * ((a₁ + a₂) / 2) = 0 := by
      rw [ha_mid]
      calc (1 - p) * a₀ + p * ((γ_new y).re * a₀) = ((1 - p) + p * (γ_new y).re) * a₀ := by ring
        _ = 0 := by rw [hp_orth, zero_mul]
    have hsplit : (1 - p) * Real.exp (t * (g z + a₀)) +
        (p / 2) * Real.exp (t * (g (z + y) + a₁)) +
        (p / 2) * Real.exp (t * (g (z - y) + a₂)) =
        (1 - p) * Real.exp (t * (g z + a₀)) +
        p * ((Real.exp (t * (g (z + y) + a₁)) + Real.exp (t * (g (z - y) + a₂))) / 2) := by ring
    rw [hsplit]
    calc (1 - p) * Real.exp (t * (g z + a₀)) +
          p * ((Real.exp (t * (g (z + y) + a₁)) + Real.exp (t * (g (z - y) + a₂))) / 2)
        ≤ (1 - p) * (Real.exp (t * r₂) * Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * a₀) + (3 / 128 : ℝ) * t ^ 2)) +
          p * (Real.exp (t * r₂) * Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) * (Real.cosh t + Real.sinh t * ((a₁ + a₂) / 2)) +
              (3 / 128 : ℝ) * t ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hF0 (by linarith))
            (mul_le_mul_of_nonneg_left hFsym hp0)
      _ = Real.exp (t * r₂) * Real.exp (t * g z) *
            (Real.exp (t ^ 2 / 2) *
              (Real.cosh t + Real.sinh t * ((1 - p) * a₀ + p * ((a₁ + a₂) / 2))) +
              (3 / 128 : ℝ) * t ^ 2) := by ring
      _ = Real.exp (t * r₂) *
            (Real.exp (t ^ 2 / 2) * Real.cosh t + (3 / 128 : ℝ) * t ^ 2) *
            Real.exp (t * g z) := by rw [hlin_orth, mul_zero, add_zero]; ring
  have hsinh_nn : 0 ≤ Real.sinh t * (δ / 4) :=
    mul_nonneg (sinh_nonneg_of_nonneg ht0) (by positivity)
  have hfac : Real.exp (t * r₂) * (Real.exp (t ^ 2 / 2) * Real.cosh t + (3 / 128 : ℝ) * t ^ 2) ≤
      Real.exp (7 * δ ^ 2 / 64) := by
    refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)).trans
      (exp_symm_step_factor_le hδ0 hδ1)
    have : 0 < Real.exp (t ^ 2 / 2) := Real.exp_pos _
    dsimp [t]; nlinarith
  exact hcomb.trans (mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _))

private lemma localChang_step_le_K {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSet G} {X W : Finset G} (hX : X.Nonempty) (hXW : X ⊆ W)
    {δ : ℝ} (hδ0 : 0 < δ) {K_max : ℕ}
    (hK_gt : 64 * δ⁻¹ ^ 2 * Real.log (2 / ((#X : ℝ) / (#B.toFinset : ℝ))) < (K_max : ℝ) + 1)
    {j : ℕ} (γ_seq : Fin j → AddChar G ℂ) (u_seq : Fin j → ℂ)
    (hγ_spec : ∀ i : Fin j, γ_seq i ∈ AddChar.largeSpectrum X δ)
    (hu_align : ∀ i : Fin j, (u_seq i * (γ_seq i).charSum X).re = ‖(γ_seq i).charSum X‖)
    (hE_le : ∑ z ∈ W, Real.exp ((δ / 8) * ∑ i : Fin j, (u_seq i * γ_seq i z).re) ≤
      2 * (#B.toFinset : ℝ) * Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64))) :
    j ≤ K_max := by
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  let μBX : ℝ := (#X : ℝ) / (#B.toFinset : ℝ)
  let g : G → ℝ := fun z ↦ ∑ i : Fin j, (u_seq i * γ_seq i z).re
  have hg_avg : (j : ℝ) * δ ≤ 𝔼 x ∈ X, g x := by
    dsimp [g]; rw [Finset.expect_sum_comm]
    have hterm : ∀ i : Fin j, δ ≤ 𝔼 x ∈ X, (u_seq i * γ_seq i x).re := fun i ↦ by
      have hsum : ∑ x ∈ X, (u_seq i * γ_seq i x).re = ‖(γ_seq i).charSum X‖ := by
        have h1 : ∑ x ∈ X, (u_seq i * γ_seq i x).re = (∑ x ∈ X, u_seq i * γ_seq i x).re := by simp
        rw [h1, ← Finset.mul_sum, ← AddChar.charSum_def, hu_align i]
      rw [Finset.expect_eq_sum_div_card, hsum, le_div_iff₀ hXpos]
      exact AddChar.mem_largeSpectrum_iff.mp (hγ_spec i)
    calc (j : ℝ) * δ = ∑ _i : Fin j, δ := by simp
      _ ≤ ∑ i : Fin j, 𝔼 x ∈ X, (u_seq i * γ_seq i x).re := Finset.sum_le_sum fun i _ ↦ hterm i
  have hjensen : Real.exp ((δ / 8) * ((j : ℝ) * δ)) ≤
      (#X : ℝ)⁻¹ * ∑ x ∈ X, Real.exp ((δ / 8) * g x) := by
    have hconv := convexOn_exp.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hXpos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hXpos.ne'])
      (fun x _ ↦ Set.mem_univ ((δ / 8) * g x))
    have hlhs : ∑ x ∈ X, (#X : ℝ)⁻¹ • ((δ / 8) * g x) = (δ / 8) * (𝔼 x ∈ X, g x) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, Finset.expect_eq_sum_div_card, div_eq_inv_mul]
      ring
    have hrhs : ∑ x ∈ X, (#X : ℝ)⁻¹ • Real.exp ((δ / 8) * g x) =
        (#X : ℝ)⁻¹ * ∑ x ∈ X, Real.exp ((δ / 8) * g x) := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
    rw [hlhs, hrhs] at hconv
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hg_avg (by positivity))).trans hconv
  have hX_le_W : ∑ x ∈ X, Real.exp ((δ / 8) * g x) ≤ ∑ z ∈ W, Real.exp ((δ / 8) * g z) :=
    Finset.sum_le_sum_of_subset_of_nonneg hXW fun _ _ _ ↦ (Real.exp_pos _).le
  have hexp_ineq : Real.exp ((j : ℝ) * (δ ^ 2 / 8)) ≤
      (2 / μBX) * Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64)) := by
    have hmul := mul_le_mul_of_nonneg_left (hjensen.trans (mul_le_mul_of_nonneg_left
      (hX_le_W.trans hE_le) (inv_nonneg.mpr hXpos.le))) hXpos.le
    have hcancel : (#X : ℝ) * ((#X : ℝ)⁻¹ * (2 * (#B.toFinset : ℝ) *
        Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64)))) =
        (2 / μBX) * (#X : ℝ) * Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64)) := by
      dsimp [μBX]; field_simp [hXpos.ne', hBpos.ne']
    rw [hcancel, show (δ / 8) * ((j : ℝ) * δ) = (j : ℝ) * (δ ^ 2 / 8) by ring] at hmul
    nlinarith [Real.exp_pos ((j : ℝ) * (7 * δ ^ 2 / 64))]
  have hlog_ineq := Real.log_le_log (Real.exp_pos _) hexp_ineq
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog_ineq
  have hdiff : (j : ℝ) * (δ ^ 2 / 64) ≤ Real.log (2 / μBX) := by linarith
  have hj_lt : (j : ℝ) < (K_max : ℝ) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 64 * δ⁻¹ ^ 2 by positivity)
    have hcancel : (64 * δ⁻¹ ^ 2) * ((j : ℝ) * (δ ^ 2 / 64)) = (j : ℝ) := by field_simp [hδ0.ne']
    dsimp [μBX] at hmul
    linarith only [hK_gt, hmul, hcancel]
  have hj_lt_nat : j < K_max + 1 := by exact_mod_cast hj_lt
  exact Nat.lt_succ_iff.mp hj_lt_nat

private lemma bounded_search_of_step_unary {α : Type*} (K : ℕ)
    (Inv : ℕ → α → Prop) (P : α → Prop)
    (hbound : ∀ j a, Inv j a → j ≤ K)
    (hstep : ∀ j a, Inv j a → P a ∨ ∃ a', Inv (j + 1) a')
    {a₀ : α} (h0 : Inv 0 a₀) :
    ∃ j a, Inv j a ∧ P a := by
  suffices hrec : ∀ k : ℕ, ∀ j a, Inv j a → j + k = K + 1 → ∃ j' a', Inv j' a' ∧ P a' from
    hrec (K + 1) 0 a₀ h0 (zero_add _)
  intro k
  induction k with
  | zero => intro j a hInv hjk; have := hbound j a hInv; omega
  | succ k ih =>
    intro j a hInv hjk
    rcases hstep j a hInv with hp | ⟨a', hInv'⟩
    · exact ⟨j, a, hInv, hp⟩
    · exact ih (j + 1) a' hInv' (by omega)

private lemma localChang_greedy_step {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : BohrSet G} {K_max : ℕ}
    {ρ₁ : ℝ} (hρ₁0 : 0 ≤ ρ₁) (h4ρ₁_le : 4 * ρ₁ ≤ 1 / (96 * ((K_max + 1 : ℕ) : ℝ)))
    {X : Finset G} (hX : X.Nonempty) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK_step : 1 / ((K_max : ℝ) + 1) ≤ δ ^ 2 / 32)
    {j : ℕ} (hj_le_K : j ≤ K_max) {Λ : Finset (AddChar G ℂ)} (hΛ_card : #Λ ≤ j)
    (γ_seq : Fin j → AddChar G ℂ) (u_seq : Fin j → ℂ)
    (hγ_mem : ∀ i : Fin j, γ_seq i ∈ Λ)
    (hγ_seq_spec : ∀ i : Fin j, γ_seq i ∈ AddChar.largeSpectrum X δ)
    (hu_norm : ∀ i : Fin j, ‖u_seq i‖ = 1)
    (hu_align : ∀ i : Fin j, (u_seq i * (γ_seq i).charSum X).re = ‖(γ_seq i).charSum X‖)
    {W_curr W_next : Finset G} (hW_sub : W_next ⊆ W_curr)
    (hW_shift : ∀ x ∈ (⟨B.freq, 4 * ρ₁, by positivity⟩ : BohrSet G).toFinset,
      W_next.image (· + x) ⊆ W_curr)
    (hE_le : ∑ z ∈ W_curr, Real.exp ((δ / 8) * ∑ i : Fin j, (u_seq i * γ_seq i z).re) ≤
      2 * (#B.toFinset : ℝ) * Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64)))
    {γ_new : AddChar G ℂ} (hγ_spec : γ_new ∈ AddChar.largeSpectrum X δ)
    {t₀ : G} (ht₀ : t₀ ∈ (⟨B.freq ∪ Λ, ρ₁, hρ₁0⟩ : BohrSet G).toFinset)
    (ht₀_gt : 1 / 2 < ‖γ_new t₀ - 1‖) :
    let Λ' : Finset (AddChar G ℂ) := insert γ_new Λ
    #Λ' ≤ j + 1 ∧
      ∃ (γ_seq' : Fin (j + 1) → AddChar G ℂ) (u_seq' : Fin (j + 1) → ℂ),
        (∀ i : Fin (j + 1), γ_seq' i ∈ Λ') ∧
        (∀ i : Fin (j + 1), γ_seq' i ∈ AddChar.largeSpectrum X δ) ∧
        (∀ i : Fin (j + 1), ‖u_seq' i‖ = 1) ∧
        (∀ i : Fin (j + 1), (u_seq' i * (γ_seq' i).charSum X).re = ‖(γ_seq' i).charSum X‖) ∧
        ∑ z ∈ W_next, Real.exp ((δ / 8) * ∑ i : Fin (j + 1), (u_seq' i * γ_seq' i z).re) ≤
          2 * (#B.toFinset : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) * (7 * δ ^ 2 / 64)) := by
  classical
  intro Λ'
  refine ⟨(Finset.card_insert_le γ_new Λ).trans (Nat.succ_le_succ hΛ_card), ?_⟩
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hγ_char_pos : 0 < ‖γ_new.charSum X‖ :=
    (mul_pos hδ0 hXpos).trans_le (AddChar.mem_largeSpectrum_iff.mp hγ_spec)
  let u_new : ℂ := star (γ_new.charSum X) / (‖γ_new.charSum X‖ : ℂ)
  have hu_new_norm : ‖u_new‖ = 1 := by
    simp only [u_new, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg hγ_char_pos.le, div_self hγ_char_pos.ne']
  have hu_new_align : (u_new * γ_new.charSum X).re = ‖γ_new.charSum X‖ := by
    have hne : (‖γ_new.charSum X‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ_char_pos.ne'
    have hprod : u_new * γ_new.charSum X = (‖γ_new.charSum X‖ : ℂ) := by
      simp only [u_new, div_mul_eq_mul_div, div_eq_iff hne]
      rw [Complex.star_def, Complex.conj_mul', sq]
    rw [hprod, Complex.ofReal_re]
  let γ_seq' : Fin (j + 1) → AddChar G ℂ := Fin.snoc γ_seq γ_new
  let u_seq' : Fin (j + 1) → ℂ := Fin.snoc u_seq u_new
  refine ⟨γ_seq', u_seq',
    Fin.lastCases (by simp [γ_seq', Λ'])
      fun k ↦ by simp [γ_seq', Λ', Finset.mem_insert_of_mem (hγ_mem k)],
    Fin.lastCases (by simpa [γ_seq'] using hγ_spec) fun k ↦ by simpa [γ_seq'] using hγ_seq_spec k,
    Fin.lastCases (by simpa [u_seq'] using hu_new_norm) fun k ↦ by simpa [u_seq'] using hu_norm k,
    Fin.lastCases (by simpa [u_seq', γ_seq'] using hu_new_align)
      fun k ↦ by simpa [u_seq', γ_seq'] using hu_align k, ?_⟩
  obtain ⟨m, hm4, hm_re⟩ :=
    exists_pow_re_nonpos_of_half_lt_norm_sub_one (γ_new.norm_apply t₀) ht₀_gt
  let y : G := m • t₀
  have hy_re : (γ_new y).re ≤ 0 := by simpa only [y, γ_new.map_nsmul_eq_pow] using hm_re
  let D4 : BohrSet G := ⟨B.freq ∪ Λ, 4 * ρ₁, by positivity⟩
  have hy_D4 : y ∈ D4.toFinset := by
    rw [BohrSet.mem_toFinset_iff]
    intro ψ hψ
    have ht₀_ψ : ‖ψ t₀ - 1‖ ≤ ρ₁ := (BohrSet.mem_toFinset_iff.mp ht₀) ψ hψ
    have hm_r : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    calc ‖ψ y - 1‖ = ‖(ψ t₀) ^ m - 1‖ := by dsimp [y]; rw [ψ.map_nsmul_eq_pow]
      _ ≤ (m : ℝ) * ‖ψ t₀ - 1‖ := norm_pow_sub_one_le_nsmul (ψ.norm_apply t₀) m
      _ ≤ 4 * ρ₁ := mul_le_mul hm_r ht₀_ψ (norm_nonneg _) zero_le_four
  have hy_B4 : y ∈ (⟨B.freq, 4 * ρ₁, by positivity⟩ : BohrSet G).toFinset := by
    rw [BohrSet.mem_toFinset_iff]
    intro ψ hψ
    exact (BohrSet.mem_toFinset_iff.mp hy_D4) ψ (Finset.mem_union_left _ hψ)
  have hny_B4 : -y ∈ (⟨B.freq, 4 * ρ₁, by positivity⟩ : BohrSet G).toFinset := by
    rw [← (⟨B.freq, 4 * ρ₁, by positivity⟩ : BohrSet G).neg_toFinset]
    exact Finset.mem_neg.mpr (by simpa using hy_B4)
  let g : G → ℝ := fun z ↦ ∑ i : Fin j, (u_seq i * γ_seq i z).re
  have hsum_step : ∀ z : G, (∑ i : Fin (j + 1), (u_seq' i * γ_seq' i z).re) =
      g z + (u_new * γ_new z).re := fun z ↦ by
    rw [Fin.sum_univ_castSucc]; simp [g, γ_seq', u_seq']
  simp_rw [hsum_step]
  let p : ℝ := 1 / (1 - (γ_new y).re)
  have hw_abs : |(γ_new y).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (γ_new.norm_apply y)
  have hw_ge : -1 ≤ (γ_new y).re := (abs_le.mp hw_abs).1
  have hp0 : 0 ≤ p := by dsimp [p]; refine div_nonneg zero_le_one (by linarith)
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one (by linarith)]; linarith
  let F : G → ℝ := fun u ↦ Real.exp ((δ / 8) * (g u + (u_new * γ_new u).re))
  have hLHS_le : ∑ u ∈ W_next, F u ≤
      ∑ z ∈ W_curr, ((1 - p) * F z + (p / 2) * F (z + y) + (p / 2) * F (z - y)) := by
    have h0 : ∑ u ∈ W_next, F u ≤ ∑ z ∈ W_curr, F z :=
      Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun _ _ _ ↦ (Real.exp_pos _).le
    have hplus : ∑ u ∈ W_next, F u ≤ ∑ z ∈ W_curr, F (z + y) := by
      have heq : ∑ u ∈ W_next, F u = ∑ z ∈ W_next.image (· + (-y)), F (z + y) := by
        rw [Finset.sum_image (add_left_injective (-y)).injOn]
        exact Finset.sum_congr rfl fun u _ ↦ by simp
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hW_shift (-y) hny_B4)
        fun _ _ _ ↦ (Real.exp_pos _).le
    have hminus : ∑ u ∈ W_next, F u ≤ ∑ z ∈ W_curr, F (z - y) := by
      have heq : ∑ u ∈ W_next, F u = ∑ z ∈ W_next.image (· + y), F (z - y) := by
        rw [Finset.sum_image (add_left_injective y).injOn]
        exact Finset.sum_congr rfl fun u _ ↦ by simp
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hW_shift y hy_B4)
        fun _ _ _ ↦ (Real.exp_pos _).le
    have hcomb : ∑ u ∈ W_next, F u =
        (1 - p) * (∑ u ∈ W_next, F u) + (p / 2) * (∑ u ∈ W_next, F u) +
          (p / 2) * (∑ u ∈ W_next, F u) := by ring
    have hrhs : ∑ z ∈ W_curr, ((1 - p) * F z + (p / 2) * F (z + y) + (p / 2) * F (z - y)) =
        (1 - p) * (∑ z ∈ W_curr, F z) + (p / 2) * (∑ z ∈ W_curr, F (z + y)) +
          (p / 2) * (∑ z ∈ W_curr, F (z - y)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcomb, hrhs]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith))
      (mul_le_mul_of_nonneg_left hplus (by positivity)))
      (mul_le_mul_of_nonneg_left hminus (by positivity))
  let r_step : ℝ := 1 / (96 * ((K_max + 1 : ℕ) : ℝ))
  have hr1_cond : (j : ℝ) * r_step ≤ 1 / 96 := by
    dsimp [r_step]
    calc (j : ℝ) * (1 / (96 * ((K_max + 1 : ℕ) : ℝ)))
        ≤ ((K_max + 1 : ℕ) : ℝ) * (1 / (96 * ((K_max + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (by omega)) (by positivity)
      _ = 1 / 96 := by field_simp
  have hr2_cond : (j : ℝ) * (r_step ^ 2 / 2) ≤ δ ^ 2 / 128 := by
    dsimp [r_step]
    have hcast : ((K_max + 1 : ℕ) : ℝ) = (K_max : ℝ) + 1 := by push_cast; ring
    have hstep1 : 1 / (18432 * ((K_max + 1 : ℕ) : ℝ)) ≤
        (1 / 32) * (1 / ((K_max + 1 : ℕ) : ℝ)) := by
      rw [one_div_mul_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have hstep2 : (1 / 32) * (1 / ((K_max + 1 : ℕ) : ℝ)) ≤ δ ^ 2 / 128 := by
      rw [hcast]; nlinarith [hK_step]
    calc (j : ℝ) * ((1 / (96 * ((K_max + 1 : ℕ) : ℝ))) ^ 2 / 2)
        ≤ ((K_max + 1 : ℕ) : ℝ) * ((1 / (96 * ((K_max + 1 : ℕ) : ℝ))) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (by omega)) (by positivity)
      _ = 1 / (18432 * ((K_max + 1 : ℕ) : ℝ)) := by field_simp; ring
      _ ≤ δ ^ 2 / 128 := hstep1.trans hstep2
  have hbounds := fun z ↦ symm_charSum_diff_and_mid_bounds D4 γ_seq u_seq
    (fun i ↦ Finset.mem_union_right _ (hγ_mem i)) hu_norm h4ρ₁_le hr1_cond hr2_cond z hy_D4
  have hcast_j1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  change ∑ u ∈ W_next, F u ≤ _
  calc ∑ u ∈ W_next, F u
      ≤ ∑ z ∈ W_curr, ((1 - p) * F z + (p / 2) * F (z + y) + (p / 2) * F (z - y)) := hLHS_le
    _ ≤ ∑ z ∈ W_curr, Real.exp (7 * δ ^ 2 / 64) * Real.exp ((δ / 8) * g z) :=
        Finset.sum_le_sum fun z _ ↦ three_point_exp_step g y hδ0 hδ1
          (fun z' ↦ (hbounds z').1) (fun z' ↦ (hbounds z').2)
          u_new hu_new_norm γ_new hy_re z
    _ = Real.exp (7 * δ ^ 2 / 64) * ∑ z ∈ W_curr, Real.exp ((δ / 8) * g z) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (7 * δ ^ 2 / 64) *
          (2 * (#B.toFinset : ℝ) * Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64))) :=
        mul_le_mul_of_nonneg_left hE_le (Real.exp_nonneg _)
    _ = 2 * (#B.toFinset : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) * (7 * δ ^ 2 / 64)) := by
        rw [hcast_j1, ← mul_assoc, mul_comm (Real.exp (7 * δ ^ 2 / 64)), mul_assoc,
          ← Real.exp_add]; congr 2; ring

private lemma localChang_sanders_bounded_radius {G : Type*} [AddCommGroup G] [Fintype G]
    {B : BohrSet G} (hB : B.IsRegular) (hρ0 : 0 < B.radius) (hρ3 : B.radius ≤ 3)
    {X : Finset G} (hX : X.Nonempty) (hXB : X ⊆ B.toFinset)
    {δ ν : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hν : ν ∈ Set.Ioc (0 : ℝ) 1) :
    let μBX : ℝ := (#X : ℝ) / (#B.toFinset : ℝ)
    ∃ (Λ : Finset (AddChar G ℂ)) (B' : BohrSet G),
      B'.freq = B.freq ∪ Λ ∧ B' ≤ B ∧ B'.IsRegular ∧
      (#Λ : ℝ) ≤ 64 * δ⁻¹ ^ 2 * Real.log (2 / μBX) ∧
      (1 / (2 ^ 20 : ℝ)) * B.radius * ν * δ ^ 2 /
        ((max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / μBX)) ≤ B'.radius ∧
      ∀ γ ∈ AddChar.largeSpectrum X δ, ∀ t ∈ B'.toFinset, ‖γ t - 1‖ ≤ ν := by
  classical
  intro μBX
  have hδ0 : 0 < δ := hδ.1; have hδ1 : δ ≤ 1 := hδ.2
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hμ_pos : 0 < μBX := div_pos hXpos hBpos
  have hμ_le_one : μBX ≤ 1 := (div_le_one hBpos).mpr (Nat.cast_le.mpr (Finset.card_le_card hXB))
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 / μBX) := by
    have h2 : (2 : ℝ) ≤ 2 / μBX := (le_div_iff₀ hμ_pos).mpr (by linarith)
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  have hlog_pos : 0 < Real.log (2 / μBX) := by linarith
  let d₁ : ℕ := max 1 B.rk
  have hd₁_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := Nat.one_le_cast.mpr (le_max_left 1 B.rk)
  have hd₁_eq_max : (d₁ : ℝ) = max 1 (B.rk : ℝ) := by
    dsimp [d₁]; rw [Nat.cast_max, Nat.cast_one]
  let K_max : ℕ := ⌊64 * δ⁻¹ ^ 2 * Real.log (2 / μBX)⌋₊
  have hK_le : (K_max : ℝ) ≤ 64 * δ⁻¹ ^ 2 * Real.log (2 / μBX) := Nat.floor_le (by positivity)
  have hK_gt : 64 * δ⁻¹ ^ 2 * Real.log (2 / μBX) < (K_max : ℝ) + 1 := Nat.lt_floor_add_one _
  have hinv_δ_sq_ge1 : 1 ≤ δ⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hδ0).mpr hδ1)
  have hK_step_bound : 1 / ((K_max : ℝ) + 1) ≤ δ ^ 2 / 32 := by
    have h1 : 32 * δ⁻¹ ^ 2 < (K_max : ℝ) + 1 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq_inv : δ ^ 2 * δ⁻¹ ^ 2 = 1 := by field_simp [hδ0.ne']
    nlinarith
  have hsum_bound : ((d₁ + K_max + 1 : ℕ) : ℝ) ≤ 68 * (d₁ : ℝ) * δ⁻¹ ^ 2 * Real.log (2 / μBX) := by
    have hcast : ((d₁ + K_max + 1 : ℕ) : ℝ) = (d₁ : ℝ) + ((K_max : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hprod : 1 / 2 ≤ δ⁻¹ ^ 2 * Real.log (2 / μBX) := by
      nlinarith [hinv_δ_sq_ge1, hlog_ge]
    have h1 : (d₁ : ℝ) ≤ 2 * (d₁ : ℝ) * δ⁻¹ ^ 2 * Real.log (2 / μBX) := by
      nlinarith [hd₁_ge1, hprod]
    have h2 : (K_max : ℝ) + 1 ≤ 66 * (d₁ : ℝ) * δ⁻¹ ^ 2 * Real.log (2 / μBX) := by
      nlinarith [hd₁_ge1, hK_gt]
    linarith
  let ρ₁ : ℝ := B.radius / (1152 * (d₁ : ℝ) * ((d₁ + K_max + 1 : ℕ) : ℝ))
  have hρ₁_pos : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁_le_B : ρ₁ ≤ B.radius := by
    dsimp [ρ₁]; rw [div_le_iff₀ (by positivity)]
    have hge1 : (1 : ℝ) ≤ ((d₁ + K_max + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hmul1 : 1 ≤ 1152 * (d₁ : ℝ) * ((d₁ + K_max + 1 : ℕ) : ℝ) := by nlinarith
    exact le_mul_of_one_le_right hρ0.le hmul1
  have h4ρ₁_le : 4 * ρ₁ ≤ 1 / (96 * ((K_max + 1 : ℕ) : ℝ)) := by
    dsimp [ρ₁]
    have hk_le : ((K_max + 1 : ℕ) : ℝ) ≤ ((d₁ + K_max + 1 : ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr (by omega)
    calc 4 * (B.radius / (1152 * (d₁ : ℝ) * ((d₁ + K_max + 1 : ℕ) : ℝ)))
        ≤ 4 * (3 / (1152 * 1 * ((K_max + 1 : ℕ) : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_four
          exact div_le_div₀ zero_le_three hρ3 (by positivity)
            (mul_le_mul (by linarith) hk_le (by positivity) (by positivity))
      _ = 1 / (96 * ((K_max + 1 : ℕ) : ℝ)) := by ring
  let w_off : ℕ → ℝ := fun j ↦
    (((K_max + 1 - j : ℕ) : ℝ) / ((K_max + 1 : ℕ) : ℝ)) / (24 * (d₁ : ℝ))
  have hw_nn : ∀ j : ℕ, 0 ≤ w_off j := fun j ↦ by dsimp [w_off]; positivity
  let W : ℕ → Finset G := fun j ↦ (B.narrow (1 + w_off j)).toFinset
  have hW_card : (#(W 0) : ℝ) ≤ 2 * (#B.toFinset : ℝ) := by
    have hw0 : w_off 0 = 1 / (24 * (d₁ : ℝ)) := by
      dsimp [w_off]; rw [div_self (by positivity)]
    have hτw1 : 12 * (B.rk : ℝ) * w_off 0 ≤ 1 := by
      rw [hw0, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) B.rk,
        show (B.rk : ℝ) ≤ (d₁ : ℝ) from Nat.cast_le.mpr (le_max_right 1 B.rk)]
    have hreg := hB.card_narrow_one_add_le (hw_nn 0) hτw1
    dsimp [W]; nlinarith
  have hW_sub_X : ∀ j : ℕ, X ⊆ W j := fun j ↦
    hXB.trans (B.toFinset_mono (self_le_narrow_one_add B (hw_nn j)))
  have hW_mono : ∀ j : ℕ, W (j + 1) ⊆ W j := fun j ↦ by
    refine BohrSet.toFinset_mono (B.narrow_mono ?_)
    dsimp [w_off]
    have hle : ((K_max + 1 - (j + 1) : ℕ) : ℝ) ≤ ((K_max + 1 - j : ℕ) : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr (by omega)
    gcongr
  have hW_shift : ∀ j : ℕ, j ≤ K_max →
      ∀ x ∈ (⟨B.freq, 4 * ρ₁, by positivity⟩ : BohrSet G).toFinset,
      (W (j + 1)).image (· + x) ⊆ W j := by
    intro j hjK x hx u hu_img
    rcases Finset.mem_image.mp hu_img with ⟨z, hz, rfl⟩
    have hx_nar : x ∈ (B.narrow (1 / (24 * (d₁ : ℝ) * ((K_max + 1 : ℕ) : ℝ)))).toFinset := by
      rw [BohrSet.mem_toFinset_iff] at hx ⊢
      intro ψ hψ
      rw [B.narrow_freq] at hψ
      rw [B.narrow_radius_of_nonneg (by positivity)]
      have hk_le : ((K_max + 1 : ℕ) : ℝ) ≤ ((d₁ + K_max + 1 : ℕ) : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr (by omega)
      calc ‖ψ x - 1‖ ≤ 4 * ρ₁ := hx ψ hψ
        _ = B.radius / (288 * (d₁ : ℝ) * ((d₁ + K_max + 1 : ℕ) : ℝ)) := by dsimp [ρ₁]; ring
        _ ≤ B.radius / (24 * (d₁ : ℝ) * ((K_max + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left hρ0.le (by positivity)
              (mul_le_mul (by linarith) hk_le (by positivity) (by positivity))
        _ = (1 / (24 * (d₁ : ℝ) * ((K_max + 1 : ℕ) : ℝ))) * B.radius := by ring
    refine BohrSet.toFinset_mono (B.narrow_mono ?_)
      (B.add_narrow_toFinset_subset (by positivity) (by positivity) (Finset.add_mem_add hz hx_nar))
    dsimp [w_off]
    have hnat : (K_max + 1 - (j + 1) : ℕ) + 1 = K_max + 1 - j := by omega
    have hcast : ((K_max + 1 - j : ℕ) : ℝ) = ((K_max + 1 - (j + 1) : ℕ) : ℝ) + 1 := by
      rw [← hnat]; push_cast; ring
    rw [hcast]
    have hne1 : (24 * (d₁ : ℝ)) ≠ 0 := by positivity
    have hne2 : (((K_max + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have heq :
        (1 + ((K_max + 1 - (j + 1) : ℕ) : ℝ) / ((K_max + 1 : ℕ) : ℝ) / (24 * (d₁ : ℝ))) +
          1 / (24 * (d₁ : ℝ) * ((K_max + 1 : ℕ) : ℝ)) =
        1 + (((K_max + 1 - (j + 1) : ℕ) : ℝ) + 1) /
          ((K_max + 1 : ℕ) : ℝ) / (24 * (d₁ : ℝ)) := by
      field_simp [hne1, hne2]; ring
    linarith only [heq]
  let D : Finset (AddChar G ℂ) → BohrSet G := fun Λ ↦ ⟨B.freq ∪ Λ, ρ₁, hρ₁_pos.le⟩
  let Inv : ℕ → Finset (AddChar G ℂ) → Prop := fun j Λ ↦
    #Λ ≤ j ∧
    ∃ (γ_seq : Fin j → AddChar G ℂ) (u_seq : Fin j → ℂ),
      (∀ i : Fin j, γ_seq i ∈ Λ) ∧ (∀ i : Fin j, γ_seq i ∈ AddChar.largeSpectrum X δ) ∧
      (∀ i : Fin j, ‖u_seq i‖ = 1) ∧
      (∀ i : Fin j, (u_seq i * (γ_seq i).charSum X).re = ‖(γ_seq i).charSum X‖) ∧
      ∑ z ∈ W j, Real.exp ((δ / 8) * ∑ i : Fin j, (u_seq i * γ_seq i z).re) ≤
        2 * (#B.toFinset : ℝ) * Real.exp ((j : ℝ) * (7 * δ ^ 2 / 64))
  have hInv_le_K : ∀ j Λ, Inv j Λ → j ≤ K_max := by
    intro j Λ ⟨_, γ_seq, u_seq, _, hγ_spec, _, hu_align, hE_le⟩
    exact localChang_step_le_K hX (hW_sub_X j) hδ0 hK_gt γ_seq u_seq hγ_spec hu_align hE_le
  have hstep : ∀ j Λ, Inv j Λ →
      (∀ γ ∈ AddChar.largeSpectrum X δ, ∀ t ∈ (D Λ).toFinset, ‖γ t - 1‖ ≤ 1 / 2) ∨
      ∃ Λ', Inv (j + 1) Λ' := by
    intro j Λ hInv
    by_cases hstop : ∀ γ ∈ AddChar.largeSpectrum X δ, ∀ t ∈ (D Λ).toFinset, ‖γ t - 1‖ ≤ 1 / 2
    · exact Or.inl hstop
    · right; push Not at hstop
      obtain ⟨γ_new, hγ_spec, t₀, ht₀, ht₀_gt⟩ := hstop
      have hj_le_K : j ≤ K_max := hInv_le_K j Λ hInv
      obtain ⟨hΛ_card, γ_seq, u_seq, hγ_mem, hγ_seq_spec, hu_norm, hu_align, hE_le⟩ := hInv
      exact ⟨insert γ_new Λ, localChang_greedy_step hρ₁_pos.le h4ρ₁_le hX hδ0 hδ1
        hK_step_bound hj_le_K hΛ_card γ_seq u_seq hγ_mem hγ_seq_spec hu_norm hu_align
        (hW_mono j) (hW_shift j hj_le_K) hE_le hγ_spec ht₀ ht₀_gt⟩
  have hInv0 : Inv 0 ∅ := by
    refine ⟨le_rfl, Fin.elim0, Fin.elim0, by simp, by simp, by simp, by simp, ?_⟩
    have hsum0 :
        (∑ z ∈ W 0, Real.exp ((δ / 8) * ∑ i : Fin 0,
          ((Fin.elim0 i : ℂ) * (Fin.elim0 i : AddChar G ℂ) z).re)) = (#(W 0) : ℝ) := by
      have hzero : ∀ z : G,
          Real.exp ((δ / 8) * ∑ i : Fin 0,
            ((Fin.elim0 i : ℂ) * (Fin.elim0 i : AddChar G ℂ) z).re) = 1 := fun _ ↦ by simp
      simp_rw [hzero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum0, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    exact hW_card
  obtain ⟨j, Λ, hInv_j, hstop_j⟩ :=
    bounded_search_of_step_unary K_max Inv
      (fun Λ ↦ ∀ γ ∈ AddChar.largeSpectrum X δ, ∀ t ∈ (D Λ).toFinset, ‖γ t - 1‖ ≤ 1 / 2)
      hInv_le_K hstep hInv0
  have hj_le_K : j ≤ K_max := hInv_le_K j Λ hInv_j
  obtain ⟨B', hB'_freq, hB'_le_D, hB'_reg, hB'_rad_ge, hB'_nu⟩ :=
    exists_regular_narrow_to_nu (B₁ := D Λ) hρ₁_pos hstop_j hν
  have hD_le_B : D Λ ≤ B := ⟨Finset.subset_union_left, hρ₁_le_B⟩
  refine ⟨Λ, B', hB'_freq, hB'_le_D.trans hD_le_B, hB'_reg,
    (Nat.cast_le.mpr (hInv_j.1.trans hj_le_K)).trans hK_le, ?_, hB'_nu⟩
  have hν0 : 0 < ν := hν.1
  have hden_le : 1152 * (d₁ : ℝ) * ((d₁ + K_max + 1 : ℕ) : ℝ) ≤
      1152 * 68 * (d₁ : ℝ) ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / μBX) := by
    calc 1152 * (d₁ : ℝ) * ((d₁ + K_max + 1 : ℕ) : ℝ)
        ≤ 1152 * (d₁ : ℝ) * (68 * (d₁ : ℝ) * δ⁻¹ ^ 2 * Real.log (2 / μBX)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = 1152 * 68 * (d₁ : ℝ) ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / μBX) := by ring
  have hρ₁_ge : B.radius * δ ^ 2 /
      (1152 * 68 * (d₁ : ℝ) ^ 2 * Real.log (2 / μBX)) ≤ ρ₁ := by
    have heq : B.radius / (1152 * 68 * (d₁ : ℝ) ^ 2 * δ⁻¹ ^ 2 * Real.log (2 / μBX)) =
        B.radius * δ ^ 2 / (1152 * 68 * (d₁ : ℝ) ^ 2 * Real.log (2 / μBX)) := by
      field_simp [hδ0.ne', (show (d₁ : ℝ) ≠ 0 by positivity), hlog_pos.ne']
    rw [← heq]
    exact div_le_div_of_nonneg_left hρ0.le (by positivity) hden_le
  rw [← hd₁_eq_max]
  calc (1 / (2 ^ 20 : ℝ)) * B.radius * ν * δ ^ 2 / ((d₁ : ℝ) ^ 2 * Real.log (2 / μBX))
      ≤ (1 / (8 * 1152 * 68 : ℝ)) * B.radius * ν * δ ^ 2 / ((d₁ : ℝ) ^ 2 * Real.log (2 / μBX)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        gcongr; norm_num
    _ = (ν / 8) * (B.radius * δ ^ 2 / (1152 * 68 * (d₁ : ℝ) ^ 2 * Real.log (2 / μBX))) := by
        field_simp [(show (d₁ : ℝ) ≠ 0 by positivity), hlog_pos.ne']
    _ ≤ (ν / 8) * ρ₁ := mul_le_mul_of_nonneg_left hρ₁_ge (by positivity)
    _ ≤ B'.radius := hB'_rad_ge

private lemma bohrSet_toFinset_eq_univ_of_two_le {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSet G) (hB : 2 ≤ B.radius) : B.toFinset = Finset.univ := by
  ext x
  simp only [BohrSet.mem_toFinset_iff, Finset.mem_univ, iff_true]
  intro ψ _
  calc ‖ψ x - 1‖ ≤ ‖ψ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [ψ.norm_apply, norm_one]; norm_num
    _ ≤ B.radius := hB

private lemma bohrSet_cap_isRegular {G : Type*} [AddCommGroup G] [Fintype G]
    (B : BohrSet G) (hB : 24 / 11 ≤ B.radius) :
    (⟨B.freq, 24 / 11, by norm_num⟩ : BohrSet G).IsRegular ∧
      (⟨B.freq, 24 / 11, by norm_num⟩ : BohrSet G) ≤ B ∧
      (⟨B.freq, 24 / 11, by norm_num⟩ : BohrSet G).toFinset = B.toFinset := by
  let B_cap : BohrSet G := ⟨B.freq, 24 / 11, by norm_num⟩
  have hB_univ : B.toFinset = Finset.univ :=
    bohrSet_toFinset_eq_univ_of_two_le B ((by norm_num : (2 : ℝ) ≤ 24 / 11).trans hB)
  have hcap_univ : B_cap.toFinset = Finset.univ :=
    bohrSet_toFinset_eq_univ_of_two_le B_cap (by norm_num)
  refine ⟨fun τ hτ ↦ ?_, ⟨Finset.Subset.rfl, hB⟩, hcap_univ.trans hB_univ.symm⟩
  have hnar_univ : (B_cap.narrow (1 + τ)).toFinset = Finset.univ := by
    by_cases hrk0 : B_cap.rk = 0
    · have hemp : B_cap.freq = ∅ := Finset.card_eq_zero.mp hrk0
      ext x; simp [BohrSet.mem_toFinset_iff, BohrSet.narrow_freq, hemp]
    · have hrk1 : (1 : ℝ) ≤ (B_cap.rk : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hrk0)
      have habs : |τ| ≤ 1 / 12 := by nlinarith
      have h1τ : 11 / 12 ≤ 1 + τ := by linarith [(abs_le.mp habs).1]
      refine bohrSet_toFinset_eq_univ_of_two_le _ ?_
      rw [B_cap.narrow_radius_of_nonneg (by linarith)]
      dsimp [B_cap]; nlinarith
  rw [hcap_univ, hnar_univ]
  have hnn : 0 ≤ 12 * (B_cap.rk : ℝ) * |τ| * (#(Finset.univ : Finset G) : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 6.6 (`\label{lemma:localChang}`, Chang--Sanders local large-spectrum lemma)**:
given a regular Bohr set $B = \mathrm{Bohr}(\Gamma, \rho)$ of rank $d$ and radius $\rho > 0$ in a
finite abelian group $G$, a nonempty subset $X \subseteq B$, and parameters
$\delta, \nu \in (0, 1]$,
there exist a character set $\Lambda \subseteq \widehat{G}$ with
$|\Lambda| \le 64 \delta^{-2} \log(2 / \mu_B(X))$ and a regular sub-Bohr set
$B' = \mathrm{Bohr}(\Gamma \cup \Lambda, \rho') \le B$ with
$\rho' \ge 2^{-20} \min(\rho, 2) \nu \delta^2 / (\max(1, d)^2 \log(2 / \mu_B(X)))$ such that
$\|\gamma(t) - 1\| \le \nu$ for every $\gamma \in \mathrm{Spec}_\delta(X)$ and every
$t \in B'$. -/
theorem localChang_sanders :
    ∃ C₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {B : BohrSet G}, B.IsRegular → 0 < B.radius →
      ∀ {X : Finset G}, X.Nonempty → X ⊆ B.toFinset →
      ∀ {δ ν : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 → ν ∈ Set.Ioc (0 : ℝ) 1 →
      let μBX : ℝ := (#X : ℝ) / (#B.toFinset : ℝ)
      ∃ (Λ : Finset (AddChar G ℂ)) (B' : BohrSet G),
        B'.freq = B.freq ∪ Λ ∧ B' ≤ B ∧ B'.IsRegular ∧
        (#Λ : ℝ) ≤ C₁ * δ⁻¹ ^ 2 * Real.log (2 / μBX) ∧
        c₂ * min B.radius 2 * ν * δ ^ 2 /
          ((max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / μBX)) ≤ B'.radius ∧
        ∀ γ ∈ AddChar.largeSpectrum X δ, ∀ t ∈ B'.toFinset, ‖γ t - 1‖ ≤ ν := by
  refine ⟨64, by norm_num, 1 / (2 ^ 20 : ℝ), by positivity, ?_⟩
  intro G _ _ B hB hρ X hX hXB δ ν hδ hν μBX
  have hν0 : 0 < ν := hν.1; have hδ0 : 0 < δ := hδ.1
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hBpos : (0 : ℝ) < (#B.toFinset : ℝ) := Nat.cast_pos.mpr B.card_toFinset_pos
  have hμ_pos : 0 < μBX := div_pos hXpos hBpos
  have hμ_le1 : μBX ≤ 1 := (div_le_one hBpos).mpr (Nat.cast_le.mpr (Finset.card_le_card hXB))
  have hlog_pos : 0 < Real.log (2 / μBX) :=
    Real.log_pos ((one_lt_div hμ_pos).mpr (by linarith))
  rcases le_or_gt B.radius (24 / 11) with hle | hgt
  · obtain ⟨Λ, B', hfreq, hleB, hreg, hΛ, hrad, hnu⟩ :=
      localChang_sanders_bounded_radius hB hρ (hle.trans (by norm_num)) hX hXB hδ hν
    refine ⟨Λ, B', hfreq, hleB, hreg, hΛ, le_trans ?_ hrad, hnu⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmin : min B.radius 2 ≤ B.radius := min_le_left _ _
    gcongr
  · obtain ⟨hcap_reg, hcap_le, hcap_finset⟩ := bohrSet_cap_isRegular B hgt.le
    let B_cap : BohrSet G := ⟨B.freq, 24 / 11, by norm_num⟩
    obtain ⟨Λ, B', hfreq, hleB, hreg, hΛ, hrad, hnu⟩ :=
      localChang_sanders_bounded_radius hcap_reg (by norm_num) (by norm_num)
        hX (by rwa [hcap_finset]) hδ hν
    have hμ_eq : (#X : ℝ) / (#B_cap.toFinset : ℝ) = μBX := by
      dsimp [μBX]; rw [hcap_finset]
    rw [hμ_eq] at hΛ hrad
    refine ⟨Λ, B', hfreq, hleB.trans hcap_le, hreg, hΛ, le_trans ?_ hrad, hnu⟩
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hmin : min B.radius 2 ≤ B_cap.radius :=
      (min_le_right _ _).trans (by dsimp [B_cap]; norm_num)
    gcongr

private def zmodTwoSignChar : AddChar (ZMod 2) ℂ where
  toFun x := (-1 : ℂ) ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hv : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> tauto
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    rcases hv a with rfl | rfl <;> rcases hv b with rfl | rfl <;>
      simp [h11, ZMod.val_zero, ZMod.val_one]

/-- Explicit counterexample on `ZMod 2` demonstrating that the chordal radius cap `min B.radius 2`
(or `B.radius ≤ 2`) in `localChang_sanders` is necessary when `B.radius > 2`: for arbitrarily
large `B.radius`, `B` remains regular while every valid sub-Bohr set `B'` satisfies
`B'.radius < 2`. -/
theorem not_localChang_unbounded_radius :
    ¬ (∃ C₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ {G : Type} [AddCommGroup G] [Fintype G]
      {B : BohrSet G}, B.IsRegular → 0 < B.radius →
      ∀ {X : Finset G}, X.Nonempty → X ⊆ B.toFinset →
      ∀ {δ ν : ℝ}, δ ∈ Set.Ioc (0 : ℝ) 1 → ν ∈ Set.Ioc (0 : ℝ) 1 →
      let μBX : ℝ := (#X : ℝ) / (#B.toFinset : ℝ)
      ∃ (Λ : Finset (AddChar G ℂ)) (B' : BohrSet G),
        B'.freq = B.freq ∪ Λ ∧ B' ≤ B ∧ B'.IsRegular ∧
        (#Λ : ℝ) ≤ C₁ * δ⁻¹ ^ 2 * Real.log (2 / μBX) ∧
        c₂ * B.radius * ν * δ ^ 2 / ((max 1 (B.rk : ℝ)) ^ 2 * Real.log (2 / μBX)) ≤ B'.radius ∧
        ∀ γ ∈ AddChar.largeSpectrum X δ, ∀ t ∈ B'.toFinset, ‖γ t - 1‖ ≤ ν) := by
  rintro ⟨_, _, c₂, hc₂, h⟩
  let R : ℝ := max 3 (4 * Real.log 4 / c₂ + 1)
  let B : BohrSet (ZMod 2) := ⟨{zmodTwoSignChar}, R, by positivity⟩
  have hB_univ : B.toFinset = Finset.univ :=
    bohrSet_toFinset_eq_univ_of_two_le B ((by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _))
  have hB_reg : B.IsRegular := by
    intro τ hτ
    have hrk : B.rk = 1 := Finset.card_singleton zmodTwoSignChar
    rw [hrk, Nat.cast_one, mul_one] at hτ
    have habs : |τ| ≤ 1 / 12 := by linarith
    have h1τ : 11 / 12 ≤ 1 + τ := by linarith [(abs_le.mp habs).1]
    have hnar_univ : (B.narrow (1 + τ)).toFinset = Finset.univ := by
      refine bohrSet_toFinset_eq_univ_of_two_le _ ?_
      rw [B.narrow_radius_of_nonneg (by linarith)]
      have h3 : (3 : ℝ) ≤ R := le_max_left _ _
      dsimp [B]; nlinarith
    rw [hB_univ, hnar_univ]
    have hnn : 0 ≤ 12 * (B.rk : ℝ) * |τ| * (#(Finset.univ : Finset (ZMod 2)) : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Λ, B', _, _, _, _, hrad, hnu⟩ :=
    h hB_reg (by positivity : 0 < B.radius) (Finset.singleton_nonempty (0 : ZMod 2))
      (by simp [hB_univ]) (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Ioc 0 1)
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioc 0 1)
  have hψ_spec : zmodTwoSignChar ∈ AddChar.largeSpectrum ({0} : Finset (ZMod 2)) 1 := by
    rw [AddChar.mem_largeSpectrum_iff, AddChar.charSum_singleton]; simp [zmodTwoSignChar]
  have h1_notMem : (1 : ZMod 2) ∉ B'.toFinset := by
    intro h1; have hle := hnu zmodTwoSignChar hψ_spec 1 h1
    have hval : zmodTwoSignChar 1 = -1 := by simp [zmodTwoSignChar, ZMod.val_one]
    rw [hval] at hle; norm_num at hle
  have hB'_lt2 : B'.radius < 2 := by
    by_contra hge2; push Not at hge2; apply h1_notMem
    rw [BohrSet.mem_toFinset_iff]; intro φ _
    calc ‖φ 1 - 1‖ ≤ ‖φ 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [φ.norm_apply, norm_one]; norm_num
      _ ≤ B'.radius := hge2
  have hμ : ((#({0} : Finset (ZMod 2)) : ℝ) / (#B.toFinset : ℝ)) = 1 / 2 := by
    rw [hB_univ]; norm_num
  have hrk : B.rk = 1 := Finset.card_singleton zmodTwoSignChar
  rw [hμ, hrk] at hrad
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hR_ge : 4 * Real.log 4 / c₂ + 1 ≤ R := le_max_right 3 (4 * Real.log 4 / c₂ + 1)
  have hmul : 4 * Real.log 4 < c₂ * R :=
    ((div_lt_iff₀ hc₂).mp (by linarith)).trans_eq (mul_comm R c₂)
  have hlow : 2 < c₂ * R * (1 / 2) * 1 ^ 2 /
      ((max 1 ((1 : ℕ) : ℝ)) ^ 2 * Real.log (2 / (1 / 2))) := by
    have hmax : (max 1 ((1 : ℕ) : ℝ)) = 1 := by norm_num
    have hdiv : (2 : ℝ) / (1 / 2) = 4 := by norm_num
    rw [hmax, hdiv, one_pow, one_mul, mul_one, lt_div_iff₀ hlog4]
    nlinarith
  linarith

end Papers.arxiv_1810_12791
