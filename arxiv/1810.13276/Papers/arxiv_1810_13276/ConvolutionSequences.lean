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

public import Mathlib.NumberTheory.Bernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Convolution Sequences for Euler–Bernoulli Beam Differential Parametrizations

This module formalizes the recursive convolution kernels `beamEta` ($\eta_k$) and `beamMu`
($\mu_k$) introduced in Sections 3 and 4 of Kolar, Gehring, and Schöberl (2018) for formal
differential parametrizations of a cantilevered Euler–Bernoulli beam actuated by the bending
moment at its free end:
- Recursive definitions of `beamEta` and `beamMu`, low-order exact evaluations, Cauchy-product
  convolution identities, and specializations to the flat parametrization sequence
  $c_{k,0} = \frac{(-1)^k}{(4k)!} c_{0,0}$.
- Closed-form representations in terms of Bernoulli numbers `bernoulli (4 * k)` and secant/Euler
  numbers `eulerNumber (2 * i)`, proved via formal power series identities.
- Positivity `0 < beamMu k` for all $k \in \mathbb{N}$ and an exponential lower bound
  $c \cdot r^k \le \mu_k$ (with $r = 1/25 < 4/\pi^4$), obtained via meromorphic continuation and
  Cauchy estimates at the nearest poles $|z| = \pi/\sqrt{2}$ of the generating function.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_1810_13276

open Finset BigOperators

/-! ## Recursive Convolution Kernels `beamEta` and `beamMu` -/

/-- Recursive convolution kernel $(\eta_k)_{k \in \mathbb{N}}$ generating the polynomial
coefficients $(d_{k,0})_{k \in \mathbb{N}}$ from $(c_{k,0})_{k \in \mathbb{N}}$:
$\eta_0 = 0$ and $\eta_k = -\frac{(-1)^k}{3(4k-1)!} - \sum_{i=1}^k \eta_{k-i} \frac{(-1)^i}{(4i)!}$
for $k \ge 1$. -/
noncomputable def beamEta : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    -((-1 : ℝ) ^ (k + 1)) / (3 * ((4 * (k + 1) - 1).factorial : ℝ)) -
      ∑ i ∈ (Finset.Icc 1 (k + 1)).attach,
        beamEta (k + 1 - i.1) * ((-1 : ℝ) ^ i.1 / ((4 * i.1).factorial : ℝ))
decreasing_by have hi := (Finset.mem_Icc.mp i.2).1; omega

/-- Base value $\eta_0 = 0$. -/
@[simp] theorem beamEta_zero : beamEta 0 = 0 := by rw [beamEta]
/-- Step recurrence for `beamEta` at `k + 1`. -/
theorem beamEta_succ (k : ℕ) :
    beamEta (k + 1) =
      -((-1 : ℝ) ^ (k + 1)) / (3 * ((4 * (k + 1) - 1).factorial : ℝ)) -
        ∑ i ∈ Finset.Icc 1 (k + 1),
          beamEta (k + 1 - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) := by
  rw [beamEta]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (k + 1)) fun i =>
    beamEta (k + 1 - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ))
/-- Recurrence relation for `beamEta k` for every `k ≥ 1`. -/
theorem beamEta_of_pos {k : ℕ} (hk : 1 ≤ k) :
    beamEta k =
      -((-1 : ℝ) ^ k) / (3 * ((4 * k - 1).factorial : ℝ)) -
        ∑ i ∈ Finset.Icc 1 k, beamEta (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk); exact beamEta_succ m
/-- Recursive convolution kernel $(\mu_k)_{k \in \mathbb{N}}$ generating the input series
coefficients $(\beta_{2k})_{k \in \mathbb{N}}$ from $(c_{k,0})_{k \in \mathbb{N}}$:
$\mu_0 = 2$ and $\mu_k = \frac{4^k}{(4k)!} - \sum_{i=1}^k \mu_{k-i} \frac{(-1)^i}{(4i)!}$
for $k \ge 1$. -/
noncomputable def beamMu : ℕ → ℝ
  | 0 => 2
  | k + 1 =>
    (4 : ℝ) ^ (k + 1) / ((4 * (k + 1)).factorial : ℝ) -
      ∑ i ∈ (Finset.Icc 1 (k + 1)).attach,
        beamMu (k + 1 - i.1) * ((-1 : ℝ) ^ i.1 / ((4 * i.1).factorial : ℝ))
decreasing_by have hi := (Finset.mem_Icc.mp i.2).1; omega
/-- Base value $\mu_0 = 2$. -/
@[simp] theorem beamMu_zero : beamMu 0 = 2 := by rw [beamMu]
/-- Step recurrence for `beamMu` at `k + 1`. -/
theorem beamMu_succ (k : ℕ) :
    beamMu (k + 1) =
      (4 : ℝ) ^ (k + 1) / ((4 * (k + 1)).factorial : ℝ) -
        ∑ i ∈ Finset.Icc 1 (k + 1),
          beamMu (k + 1 - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) := by
  rw [beamMu]; congr 1
  exact Finset.sum_attach (Finset.Icc 1 (k + 1)) fun i =>
    beamMu (k + 1 - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ))
/-- Recurrence relation for `beamMu k` for every `k ≥ 1`. -/
theorem beamMu_of_pos {k : ℕ} (hk : 1 ≤ k) :
    beamMu k =
      (4 : ℝ) ^ k / ((4 * k).factorial : ℝ) -
        ∑ i ∈ Finset.Icc 1 k, beamMu (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk); exact beamMu_succ m

/-! ## Exact Low-Order Evaluations -/

/-- Exact value $\eta_1 = \frac{1}{18}$. -/
theorem beamEta_one : beamEta 1 = 1 / 18 := by
  rw [beamEta_succ, Finset.Icc_self 1, Finset.sum_singleton]; norm_num [Nat.factorial]
/-- Exact value $\eta_2 = \frac{17}{7560}$. -/
theorem beamEta_two : beamEta 2 = 17 / 7560 := by
  rw [beamEta_succ, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self 1, Finset.sum_singleton]
  norm_num [beamEta_one, Nat.factorial]
/-- Exact value $\mu_1 = \frac{1}{4}$. -/
theorem beamMu_one : beamMu 1 = 1 / 4 := by
  rw [beamMu_succ, Finset.Icc_self 1, Finset.sum_singleton]; norm_num [Nat.factorial]
/-- Exact value $\mu_2 = \frac{31}{2880}$. -/
theorem beamMu_two : beamMu 2 = 31 / 2880 := by
  rw [beamMu_succ, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self 1, Finset.sum_singleton]
  norm_num [beamMu_one, Nat.factorial]
/-- Exact value $\mu_3 = \frac{35321}{79833600}$. -/
theorem beamMu_three : beamMu 3 = 35321 / 79833600 := by
  rw [beamMu_succ, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.Icc_self 1, Finset.sum_singleton]; norm_num [beamMu_one, beamMu_two, Nat.factorial]

/-! ## Cauchy-Product Convolution Identities and Natural-Choice Specializations -/

private lemma range_succ_eq_insert_Icc (k : ℕ) :
    Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
  ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- Cauchy product of `beamEta` with $a_i = \frac{(-1)^i}{(4i)!}$ for $k \ge 1$. -/
theorem sum_beamEta_mul_alt_inv_factorial_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), beamEta (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ))) =
      -((-1 : ℝ) ^ k) / (3 * ((4 * k - 1).factorial : ℝ)) := by
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), Nat.sub_zero, pow_zero, mul_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, beamEta_of_pos hk]; ring
/-- Cauchy product of `beamEta` with $a_i = \frac{(-1)^i}{(4i)!}$ for all $k \in \mathbb{N}$:
$\sum_{i=0}^k \eta_{k-i} \frac{(-1)^i}{(4i)!} = -\frac{4k(-1)^k}{3(4k)!}$. -/
theorem sum_beamEta_mul_alt_inv_factorial (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), beamEta (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ))) =
      -(4 * (k : ℝ)) * (-1 : ℝ) ^ k / (3 * ((4 * k).factorial : ℝ)) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [sum_beamEta_mul_alt_inv_factorial_of_pos (by omega)]
    have hpos : 4 * (m + 1) = (4 * (m + 1) - 1) + 1 := by omega
    have hcast : (((4 * (m + 1) - 1) + 1 : ℕ) : ℝ) = 4 * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hpos.symm
    have hfact : ((4 * (m + 1)).factorial : ℝ) =
        (4 * ((m + 1 : ℕ) : ℝ)) * ((4 * (m + 1) - 1).factorial : ℝ) := by
      conv_lhs => rw [hpos, Nat.factorial_succ, Nat.cast_mul, hcast]
    rw [hfact]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      (by positivity : (4 * ((m + 1 : ℕ) : ℝ)) ≠ 0)]
/-- Cauchy product of `beamMu` with $a_i = \frac{(-1)^i}{(4i)!}$ for all $k \in \mathbb{N}$:
$\sum_{i=0}^k \mu_{k-i} \frac{(-1)^i}{(4i)!}$ equals $2$ for $k = 0$ and $\frac{4^k}{(4k)!}$
for $k \ge 1$. -/
theorem sum_beamMu_mul_alt_inv_factorial (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), beamMu (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ))) =
      if k = 0 then 2 else (4 : ℝ) ^ k / ((4 * k).factorial : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [ite_eq_right_iff.mpr (by omega), range_succ_eq_insert_Icc, Finset.sum_insert (by simp),
      Nat.sub_zero, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      beamMu_succ]; ring
private lemma conv_split_aux (seq c : ℕ → ℝ) (k : ℕ) (rhs : ℝ)
    (hsum : (∑ i ∈ Finset.range (k + 1),
      seq (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ))) = rhs) :
    (∑ i ∈ Finset.range (k + 1), seq (k - i) * c i) =
      rhs * c 0 + ∑ i ∈ Finset.Icc 1 k,
        seq (k - i) * (c i - ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c 0) := by
  have h1 := congrArg (· * c 0) hsum
  rw [Finset.sum_mul, range_succ_eq_insert_Icc, Finset.sum_insert (by simp)] at h1
  rw [range_succ_eq_insert_Icc, Finset.sum_insert (by simp), Nat.sub_zero]
  simp only [Nat.sub_zero, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have hdiff : (∑ i ∈ Finset.Icc 1 k, seq (k - i) * c i) -
      ∑ i ∈ Finset.Icc 1 k, seq (k - i) * ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c 0 =
      ∑ i ∈ Finset.Icc 1 k,
        seq (k - i) * (c i - ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c 0) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- Convolution decomposition isolating the $i = 0$ term for `beamEta` and an arbitrary sequence
$(c_i)_{i \in \mathbb{N}}$. -/
theorem beamEta_conv_split (c : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), beamEta (k - i) * c i) =
      -((-1 : ℝ) ^ k) / (3 * ((4 * k - 1).factorial : ℝ)) * c 0 +
        ∑ i ∈ Finset.Icc 1 k,
          beamEta (k - i) * (c i - ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c 0) :=
  conv_split_aux beamEta c k _ (sum_beamEta_mul_alt_inv_factorial_of_pos hk)

/-- Convolution decomposition isolating the $i = 0$ term for `beamMu` and an arbitrary sequence
$(c_i)_{i \in \mathbb{N}}$. -/
theorem beamMu_conv_split (c : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.range (k + 1), beamMu (k - i) * c i) =
      (4 : ℝ) ^ k / ((4 * k).factorial : ℝ) * c 0 +
        ∑ i ∈ Finset.Icc 1 k,
          beamMu (k - i) * (c i - ((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c 0) :=
  conv_split_aux beamMu c k _
    (by rw [sum_beamMu_mul_alt_inv_factorial k, ite_eq_right_iff.mpr (by omega)])

/-- Specialization of the `beamEta` convolution to the flat parametrization sequence
$c_{i,0} = \frac{(-1)^i}{(4i)!} c_0$, yielding $d_{k,0} = -\frac{4k(-1)^k}{3(4k)!} c_0$. -/
theorem beamEta_conv_alt_inv_factorial (c₀ : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      beamEta (k - i) * (((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c₀)) =
      -(4 * (k : ℝ)) * (-1 : ℝ) ^ k / (3 * ((4 * k).factorial : ℝ)) * c₀ := by
  have h := congrArg (· * c₀) (sum_beamEta_mul_alt_inv_factorial k)
  rw [Finset.sum_mul] at h; simpa [mul_assoc] using h

/-- Specialization of the `beamMu` convolution to the flat parametrization sequence
$c_{i,0} = \frac{(-1)^i}{(4i)!} c_0$, yielding $\beta_0 = 2 c_0$ and
$\beta_{2k} = \frac{4^k}{(4k)!} c_0$ for $k \ge 1$. -/
theorem beamMu_conv_alt_inv_factorial (c₀ : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      beamMu (k - i) * (((-1 : ℝ) ^ i / ((4 * i).factorial : ℝ)) * c₀)) =
      if k = 0 then 2 * c₀ else ((4 : ℝ) ^ k / ((4 * k).factorial : ℝ)) * c₀ := by
  have h := congrArg (· * c₀) (sum_beamMu_mul_alt_inv_factorial k)
  rw [Finset.sum_mul] at h; split_ifs at h ⊢ <;> simpa [mul_assoc] using h

/-! ## Formal Power Series Identities and Closed-Form Bernoulli / Euler Representations -/

private noncomputable def expPS (c : ℂ) : PowerSeries ℂ := PowerSeries.rescale c (PowerSeries.exp ℂ)
private lemma coeff_expPS (c : ℂ) (n : ℕ) : (expPS c).coeff n = c ^ n / (n.factorial : ℂ) := by
  simp [expPS, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv, mul_comm]
private lemma expPS_zero : expPS 0 = 1 := by ext n; cases n <;> simp [coeff_expPS]
private lemma expPS_mul_expPS (a b : ℂ) : expPS a * expPS b = expPS (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b
private lemma rescale_expPS (a b : ℂ) : PowerSeries.rescale a (expPS b) = expPS (a * b) := by
  ext n; simp [coeff_expPS, PowerSeries.coeff_rescale, mul_pow, mul_div_assoc]
private lemma coeff_X_mul_ps (P : PowerSeries ℂ) (n : ℕ) :
    (PowerSeries.X * P).coeff n = if n = 0 then 0 else P.coeff (n - 1) := by cases n <;> simp
private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Complex.I_sq]; ring

private noncomputable def proj4 (P : PowerSeries ℂ) : PowerSeries ℂ :=
  (1 / 4 : ℂ) • (P + PowerSeries.rescale Complex.I P + PowerSeries.rescale (-1) P +
    PowerSeries.rescale (-Complex.I) P)

private lemma fourth_roots_sum (n : ℕ) :
    (1 : ℂ) + Complex.I ^ n + (-1 : ℂ) ^ n + (-Complex.I) ^ n = if 4 ∣ n then 4 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | m
    · norm_num
    · norm_num
    · norm_num
    · have hni : (-Complex.I) ^ 3 = Complex.I := by
        rw [show (-Complex.I) ^ 3 = -(Complex.I ^ 3) by ring, I_pow_three]; ring
      rw [show (0 + 1 + 1 + 1 : ℕ) = 3 by rfl, I_pow_three, hni]; norm_num
    · rw [show m + 1 + 1 + 1 + 1 = m + 4 by omega]
      have hp : ∀ z : ℂ, z ^ (m + 4) = z ^ m * z ^ 4 := fun z => pow_add z m 4
      have h4 : 4 ∣ m + 4 ↔ 4 ∣ m :=
        ⟨fun ⟨k, hk⟩ => ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ => ⟨k + 1, by omega⟩⟩
      have hI4 : Complex.I ^ 4 = 1 := by norm_num
      have hnI4 : (-Complex.I) ^ 4 = 1 := by ring_nf; exact hI4
      rw [hp Complex.I, hp (-1), hp (-Complex.I), hI4, show (-1 : ℂ) ^ 4 = 1 by norm_num, hnI4,
        mul_one, mul_one, mul_one, ih m (by omega)]
      by_cases hm : 4 ∣ m <;> simp [hm, h4.mpr]

private lemma coeff_proj4 (P : PowerSeries ℂ) (n : ℕ) :
    (proj4 P).coeff n = if 4 ∣ n then P.coeff n else 0 := by
  simp only [proj4, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale, smul_eq_mul]
  rw [show P.coeff n + Complex.I ^ n * P.coeff n + (-1 : ℂ) ^ n * P.coeff n +
    (-Complex.I) ^ n * P.coeff n =
    ((1 : ℂ) + Complex.I ^ n + (-1 : ℂ) ^ n + (-Complex.I) ^ n) * P.coeff n by ring,
    fourth_roots_sum]; split_ifs <;> ring
private lemma coeff_proj4_four_mul (P : PowerSeries ℂ) (k : ℕ) :
    (proj4 P).coeff (4 * k) = P.coeff (4 * k) := by
  rw [coeff_proj4, ite_eq_left_iff.mpr (fun h => absurd ⟨k, rfl⟩ h)]
private lemma coeff_proj4_of_not_dvd (P : PowerSeries ℂ) {n : ℕ} (hn : ¬ 4 ∣ n) :
    (proj4 P).coeff n = 0 := by rw [coeff_proj4, ite_eq_right_iff.mpr (fun h => absurd h hn)]

private noncomputable def s2C : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
private lemma s2C_sq : s2C ^ 2 = 2 := by
  simp only [s2C]; norm_cast; exact Real.sq_sqrt (by norm_num)
private lemma s2C_ne_zero : s2C ≠ 0 := by
  intro h; have h2 := congrArg (· ^ 2) h; rw [s2C_sq] at h2; norm_num at h2
private noncomputable def ω₀ : ℂ := (1 + Complex.I) / s2C
private noncomputable def ω₁ : ℂ := (-1 + Complex.I) / s2C
private lemma ω₀_pow_four : ω₀ ^ 4 = -1 := by
  have h2 : ω₀ ^ 2 = Complex.I := by rw [ω₀, div_pow, s2C_sq]; ring_nf; rw [Complex.I_sq]; ring
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, Complex.I_sq]
private lemma I_mul_ω₀ : Complex.I * ω₀ = ω₁ := by
  simp only [ω₀, ω₁]; ring_nf; rw [Complex.I_sq]; ring
private lemma neg_I_mul_ω₀ : (-Complex.I) * ω₀ = -ω₁ := by rw [neg_mul, I_mul_ω₀]
private noncomputable def A4PS : PowerSeries ℂ := proj4 (expPS ω₀)
private lemma coeff_A4PS_four_mul (k : ℕ) :
    A4PS.coeff (4 * k) = (-1 : ℂ) ^ k / ((4 * k).factorial : ℂ) := by
  rw [A4PS, coeff_proj4_four_mul, coeff_expPS, pow_mul, ω₀_pow_four]
private lemma coeff_A4PS_of_not_dvd {n : ℕ} (hn : ¬ 4 ∣ n) : A4PS.coeff n = 0 :=
  coeff_proj4_of_not_dvd _ hn
private lemma isUnit_A4PS : IsUnit A4PS := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    show (0 : ℕ) = 4 * 0 from rfl, coeff_A4PS_four_mul]; simp
private lemma four_smul_A4PS :
    (4 : ℂ) • A4PS = expPS ω₀ + expPS ω₁ + expPS (-ω₀) + expPS (-ω₁) := by
  simp only [A4PS, proj4, smul_smul, show (4 : ℂ) * (1 / 4 : ℂ) = 1 by norm_num, one_smul,
    rescale_expPS, I_mul_ω₀, show (-1 : ℂ) * ω₀ = -ω₀ by ring, neg_I_mul_ω₀]

private noncomputable def bernoulliJ : PowerSeries ℂ :=
  bernoulliPowerSeries ℂ - PowerSeries.rescale 2 (bernoulliPowerSeries ℂ) -
    PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X
private lemma rescale_smul (c a : ℂ) (P : PowerSeries ℂ) :
    PowerSeries.rescale c (a • P) = a • PowerSeries.rescale c P := by
  ext n; simp [PowerSeries.coeff_rescale]; ring

private lemma bernoulliJ_mul_expPS_add_one :
    bernoulliJ * (expPS 1 + 1) = -PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X * (expPS 1 - 1) := by
  have hB1 : bernoulliPowerSeries ℂ * (expPS 1 - 1) = PowerSeries.X := by
    simpa [expPS] using bernoulliPowerSeries_mul_exp_sub_one ℂ
  have hB2 : PowerSeries.rescale 2 (bernoulliPowerSeries ℂ) * (expPS 2 - 1) =
      PowerSeries.C (2 : ℂ) * PowerSeries.X := by
    simpa [expPS, map_mul, map_sub, PowerSeries.rescale_X] using
      congrArg (PowerSeries.rescale (2 : ℂ)) hB1
  have hE2 : expPS 2 - 1 = (expPS 1 - 1) * (expPS 1 + 1) := by
    rw [show expPS 2 = expPS 1 * expPS 1 by rw [expPS_mul_expPS]; norm_num]; ring
  have hC2 : PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) := map_ofNat PowerSeries.C 2
  have hC_half : PowerSeries.C (1 / 2 : ℂ) * (2 : PowerSeries ℂ) = 1 := by ext n; cases n <;> simp
  have hne : expPS 1 - 1 ≠ 0 := fun h0 => by
    have hc := congrArg (fun P : PowerSeries ℂ => P.coeff 1) h0; simp [coeff_expPS] at hc
  suffices (bernoulliJ * (expPS 1 + 1)) * (expPS 1 - 1) =
      (-PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X * (expPS 1 - 1)) * (expPS 1 - 1) from
    (mul_eq_mul_right_iff.mp this).resolve_right hne
  calc (bernoulliJ * (expPS 1 + 1)) * (expPS 1 - 1)
    _ = (bernoulliPowerSeries ℂ * (expPS 1 - 1)) * (expPS 1 + 1) -
          PowerSeries.rescale 2 (bernoulliPowerSeries ℂ) * (expPS 2 - 1) -
          PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X * (expPS 2 - 1) := by rw [bernoulliJ, hE2]; ring
    _ = PowerSeries.X * (expPS 1 + 1) - (2 : PowerSeries ℂ) * PowerSeries.X -
          PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X * ((expPS 1 - 1) * (expPS 1 + 1)) := by
          rw [hB1, hB2, hC2, hE2]
    _ = (-PowerSeries.C (1 / 2 : ℂ) * PowerSeries.X * (expPS 1 - 1)) * (expPS 1 - 1) := by
          linear_combination -PowerSeries.X * expPS 1 * hC_half + PowerSeries.X * hC_half

private noncomputable def F4PS : PowerSeries ℂ :=
  (1 / 3 : ℂ) •
    (PowerSeries.rescale s2C bernoulliJ + PowerSeries.rescale (Complex.I * s2C) bernoulliJ)

private lemma coeff_F4PS_four_mul (k : ℕ) :
    F4PS.coeff (4 * k) =
      ((4 : ℂ) ^ (k + 1) * (1 - (16 : ℂ) ^ k) / (6 * ((4 * k).factorial : ℂ))) *
        (bernoulli (4 * k) : ℂ) := by
  cases k with
  | zero =>
    rw [mul_zero, PowerSeries.coeff_zero_eq_constantCoeff]
    simp [F4PS, bernoulliJ, ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp [mul_comm _ PowerSeries.X]
  | succ m =>
    have h4 : 4 * (m + 1) ≠ 1 := by omega
    have hJ : bernoulliJ.coeff (4 * (m + 1)) =
        (1 - (16 : ℂ) ^ (m + 1)) / (((4 * (m + 1)).factorial : ℂ)) *
          (bernoulli (4 * (m + 1)) : ℂ) := by
      simp only [bernoulliJ, bernoulliPowerSeries, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        ite_eq_right_iff.mpr (fun h => absurd h h4)]
      norm_num
      rw [show (2 : ℂ) ^ (4 * (m + 1)) = (16 : ℂ) ^ (m + 1) by rw [pow_mul]; norm_num]; ring
    have hs2_4 : s2C ^ (4 * (m + 1)) = (4 : ℂ) ^ (m + 1) := by
      rw [pow_mul, show s2C ^ 4 = (s2C ^ 2) ^ 2 by ring, s2C_sq]; norm_num
    have hIs2_4 : (Complex.I * s2C) ^ (4 * (m + 1)) = (4 : ℂ) ^ (m + 1) := by
      rw [mul_pow, pow_mul Complex.I, show Complex.I ^ 4 = 1 by norm_num, one_pow, one_mul, hs2_4]
    simp only [F4PS, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale, smul_eq_mul,
      hs2_4, hIs2_4, hJ]; ring

private lemma rescale_bernoulliJ_mul (c : ℂ) :
    PowerSeries.rescale c bernoulliJ * (expPS c + 1) =
      -PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.C c * PowerSeries.X) * (expPS c - 1) := by
  have h := congrArg (PowerSeries.rescale c) bernoulliJ_mul_expPS_add_one
  have hrc : PowerSeries.rescale c (PowerSeries.C (1 / 2 : ℂ)) = PowerSeries.C (1 / 2 : ℂ) := by
    ext n; cases n <;> simp [PowerSeries.coeff_rescale]
  simp only [map_mul, map_add, map_sub, map_neg, map_one, hrc, rescale_expPS,
    PowerSeries.rescale_X, mul_one] at h; exact h

private lemma coeff_F4PS_mul_A4PS (n : ℕ) :
    (F4PS * A4PS).coeff n = -(1 / 3 : ℂ) * (n : ℂ) * A4PS.coeff n := by
  have hs0 : s2C + ω₁ = ω₀ := by
    simp only [ω₀, ω₁]; field_simp [s2C_ne_zero]; ring_nf; rw [s2C_sq]; ring
  have hs1 : s2C + (-ω₀) = -ω₁ := by
    simp only [ω₀, ω₁]; field_simp [s2C_ne_zero]; ring_nf; rw [s2C_sq]; ring
  have hi0 : Complex.I * s2C + (-ω₀) = ω₁ := by
    simp only [ω₀, ω₁]; field_simp [s2C_ne_zero]; ring_nf; rw [s2C_sq]; ring
  have hi1 : Complex.I * s2C + (-ω₁) = ω₀ := by
    simp only [ω₀, ω₁]; field_simp [s2C_ne_zero]; ring_nf; rw [s2C_sq]; ring
  have hfac0 : (4 : ℂ) • A4PS = (expPS s2C + 1) * (expPS ω₁ + expPS (-ω₀)) := by
    rw [four_smul_A4PS]; simp only [add_mul, mul_add, one_mul, expPS_mul_expPS, hs0, hs1]; ring
  have hfac1 : (4 : ℂ) • A4PS = (expPS (Complex.I * s2C) + 1) * (expPS (-ω₀) + expPS (-ω₁)) := by
    rw [four_smul_A4PS]; simp only [add_mul, mul_add, one_mul, expPS_mul_expPS, hi0, hi1]; ring
  have hexp0 : (expPS s2C - 1) * (expPS ω₁ + expPS (-ω₀)) =
      expPS ω₀ + expPS (-ω₁) - expPS ω₁ - expPS (-ω₀) := by
    simp only [sub_mul, mul_add, one_mul, expPS_mul_expPS, hs0, hs1]; ring
  have hexp1 : (expPS (Complex.I * s2C) - 1) * (expPS (-ω₀) + expPS (-ω₁)) =
      expPS ω₁ + expPS ω₀ - expPS (-ω₀) - expPS (-ω₁) := by
    simp only [sub_mul, mul_add, one_mul, expPS_mul_expPS, hi0, hi1]; ring
  have hprod : (12 : ℂ) • (F4PS * A4PS) = -PowerSeries.X *
      (ω₀ • expPS ω₀ + ω₁ • expPS ω₁ + (-ω₀) • expPS (-ω₀) + (-ω₁) • expPS (-ω₁)) := by
    have hstep1 : (12 : ℂ) • (F4PS * A4PS) =
        (PowerSeries.rescale s2C bernoulliJ + PowerSeries.rescale (Complex.I * s2C) bernoulliJ) *
          ((4 : ℂ) • A4PS) := by rw [F4PS, smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    rw [hstep1, add_mul]
    conv_lhs => arg 1; rw [hfac0, ← mul_assoc, rescale_bernoulliJ_mul s2C, mul_assoc, hexp0]
    conv_lhs =>
      arg 2; rw [hfac1, ← mul_assoc, rescale_bernoulliJ_mul (Complex.I * s2C), mul_assoc, hexp1]
    have hC_X : ∀ c : ℂ, -PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.C c * PowerSeries.X) =
        PowerSeries.C (-(1 / 2 * c)) * PowerSeries.X := fun c => by
      ext m; cases m <;> simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_C]
    rw [hC_X s2C, hC_X (Complex.I * s2C)]
    have hX0 : ∀ (a : ℂ) (P : PowerSeries ℂ), (PowerSeries.C a * PowerSeries.X * P).coeff 0 = 0 :=
      fun a P => by rw [mul_comm (PowerSeries.C a) PowerSeries.X, mul_assoc, coeff_X_mul_ps]; simp
    have hX1 : ∀ (r : ℕ) (a : ℂ) (P : PowerSeries ℂ),
        (PowerSeries.C a * PowerSeries.X * P).coeff (r + 1) = a * P.coeff r := fun r a P => by
      rw [mul_comm (PowerSeries.C a) PowerSeries.X, mul_assoc, coeff_X_mul_ps]
      simp [PowerSeries.coeff_C_mul]
    ext m; cases m with
    | zero => rw [map_add, hX0, hX0, neg_mul, map_neg, coeff_X_mul_ps]; simp
    | succ r =>
      have hR : (-PowerSeries.X *
          (ω₀ • expPS ω₀ + ω₁ • expPS ω₁ + (-ω₀) • expPS (-ω₀) + (-ω₁) • expPS (-ω₁))).coeff
            (r + 1) =
          -(ω₀ • expPS ω₀ + ω₁ • expPS ω₁ + (-ω₀) • expPS (-ω₀) + (-ω₁) • expPS (-ω₁)).coeff r := by
        rw [neg_mul, map_neg, coeff_X_mul_ps]; simp
      rw [map_add, hX1, hX1, hR]
      simp only [PowerSeries.coeff_smul, map_add, map_sub, smul_eq_mul, ω₀, ω₁]
      field_simp [s2C_ne_zero]; ring_nf; rw [s2C_sq]; ring
  have hc := congrArg (fun P : PowerSeries ℂ => P.coeff n) hprod
  have hA := congrArg (fun P : PowerSeries ℂ => P.coeff n) four_smul_A4PS
  cases n with
  | zero =>
    rw [PowerSeries.coeff_smul, neg_mul, map_neg, coeff_X_mul_ps] at hc
    simp only [↓reduceIte, neg_zero, smul_eq_mul] at hc
    simp only [Nat.cast_zero, mul_zero, zero_mul]; linear_combination (1 / 12 : ℂ) * hc
  | succ m =>
    rw [PowerSeries.coeff_smul, neg_mul, map_neg, coeff_X_mul_ps] at hc
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_smul, map_add,
      smul_eq_mul, coeff_expPS, Nat.factorial_succ, Nat.cast_mul, pow_succ'] at hc hA
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by norm_cast
    have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h1 : (ω₀ * (ω₀ ^ m / (m.factorial : ℂ)) + ω₁ * (ω₁ ^ m / (m.factorial : ℂ)) +
        (-ω₀) * ((-ω₀) ^ m / (m.factorial : ℂ)) + -ω₁ * ((-ω₁) ^ m / (m.factorial : ℂ))) =
        ((m : ℂ) + 1) * (4 * A4PS.coeff (m + 1)) := by
      rw [hA]; push_cast; field_simp [hm1, hfac_ne]
    rw [h1] at hc; push_cast at hc ⊢; linear_combination (1 / 12 : ℂ) * hc

private lemma sum_range_reflect_sub (N : ℕ) (h : ℕ → ℕ → ℂ) :
    (∑ i ∈ Finset.range (N + 1), h i (N - i)) = ∑ i ∈ Finset.range (N + 1), h (N - i) i := by
  rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma sum_range_mul_step {α : Type*} [AddCommMonoid α] (d M : ℕ) (hd : 0 < d)
    (g : ℕ → α) (hg : ∀ x ∈ Finset.range (d * M + 1), ¬ d ∣ x → g x = 0) :
    (∑ x ∈ Finset.range (d * M + 1), g x) = ∑ i ∈ Finset.range (M + 1), g (d * i) := by
  refine (Finset.sum_subset (s₁ := (Finset.range (M + 1)).image (d * ·)) ?_ ?_).symm.trans ?_
  · intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi ⊢; nlinarith
  · intro x hx hximg; refine hg x hx fun ⟨i, hi⟩ => hximg ?_
    exact Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; nlinarith), hi.symm⟩
  · exact Finset.sum_image fun a _ b _ h => Nat.mul_left_cancel hd h

private lemma cast_choose_mul_factorial_complex {a b : ℕ} (hab : b ≤ a) :
    ((a.choose b : ℂ)) * (b.factorial : ℂ) * ((a - b).factorial : ℂ) = (a.factorial : ℂ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hab

private lemma coeff_mul_four_filter (f g : ℕ → ℂ) (n : ℕ) :
    ((PowerSeries.mk fun i => if 4 ∣ i then f (i / 4) else 0) *
      (PowerSeries.mk fun j => if 4 ∣ j then g (j / 4) else 0)).coeff n =
      if 4 ∣ n then ∑ i ∈ Finset.range (n / 4 + 1), f (n / 4 - i) * g i else 0 := by
  rw [PowerSeries.coeff_mul]; simp only [PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (if 4 ∣ i then f (i / 4) else 0) * (if 4 ∣ j then g (j / 4) else 0)) n]
  split_ifs with h4
  · obtain ⟨r, rfl⟩ := h4; rw [Nat.mul_div_cancel_left _ (by omega : 0 < 4)]
    rw [sum_range_reflect_sub (4 * r) fun a b =>
      (if 4 ∣ a then f (a / 4) else 0) * (if 4 ∣ b then g (b / 4) else 0),
      sum_range_mul_step 4 r (by omega) _ fun x _ hnd => by simp [hnd]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show 4 * r - 4 * i = 4 * (r - i) by omega]
    simp [Nat.mul_div_cancel_left _ (by omega : 0 < 4)]
  · refine Finset.sum_eq_zero fun x hx => ?_
    have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    by_cases hx4 : 4 ∣ x
    · have hnx4 : ¬ 4 ∣ n - x := by
        intro ⟨b, hb⟩; obtain ⟨a, rfl⟩ := hx4; exact h4 ⟨a + b, by omega⟩
      simp [hnx4]
    · simp [hx4]

private lemma A4PS_eq_mk :
    A4PS = PowerSeries.mk fun j =>
      if 4 ∣ j then (-1 : ℂ) ^ (j / 4) / ((4 * (j / 4)).factorial : ℂ) else 0 := by
  ext j; simp only [PowerSeries.coeff_mk]; split_ifs with hj
  · obtain ⟨r, rfl⟩ := hj; rw [Nat.mul_div_cancel_left _ (by omega : 0 < 4), coeff_A4PS_four_mul]
  · exact coeff_A4PS_of_not_dvd hj

/-- **Closed-form Bernoulli representation of `beamEta`** (Section 3, eq. on lines 462–464):
for every $k \in \mathbb{N}$,
$$\eta_k = \frac{4^{k+1}(1 - 16^k)}{6(4k)!} B_{4k}.$$ -/
theorem beamEta_eq_bernoulli (k : ℕ) :
    beamEta k =
      (4 : ℝ) ^ (k + 1) * (1 - (16 : ℝ) ^ k) / (6 * ((4 * k).factorial : ℝ)) *
        (bernoulli (4 * k) : ℝ) := by
  let E4PS : PowerSeries ℂ := PowerSeries.mk fun i => if 4 ∣ i then (beamEta (i / 4) : ℂ) else 0
  have hE4_mul : E4PS * A4PS = F4PS * A4PS := by
    ext n; have hfilt := coeff_mul_four_filter (fun i => (beamEta i : ℂ))
      (fun j => (-1 : ℂ) ^ j / ((4 * j).factorial : ℂ)) n
    dsimp only [E4PS]; rw [A4PS_eq_mk, hfilt, ← A4PS_eq_mk, coeff_F4PS_mul_A4PS]
    split_ifs with h4
    · obtain ⟨r, rfl⟩ := h4; rw [Nat.mul_div_cancel_left _ (by omega : 0 < 4), coeff_A4PS_four_mul]
      have hreal := congrArg Complex.ofReal (sum_beamEta_mul_alt_inv_factorial r)
      push_cast at hreal ⊢; rw [hreal]; ring
    · simp [coeff_A4PS_of_not_dvd h4]
  have hE4_eq : E4PS = F4PS := isUnit_A4PS.mul_left_inj.mp hE4_mul
  have hk_coeff := congrArg (fun P : PowerSeries ℂ => P.coeff (4 * k)) hE4_eq
  simp only [E4PS, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by omega : 0 < 4), coeff_F4PS_four_mul] at hk_coeff
  apply Complex.ofReal_injective; push_cast; exact hk_coeff

private noncomputable def eulerPS : PowerSeries ℂ :=
  PowerSeries.mk fun n => (eulerNumber n : ℂ) / (n.factorial : ℂ)
private noncomputable def coshPS : PowerSeries ℂ := (1 / 2 : ℂ) • (expPS 1 + expPS (-1))

private lemma coeff_coshPS (n : ℕ) :
    coshPS.coeff n = if Even n then (1 : ℂ) / (n.factorial : ℂ) else 0 := by
  simp only [coshPS, PowerSeries.coeff_smul, map_add, coeff_expPS, smul_eq_mul, one_pow]
  by_cases hev : Even n
  · simp [hev, hev.neg_one_pow]; ring
  · simp [hev, (Nat.not_even_iff_odd.mp hev).neg_one_pow]; ring

private lemma sum_choose_mul_eulerNumber (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), ((2 * m).choose (2 * j) : ℚ) * eulerNumber (2 * j)) =
      if m = 0 then 1 else 0 := by
  have hadd := Polynomial.aeval_euler_add (R := ℚ) (2 * m) (1 / 2 : ℚ) (-1 / 2 : ℚ)
  simp only [Polynomial.aeval_def, Polynomial.eval₂_id, Algebra.algebraMap_self] at hadd
  have hmul := congrArg ((2 : ℚ) ^ (2 * m) * ·) hadd
  rw [Finset.mul_sum, sum_range_mul_step 2 m (by omega) _ fun x _ hnd => ?_] at hmul
  · have hrhs : (∑ i ∈ Finset.range (m + 1), (2 : ℚ) ^ (2 * m) *
        (((2 * m).choose (2 * i) : ℚ) * (Polynomial.euler (2 * i)).eval (1 / 2) *
          (-1 / 2 : ℚ) ^ (2 * m - 2 * i))) =
        ∑ j ∈ Finset.range (m + 1), ((2 * m).choose (2 * j) : ℚ) * eulerNumber (2 * j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : 2 * j ≤ 2 * m := by have := Finset.mem_range.mp hj; omega
      have hpow2 : (2 : ℚ) ^ (2 * m) = (2 : ℚ) ^ (2 * j) * (2 : ℚ) ^ (2 * m - 2 * j) := by
        rw [← pow_add, Nat.add_sub_of_le hjle]
      have hneg1 : (2 : ℚ) ^ (2 * m - 2 * j) * (-1 / 2 : ℚ) ^ (2 * m - 2 * j) = 1 := by
        rw [← mul_pow, show (2 : ℚ) * (-1 / 2 : ℚ) = -1 by norm_num,
          show 2 * m - 2 * j = 2 * (m - j) by omega, pow_mul]; norm_num
      calc (2 : ℚ) ^ (2 * m) * (((2 * m).choose (2 * j) : ℚ) *
            (Polynomial.euler (2 * j)).eval (1 / 2) * (-1 / 2 : ℚ) ^ (2 * m - 2 * j))
        _ = ((2 * m).choose (2 * j) : ℚ) *
              ((2 : ℚ) ^ (2 * j) * (Polynomial.euler (2 * j)).eval (1 / 2)) *
              ((2 : ℚ) ^ (2 * m - 2 * j) * (-1 / 2 : ℚ) ^ (2 * m - 2 * j)) := by rw [hpow2]; ring
        _ = ((2 * m).choose (2 * j) : ℚ) * eulerNumber (2 * j) := by
              rw [← eulerNumber_def, hneg1, mul_one]
    rw [hrhs, show (1 / 2 : ℚ) + -1 / 2 = 0 by norm_num] at hmul; rw [← hmul]
    cases m with
    | zero => simp
    | succ k =>
      rw [ite_eq_right_iff.mpr (by omega)]
      have hz := Polynomial.aeval_euler_zero (R := ℚ) (2 * (k + 1))
      simp only [Polynomial.aeval_def, Polynomial.eval₂_id, Algebra.algebraMap_self] at hz
      have hb := bernoulli_eq_zero_of_odd ⟨k + 1, rfl⟩ (by omega : 1 < 2 * (k + 1) + 1)
      simp [hz, hb]
  · obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp fun hev => hnd (even_iff_two_dvd.mp hev)
    have hodd_e : (Polynomial.euler (2 * j + 1)).eval (1 / 2 : ℚ) = 0 := by
      have h0 := eulerNumber_two_mul_add_one j; rw [eulerNumber_def] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
    rw [hodd_e]; simp

private lemma eulerPS_mul_coshPS : eulerPS * coshPS = 1 := by
  ext n; rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => eulerPS.coeff i * coshPS.coeff j) n]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · rw [show m + m = 2 * m by omega,
      sum_range_reflect_sub (2 * m) fun a b => eulerPS.coeff a * coshPS.coeff b,
      sum_range_mul_step 2 m (by omega) _ fun x _ hnd => by
        rw [coeff_coshPS, ite_eq_right_iff.mpr (fun hev => absurd (even_iff_two_dvd.mp hev) hnd),
          mul_zero]]
    have hfact2m : ((2 * m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum_eq :
        (∑ j ∈ Finset.range (m + 1), eulerPS.coeff (2 * m - 2 * j) * coshPS.coeff (2 * j)) =
          (∑ j ∈ Finset.range (m + 1),
            (((2 * m).choose (2 * (m - j)) : ℂ) * (eulerNumber (2 * (m - j)) : ℂ))) /
            ((2 * m).factorial : ℂ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : 2 * j ≤ 2 * m := by rw [Finset.mem_range] at hj; omega
      have hsub2 : 2 * m - 2 * j = 2 * (m - j) := by omega
      rw [hsub2, coeff_coshPS, ite_eq_left_iff.mpr (fun h => absurd ⟨j, by omega⟩ h)]
      simp only [eulerPS, PowerSeries.coeff_mk]
      have hchoose := cast_choose_mul_factorial_complex (by omega : 2 * (m - j) ≤ 2 * m)
      have hsub3 : 2 * m - 2 * (m - j) = 2 * j := by omega
      rw [hsub3] at hchoose
      have hjf : ((2 * j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmjf : ((2 * (m - j)).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hfact2m, hjf, hmjf]; rw [← hchoose]; ring
    rw [hsum_eq, sum_range_reflect_sub m fun a b =>
      ((2 * m).choose (2 * b) : ℂ) * (eulerNumber (2 * b) : ℂ)]
    have hbinom := congrArg (Rat.cast : ℚ → ℂ) (sum_choose_mul_eulerNumber m)
    push_cast at hbinom; rw [hbinom]; cases m <;> simp
  · obtain ⟨k, rfl⟩ := hodd; rw [ite_eq_right_iff.mpr (by omega)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hile : i ≤ 2 * k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rcases Nat.even_or_odd i with ⟨a, ha⟩ | ⟨b, hb⟩
    · subst ha; rw [show 2 * k + 1 - (a + a) = 2 * (k - a) + 1 by omega]
      exact mul_eq_zero_of_right _ (by simp [coeff_coshPS, Nat.not_even_iff_odd.mpr ⟨k - a, rfl⟩])
    · subst hb; exact mul_eq_zero_of_left (by simp [eulerPS, PowerSeries.coeff_mk]) _

private noncomputable def v₀ : ℂ := 1 / s2C
private noncomputable def v₁ : ℂ := Complex.I / s2C
private lemma rescale_coshPS (c : ℂ) :
    PowerSeries.rescale c coshPS = (1 / 2 : ℂ) • (expPS c + expPS (-c)) := by
  simp only [coshPS, rescale_smul, map_add, rescale_expPS, mul_one, mul_neg_one]

private lemma cosh_v₀_mul_cosh_v₁ :
    PowerSeries.rescale v₀ coshPS * PowerSeries.rescale v₁ coshPS = A4PS := by
  rw [rescale_coshPS v₀, rescale_coshPS v₁, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hring : (expPS v₀ + expPS (-v₀)) * (expPS v₁ + expPS (-v₁)) =
      expPS ω₀ + expPS ω₁ + expPS (-ω₀) + expPS (-ω₁) := by
    simp only [add_mul, mul_add, expPS_mul_expPS,
      show v₀ + v₁ = ω₀ by simp only [v₀, v₁, ω₀]; ring,
      show v₀ + -v₁ = -ω₁ by simp only [v₀, v₁, ω₁]; ring,
      show -v₀ + v₁ = ω₁ by simp only [v₀, v₁, ω₁]; ring,
      show -v₀ + -v₁ = -ω₀ by simp only [v₀, v₁, ω₀]; ring]; ring
  ext n; have hc := congrArg (fun P : PowerSeries ℂ => P.coeff n) hring
  simp only [four_smul_A4PS.symm, PowerSeries.coeff_smul, smul_eq_mul] at hc ⊢
  linear_combination (1 / 4 : ℂ) * hc

private lemma cosh_v₀_sq_add_cosh_v₁_sq :
    PowerSeries.rescale v₀ coshPS ^ 2 + PowerSeries.rescale v₁ coshPS ^ 2 =
      1 + proj4 (expPS s2C) := by
  have hv0 : 2 * v₀ = s2C := by simp only [v₀]; field_simp [s2C_ne_zero]; exact s2C_sq.symm
  have hv1 : 2 * v₁ = Complex.I * s2C := by
    have hv1_eq : v₁ = Complex.I * v₀ := by simp only [v₀, v₁, div_eq_mul_inv, one_mul]
    rw [hv1_eq, mul_left_comm, hv0]
  have hsq_exp : ∀ c : ℂ, ((1 / 2 : ℂ) • (expPS c + expPS (-c))) ^ 2 =
      (1 / 4 : ℂ) • (expPS (2 * c) + expPS (-(2 * c)) + 2) := fun c => by
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hring : (expPS c + expPS (-c)) * (expPS c + expPS (-c)) =
        expPS (2 * c) + expPS (-(2 * c)) + 2 := by
      simp only [add_mul, mul_add, expPS_mul_expPS, show c + c = 2 * c by ring,
        show -c + -c = -(2 * c) by ring, add_neg_cancel, neg_add_cancel, expPS_zero]; ring
    ext n; have hc := congrArg (fun P : PowerSeries ℂ => P.coeff n) hring
    simp only [PowerSeries.coeff_smul, smul_eq_mul] at hc ⊢; linear_combination (1 / 4 : ℂ) * hc
  rw [rescale_coshPS v₀, rescale_coshPS v₁, hsq_exp v₀, hsq_exp v₁, hv0, hv1, proj4,
    rescale_expPS, rescale_expPS, rescale_expPS]
  ext n; simp only [PowerSeries.coeff_smul, map_add, PowerSeries.coeff_one, smul_eq_mul,
    show (2 : PowerSeries ℂ) = PowerSeries.C (2 : ℂ) from rfl, PowerSeries.coeff_C]
  split_ifs <;> ring_nf

private noncomputable def M4PS : PowerSeries ℂ :=
  PowerSeries.rescale v₁ eulerPS * PowerSeries.rescale v₀ coshPS +
    PowerSeries.rescale v₀ eulerPS * PowerSeries.rescale v₁ coshPS

private lemma coeff_M4PS_four_mul (k : ℕ) :
    M4PS.coeff (4 * k) = ((2 : ℂ) / ((4 : ℂ) ^ k * ((4 * k).factorial : ℂ))) *
      ∑ i ∈ Finset.range (2 * k + 1),
        (-1 : ℂ) ^ i * (eulerNumber (2 * i) : ℂ) * ((4 * k).choose (2 * i) : ℂ) := by
  have hsingle (c d : ℂ)
      (hpow : ∀ i ≤ 2 * k, c ^ (2 * i) * d ^ (2 * (2 * k - i)) = (-1 : ℂ) ^ i / (4 : ℂ) ^ k) :
      (PowerSeries.rescale c eulerPS * PowerSeries.rescale d coshPS).coeff (4 * k) =
        ((1 : ℂ) / ((4 : ℂ) ^ k * ((4 * k).factorial : ℂ))) *
          ∑ i ∈ Finset.range (2 * k + 1),
            (-1 : ℂ) ^ i * (eulerNumber (2 * i) : ℂ) * ((4 * k).choose (2 * i) : ℂ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (PowerSeries.rescale c eulerPS).coeff i *
        (PowerSeries.rescale d coshPS).coeff j) (4 * k),
      show (4 * k).succ = 2 * (2 * k) + 1 by omega,
      sum_range_mul_step 2 (2 * k) (by omega) _ fun x _ hnd => by
        rcases x with _ | m
        · exact absurd ⟨0, rfl⟩ hnd
        · rw [show m + 1 = 2 * (m / 2) + 1 by omega, mul_eq_zero]; left
          simp [PowerSeries.coeff_rescale, eulerPS]]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub2 : 4 * k - 2 * i = 2 * (2 * k - i) := by omega
    have hev : Even (2 * (2 * k - i)) := ⟨2 * k - i, by omega⟩
    rw [hsub2]; simp only [PowerSeries.coeff_rescale, eulerPS, PowerSeries.coeff_mk, coeff_coshPS,
      hev, ↓reduceIte]
    have hchoose := cast_choose_mul_factorial_complex (by omega : 2 * i ≤ 4 * k)
    rw [hsub2] at hchoose
    have h4kf : ((4 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2if : ((2 * i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsubf : ((2 * (2 * k - i)).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hcd : c ^ (2 * i) * d ^ (2 * (2 * k - i)) * (4 : ℂ) ^ k = (-1 : ℂ) ^ i := by
      rw [hpow i hile, div_mul_cancel₀ _ h4k]
    field_simp [h4kf, h2if, hsubf, h4k]
    calc c ^ (2 * i) * (eulerNumber (2 * i) : ℂ) * d ^ (2 * (2 * k - i)) * (4 : ℂ) ^ k *
          ((4 * k).factorial : ℂ)
      _ = (c ^ (2 * i) * d ^ (2 * (2 * k - i)) * (4 : ℂ) ^ k) * (eulerNumber (2 * i) : ℂ) *
            ((4 * k).factorial : ℂ) := by ring
      _ = (-1 : ℂ) ^ i * (eulerNumber (2 * i) : ℂ) *
            (((4 * k).choose (2 * i) : ℂ) * ((2 * i).factorial : ℂ) *
              ((2 * (2 * k - i)).factorial : ℂ)) := by rw [hcd, ← hchoose]
      _ = _ := by ring
  have hv₀_sq : v₀ ^ 2 = 1 / 2 := by simp only [v₀, div_pow, one_pow, s2C_sq]
  have hv₁_sq : v₁ ^ 2 = -1 / 2 := by simp only [v₁, div_pow, Complex.I_sq, s2C_sq]
  have hhalf : (1 / 2 : ℂ) ^ (2 * k) = 1 / (4 : ℂ) ^ k := by
    rw [pow_mul]; norm_num; rw [one_div, inv_pow]
  have hpow1 : ∀ i ≤ 2 * k, v₁ ^ (2 * i) * v₀ ^ (2 * (2 * k - i)) = (-1 : ℂ) ^ i / (4 : ℂ) ^ k := by
    intro i hi; rw [pow_mul, hv₁_sq, pow_mul, hv₀_sq,
      show (-1 / 2 : ℂ) ^ i = (-1 : ℂ) ^ i * (1 / 2 : ℂ) ^ i by rw [← mul_pow]; ring_nf,
      mul_assoc, ← pow_add, Nat.add_sub_of_le hi, hhalf]; ring
  have hpow2 : ∀ i ≤ 2 * k, v₀ ^ (2 * i) * v₁ ^ (2 * (2 * k - i)) = (-1 : ℂ) ^ i / (4 : ℂ) ^ k := by
    intro i hi; rw [pow_mul, hv₀_sq, pow_mul, hv₁_sq,
      show (-1 / 2 : ℂ) ^ (2 * k - i) = (-1 : ℂ) ^ (2 * k - i) * (1 / 2 : ℂ) ^ (2 * k - i) by
        rw [← mul_pow]; ring_nf]
    have hneg : (-1 : ℂ) ^ (2 * k - i) = (-1 : ℂ) ^ i := by
      have heq : (-1 : ℂ) ^ (2 * k - i) * (-1 : ℂ) ^ i = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hi, pow_mul]; norm_num
      calc (-1 : ℂ) ^ (2 * k - i)
        _ = ((-1 : ℂ) ^ (2 * k - i) * (-1 : ℂ) ^ i) * (-1 : ℂ) ^ i := by
            rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        _ = (-1 : ℂ) ^ i := by rw [heq, one_mul]
    rw [hneg, show (1 / 2 : ℂ) ^ i * ((-1 : ℂ) ^ i * (1 / 2 : ℂ) ^ (2 * k - i)) =
      (-1 : ℂ) ^ i * ((1 / 2 : ℂ) ^ i * (1 / 2 : ℂ) ^ (2 * k - i)) by ring, ← pow_add,
      Nat.add_sub_of_le hi, hhalf]; ring
  rw [M4PS, map_add, hsingle v₁ v₀ hpow1, hsingle v₀ v₁ hpow2]; ring

private lemma M4PS_mul_A4PS : M4PS * A4PS = 1 + proj4 (expPS s2C) := by
  have he0 : PowerSeries.rescale v₀ eulerPS * PowerSeries.rescale v₀ coshPS = 1 := by
    simpa [map_mul, map_one] using congrArg (PowerSeries.rescale v₀) eulerPS_mul_coshPS
  have he1 : PowerSeries.rescale v₁ eulerPS * PowerSeries.rescale v₁ coshPS = 1 := by
    simpa [map_mul, map_one] using congrArg (PowerSeries.rescale v₁) eulerPS_mul_coshPS
  calc M4PS * A4PS
    _ = (PowerSeries.rescale v₁ eulerPS * PowerSeries.rescale v₀ coshPS +
          PowerSeries.rescale v₀ eulerPS * PowerSeries.rescale v₁ coshPS) *
          (PowerSeries.rescale v₀ coshPS * PowerSeries.rescale v₁ coshPS) := by
          rw [M4PS, cosh_v₀_mul_cosh_v₁]
    _ = (PowerSeries.rescale v₁ eulerPS * PowerSeries.rescale v₁ coshPS) *
          PowerSeries.rescale v₀ coshPS ^ 2 +
          (PowerSeries.rescale v₀ eulerPS * PowerSeries.rescale v₀ coshPS) *
          PowerSeries.rescale v₁ coshPS ^ 2 := by ring
    _ = PowerSeries.rescale v₀ coshPS ^ 2 + PowerSeries.rescale v₁ coshPS ^ 2 := by
          rw [he0, he1, one_mul, one_mul]
    _ = 1 + proj4 (expPS s2C) := cosh_v₀_sq_add_cosh_v₁_sq

/-- **Closed-form Euler number representation of `beamMu`** (Section 3, eq. on lines 466–468):
for every $k \in \mathbb{N}$,
$$\mu_k = \frac{2}{4^k (4k)!} \sum_{i=0}^{2k} (-1)^i E_{2i} \binom{4k}{2i}.$$ -/
theorem beamMu_eq_eulerNumber (k : ℕ) :
    beamMu k = (2 : ℝ) / ((4 : ℝ) ^ k * ((4 * k).factorial : ℝ)) *
      ∑ i ∈ Finset.range (2 * k + 1),
        (-1 : ℝ) ^ i * (eulerNumber (2 * i) : ℝ) * ((4 * k).choose (2 * i) : ℝ) := by
  let Mu4PS : PowerSeries ℂ := PowerSeries.mk fun i => if 4 ∣ i then (beamMu (i / 4) : ℂ) else 0
  have hMu4_mul : Mu4PS * A4PS = M4PS * A4PS := by
    ext n; have hfilt := coeff_mul_four_filter (fun i => (beamMu i : ℂ))
      (fun j => (-1 : ℂ) ^ j / ((4 * j).factorial : ℂ)) n
    dsimp only [Mu4PS]; rw [A4PS_eq_mk, hfilt, ← A4PS_eq_mk, M4PS_mul_A4PS]
    split_ifs with h4
    · obtain ⟨r, rfl⟩ := h4; rw [Nat.mul_div_cancel_left _ (by omega : 0 < 4)]
      have hreal := congrArg Complex.ofReal (sum_beamMu_mul_alt_inv_factorial r)
      push_cast at hreal; rw [hreal]
      cases r with
      | zero =>
        simp only [map_add, coeff_proj4_four_mul, coeff_expPS]; norm_num
      | succ q =>
        rw [ite_eq_right_iff.mpr (by omega)]; push_cast
        simp only [map_add, PowerSeries.coeff_one, show 4 * (q + 1) ≠ 0 by omega, ↓reduceIte,
          zero_add, coeff_proj4_four_mul, coeff_expPS]
        rw [show s2C ^ (4 * (q + 1)) = (4 : ℂ) ^ (q + 1) by
          rw [pow_mul, show s2C ^ 4 = (s2C ^ 2) ^ 2 by ring, s2C_sq]; norm_num]
    · simp [coeff_proj4_of_not_dvd _ h4, show n ≠ 0 by rintro rfl; exact h4 ⟨0, rfl⟩]
  have hMu4_eq : Mu4PS = M4PS := isUnit_A4PS.mul_left_inj.mp hMu4_mul
  have hk_coeff := congrArg (fun P : PowerSeries ℂ => P.coeff (4 * k)) hMu4_eq
  simp only [Mu4PS, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (by omega : 0 < 4), coeff_M4PS_four_mul] at hk_coeff
  apply Complex.ofReal_injective; push_cast; exact hk_coeff

/-! ## Positivity and Exponential Lower Bound for `beamMu` -/

private noncomputable def z₀ : ℝ := Real.pi / Real.sqrt 2
private lemma z₀_pos : 0 < z₀ := by unfold z₀; positivity
private lemma z₀_pow_four_lt_twenty_five : z₀ ^ 4 < 25 := by
  have h4 : z₀ ^ 4 = Real.pi ^ 4 / 4 := by
    rw [z₀, div_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]; norm_num
  rw [h4]; have hpi := Real.pi_lt_d2; have hpi0 := Real.pi_pos
  have hsq : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  have hpi4 : Real.pi ^ 4 < 3.15 ^ 4 := by nlinarith [sq_nonneg Real.pi]
  linarith

private noncomputable def denomFun (z : ℂ) : ℂ := Complex.cos (z / s2C) * Complex.cosh (z / s2C)
private noncomputable def numerFun (z : ℂ) : ℂ :=
  1 + (Complex.cos (s2C * z) + Complex.cosh (s2C * z)) / 2
private noncomputable def genMu (z : ℂ) : ℂ := numerFun z / denomFun z
private lemma differentiable_denomFun : Differentiable ℂ denomFun :=
  (Complex.differentiable_cos.comp (differentiable_id.div_const s2C)).mul
    (Complex.differentiable_cosh.comp (differentiable_id.div_const s2C))
private lemma differentiable_numerFun : Differentiable ℂ numerFun :=
  (differentiable_const 1).add (((Complex.differentiable_cos.comp
    (differentiable_id.const_mul s2C)).add
      (Complex.differentiable_cosh.comp (differentiable_id.const_mul s2C))).div_const 2)

private lemma denomFun_eq_exp_sum (z : ℂ) :
    denomFun z = (Complex.exp (ω₀ * z) + Complex.exp (ω₁ * z) +
      Complex.exp (-ω₀ * z) + Complex.exp (-ω₁ * z)) / 4 := by
  simp only [denomFun, Complex.cos, Complex.cosh]
  have h1 : (Complex.exp (z / s2C * Complex.I) + Complex.exp (-(z / s2C) * Complex.I)) / 2 *
      ((Complex.exp (z / s2C) + Complex.exp (-(z / s2C))) / 2) =
      (Complex.exp (z / s2C * Complex.I) * Complex.exp (z / s2C) +
        Complex.exp (z / s2C * Complex.I) * Complex.exp (-(z / s2C)) +
        Complex.exp (-(z / s2C) * Complex.I) * Complex.exp (-(z / s2C)) +
        Complex.exp (-(z / s2C) * Complex.I) * Complex.exp (z / s2C)) / 4 := by ring
  rw [h1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    show z / s2C * Complex.I + z / s2C = ω₀ * z by simp only [ω₀]; ring,
    show z / s2C * Complex.I + -(z / s2C) = ω₁ * z by simp only [ω₁]; ring,
    show -(z / s2C) * Complex.I + -(z / s2C) = -ω₀ * z by simp only [ω₀]; ring,
    show -(z / s2C) * Complex.I + z / s2C = -ω₁ * z by simp only [ω₁]; ring]

private lemma numerFun_eq_exp_sum (z : ℂ) :
    numerFun z = 1 + (Complex.exp (s2C * z) + Complex.exp (Complex.I * s2C * z) +
      Complex.exp (-s2C * z) + Complex.exp (-Complex.I * s2C * z)) / 4 := by
  simp only [numerFun, Complex.cos, Complex.cosh]
  rw [show s2C * z * Complex.I = Complex.I * s2C * z by ring,
    show -(s2C * z) * Complex.I = -Complex.I * s2C * z by ring,
    show -(s2C * z) = -s2C * z by ring]; ring

private lemma iteratedDeriv_exp_const_mul_complex (n : ℕ) (a : ℂ) :
    (iteratedDeriv n fun z : ℂ => Complex.exp (a * z)) = fun z => a ^ n * Complex.exp (a * z) := by
  induction n with
  | zero => ext z; simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun z : ℂ => Complex.exp (a * z)) = fun z => a * Complex.exp (a * z) := by
      ext z
      have hd : HasDerivAt (fun w : ℂ => Complex.exp (a * w))
          (Complex.exp (a * z) * (a * 1)) z :=
        (Complex.hasDerivAt_exp (a * z)).comp z ((hasDerivAt_id z).const_mul a)
      simpa [mul_comm] using hd.deriv
    rw [hderiv]; ext z
    change iteratedDeriv m (a • fun w : ℂ => Complex.exp (a * w)) z = _
    rw [iteratedDeriv_const_smul_field, ih]; ring

private lemma iteratedDeriv_four_exp_zero (n : ℕ) (a b c d : ℂ) :
    iteratedDeriv n (((fun z : ℂ => Complex.exp (a * z)) + (fun z => Complex.exp (b * z))) +
      (fun z => Complex.exp (c * z)) + (fun z => Complex.exp (d * z))) 0 =
      a ^ n + b ^ n + c ^ n + d ^ n := by
  have hd : ∀ u : ℂ, ContDiffAt ℂ (n : ℕ) (fun z : ℂ => Complex.exp (u * z)) 0 := fun u =>
    (Complex.differentiable_exp.comp (differentiable_id.const_mul u)).contDiff.contDiffAt
  erw [iteratedDeriv_add (((hd a).add (hd b)).add (hd c)) (hd d),
    iteratedDeriv_add ((hd a).add (hd b)) (hd c), iteratedDeriv_add (hd a) (hd b)]
  simp only [iteratedDeriv_exp_const_mul_complex, mul_zero, Complex.exp_zero, mul_one]

private lemma iteratedDeriv_denomFun_zero (n : ℕ) :
    iteratedDeriv n denomFun 0 / (n.factorial : ℂ) = A4PS.coeff n := by
  have heq : denomFun = (1 / 4 : ℂ) •
      (((fun z : ℂ => Complex.exp (ω₀ * z)) + (fun z => Complex.exp (ω₁ * z))) +
        (fun z => Complex.exp (-ω₀ * z)) + (fun z => Complex.exp (-ω₁ * z))) := by
    ext z; rw [denomFun_eq_exp_sum]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_four_exp_zero]
  simp only [smul_eq_mul, A4PS, proj4, PowerSeries.coeff_smul, map_add, rescale_expPS, I_mul_ω₀,
    show (-1 : ℂ) * ω₀ = -ω₀ by ring, neg_I_mul_ω₀, coeff_expPS]; ring

private lemma iteratedDeriv_numerFun_zero (n : ℕ) :
    iteratedDeriv n numerFun 0 / (n.factorial : ℂ) = (1 + proj4 (expPS s2C)).coeff n := by
  have heq : numerFun = (fun _ : ℂ => (1 : ℂ)) + (1 / 4 : ℂ) •
      (((fun z : ℂ => Complex.exp (s2C * z)) + (fun z => Complex.exp (Complex.I * s2C * z))) +
        (fun z => Complex.exp (-s2C * z)) + (fun z => Complex.exp (-Complex.I * s2C * z))) := by
    ext z; rw [numerFun_eq_exp_sum]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsum_cd : ContDiffAt ℂ (n : ℕ) ((1 / 4 : ℂ) •
      (((fun z : ℂ => Complex.exp (s2C * z)) + (fun z => Complex.exp (Complex.I * s2C * z))) +
        (fun z => Complex.exp (-s2C * z)) + (fun z => Complex.exp (-Complex.I * s2C * z)))) 0 := by
    have hd : ∀ u : ℂ, ContDiffAt ℂ (n : ℕ) (fun z : ℂ => Complex.exp (u * z)) 0 := fun u =>
      (Complex.differentiable_exp.comp (differentiable_id.const_mul u)).contDiff.contDiffAt
    exact ((((hd s2C).add (hd (Complex.I * s2C))).add (hd (-s2C))).add
      (hd (-Complex.I * s2C))).const_smul (1 / 4 : ℂ)
  rw [heq, iteratedDeriv_add contDiff_const.contDiffAt hsum_cd, iteratedDeriv_const_smul_field,
    iteratedDeriv_four_exp_zero]
  simp only [smul_eq_mul, map_add, PowerSeries.coeff_one, proj4, PowerSeries.coeff_smul,
    rescale_expPS, coeff_expPS]
  cases n with
  | zero => simp [iteratedDeriv_zero]
  | succ m =>
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr (by omega)]
    simp [show (-1 : ℂ) * s2C = -s2C by ring, show -Complex.I * s2C = -(Complex.I * s2C) by ring]
    ring

private lemma genMu_I_mul (z : ℂ) : genMu (Complex.I * z) = genMu z := by
  have hden : denomFun (Complex.I * z) = denomFun z := by
    rw [denomFun_eq_exp_sum, denomFun_eq_exp_sum]
    have hIω₁ : Complex.I * ω₁ = -ω₀ := by simp only [ω₀, ω₁]; ring_nf; rw [Complex.I_sq]; ring
    rw [show ω₀ * (Complex.I * z) = (Complex.I * ω₀) * z by ring, I_mul_ω₀,
      show ω₁ * (Complex.I * z) = (Complex.I * ω₁) * z by ring, hIω₁,
      show -ω₀ * (Complex.I * z) = -(Complex.I * ω₀) * z by ring, I_mul_ω₀,
      show -ω₁ * (Complex.I * z) = -(Complex.I * ω₁) * z by ring, hIω₁, neg_neg]; ring
  have hnum : numerFun (Complex.I * z) = numerFun z := by
    rw [numerFun_eq_exp_sum, numerFun_eq_exp_sum,
      show Complex.I * s2C * (Complex.I * z) = Complex.I ^ 2 * s2C * z by ring,
      show -Complex.I * s2C * (Complex.I * z) = -(Complex.I ^ 2) * s2C * z by ring, Complex.I_sq,
      show (-1 : ℂ) * s2C * z = -s2C * z by ring, show -(-1 : ℂ) * s2C * z = s2C * z by ring,
      show s2C * (Complex.I * z) = Complex.I * s2C * z by ring,
      show -s2C * (Complex.I * z) = -Complex.I * s2C * z by ring]; ring
  simp only [genMu, hnum, hden]

private noncomputable def pole (r : ℕ) : ℂ := Complex.I ^ r * (z₀ : ℂ)
private lemma pole_zero_div_s2C : pole 0 / s2C = (Real.pi / 2 : ℂ) := by
  simp only [pole, pow_zero, one_mul, z₀, s2C]; push_cast
  rw [div_div, show (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)]

private lemma denomFun_eq_zero_in_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (3 * z₀))
    (hd : denomFun z = 0) : z = pole 0 ∨ z = pole 1 ∨ z = pole 2 ∨ z = pole 3 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hw_norm : ‖z / s2C‖ < 3 * Real.pi / 2 := by
    rw [norm_div, show ‖s2C‖ = Real.sqrt 2 by simp [s2C, abs_of_pos hs2_pos], div_lt_iff₀ hs2_pos]
    calc ‖z‖ < 3 * (Real.pi / Real.sqrt 2) := hz
      _ = 3 * Real.pi / 2 * Real.sqrt 2 := by
          field_simp [hs2_pos.ne']; exact (Real.sq_sqrt (by norm_num)).symm
  have hcos_zero : ∀ w : ℂ, ‖w‖ < 3 * Real.pi / 2 → Complex.cos w = 0 →
      w = (Real.pi / 2 : ℂ) ∨ w = -(Real.pi / 2 : ℂ) := by
    intro w hw hcw; rw [Complex.cos_eq_zero_iff] at hcw; obtain ⟨k, rfl⟩ := hcw
    have hk_norm : ‖((2 * (k : ℂ) + 1) * Real.pi / 2)‖ = |(2 * (k : ℝ) + 1)| * (Real.pi / 2) := by
      have heq : (2 * (k : ℂ) + 1) * Real.pi / 2 =
          (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)]
    rw [hk_norm] at hw; have habs : |(2 * (k : ℝ) + 1)| < 3 := by nlinarith [Real.pi_pos]
    rw [abs_lt] at habs
    have hk_int : k = 0 ∨ k = -1 := by
      have hk1 : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℝ) < (k : ℝ))
      have hk2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
      omega
    rcases hk_int with rfl | rfl <;> [left; right] <;> (push_cast; ring)
  have hp0 : (Real.pi / 2 : ℂ) * s2C = pole 0 := by
    rw [← pole_zero_div_s2C, div_mul_cancel₀ _ s2C_ne_zero]
  have hII : Complex.I * -Complex.I = 1 := by ring_nf; rw [Complex.I_sq]; ring
  simp only [denomFun, mul_eq_zero] at hd
  rcases hd with hcos | hcosh
  · rcases hcos_zero (z / s2C) hw_norm hcos with h1 | h2
    · left; rw [(div_eq_iff s2C_ne_zero).mp h1, hp0]
    · right; right; left; rw [← div_mul_cancel₀ z s2C_ne_zero, h2, neg_mul, hp0, pole, pole,
        pow_zero, one_mul, Complex.I_sq]; ring
  · have hcosI : Complex.cos (z / s2C * Complex.I) = 0 := by rw [Complex.cos_mul_I]; exact hcosh
    rcases hcos_zero (z / s2C * Complex.I) (by simpa using hw_norm) hcosI with h1 | h2
    · right; right; right
      have h1' : z / s2C = -Complex.I * (Real.pi / 2 : ℂ) := by
        rw [← mul_one (z / s2C), ← hII, ← mul_assoc, h1]; ring
      rw [(div_eq_iff s2C_ne_zero).mp h1', mul_assoc, hp0, pole, pole, pow_zero, one_mul,
        I_pow_three]
    · right; left
      have h2' : z / s2C = Complex.I * (Real.pi / 2 : ℂ) := by
        rw [← mul_one (z / s2C), ← hII, ← mul_assoc, h2]; ring
      rw [(div_eq_iff s2C_ne_zero).mp h2', mul_assoc, hp0, pole, pole, pow_zero, pow_one, one_mul]

private noncomputable def res₀ : ℂ :=
  -((1 + Real.cosh Real.pi : ℝ) : ℂ) / (s2C * (Real.cosh (Real.pi / 2) : ℂ))
private noncomputable def principalPart (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range 4, (Complex.I ^ r * res₀) / (z - pole r)

private lemma principalPart_I_mul (z : ℂ) : principalPart (Complex.I * z) = principalPart z := by
  simp only [principalPart, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h0 : (Complex.I ^ 0 * res₀) / (Complex.I * z - pole 0) =
      (Complex.I ^ 3 * res₀) / (z - pole 3) := by
    simp only [pole, pow_zero, one_mul, I_pow_three]
    rw [show Complex.I * z - (z₀ : ℂ) = Complex.I * (z - -Complex.I * (z₀ : ℂ)) by
      ring_nf; rw [hI2]; ring]; field_simp [Complex.I_ne_zero]; rw [hI2]; ring
  have h1 : (Complex.I ^ 1 * res₀) / (Complex.I * z - pole 1) =
      (Complex.I ^ 0 * res₀) / (z - pole 0) := by
    simp only [pole, pow_zero, pow_one, one_mul, ← mul_sub, mul_div_mul_left _ _ Complex.I_ne_zero]
  have h2 : (Complex.I ^ 2 * res₀) / (Complex.I * z - pole 2) =
      (Complex.I ^ 1 * res₀) / (z - pole 1) := by
    simp only [pole, pow_one, hI2]
    rw [show Complex.I * z - (-1 : ℂ) * (z₀ : ℂ) = Complex.I * (z - Complex.I * (z₀ : ℂ)) by
      ring_nf; rw [hI2]; ring]; field_simp [Complex.I_ne_zero]; rw [hI2]; ring
  have h3 : (Complex.I ^ 3 * res₀) / (Complex.I * z - pole 3) =
      (Complex.I ^ 2 * res₀) / (z - pole 2) := by
    simp only [pole, hI2, I_pow_three]
    rw [show Complex.I * z - -Complex.I * (z₀ : ℂ) = Complex.I * (z - (-1 : ℂ) * (z₀ : ℂ)) by
      ring_nf]; field_simp [Complex.I_ne_zero]
  rw [h0, h1, h2, h3]; ring

private lemma denomFun_pole_zero : denomFun (pole 0) = 0 := by simp [denomFun, pole_zero_div_s2C]
private lemma deriv_denomFun_pole_zero :
    deriv denomFun (pole 0) = -((Real.cosh (Real.pi / 2) : ℝ) : ℂ) / s2C := by
  have h1 : HasDerivAt (fun z : ℂ => Complex.cos (z / s2C))
      (-Complex.sin ((pole 0) / s2C) * (1 / s2C)) (pole 0) := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_cos ((pole 0) / s2C)).comp (pole 0)
      ((hasDerivAt_id (pole 0)).div_const s2C)
  have h2 : HasDerivAt (fun z : ℂ => Complex.cosh (z / s2C))
      (Complex.sinh ((pole 0) / s2C) * (1 / s2C)) (pole 0) := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_cosh ((pole 0) / s2C)).comp (pole 0)
      ((hasDerivAt_id (pole 0)).div_const s2C)
  change deriv ((fun z : ℂ => Complex.cos (z / s2C)) * (fun z : ℂ => Complex.cosh (z / s2C)))
    (pole 0) = _
  rw [(h1.mul h2).deriv, pole_zero_div_s2C, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
  have hcosh : Complex.cosh (Real.pi / 2 : ℂ) = ((Real.cosh (Real.pi / 2) : ℝ) : ℂ) := by norm_cast
  rw [hcosh]; ring

private noncomputable def numAdj (z : ℂ) : ℂ := numerFun z - res₀ * dslope denomFun (pole 0) z
private lemma numAdj_pole_zero : numAdj (pole 0) = 0 := by
  have hs2p0 : s2C * pole 0 = (Real.pi : ℂ) := by
    rw [← div_mul_cancel₀ (pole 0) s2C_ne_zero, pole_zero_div_s2C, mul_comm (Real.pi / 2 : ℂ),
      ← mul_assoc, ← sq, s2C_sq]; ring
  have hnum0 : numerFun (pole 0) = ((1 + Real.cosh Real.pi : ℝ) : ℂ) / 2 := by
    simp only [numerFun, hs2p0, Complex.cos_pi]
    have hch : Complex.cosh (Real.pi : ℂ) = ((Real.cosh Real.pi : ℝ) : ℂ) := by norm_cast
    rw [hch]; push_cast; ring
  simp only [numAdj, dslope_same, deriv_denomFun_pole_zero, hnum0, res₀]
  have hch_ne : ((Real.cosh (Real.pi / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  field_simp [s2C_ne_zero, hch_ne]; rw [s2C_sq]; ring

private noncomputable def rem₀ (z : ℂ) : ℂ :=
  dslope numAdj (pole 0) z / dslope denomFun (pole 0) z -
    ∑ r ∈ Finset.Icc 1 3, (Complex.I ^ r * res₀) / (z - pole r)

private lemma rem₀_eq_sub {z : ℂ} (hz : z ≠ pole 0) (hd0 : denomFun z ≠ 0) :
    rem₀ z = genMu z - principalPart z := by
  have hnum : dslope numAdj (pole 0) z = numAdj z / (z - pole 0) := by
    rw [dslope_of_ne _ hz, slope_def_field, numAdj_pole_zero, sub_zero]
  have hden : dslope denomFun (pole 0) z = denomFun z / (z - pole 0) := by
    rw [dslope_of_ne _ hz, slope_def_field, denomFun_pole_zero, sub_zero]
  have hne : z - pole 0 ≠ 0 := sub_ne_zero.mpr hz
  have hprin : principalPart z = res₀ / (z - pole 0) +
      ∑ r ∈ Finset.Icc 1 3, (Complex.I ^ r * res₀) / (z - pole r) := by
    rw [principalPart, range_succ_eq_insert_Icc, Finset.sum_insert (by simp), pow_zero, one_mul]
  rw [rem₀, hnum, hden, hprin, genMu, numAdj, hden, div_div_div_cancel_right₀ hne]
  field_simp [hd0, hne]; ring

private lemma poles_distinct :
    pole 0 ≠ pole 1 ∧ pole 0 ≠ pole 2 ∧ pole 0 ≠ pole 3 ∧
      pole 1 ≠ pole 2 ∧ pole 1 ≠ pole 3 ∧ pole 2 ≠ pole 3 := by
  have hz0 : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z₀_pos.ne'
  have hc : ∀ a b : ℂ, a ≠ b → a * (z₀ : ℂ) ≠ b * (z₀ : ℂ) := fun a b hab h =>
    hab (mul_right_cancel₀ hz0 h)
  simp only [pole, pow_zero, pow_one, show Complex.I ^ 2 = -1 from Complex.I_sq, I_pow_three]
  refine ⟨hc 1 Complex.I ?_, hc 1 (-1) ?_, hc 1 (-Complex.I) ?_, hc Complex.I (-1) ?_,
    hc Complex.I (-Complex.I) ?_, hc (-1) (-Complex.I) ?_⟩
  all_goals
    intro h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h
    simp only [Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, neg_zero] at h1 h2
    linarith [h1, h2]

private lemma differentiableOn_rem₀ :
    DifferentiableOn ℂ rem₀ (Metric.ball (0 : ℂ) (3 * z₀) \ {pole 1, pole 2, pole 3}) := by
  have hd_den : Differentiable ℂ (dslope denomFun (pole 0)) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem,
      differentiableOn_univ]; exact differentiable_denomFun
  have hd_num : Differentiable ℂ (dslope numAdj (pole 0)) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem,
      differentiableOn_univ]; exact differentiable_numerFun.sub (hd_den.const_mul _)
  intro z hz
  have hden_ne : dslope denomFun (pole 0) z ≠ 0 := by
    by_cases hzp0 : z = pole 0
    · subst hzp0; rw [dslope_same, deriv_denomFun_pole_zero]
      exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'))
        s2C_ne_zero
    · rw [dslope_of_ne _ hzp0, slope_def_field, denomFun_pole_zero, sub_zero]
      refine div_ne_zero (fun h0 => ?_) (sub_ne_zero.mpr hzp0)
      rcases denomFun_eq_zero_in_ball hz.1 h0 with rfl | rfl | rfl | rfl
      · exact hzp0 rfl
      all_goals exact hz.2 (by simp)
  have hsum : DifferentiableAt ℂ
      (fun w : ℂ => ∑ r ∈ Finset.Icc 1 3, (Complex.I ^ r * res₀) / (w - pole r)) z := by
    refine DifferentiableAt.fun_sum fun r hr => ?_
    have hne : z ≠ pole r := by
      obtain ⟨hr1, hr3⟩ := Finset.mem_Icc.mp hr
      interval_cases r <;> intro h <;> exact hz.2 (by simp [h])
    exact (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
      (sub_ne_zero.mpr hne)
  exact (((hd_num z).div (hd_den z) hden_ne).sub hsum).differentiableWithinAt

private noncomputable def remFun (z : ℂ) : ℂ :=
  if z = pole 1 then rem₀ (-Complex.I * z) else if z = pole 2 then rem₀ (-z)
  else if z = pole 3 then rem₀ (Complex.I * z) else rem₀ z

private lemma remFun_eq_sub_of_not_pole {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (3 * z₀))
    (h0 : z ≠ pole 0) (h1 : z ≠ pole 1) (h2 : z ≠ pole 2) (h3 : z ≠ pole 3) :
    remFun z = genMu z - principalPart z := by
  have hden : denomFun z ≠ 0 := fun hd => by
    rcases denomFun_eq_zero_in_ball hz hd with rfl | rfl | rfl | rfl <;> tauto
  simp only [remFun, h1, h2, h3, ↓reduceIte]; exact rem₀_eq_sub h0 hden

private lemma remFun_I_mul_in_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (3 * z₀)) :
    remFun (Complex.I * z) = remFun z := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hp0 : Complex.I * pole 0 = pole 1 := by simp [pole]
  have hp1 : Complex.I * pole 1 = pole 2 := by simp only [pole, pow_one]; ring_nf
  have hp2 : Complex.I * pole 2 = pole 3 := by simp only [pole, hI2, I_pow_three]; ring_nf
  have hp3 : Complex.I * pole 3 = pole 0 := by
    simp only [pole, pow_zero, one_mul, I_pow_three]; ring_nf; rw [hI2]; ring
  have h1n : -Complex.I * pole 1 = pole 0 := by
    simp only [pole, pow_zero, pow_one, one_mul]; ring_nf; rw [hI2]; ring
  have h2n : -pole 2 = pole 0 := by simp [pole, hI2]
  have hd := poles_distinct
  by_cases h0 : z = pole 0
  · subst h0; rw [hp0]; simp only [remFun, ↓reduceIte, hd.1, hd.2.1, hd.2.2.1, h1n]
  · by_cases h1 : z = pole 1
    · subst h1; rw [hp1]; simp only [remFun, ↓reduceIte, hd.2.2.2.1.symm, h1n, h2n]
    · by_cases h2 : z = pole 2
      · subst h2; rw [hp2]
        simp only [remFun, ↓reduceIte, hd.2.2.2.1.symm, hd.2.2.2.2.1.symm, hd.2.2.2.2.2.symm,
          h2n, hp3]
      · by_cases h3 : z = pole 3
        · subst h3; rw [hp3]
          simp only [remFun, ↓reduceIte, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.2.1.symm,
            hd.2.2.2.2.2.symm, hp3]
        · have hIz_ball : Complex.I * z ∈ Metric.ball (0 : ℂ) (3 * z₀) := by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul,
              ← dist_zero_right]; exact Metric.mem_ball.mp hz
          rw [remFun_eq_sub_of_not_pole hIz_ball
              (fun h => h3 (mul_left_cancel₀ Complex.I_ne_zero (h.trans hp3.symm)))
              (fun h => h0 (mul_left_cancel₀ Complex.I_ne_zero (h.trans hp0.symm)))
              (fun h => h1 (mul_left_cancel₀ Complex.I_ne_zero (h.trans hp1.symm)))
              (fun h => h2 (mul_left_cancel₀ Complex.I_ne_zero (h.trans hp2.symm))),
            remFun_eq_sub_of_not_pole hz h0 h1 h2 h3, genMu_I_mul, principalPart_I_mul]

private lemma remFun_I_pow_mul_in_ball (k : ℕ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (3 * z₀)) :
    remFun (Complex.I ^ k * z) = remFun z := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : Complex.I ^ m * z ∈ Metric.ball (0 : ℂ) (3 * z₀) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_I, one_pow,
        one_mul, ← dist_zero_right]; exact Metric.mem_ball.mp hz
    rw [pow_succ', mul_assoc, remFun_I_mul_in_ball hm, ih]

private lemma differentiableOn_remFun :
    DifferentiableOn ℂ remFun (Metric.ball (0 : ℂ) (3 * z₀)) := by
  have hp_mem : ∀ r : ℕ, pole r ∈ Metric.ball (0 : ℂ) (3 * z₀) := fun r => by
    rw [Metric.mem_ball, dist_zero_right, pole, norm_mul, norm_pow, Complex.norm_I, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z₀_pos]; linarith [z₀_pos]
  have hU_open : IsOpen (Metric.ball (0 : ℂ) (3 * z₀) \ {pole 1, pole 2, pole 3}) :=
    Metric.isOpen_ball.sdiff ((Set.finite_singleton _ |>.insert _ |>.insert _).isClosed)
  have hd_U : ∀ z ∈ Metric.ball (0 : ℂ) (3 * z₀) \ {pole 1, pole 2, pole 3},
      DifferentiableAt ℂ remFun z := fun z hz => by
    refine (differentiableOn_rem₀.differentiableAt (hU_open.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hz] with w hw
    simp [remFun, show w ≠ pole 1 by intro h; exact hw.2 (by simp [h]),
      show w ≠ pole 2 by intro h; exact hw.2 (by simp [h]),
      show w ≠ pole 3 by intro h; exact hw.2 (by simp [h])]
  have hp0_in : pole 0 ∈ Metric.ball (0 : ℂ) (3 * z₀) \ {pole 1, pole 2, pole 3} :=
    ⟨hp_mem 0, by simp [poles_distinct.1, poles_distinct.2.1, poles_distinct.2.2.1]⟩
  have hrot : ∀ r ≤ 4, Complex.I ^ (4 - r) * pole r = pole 0 := fun r hr => by
    simp only [pole, pow_zero, one_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr,
      show Complex.I ^ 4 = 1 by norm_num]
  have hdiff_rot : ∀ (r m : ℕ), Complex.I ^ m * pole r = pole 0 →
      DifferentiableAt ℂ remFun (pole r) := fun r m hm => by
    refine ((hd_U _ (by simpa [hm] using hp0_in)).comp _
      (differentiableAt_id.const_mul (Complex.I ^ m))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (pole r) z₀_pos] with w hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) (3 * z₀) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hw1 : ‖w - pole r‖ < z₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hpr_norm : ‖pole r‖ = z₀ := by
        simp [pole, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z₀_pos]
      linarith [norm_sub_norm_le w (pole r), z₀_pos]
    exact (remFun_I_pow_mul_in_ball m hw_ball).symm
  intro z hz
  by_cases h1 : z = pole 1
  · subst h1; exact (hdiff_rot 1 3 (hrot 1 (by omega))).differentiableWithinAt
  · by_cases h2 : z = pole 2
    · subst h2; exact (hdiff_rot 2 2 (hrot 2 (by omega))).differentiableWithinAt
    · by_cases h3 : z = pole 3
      · subst h3; exact (hdiff_rot 3 1 (hrot 3 (by omega))).differentiableWithinAt
      · exact (hd_U z ⟨hz, by simp [h1, h2, h3]⟩).differentiableWithinAt

private lemma iteratedDeriv_inv_sub_zero (n : ℕ) {a : ℂ} (ha : a ≠ 0) :
    iteratedDeriv n (fun z : ℂ => (z - a)⁻¹) 0 / (n.factorial : ℂ) = -(1 / a ^ (n + 1)) := by
  have hgen : ∀ z : ℂ, z ≠ a → iteratedDeriv n (fun w : ℂ => (w - a)⁻¹) z =
      (-1 : ℂ) ^ n * (n.factorial : ℂ) * (z - a)⁻¹ ^ (n + 1) := by
    induction n with
    | zero => intro z _; simp
    | succ m ih =>
      intro z hza; rw [iteratedDeriv_succ]
      have hev : iteratedDeriv m (fun w : ℂ => (w - a)⁻¹) =ᶠ[nhds z]
          fun w : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - a)⁻¹ ^ (m + 1) := by
        filter_upwards [isOpen_ne.mem_nhds hza] with w hwa; exact ih w hwa
      rw [hev.deriv_eq]
      have hdiff1 : HasDerivAt (fun w : ℂ => (w - a)⁻¹) (-1 / (z - a) ^ 2) z := by
        have h1 : HasDerivAt (fun w : ℂ => (w - a)⁻¹) (-(1 - 0) / (z - a) ^ 2) z :=
          ((hasDerivAt_id z).sub (hasDerivAt_const z a)).inv (sub_ne_zero.mpr hza)
        convert h1 using 1; ring
      have hmul_d : HasDerivAt
          (fun w : ℂ => (-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - a)⁻¹ ^ (m + 1))
          ((-1 : ℂ) ^ m * (m.factorial : ℂ) *
            (((m + 1 : ℕ) : ℂ) * (z - a)⁻¹ ^ m * (-1 / (z - a) ^ 2))) z := by
        simpa [Nat.add_sub_cancel] using
          (hdiff1.pow (m + 1)).const_mul ((-1 : ℂ) ^ m * (m.factorial : ℂ))
      rw [hmul_d.deriv]; simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp [sub_ne_zero.mpr hza]
  rw [hgen 0 ha.symm, zero_sub, inv_neg, neg_pow a⁻¹, inv_pow]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_add, pow_mul,
      show (-1 : ℂ) ^ 2 = 1 by norm_num]; ring
  have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfact]; exact hsign

private lemma iteratedDeriv_principalPart_four_mul (k : ℕ) :
    iteratedDeriv (4 * k) principalPart 0 / ((4 * k).factorial : ℂ) =
      -(4 * res₀ / (z₀ : ℂ) ^ (4 * k + 1)) := by
  let f : ℕ → ℂ → ℂ := fun r z => (Complex.I ^ r * res₀) * (z - pole r)⁻¹
  have heq : principalPart = (f 0 + f 1) + (f 2 + f 3) := by
    ext z; simp only [principalPart, f, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      div_eq_mul_inv, Pi.add_apply]; ring
  have hp_ne : ∀ r : ℕ, pole r ≠ 0 := fun r =>
    mul_ne_zero (pow_ne_zero r Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr z₀_pos.ne')
  have hcd : ∀ r : ℕ, ContDiffAt ℂ ((4 * k : ℕ) : WithTop ℕ∞) (f r) 0 := fun r =>
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv (by simp [hp_ne r]))
  rw [heq]; erw [iteratedDeriv_add ((hcd 0).add (hcd 1)) ((hcd 2).add (hcd 3)),
    iteratedDeriv_add (hcd 0) (hcd 1), iteratedDeriv_add (hcd 2) (hcd 3)]
  have hterm : ∀ r : ℕ, iteratedDeriv (4 * k) (f r) 0 / ((4 * k).factorial : ℂ) =
      -(res₀ / (z₀ : ℂ) ^ (4 * k + 1)) := fun r => by
    change iteratedDeriv (4 * k) ((Complex.I ^ r * res₀) • fun z : ℂ => (z - pole r)⁻¹) 0 / _ = _
    rw [iteratedDeriv_const_smul_field, smul_eq_mul, mul_div_assoc,
      iteratedDeriv_inv_sub_zero (4 * k) (hp_ne r), pole, mul_pow, ← pow_mul,
      show r * (4 * k + 1) = r + 4 * (r * k) by ring, pow_add, pow_mul Complex.I,
      show Complex.I ^ 4 = 1 by norm_num, one_pow, mul_one]
    field_simp [Complex.I_ne_zero, pow_ne_zero (4 * k + 1) (Complex.ofReal_ne_zero.mpr z₀_pos.ne')]
  simp only [add_div, hterm]; ring

private lemma iteratedDeriv_remFun_four_mul (k : ℕ) :
    iteratedDeriv (4 * k) remFun 0 / ((4 * k).factorial : ℂ) =
      (beamMu k : ℂ) + 4 * res₀ / (z₀ : ℂ) ^ (4 * k + 1) := by
  have hball_sub : Metric.ball (0 : ℂ) z₀ ⊆ Metric.ball (0 : ℂ) (3 * z₀) :=
    Metric.ball_subset_ball (by linarith [z₀_pos])
  have hp_not_mem : ∀ r : ℕ, pole r ∉ Metric.ball (0 : ℂ) z₀ := fun r h => by
    rw [Metric.mem_ball, dist_zero_right, pole, norm_mul, norm_pow, Complex.norm_I, one_pow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos z₀_pos] at h; exact lt_irrefl _ h
  have hden_ne_ball : ∀ z ∈ Metric.ball (0 : ℂ) z₀, denomFun z ≠ 0 := fun z hz h0 => by
    rcases denomFun_eq_zero_in_ball (hball_sub hz) h0 with rfl | rfl | rfl | rfl <;>
      exact hp_not_mem _ hz
  have hgen_diff : DifferentiableOn ℂ genMu (Metric.ball (0 : ℂ) z₀) := fun z hz =>
    ((differentiable_numerFun z).div (differentiable_denomFun z)
      (hden_ne_ball z hz)).differentiableWithinAt
  have hgen_cd : ∀ n : ℕ, ContDiffAt ℂ (n : ℕ) genMu 0 := fun n =>
    (hgen_diff.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.ball_mem_nhds 0 z₀_pos)
  have hrem_cd : ContDiffAt ℂ ((4 * k : ℕ) : WithTop ℕ∞) remFun 0 :=
    (differentiableOn_remFun.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.ball_mem_nhds 0 (mul_pos (by norm_num) z₀_pos))
  have hprin_cd : ContDiffAt ℂ ((4 * k : ℕ) : WithTop ℕ∞) principalPart 0 := by
    have hp_ne : ∀ r : ℕ, pole r ≠ 0 := fun r =>
      mul_ne_zero (pow_ne_zero r Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr z₀_pos.ne')
    exact ContDiffAt.sum fun r _ =>
      contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (by simp [hp_ne r])
  let G_PS : PowerSeries ℂ := PowerSeries.mk fun n => iteratedDeriv n genMu 0 / (n.factorial : ℂ)
  have hG_mul : G_PS * A4PS = M4PS * A4PS := by
    ext n; rw [M4PS_mul_A4PS, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => G_PS.coeff i * A4PS.coeff j) n,
      ← iteratedDeriv_numerFun_zero]
    have hmul_ev : (genMu * denomFun) =ᶠ[nhds 0] numerFun := by
      filter_upwards [Metric.ball_mem_nhds 0 z₀_pos] with z hz
      exact div_mul_cancel₀ _ (hden_ne_ball z hz)
    rw [← hmul_ev.iteratedDeriv_eq,
      iteratedDeriv_mul (hgen_cd n) (differentiable_denomFun.contDiff.contDiffAt), Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [G_PS, PowerSeries.coeff_mk, ← iteratedDeriv_denomFun_zero]
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hif : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hnif : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    field_simp [hnf, hif, hnif]; rw [← cast_choose_mul_factorial_complex hile]; ring
  have hG_eq : G_PS = M4PS := isUnit_A4PS.mul_left_inj.mp hG_mul
  have hgen_4k : iteratedDeriv (4 * k) genMu 0 / ((4 * k).factorial : ℂ) = (beamMu k : ℂ) := by
    have hc := congrArg (fun P : PowerSeries ℂ => P.coeff (4 * k)) hG_eq
    simp only [G_PS, PowerSeries.coeff_mk, coeff_M4PS_four_mul] at hc
    have hmu := congrArg Complex.ofReal (beamMu_eq_eulerNumber k); push_cast at hmu; rw [hc, hmu]
  have hgen_ev : genMu =ᶠ[nhds 0] remFun + principalPart := by
    filter_upwards [Metric.ball_mem_nhds 0 z₀_pos] with z hz
    rw [Pi.add_apply, remFun_eq_sub_of_not_pole (hball_sub hz) (fun h => hp_not_mem 0 (h ▸ hz))
      (fun h => hp_not_mem 1 (h ▸ hz)) (fun h => hp_not_mem 2 (h ▸ hz))
      (fun h => hp_not_mem 3 (h ▸ hz)), sub_add_cancel]
  have h4k_eq := congrArg (fun x => x / ((4 * k).factorial : ℂ))
    (hgen_ev.iteratedDeriv_eq (n := 4 * k))
  rw [iteratedDeriv_add hrem_cd hprin_cd, add_div, iteratedDeriv_principalPart_four_mul,
    hgen_4k] at h4k_eq
  linear_combination -h4k_eq

private lemma norm_cos_ge_half {w : ℂ} (hw : ‖w‖ = Real.pi) : (1 / 2 : ℝ) ≤ ‖Complex.cos w‖ := by
  have hsq_norm : ‖Complex.cos w‖ ^ 2 = Real.cos w.re ^ 2 + Real.sinh w.im ^ 2 := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.cos_add_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.cosh_ofReal_re,
      Complex.cos_ofReal_im, Complex.cosh_ofReal_im, Complex.sin_ofReal_re, Complex.sinh_ofReal_re,
      Complex.sin_ofReal_im, Complex.sinh_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.mul_im]
    linear_combination Real.cos w.re ^ 2 * Real.cosh_sq_sub_sinh_sq w.im +
      Real.sinh w.im ^ 2 * Real.sin_sq_add_cos_sq w.re
  have hre_im : w.re ^ 2 + w.im ^ 2 = Real.pi ^ 2 := by
    rw [← hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq]; ring
  suffices hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖Complex.cos w‖ ^ 2 by nlinarith [norm_nonneg (Complex.cos w)]
  rw [hsq_norm]
  by_cases hy : 1 ≤ |w.im|
  · have hsinh1 : (1 / 2 : ℝ) ≤ Real.sinh 1 := by
      rw [Real.sinh_eq]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hem1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact he1)
      linarith
    have hsinhy : (1 / 2 : ℝ) ≤ |Real.sinh w.im| := by
      rcases le_abs.mp hy with hy1 | hy2
      · exact hsinh1.trans ((Real.sinh_le_sinh.mpr hy1).trans (le_abs_self _))
      · have hle := hsinh1.trans (Real.sinh_le_sinh.mpr (by linarith : 1 ≤ -w.im))
        rw [Real.sinh_neg] at hle; exact hle.trans (neg_le_abs _)
    nlinarith [sq_nonneg (Real.cos w.re), sq_abs (Real.sinh w.im)]
  · push Not at hy
    have hy2 : w.im ^ 2 < 1 := by
      have : |w.im| ^ 2 < 1 := by nlinarith [abs_nonneg w.im]
      rwa [sq_abs] at this
    have hpi3 := Real.pi_gt_three; have hpi315 := Real.pi_lt_d2
    have hx2 : 8 < w.re ^ 2 := by nlinarith
    have hx_le : |w.re| ≤ Real.pi := hw ▸ Complex.abs_re_le_norm w
    have hx_gt : (2.82 : ℝ) < |w.re| := by
      by_contra hle; push Not at hle
      have : |w.re| ^ 2 ≤ 2.82 ^ 2 := by nlinarith [abs_nonneg w.re]
      rw [sq_abs] at this; linarith
    set t : ℝ := |w.re| - Real.pi
    have ht_abs : |t| ≤ 0.35 := by rw [abs_le]; constructor <;> linarith
    have ht2 : t ^ 2 ≤ 0.35 ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have ht4 : |t| ^ 4 ≤ 0.35 ^ 4 := by
      have h1 : |t| ^ 2 ≤ 0.35 ^ 2 := by nlinarith [abs_nonneg t]
      nlinarith [sq_nonneg (|t|)]
    have hcos_t : (1 / 2 : ℝ) ≤ Real.cos t := by
      have hb := Real.cos_bound (le_trans ht_abs (by norm_num : (0.35 : ℝ) ≤ 1))
      linarith [(abs_sub_le_iff.mp hb).2]
    have hcos_eq : |Real.cos w.re| = Real.cos t := by
      rw [← Real.cos_abs w.re, show |w.re| = t + Real.pi by ring, Real.cos_add_pi, abs_neg,
        abs_of_pos (by linarith)]
    nlinarith [sq_nonneg (Real.sinh w.im), sq_abs (Real.cos w.re)]

private lemma norm_remFun_le_on_sphere :
    ∀ z ∈ Metric.sphere (0 : ℂ) (2 * z₀), ‖remFun z‖ ≤ 6000 := by
  intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_s2C : ‖s2C‖ = Real.sqrt 2 := by simp [s2C, abs_of_pos hs2_pos]
  have hw_norm : ‖z / s2C‖ = Real.pi := by
    rw [norm_div, hnorm_s2C, hz, z₀]; field_simp [hs2_pos.ne']
    exact (Real.sq_sqrt (by norm_num)).symm
  have hden_ge : (1 / 4 : ℝ) ≤ ‖denomFun z‖ := by
    rw [denomFun, norm_mul]; have h1 := norm_cos_ge_half hw_norm
    have h2 : (1 / 2 : ℝ) ≤ ‖Complex.cosh (z / s2C)‖ := by
      rw [← Complex.cos_mul_I]; exact norm_cos_ge_half (by simpa using hw_norm)
    nlinarith
  have hexp_le : ∀ ζ : ℂ, ‖ζ‖ ≤ 7 → ‖Complex.exp ζ‖ ≤ 1400 := fun ζ hζ => by
    rw [Complex.norm_exp]
    have h1 : Real.exp ζ.re ≤ (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact (le_abs_self ζ.re).trans ((Complex.abs_re_le_norm ζ).trans hζ)
    have h2 : (Real.exp 1) ^ 7 ≤ (2.8 : ℝ) ^ 7 := by gcongr; linarith [Real.exp_one_lt_d9]
    linarith [show (2.8 : ℝ) ^ 7 ≤ 1400 by norm_num]
  have hsz_le : ‖s2C * z‖ ≤ 7 := by
    rw [norm_mul, hnorm_s2C, hz, z₀,
      show Real.sqrt 2 * (2 * (Real.pi / Real.sqrt 2)) = 2 * Real.pi by field_simp [hs2_pos.ne']]
    linarith [Real.pi_lt_d2]
  have hhalf_le : ∀ ζ : ℂ, ‖ζ‖ ≤ 7 → ‖(Complex.exp ζ + Complex.exp (-ζ)) / 2‖ ≤ 1400 :=
    fun ζ hζ => by
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (Complex.exp ζ) (Complex.exp (-ζ)), hexp_le ζ hζ,
        hexp_le (-ζ) (by simpa using hζ)]
  have hnum_le : ‖numerFun z‖ ≤ 1401 := by
    have hcos : ‖Complex.cos (s2C * z)‖ ≤ 1400 := by
      rw [Complex.cos, neg_mul]; exact hhalf_le (s2C * z * Complex.I) (by simpa using hsz_le)
    have hcosh : ‖Complex.cosh (s2C * z)‖ ≤ 1400 := by
      rw [Complex.cosh]; exact hhalf_le (s2C * z) hsz_le
    have htri := norm_add_le (1 : ℂ) ((Complex.cos (s2C * z) + Complex.cosh (s2C * z)) / 2)
    have htri2 := norm_add_le (Complex.cos (s2C * z)) (Complex.cosh (s2C * z))
    simp only [numerFun, norm_one, norm_div, Complex.norm_ofNat] at htri ⊢; linarith
  have hgen_le : ‖genMu z‖ ≤ 5604 := by
    rw [genMu, norm_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg (genMu z)]
  have hres_le : ‖res₀‖ / z₀ ≤ 25 := by
    have hp : Real.exp Real.pi ≤ 65 := by
      have h1 : Real.exp Real.pi ≤ (Real.exp 1) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.pi_lt_d2]
      have h2 : (Real.exp 1) ^ 4 ≤ (2.8 : ℝ) ^ 4 := by gcongr; linarith [Real.exp_one_lt_d9]
      linarith [show (2.8 : ℝ) ^ 4 ≤ 65 by norm_num]
    have hcosh_pi : Real.cosh Real.pi ≤ 65 := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos] : -Real.pi ≤ 0)]
    have hnorm_res :
        ‖res₀‖ = (1 + Real.cosh Real.pi) / (Real.sqrt 2 * Real.cosh (Real.pi / 2)) := by
      have hpos1 : 0 < 1 + Real.cosh Real.pi := by linarith [Real.cosh_pos Real.pi]
      simp only [res₀, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        hnorm_s2C, abs_of_pos hpos1, abs_of_pos (Real.cosh_pos (Real.pi / 2))]
    rw [hnorm_res, z₀, show (1 + Real.cosh Real.pi) / (Real.sqrt 2 * Real.cosh (Real.pi / 2)) /
      (Real.pi / Real.sqrt 2) = (1 + Real.cosh Real.pi) / (Real.pi * Real.cosh (Real.pi / 2)) by
        field_simp [hs2_pos.ne', Real.pi_ne_zero, (Real.cosh_pos (Real.pi / 2)).ne'],
      div_le_iff₀ (mul_pos Real.pi_pos (Real.cosh_pos _))]
    have hpi3 := Real.pi_gt_three; have hch1 := Real.one_le_cosh (Real.pi / 2); nlinarith
  have hpr : ∀ r : ℕ, ‖pole r‖ = z₀ := fun r => by
    rw [pole, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos z₀_pos]
  have hprin_le : ‖principalPart z‖ ≤ 100 := by
    have hsum : ‖principalPart z‖ ≤ ∑ _r ∈ Finset.range 4, (‖res₀‖ / z₀) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
        refine div_le_div_of_nonneg_left (norm_nonneg _) z₀_pos ?_
        linarith [norm_sub_norm_le z (pole r), hpr r])
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum; linarith
  have hball3 : z ∈ Metric.ball (0 : ℂ) (3 * z₀) := by
    rw [Metric.mem_ball, dist_zero_right, hz]; linarith [z₀_pos]
  have hnot_pole : ∀ r : ℕ, z ≠ pole r := fun r h => by rw [h, hpr r] at hz; linarith [z₀_pos]
  rw [remFun_eq_sub_of_not_pole hball3 (hnot_pole 0) (hnot_pole 1) (hnot_pole 2) (hnot_pole 3)]
  linarith [norm_sub_le (genMu z) (principalPart z)]

private lemma beamMu_ge_inv_twenty_five_pow (k : ℕ) : (1 / 25 : ℝ) ^ k ≤ beamMu k := by
  rcases k with _ | _ | _ | _ | m
  · rw [beamMu_zero]; norm_num
  · rw [beamMu_one]; norm_num
  · rw [beamMu_two]; norm_num
  · rw [beamMu_three]; norm_num
  · set k := m + 4; have hR : 0 < 2 * z₀ := by positivity [z₀_pos]
    have hdiff : DiffContOnCl ℂ remFun (Metric.ball (0 : ℂ) (2 * z₀)) := by
      refine (differentiableOn_remFun.mono ?_).diffContOnCl
      rw [closure_ball (0 : ℂ) hR.ne']; exact Metric.closedBall_subset_ball (by linarith [z₀_pos])
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (4 * k) hR hdiff
      norm_remFun_le_on_sphere
    have hnorm_4k : ‖(beamMu k : ℂ) + 4 * res₀ / (z₀ : ℂ) ^ (4 * k + 1)‖ ≤
        6000 / (2 * z₀) ^ (4 * k) := by
      rw [← iteratedDeriv_remFun_four_mul k, norm_div, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _) : (0 : ℝ) < ((4 * k).factorial : ℝ))]
      nlinarith [show ((4 * k).factorial : ℝ) * 6000 / (2 * z₀) ^ (4 * k) =
        6000 / (2 * z₀) ^ (4 * k) * ((4 * k).factorial : ℝ) by ring]
    let C₀ : ℝ := 4 * (1 + Real.cosh Real.pi) / (Real.pi * Real.cosh (Real.pi / 2))
    have hres_eq : ((beamMu k : ℂ) + 4 * res₀ / (z₀ : ℂ) ^ (4 * k + 1)) =
        (((beamMu k - C₀ / z₀ ^ (4 * k)) : ℝ) : ℂ) := by
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      simp only [res₀, C₀, z₀, s2C]; push_cast; rw [pow_succ']
      field_simp [hs2, Real.pi_ne_zero, (Real.cosh_pos (Real.pi / 2)).ne']; ring
    rw [hres_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm_4k
    have hC₀_gt : (5 / 4 : ℝ) < C₀ := by
      have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d2]
      have he3 : (20 : ℝ) ≤ Real.exp Real.pi := by
        have h1 : (2.718 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr; linarith [Real.exp_one_gt_d9]
        have h2 : (Real.exp 1) ^ 3 ≤ Real.exp Real.pi := by
          rw [← Real.exp_nat_mul]; norm_num; exact Real.pi_gt_three.le
        linarith [show (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
      have hch_pi : (10 : ℝ) < Real.cosh Real.pi := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-Real.pi)]
      have he2 : Real.exp (Real.pi / 2) ≤ 8 := by
        have h1 : Real.exp (Real.pi / 2) ≤ (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith
        have h2 : (Real.exp 1) ^ 2 ≤ (2.8 : ℝ) ^ 2 := by gcongr; linarith [Real.exp_one_lt_d9]
        linarith [show (2.8 : ℝ) ^ 2 ≤ 8 by norm_num]
      have hch_half : Real.cosh (Real.pi / 2) < 8 := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0)]
      dsimp only [C₀]; rw [lt_div_iff₀ (mul_pos Real.pi_pos (Real.cosh_pos _))]
      nlinarith [Real.pi_pos, Real.cosh_pos (Real.pi / 2)]
    have herr_lt : 6000 / (2 * z₀) ^ (4 * k) < (1 / 4 : ℝ) / z₀ ^ (4 * k) := by
      rw [mul_pow, show (2 : ℝ) ^ (4 * k) = (16 : ℝ) ^ k by rw [pow_mul]; norm_num,
        div_lt_div_iff₀ (mul_pos (pow_pos (by norm_num) k) (pow_pos z₀_pos (4 * k)))
          (pow_pos z₀_pos (4 * k))]
      have h16k : (65536 : ℝ) ≤ (16 : ℝ) ^ k :=
        (by norm_num : (65536 : ℝ) = (16 : ℝ) ^ 4).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith [pow_pos z₀_pos (4 * k)]
    have hlow : (1 : ℝ) / z₀ ^ (4 * k) ≤ beamMu k := by
      have habs_lo := (abs_le.mp hnorm_4k).1
      have hC_div : (5 / 4 : ℝ) / z₀ ^ (4 * k) < C₀ / z₀ ^ (4 * k) :=
        div_lt_div_of_pos_right hC₀_gt (pow_pos z₀_pos (4 * k))
      linarith [show (5 / 4 : ℝ) / z₀ ^ (4 * k) - (1 / 4 : ℝ) / z₀ ^ (4 * k) =
        1 / z₀ ^ (4 * k) by ring]
    have hr_le : (1 / 25 : ℝ) ^ k ≤ 1 / z₀ ^ (4 * k) := by
      rw [one_div_pow, pow_mul]
      exact one_div_le_one_div_of_le (pow_pos (pow_pos z₀_pos 4) k)
        (pow_le_pow_left₀ (pow_nonneg z₀_pos.le 4) z₀_pow_four_lt_twenty_five.le k)
    exact hr_le.trans hlow

/-- **Strict positivity of `beamMu`**: $\mu_k > 0$ for all $k \in \mathbb{N}$. -/
theorem beamMu_pos (k : ℕ) : 0 < beamMu k :=
  lt_of_lt_of_le (pow_pos (by norm_num) k) (beamMu_ge_inv_twenty_five_pow k)

/-- **Exponential lower bound for `beamMu`**: there exist constants $c > 0$ and $r > 0$
(specifically $c = 1$ and $r = \frac{1}{25} < \frac{4}{\pi^4}$) such that
$c \cdot r^k \le \mu_k$ for all $k \in \mathbb{N}$. -/
theorem beamMu_lower_bound : ∃ c > 0, ∃ r > 0, ∀ k : ℕ, c * r ^ k ≤ beamMu k :=
  ⟨1, one_pos, 1 / 25, by norm_num, fun k => by simpa using beamMu_ge_inv_twenty_five_pow k⟩

end Papers.arxiv_1810_13276
