module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, "Analyzing stability of a
   delay differential equation involving two delays", arXiv:1806.07958 (v1),
   https://arxiv.org/abs/1806.07958, DOI: https://doi.org/10.1007/s12043-019-1783-6. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_07958.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Stability and Critical Delay Curves for Two-Delay Fractional Differential Equations

Formalizes Section 3 of Sachin Bhalekar, *Analyzing stability of a delay differential equation
involving two delays* (`arXiv:1806.07958v1`, *Pramana - J. Phys.* 93, 24, 2019).

## Main declarations

- `Papers.arxiv_1806_07958.IsTwoDelayGDDESol`: solution predicate for the generalized two-delay
  Caputo fractional differential equation $D^\alpha x(t) = g(x(t - \tau_1), x(t - \tau_2))$
  (Eq. (5)).
- `Papers.arxiv_1806_07958.IsEquilibrium`: equilibrium condition $g(x^*, x^*) = 0$ (Eq. (6)).
- `Papers.arxiv_1806_07958.IsLinearizedTwoDelaySol`: linearized two-delay equation
  $D^\alpha \xi(t) = a \xi(t - \tau_1) + b \xi(t - \tau_2)$ (Eq. (7)).
- `Papers.arxiv_1806_07958.charPoly` and `Papers.arxiv_1806_07958.IsCharRoot`: characteristic
  equation $\lambda^\alpha = a e^{-\lambda \tau_1} + b e^{-\lambda \tau_2}$ (Eq. (8)).
- `Papers.arxiv_1806_07958.zero_delay_asymptotically_stable`: asymptotic stability criterion
  $a + b < 0$ at $\tau_1 = \tau_2 = 0$ (Eqs. (9)–(10)).
- `Papers.arxiv_1806_07958.imag_charRoot_iff_trig_system`: trigonometric system (Eqs. (11)–(13))
  characterizing purely imaginary roots $\lambda = i v$ ($v > 0$).
- `Papers.arxiv_1806_07958.elim_tau2_eq` and `Papers.arxiv_1806_07958.elim_tau1_eq`:
  single-delay elimination identities (Eq. (14)).
- `Papers.arxiv_1806_07958.criticalTau1` and `Papers.arxiv_1806_07958.criticalTau2`:
  parametric critical delay curves $\tau_1(v)$ (Eq. (15)) and $\tau_2(v)$ (Eq. (16)).

## Source correspondence

- Section 3, Eqs. (5)–(16) of `arXiv:1806.07958v1`.
-/

public section

namespace Papers.arxiv_1806_07958

open MeasureTheory Set

/-- Solution predicate for the generalized two-delay fractional differential equation
$D^\alpha x(t) = g(x(t - \tau_1), x(t - \tau_2))$ (Eq. (5)) for all $t > 0$, with Caputo
order $\alpha \in (0, 1]$ and delays $\tau_1, \tau_2 \ge 0$. -/
@[expose] def IsTwoDelayGDDESol (α : ℝ) (g : ℝ → ℝ → ℝ) (τ₁ τ₂ : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ τ₁ ∧ 0 ≤ τ₂ ∧
    ∀ t > 0, caputoDerivOrderM 1 α x t = g (x (t - τ₁)) (x (t - τ₂))

/-- Bounded-interval solution predicate for the generalized two-delay fractional differential
equation $D^\alpha x(t) = g(x(t - \tau_1), x(t - \tau_2))$ on $(0, T)$. -/
@[expose] def IsTwoDelayGDDESolOn (α : ℝ) (g : ℝ → ℝ → ℝ) (τ₁ τ₂ T : ℝ) (x : ℝ → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ τ₁ ∧ 0 ≤ τ₂ ∧ 0 < T ∧
    ∀ t ∈ Ioo 0 T, caputoDerivOrderM 1 α x t = g (x (t - τ₁)) (x (t - τ₂))

/-- A global solution on $(0, \infty)$ restricts to a solution on $(0, T)$ for any $T > 0$. -/
theorem IsTwoDelayGDDESol.toOn {α : ℝ} {g : ℝ → ℝ → ℝ} {τ₁ τ₂ T : ℝ} {x : ℝ → ℝ}
    (hx : IsTwoDelayGDDESol α g τ₁ τ₂ x) (hT : 0 < T) :
    IsTwoDelayGDDESolOn α g τ₁ τ₂ T x :=
  ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hT, fun t ht ↦ hx.2.2.2.2 t ht.1⟩

/-- Equilibrium condition (Eq. (6)): $x^* \in \mathbb{R}$ is an equilibrium point of
$D^\alpha x(t) = g(x(t - \tau_1), x(t - \tau_2))$ if $g(x^*, x^*) = 0$. -/
@[expose] def IsEquilibrium (g : ℝ → ℝ → ℝ) (xStar : ℝ) : Prop :=
  g xStar xStar = 0

/-- Unfolding lemma for `IsEquilibrium`. -/
lemma isEquilibrium_def (g : ℝ → ℝ → ℝ) (xStar : ℝ) :
    IsEquilibrium g xStar = (g xStar xStar = 0) :=
  rfl

/-- Characterization of equilibrium points (Eq. (6)). -/
@[simp, grind =]
theorem isEquilibrium_iff {g : ℝ → ℝ → ℝ} {xStar : ℝ} :
    IsEquilibrium g xStar ↔ g xStar xStar = 0 :=
  Iff.rfl

/-- A constant function $x(t) \equiv x^*$ is a solution of Eq. (5) on $(0, \infty)$ if and
only if $x^*$ is an equilibrium point $g(x^*, x^*) = 0$ (Eq. (6)). -/
theorem const_isTwoDelayGDDESol_iff {α : ℝ} {g : ℝ → ℝ → ℝ} {τ₁ τ₂ xStar : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    IsTwoDelayGDDESol α g τ₁ τ₂ (fun _ ↦ xStar) ↔ IsEquilibrium g xStar := by
  have hcap : ∀ t : ℝ, caputoDerivOrderM 1 α (fun _ ↦ xStar) t = 0 := by
    intro t
    rcases eq_or_lt_of_le hα1 with rfl | hlt
    · rw [← Nat.cast_one (R := ℝ), caputoDerivOrderM_self, iteratedDeriv_one]
      simp
    · rw [caputoDerivOrderM_one_of_lt_one hlt, caputoDeriv_const]
  constructor
  · intro hx
    have h1 := hx.2.2.2.2 1 zero_lt_one
    rw [hcap 1] at h1
    exact h1.symm
  · intro heq
    refine ⟨hα0, hα1, hτ₁, hτ₂, fun t _ ↦ ?_⟩
    rw [hcap t, heq]

/-- First partial derivative $a = \partial_1 g(x^*, x^*)$ at an equilibrium $x^*$. -/
noncomputable def linearCoeffA (g : ℝ → ℝ → ℝ) (xStar : ℝ) : ℝ :=
  deriv (fun u ↦ g u xStar) xStar

/-- Second partial derivative $b = \partial_2 g(x^*, x^*)$ at an equilibrium $x^*$. -/
noncomputable def linearCoeffB (g : ℝ → ℝ → ℝ) (xStar : ℝ) : ℝ :=
  deriv (fun v ↦ g xStar v) xStar

/-- Solution predicate for the linearized two-delay fractional differential equation
$D^\alpha \xi(t) = a \xi(t - \tau_1) + b \xi(t - \tau_2)$ (Eq. (7)). -/
@[expose] def IsLinearizedTwoDelaySol (α a b τ₁ τ₂ : ℝ) (ξ : ℝ → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ τ₁ ∧ 0 ≤ τ₂ ∧
    ∀ t > 0, caputoDerivOrderM 1 α ξ t = a * ξ (t - τ₁) + b * ξ (t - τ₂)

/-- Characteristic function $\lambda^\alpha - a e^{-\lambda \tau_1} - b e^{-\lambda \tau_2}$
associated with Eq. (8). -/
noncomputable def charPoly (α a b τ₁ τ₂ : ℝ) (lam : ℂ) : ℂ :=
  lam ^ (α : ℂ) - (a : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) -
    (b : ℂ) * Complex.exp (-lam * (τ₂ : ℂ))

/-- Characteristic root predicate (Eq. (8)):
$\lambda^\alpha = a \exp(-\lambda \tau_1) + b \exp(-\lambda \tau_2)$. -/
@[expose] def IsCharRoot (α a b τ₁ τ₂ : ℝ) (lam : ℂ) : Prop :=
  charPoly α a b τ₁ τ₂ lam = 0

/-- Equivalence between `IsCharRoot` and the exponential characteristic equation (Eq. (8)). -/
@[simp, grind =]
theorem isCharRoot_iff {α a b τ₁ τ₂ : ℝ} {lam : ℂ} :
    IsCharRoot α a b τ₁ τ₂ lam ↔
      lam ^ (α : ℂ) = (a : ℂ) * Complex.exp (-lam * (τ₁ : ℂ)) +
        (b : ℂ) * Complex.exp (-lam * (τ₂ : ℂ)) := by
  unfold IsCharRoot charPoly
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- Exponential mode verification at $\alpha = 1$: the complex exponential $\xi(t) = e^{\lambda t}$
satisfies $\dot{\xi}(t) = a \xi(t - \tau_1) + b \xi(t - \tau_2)$ for all $t \in \mathbb{R}$ if and
only if $\lambda$ is a root of the characteristic equation (Eq. (8)). -/
theorem exp_mode_iff_isCharRoot_one {a b τ₁ τ₂ : ℝ} {lam : ℂ} :
    (∀ t : ℝ, deriv (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ))) t =
      (a : ℂ) * Complex.exp (lam * ((t - τ₁ : ℝ) : ℂ)) +
        (b : ℂ) * Complex.exp (lam * ((t - τ₂ : ℝ) : ℂ))) ↔
      IsCharRoot 1 a b τ₁ τ₂ lam := by
  have hderiv : ∀ t : ℝ, deriv (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ))) t =
      lam * Complex.exp (lam * (t : ℂ)) := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using hd1.const_mul lam
    have hd3 := Complex.hasDerivAt_exp (lam * (t : ℂ))
    have hcomp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)))
        (Complex.exp (lam * (t : ℂ)) * lam) t := hd3.comp t hd2
    rw [hcomp.deriv, mul_comm]
  simp_rw [hderiv]
  rw [isCharRoot_iff]
  simp only [Complex.ofReal_one, Complex.cpow_one, Complex.ofReal_sub]
  constructor
  · intro h
    have h0 := h 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub,
      mul_neg] at h0
    simpa only [neg_mul] using h0
  · intro hroot t
    have hexp1 : Complex.exp (lam * ((t : ℂ) - (τ₁ : ℂ))) =
        Complex.exp (-lam * (τ₁ : ℂ)) * Complex.exp (lam * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hexp2 : Complex.exp (lam * ((t : ℂ) - (τ₂ : ℂ))) =
        Complex.exp (-lam * (τ₂ : ℂ)) * Complex.exp (lam * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp1, hexp2]
    nth_rw 1 [hroot]
    ring

/-- Spectral asymptotic stability (Eq. (9)): all roots $\lambda \in \mathbb{C}$ of the
characteristic equation (Eq. (8)) lie in the open left half-plane
$\mathrm{Re}(\lambda) < 0$. -/
@[expose] def IsAsymptoticallyStableSpectrum (α a b τ₁ τ₂ : ℝ) : Prop :=
  ∀ lam : ℂ, IsCharRoot α a b τ₁ τ₂ lam → lam.re < 0

/-- Zero-delay asymptotic stability criterion (Eq. (10)): for Caputo order $\alpha \in (0, 1]$
and $\tau_1 = \tau_2 = 0$, if $a + b < 0$ then every characteristic root $\lambda \in \mathbb{C}$
satisfies $\mathrm{Re}(\lambda) < 0$. -/
theorem zero_delay_asymptotically_stable {α a b : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hab : a + b < 0) : IsAsymptoticallyStableSpectrum α a b 0 0 := by
  intro lam hroot
  rw [isCharRoot_iff] at hroot
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    ← Complex.ofReal_add] at hroot
  have hlam_ne : lam ≠ 0 := by
    rintro rfl
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (ne_of_gt hα0))] at hroot
    have hre := congr_arg Complex.re hroot
    simp only [Complex.zero_re, Complex.ofReal_re] at hre
    linarith
  rcases eq_or_lt_of_le hα1 with rfl | hαlt
  · rw [Complex.ofReal_one, Complex.cpow_one] at hroot
    rw [hroot, Complex.ofReal_re]
    exact hab
  · exfalso
    rw [Complex.cpow_def_of_ne_zero hlam_ne] at hroot
    let w : ℂ := Complex.log lam * (α : ℂ)
    have hw_im : w.im = Complex.arg lam * α := by
      simp [w, Complex.mul_im, Complex.log_im]
    have harg_lo : -Real.pi < Complex.arg lam := Complex.neg_pi_lt_arg lam
    have harg_hi : Complex.arg lam ≤ Real.pi := Complex.arg_le_pi lam
    have hw_im_lo : -Real.pi < w.im := by
      rw [hw_im]
      nlinarith [Real.pi_pos]
    have hw_im_hi : w.im < Real.pi := by
      rw [hw_im]
      nlinarith [Real.pi_pos]
    have him : (Complex.exp w).im = 0 := by
      have h := congr_arg Complex.im hroot
      simpa [w] using h
    rw [Complex.exp_im] at him
    have hsin : Real.sin w.im = 0 :=
      (mul_eq_zero.mp him).resolve_left (ne_of_gt (Real.exp_pos w.re))
    have hw_im_zero : w.im = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact absurd (Real.sin_neg_of_neg_of_neg_pi_lt hneg hw_im_lo) (by simp [hsin])
      · exact absurd (Real.sin_pos_of_pos_of_lt_pi hpos hw_im_hi) (by simp [hsin])
    have hre : (Complex.exp w).re = a + b := by
      have h := congr_arg Complex.re hroot
      simpa [w] using h
    rw [Complex.exp_re, hw_im_zero, Real.cos_zero, mul_one] at hre
    linarith [Real.exp_pos w.re]

/-- Sharpness of the zero-delay stability condition (Eq. (10)): for $\alpha \in (0, 1]$, if
$a + b \ge 0$ then the zero-delay characteristic equation possesses a root with
$\mathrm{Re}(\lambda) \ge 0$. -/
theorem zero_delay_not_asymptotically_stable_of_nonneg {α a b : ℝ} (hα0 : 0 < α)
    (hab : 0 ≤ a + b) : ¬ IsAsymptoticallyStableSpectrum α a b 0 0 := by
  intro hstab
  rcases eq_or_lt_of_le hab with heq | hpos
  · have hroot : IsCharRoot α a b 0 0 0 := by
      rw [isCharRoot_iff]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        ← Complex.ofReal_add, ← heq]
      exact Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (ne_of_gt hα0))
    have hlt := hstab 0 hroot
    simp at hlt
  · let r : ℝ := (a + b) ^ (1 / α)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hpos (1 / α)
    have hroot : IsCharRoot α a b 0 0 (r : ℂ) := by
      rw [isCharRoot_iff]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
        ← Complex.ofReal_add, ← Complex.ofReal_cpow (le_of_lt hr_pos)]
      congr 1
      dsimp only [r]
      rw [← Real.rpow_mul (le_of_lt hpos), one_div_mul_cancel (ne_of_gt hα0), Real.rpow_one]
    have hlt := hstab (r : ℂ) hroot
    simp only [Complex.ofReal_re] at hlt
    linarith

/-- Principal power of a purely imaginary frequency: for $\alpha \in \mathbb{R}$ and $v > 0$,
$(i v)^\alpha = v^\alpha \left(\cos\frac{\alpha\pi}{2} + i \sin\frac{\alpha\pi}{2}\right)$. -/
theorem imag_cpow_of_pos {α v : ℝ} (hv : 0 < v) :
    (Complex.I * (v : ℂ)) ^ (α : ℂ) =
      ((v ^ α : ℝ) : ℂ) *
        ((Real.cos (α * Real.pi / 2) : ℂ) + Complex.I * (Real.sin (α * Real.pi / 2) : ℂ)) := by
  have hiv_ne : Complex.I * (v : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hv))
  have hnorm : ‖Complex.I * (v : ℂ)‖ = v := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv)]
  have harg : Complex.arg (Complex.I * (v : ℂ)) = Real.pi / 2 := by
    rw [mul_comm, Complex.arg_real_mul _ hv, Complex.arg_I]
  have hlog : Complex.log (Complex.I * (v : ℂ)) =
      (Real.log v : ℂ) + (Real.pi / 2 : ℝ) * Complex.I := by
    rw [Complex.ext_iff]
    simp [Complex.log_re, Complex.log_im, harg]
  rw [Complex.cpow_def_of_ne_zero hiv_ne, hlog, add_mul, Complex.exp_add,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hv]
  congr 1
  have hphase : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I * (α : ℂ) =
      ((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hphase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

/-- Purely imaginary characteristic root equivalence (Eqs. (11)–(13)): for $v > 0$,
$\lambda = i v$ satisfies Eq. (8) if and only if
$$v^\alpha \cos\frac{\alpha\pi}{2} - a \cos(v \tau_1) = b \cos(v \tau_2), \qquad
  v^\alpha \sin\frac{\alpha\pi}{2} + a \sin(v \tau_1) = -b \sin(v \tau_2).$$ -/
theorem imag_charRoot_iff_trig_system {α a b τ₁ τ₂ v : ℝ} (hv : 0 < v) :
    IsCharRoot α a b τ₁ τ₂ (Complex.I * (v : ℂ)) ↔
      v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁) = b * Real.cos (v * τ₂) ∧
      v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁) = -b * Real.sin (v * τ₂) := by
  rw [isCharRoot_iff, imag_cpow_of_pos hv]
  have hexp1 : Complex.exp (-(Complex.I * (v : ℂ)) * (τ₁ : ℂ)) =
      (Real.cos (v * τ₁) : ℂ) - Complex.I * (Real.sin (v * τ₁) : ℂ) := by
    have harg : -(Complex.I * (v : ℂ)) * (τ₁ : ℂ) = (-(v * τ₁ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hexp2 : Complex.exp (-(Complex.I * (v : ℂ)) * (τ₂ : ℂ)) =
      (Real.cos (v * τ₂) : ℂ) - Complex.I * (Real.sin (v * τ₂) : ℂ) := by
    have harg : -(Complex.I * (v : ℂ)) * (τ₂ : ℂ) = (-(v * τ₂ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hexp1, hexp2, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- Elimination of $\tau_2$ from Eqs. (12)–(13) (giving Eq. (14)): squaring and adding gives
$v^{2\alpha} + a^2 - 2 a v^\alpha \cos(\frac{\alpha\pi}{2} + v \tau_1) = b^2$. -/
theorem elim_tau2_eq {α a b τ₁ τ₂ v : ℝ} (hv : 0 < v)
    (h1 : v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁) = b * Real.cos (v * τ₂))
    (h2 : v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁) = -b * Real.sin (v * τ₂)) :
    v ^ (2 * α) + a ^ 2 - 2 * a * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₁) = b ^ 2 := by
  have hsq : (v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) ^ 2 +
      (v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁)) ^ 2 =
      (b * Real.cos (v * τ₂)) ^ 2 + (-b * Real.sin (v * τ₂)) ^ 2 := by
    rw [h1, h2]
  have hvp : (v ^ α) ^ 2 = v ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hv)]
    ring_nf
  have hlhs : (v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) ^ 2 +
      (v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁)) ^ 2 =
      v ^ (2 * α) + a ^ 2 - 2 * a * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₁) := by
    rw [Real.cos_add]
    have htrig1 := Real.cos_sq_add_sin_sq (α * Real.pi / 2)
    have htrig2 := Real.cos_sq_add_sin_sq (v * τ₁)
    calc (v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) ^ 2 +
          (v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁)) ^ 2
        = (v ^ α) ^ 2 * (Real.cos (α * Real.pi / 2) ^ 2 + Real.sin (α * Real.pi / 2) ^ 2) +
            a ^ 2 * (Real.cos (v * τ₁) ^ 2 + Real.sin (v * τ₁) ^ 2) -
            2 * a * v ^ α *
              (Real.cos (α * Real.pi / 2) * Real.cos (v * τ₁) -
                Real.sin (α * Real.pi / 2) * Real.sin (v * τ₁)) := by ring
      _ = v ^ (2 * α) + a ^ 2 -
            2 * a * v ^ α *
              (Real.cos (α * Real.pi / 2) * Real.cos (v * τ₁) -
                Real.sin (α * Real.pi / 2) * Real.sin (v * τ₁)) := by
            rw [htrig1, htrig2, hvp]
            ring
  have hrhs : (b * Real.cos (v * τ₂)) ^ 2 + (-b * Real.sin (v * τ₂)) ^ 2 = b ^ 2 := by
    have htrig := Real.cos_sq_add_sin_sq (v * τ₂)
    calc (b * Real.cos (v * τ₂)) ^ 2 + (-b * Real.sin (v * τ₂)) ^ 2
        = b ^ 2 * (Real.cos (v * τ₂) ^ 2 + Real.sin (v * τ₂) ^ 2) := by ring
      _ = b ^ 2 := by rw [htrig]; ring
  linarith

/-- Symmetric elimination of $\tau_1$ from Eqs. (12)–(13):
$v^{2\alpha} + b^2 - 2 b v^\alpha \cos(\frac{\alpha\pi}{2} + v \tau_2) = a^2$. -/
theorem elim_tau1_eq {α a b τ₁ τ₂ v : ℝ} (hv : 0 < v)
    (h1 : v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁) = b * Real.cos (v * τ₂))
    (h2 : v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁) = -b * Real.sin (v * τ₂)) :
    v ^ (2 * α) + b ^ 2 - 2 * b * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₂) = a ^ 2 := by
  refine elim_tau2_eq (a := b) (b := a) (τ₁ := τ₂) (τ₂ := τ₁) hv ?_ ?_ <;> linarith

/-- Parametric critical delay expression $\tau_1(v)$ (Eq. (15)):
$$\tau_1(v) = \frac{1}{v}\left(-\frac{\alpha\pi}{2} +
  \arccos\!\left[\frac{v^{2\alpha} + a^2 - b^2}{2 a v^\alpha}\right]\right).$$ -/
noncomputable def criticalTau1 (α a b v : ℝ) : ℝ :=
  (1 / v) * (-(α * Real.pi / 2) + Real.arccos ((v ^ (2 * α) + a ^ 2 - b ^ 2) / (2 * a * v ^ α)))

/-- Parametric critical delay expression $\tau_2(v)$ (Eq. (16)):
$$\tau_2(v) = \frac{1}{v}\left(-\frac{\alpha\pi}{2} +
  \arccos\!\left[\frac{v^{2\alpha} - a^2 + b^2}{2 b v^\alpha}\right]\right).$$ -/
noncomputable def criticalTau2 (α a b v : ℝ) : ℝ :=
  (1 / v) * (-(α * Real.pi / 2) + Real.arccos ((v ^ (2 * α) - a ^ 2 + b ^ 2) / (2 * b * v ^ α)))

/-- `criticalTau1` satisfies the $\tau_2$-eliminated characteristic modulus equation whenever
$v > 0$, $a \ne 0$, and the $\arccos$ argument lies in $[-1, 1]$. -/
theorem criticalTau1_satisfies_elim {α a b v : ℝ} (hv : 0 < v) (ha : a ≠ 0)
    (hlo : -1 ≤ (v ^ (2 * α) + a ^ 2 - b ^ 2) / (2 * a * v ^ α))
    (hhi : (v ^ (2 * α) + a ^ 2 - b ^ 2) / (2 * a * v ^ α) ≤ 1) :
    v ^ (2 * α) + a ^ 2 -
      2 * a * v ^ α * Real.cos (α * Real.pi / 2 + v * criticalTau1 α a b v) = b ^ 2 := by
  have hvα_ne : v ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv α)
  have hang : α * Real.pi / 2 + v * criticalTau1 α a b v =
      Real.arccos ((v ^ (2 * α) + a ^ 2 - b ^ 2) / (2 * a * v ^ α)) := by
    unfold criticalTau1
    field_simp [ne_of_gt hv]
    ring
  rw [hang, Real.cos_arccos hlo hhi]
  field_simp [ha, hvα_ne]
  ring

/-- `criticalTau2` satisfies the $\tau_1$-eliminated characteristic modulus equation whenever
$v > 0$, $b \ne 0$, and the $\arccos$ argument lies in $[-1, 1]$. -/
theorem criticalTau2_satisfies_elim {α a b v : ℝ} (hv : 0 < v) (hb : b ≠ 0)
    (hlo : -1 ≤ (v ^ (2 * α) - a ^ 2 + b ^ 2) / (2 * b * v ^ α))
    (hhi : (v ^ (2 * α) - a ^ 2 + b ^ 2) / (2 * b * v ^ α) ≤ 1) :
    v ^ (2 * α) + b ^ 2 -
      2 * b * v ^ α * Real.cos (α * Real.pi / 2 + v * criticalTau2 α a b v) = a ^ 2 := by
  have h := criticalTau1_satisfies_elim (α := α) (a := b) (b := a) (v := v) hv hb
    (by convert hlo using 2; ring) (by convert hhi using 2; ring)
  unfold criticalTau2 criticalTau1 at *
  convert h using 4
  ring_nf

/-- Principal-branch uniqueness for Eq. (15): if $\tau_1$ satisfies the elimination
equation with $\frac{\alpha\pi}{2} + v \tau_1 \in [0, \pi]$, then
$\tau_1 = \mathrm{criticalTau1}$. -/
theorem eq_criticalTau1_of_elim {α a b τ₁ v : ℝ} (hv : 0 < v) (ha : a ≠ 0)
    (hang_lo : 0 ≤ α * Real.pi / 2 + v * τ₁) (hang_hi : α * Real.pi / 2 + v * τ₁ ≤ Real.pi)
    (helim : v ^ (2 * α) + a ^ 2 - 2 * a * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₁) = b ^ 2) :
    τ₁ = criticalTau1 α a b v := by
  have hvα_ne : v ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hv α)
  have hcos : Real.cos (α * Real.pi / 2 + v * τ₁) =
      (v ^ (2 * α) + a ^ 2 - b ^ 2) / (2 * a * v ^ α) := by
    have hmul : 2 * a * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₁) =
        v ^ (2 * α) + a ^ 2 - b ^ 2 := by linarith
    rw [← hmul]
    field_simp [ha, hvα_ne]
  have harccos : α * Real.pi / 2 + v * τ₁ =
      Real.arccos ((v ^ (2 * α) + a ^ 2 - b ^ 2) / (2 * a * v ^ α)) := by
    rw [← hcos, Real.arccos_cos hang_lo hang_hi]
  unfold criticalTau1
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have h2α : α * 2 = 2 * α := mul_comm α 2
  field_simp [hv_ne]
  rw [h2α]
  linarith

/-- Principal-branch uniqueness for Eq. (16): if $\tau_2$ satisfies the elimination
equation with $\frac{\alpha\pi}{2} + v \tau_2 \in [0, \pi]$, then
$\tau_2 = \mathrm{criticalTau2}$. -/
theorem eq_criticalTau2_of_elim {α a b τ₂ v : ℝ} (hv : 0 < v) (hb : b ≠ 0)
    (hang_lo : 0 ≤ α * Real.pi / 2 + v * τ₂) (hang_hi : α * Real.pi / 2 + v * τ₂ ≤ Real.pi)
    (helim : v ^ (2 * α) + b ^ 2 - 2 * b * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₂) = a ^ 2) :
    τ₂ = criticalTau2 α a b v := by
  have h := eq_criticalTau1_of_elim (α := α) (a := b) (b := a) (τ₁ := τ₂) (v := v) hv hb
    hang_lo hang_hi helim
  unfold criticalTau2 criticalTau1 at *
  convert h using 4
  ring_nf

/-- Existence of a coupled delay $\tau_2 > 0$ on the critical curve: for any $v > 0$, $a \ne 0$,
$b \ne 0$, and $\tau_1 \in \mathbb{R}$ satisfying the elimination equation
$v^{2\alpha} + a^2 - 2 a v^\alpha \cos(\frac{\alpha\pi}{2} + v \tau_1) = b^2$, there exists
$\tau_2 > 0$ such that $\lambda = i v$ is an exact characteristic root (Eq. (8)). -/
theorem exists_pos_delay_charRoot_of_elim {α a b τ₁ v : ℝ} (hv : 0 < v) (hb : b ≠ 0)
    (helim : v ^ (2 * α) + a ^ 2 - 2 * a * v ^ α * Real.cos (α * Real.pi / 2 + v * τ₁) = b ^ 2) :
    ∃ τ₂ > 0, IsCharRoot α a b τ₁ τ₂ (Complex.I * (v : ℂ)) := by
  let x : ℝ := (v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) / b
  let y : ℝ := -(v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁)) / b
  have hvp : (v ^ α) ^ 2 = v ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hv)]
    ring_nf
  have hunit : x ^ 2 + y ^ 2 = 1 := by
    dsimp only [x, y]
    have hnum : (v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) ^ 2 +
        (-(v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁))) ^ 2 = b ^ 2 := by
      have htrig1 := Real.cos_sq_add_sin_sq (α * Real.pi / 2)
      have htrig2 := Real.cos_sq_add_sin_sq (v * τ₁)
      rw [Real.cos_add] at helim
      calc (v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) ^ 2 +
            (-(v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁))) ^ 2
          = (v ^ α) ^ 2 * (Real.cos (α * Real.pi / 2) ^ 2 + Real.sin (α * Real.pi / 2) ^ 2) +
              a ^ 2 * (Real.cos (v * τ₁) ^ 2 + Real.sin (v * τ₁) ^ 2) -
              2 * a * v ^ α *
                (Real.cos (α * Real.pi / 2) * Real.cos (v * τ₁) -
                  Real.sin (α * Real.pi / 2) * Real.sin (v * τ₁)) := by ring
        _ = v ^ (2 * α) + a ^ 2 -
              2 * a * v ^ α *
                (Real.cos (α * Real.pi / 2) * Real.cos (v * τ₁) -
                  Real.sin (α * Real.pi / 2) * Real.sin (v * τ₁)) := by
              rw [htrig1, htrig2, hvp]; ring
        _ = b ^ 2 := helim
    calc ((v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) / b) ^ 2 +
          (-(v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁)) / b) ^ 2
        = ((v ^ α * Real.cos (α * Real.pi / 2) - a * Real.cos (v * τ₁)) ^ 2 +
            (-(v ^ α * Real.sin (α * Real.pi / 2) + a * Real.sin (v * τ₁))) ^ 2) / b ^ 2 := by ring
      _ = b ^ 2 / b ^ 2 := by rw [hnum]
      _ = 1 := div_self (pow_ne_zero 2 hb)
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hznorm : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg z) zero_le_one, one_pow, Complex.sq_norm, Complex.normSq_apply]
    simpa [z, sq] using hunit
  have hzne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hznorm
    norm_num at hznorm
  let θ : ℝ := Complex.arg z + 2 * Real.pi
  have hθ_pos : 0 < θ := by
    dsimp only [θ]
    linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  refine ⟨θ / v, div_pos hθ_pos hv, ?_⟩
  rw [imag_charRoot_iff_trig_system hv]
  have hvθ : v * (θ / v) = θ := mul_div_cancel₀ θ (ne_of_gt hv)
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rw [hznorm, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at hpolar
  have hcos_arg : Real.cos (Complex.arg z) = x := by
    have h := congr_arg Complex.re hpolar
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h
  have hsin_arg : Real.sin (Complex.arg z) = y := by
    have h := congr_arg Complex.im hpolar
    simpa [z, Complex.cos_ofReal_re, Complex.sin_ofReal_re] using h
  have hcos_θ : Real.cos θ = x := by
    dsimp only [θ]
    rw [Real.cos_add_two_pi, hcos_arg]
  have hsin_θ : Real.sin θ = y := by
    dsimp only [θ]
    rw [Real.sin_add_two_pi, hsin_arg]
  rw [hvθ, hcos_θ, hsin_θ]
  dsimp only [x, y]
  refine ⟨?_, ?_⟩
  · field_simp [hb]
  · field_simp [hb]

end Papers.arxiv_1806_07958
