module

/- Source paper attribution (adapted work):
   Authors: Dimitrios S. Karas, Alexandros-Apostolos A. Boulogeorgos,
     George K. Karagiannidis, Arumugam Nallanathan
   Title: "Physical Layer Security in the Presence of Interference"
   Source: arXiv:1803.09090 (v1), https://arxiv.org/abs/1803.09090
     IEEE Wireless Communications Letters, vol. 6, no. 6, Dec. 2017,
     DOI: 10.1109/LWC.2017.2743716
   Copyright: Copyright (c) 2017 Dimitrios S. Karas, Alexandros-Apostolos A. Boulogeorgos,
     George K. Karagiannidis, Arumugam Nallanathan.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
     https://creativecommons.org/licenses/by/4.0/
     https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Adaptation: This Lean 4 module is an AI-generated formalization adapted from the
     source paper above.
   Non-endorsement: The original authors and licensors do not endorse this adaptation. -/

public import Papers.arxiv_1803_09090.SecrecyOutage

/-!
# Section IV Numerical Scenarios, Monotonicity, Asymptotics, and Intended-Domain Non-Vacuity

This module formalizes Section IV (*"Numerical Results and Discussion"*,
`manuscript.tex` lines 211–267) of Dimitrios S. Karas,
Alexandros-Apostolos A. Boulogeorgos, George K. Karagiannidis, and Arumugam Nallanathan,
*"Physical Layer Security in the Presence of Interference"* (`arXiv:1803.09090v1`), and
verifies joint intended-domain non-vacuity of Section III Theorem 1 on a canonical product
probability space for the concrete multi-interferer wireless geometries studied in Figures 1–5:

1. **Monotonicity and Comparative Statics (Figures 1–5 discussion, lines 233–267)**:
   - `monotone_secrecyOutageProb_rate`, `monotoneOn_secrecyOutageIntegral_rate`: SOP increases with
     the target secrecy rate $r_s$.
   - `secrecyOutageIntegral_ge_one_sub_exp`, `secrecyOutageIntegral_le_one`,
     `tendsto_secrecyOutageIntegral_rate_atTop`: explicit sandwich bound
     $1 - \exp(-(2^{r_s} - 1)/\tilde{\gamma}_B) \le P_o(r_s) \le 1$ and high-rate limit
     $\lim_{r_s \to +\infty} P_o(r_s) = 1$.
   - `antitoneOn_signalPowerCDF_energy`, `antitoneOn_sinrCDF_energy`: desired-signal power and SINR
     CDFs decrease as Alice's transmit energy $E_s$ increases (stochastic dominance).
   - `antitoneOn_signalPowerReal_distance`, `secrecyOutageProb_le_of_eveSINR_le`: moving Eve
     further from Alice and closer to the interferers reduces $\gamma_E$, increases $C_B - C_E$,
     and reduces the SOP (Figure 4, line 264).
2. **High-Interference Asymptotic Collapse (Figure 3 discussion, line 261)**:
   - `tendsto_instantaneousSINR_interfererEnergy_atTop`,
     `tendsto_linkCapacity_interfererEnergy_atTop`,
     `tendsto_secrecyCapacity_interfererEnergy_atTop`: as common interferer transmit energy
     $E_{sI} \to +\infty$, $\gamma_{\mathcal{X}}(E_{sI}) \to 0$,
     $C_{\mathcal{X}}(E_{sI}) \to 0$, and $C_B(E_{sI}) - C_E(E_{sI}) \to 0$.
3. **Canonical Product Fading Space & Section IV Benchmark Instantiations (Figures 1–5)**:
   - `canonicalFadingMeasure`: canonical product probability measure
     $(\mathrm{Exp}((1 + d_B^\alpha)/E_s) \otimes \mathrm{Hypoexp}(b_{Bi}^{-1})) \otimes
     (\mathrm{Exp}((1 + d_E^\alpha)/E_s) \otimes \mathrm{Hypoexp}(b_{Ej}^{-1}))$ on
     $(\mathbb{R} \times \mathbb{R}) \times (\mathbb{R} \times \mathbb{R})$, with
     `secrecyOutageProb_canonicalFadingMeasure_eq_secrecyOutageClosedForm` instantiating all
     probabilistic hypotheses of Theorem 1 (`secrecyOutageProb_eq_secrecyOutageClosedForm`).
   - `defaultBobDistance` ($d_B = 2.5$), `defaultEveDistance` ($d_E = 25$),
     `defaultBobInterfererDist` ($![10, 20, 25]$), `defaultEveInterfererDist` ($![15, 10, 5]$):
     the 3-interferer benchmark geometry of Figures 1–3 (lines 215–216), with average distance
     comparison `defaultEveInterfererAvgDist_lt_defaultBobInterfererAvgDist` ($10 < 55/3$) and
     joint non-vacuity witness `theorem1_defaultThreeInterferer_benchmark`.
   - `collinearBobDistance` ($d_B = 1$), `collinearEveDistance` ($d_E = 10$),
     `collinearBobInterfererDist` ($14 - i$), `collinearEveInterfererDist` ($5 - i$):
     the collinear $M$-interferer geometry of Figure 5 (line 266), with joint non-vacuity witness
     `theorem1_collinearInterferer_benchmark`.
-/

@[expose] public section

namespace Papers.arxiv_1803_09090

open Filter MeasureTheory ProbabilityTheory Set
open Finset (univ sum_congr sum_nonneg mul_sum)
open scoped Topology

/-! ### Section IV Monotonicity in Target Rate, Transmit Energy, and Eve's Distance -/

/-- **Monotonicity of the SOP in the target secrecy rate $r_s$** (Section IV, `manuscript.tex`
lines 233, 237, 261, 264): on any finite measure space $(\Omega, \mathcal{F}, P)$ and for any SINR
random variables $\gamma_B, \gamma_E : \Omega \to \mathbb{R}$, the secrecy outage probability
$r_s \mapsto P_o(r_s)$ is monotone nondecreasing. -/
theorem monotone_secrecyOutageProb_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (γ_B γ_E : Ω → ℝ) :
    Monotone (secrecyOutageProb P γ_B γ_E) := by
  intro r₁ r₂ hr
  rw [secrecyOutageProb_apply, secrecyOutageProb_apply]
  exact measureReal_mono fun _ hω ↦ le_trans hω hr

/-- Pointwise monotonicity of `signalPowerCDF E_s d α` on $\mathbb{R}$ when $E_s > 0$ and
$1 + d^\alpha > 0$. -/
theorem monotone_signalPowerCDF {E_s d α : ℝ} (hEs : 0 < E_s) (hd : 0 < 1 + d ^ α) :
    Monotone (signalPowerCDF E_s d α) := by
  intro x₁ x₂ hx
  rw [signalPowerCDF_apply, signalPowerCDF_apply]
  have hc : 0 < (1 + d ^ α) / E_s := div_pos hd hEs
  exact sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1

/-- Nonnegativity of `signalPowerCDF E_s d α x` for $x \ge 0$, $E_s > 0$, and
$1 + d^\alpha > 0$. -/
theorem signalPowerCDF_nonneg {E_s d α x : ℝ}
    (hEs : 0 < E_s) (hd : 0 < 1 + d ^ α) (hx : 0 ≤ x) :
    0 ≤ signalPowerCDF E_s d α x := by
  have h0 : signalPowerCDF E_s d α 0 = 0 := by
    rw [signalPowerCDF_apply, mul_zero, neg_zero, Real.exp_zero, sub_self]
  rw [← h0]
  exact monotone_signalPowerCDF hEs hd hx

/-- Upper bound `signalPowerCDF E_s d α x ≤ 1` for all $x \in \mathbb{R}$. -/
theorem signalPowerCDF_le_one (E_s d α x : ℝ) :
    signalPowerCDF E_s d α x ≤ 1 := by
  rw [signalPowerCDF_apply]
  linarith [Real.exp_pos (-((1 + d ^ α) / E_s * x))]

private lemma integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi
    {M : ℕ} {E_s N_0 d α x : ℝ} {b : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α) (hb : ∀ i, 0 < b i) (hx : 0 ≤ x) :
    IntegrableOn
      (fun y : ℝ ↦ signalPowerCDF E_s d α (y * x) * interferencePlusNoisePDF N_0 b y)
      (Ioi N_0) := by
  refine (integrableOn_interferencePlusNoisePDF_Ioi N_0 hb).bdd_mul (c := 1)
    (Measurable.aestronglyMeasurable
      (by simp_rw [signalPowerCDF_apply]; fun_prop) |>.restrict)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : N_0 < y) ↦ ?_)
  have hyx : 0 ≤ y * x := mul_nonneg (hN0.trans hy).le hx
  rw [Real.norm_of_nonneg (signalPowerCDF_nonneg hEs hd hyx)]
  exact signalPowerCDF_le_one E_s d α (y * x)

/-- Monotonicity of `sinrCDF E_s N_0 d α b` on $[0, \infty)$ for $M \ge 1$, $E_s > 0$,
$N_0 > 0$, $1 + d^\alpha > 0$, and pairwise distinct $b_i > 0$. -/
theorem monotoneOn_sinrCDF_Ici {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d α : ℝ} {b : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) :
    MonotoneOn (sinrCDF E_s N_0 d α b) (Ici 0) := by
  intro x₁ (hx₁ : 0 ≤ x₁) x₂ (hx₂ : 0 ≤ x₂) hx
  rw [← integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hEs hd hb hinj hx₁,
    ← integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hEs hd hb hinj hx₂]
  refine setIntegral_mono_on
    (integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi hEs hN0 hd hb hx₁)
    (integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi hEs hN0 hd hb hx₂)
    measurableSet_Ioi fun y (hy : N_0 < y) ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (monotone_signalPowerCDF hEs hd (mul_le_mul_of_nonneg_left hx (hN0.trans hy).le))
    (interferencePlusNoisePDF_nonneg hb hinj hy)

/-- Lower bound on `sinrCDF E_s N_0 d α b x` for $x \ge 0$:
$$1 - \exp\left(-\frac{(1 + d^\alpha) N_0}{E_s} x\right) \le F_{\gamma_{\mathcal{X}}}(x) \le 1.$$ -/
theorem sinrCDF_ge_signalPowerCDF_mul_noise {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d α x : ℝ} {b : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (hx : 0 ≤ x) :
    signalPowerCDF E_s d α (N_0 * x) ≤ sinrCDF E_s N_0 d α b x := by
  rw [← integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hEs hd hb hinj hx]
  have h1 := integral_Ioi_interferencePlusNoisePDF_eq_one N_0 hb hinj
  calc signalPowerCDF E_s d α (N_0 * x)
    _ = signalPowerCDF E_s d α (N_0 * x) *
        ∫ y in Ioi N_0, interferencePlusNoisePDF N_0 b y := by rw [h1, mul_one]
    _ = ∫ y in Ioi N_0,
        signalPowerCDF E_s d α (N_0 * x) * interferencePlusNoisePDF N_0 b y := by
      rw [← integral_const_mul]
    _ ≤ ∫ y in Ioi N_0,
        signalPowerCDF E_s d α (y * x) * interferencePlusNoisePDF N_0 b y := by
      refine setIntegral_mono_on
        ((integrableOn_interferencePlusNoisePDF_Ioi N_0 hb).const_mul _)
        (integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi hEs hN0 hd hb hx)
        measurableSet_Ioi fun y (hy : N_0 < y) ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (monotone_signalPowerCDF hEs hd (mul_le_mul_of_nonneg_right hy.le hx))
        (interferencePlusNoisePDF_nonneg hb hinj hy)

/-- Upper bound `sinrCDF E_s N_0 d α b x ≤ 1` for $x \ge 0$. -/
theorem sinrCDF_le_one {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d α x : ℝ} {b : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α)
    (hb : ∀ i, 0 < b i) (hinj : Function.Injective b) (hx : 0 ≤ x) :
    sinrCDF E_s N_0 d α b x ≤ 1 := by
  rw [← integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hEs hd hb hinj hx,
    ← integral_Ioi_interferencePlusNoisePDF_eq_one N_0 hb hinj]
  refine setIntegral_mono_on
    (integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi hEs hN0 hd hb hx)
    (integrableOn_interferencePlusNoisePDF_Ioi N_0 hb)
    measurableSet_Ioi fun y (hy : N_0 < y) ↦ ?_
  simpa using mul_le_mul_of_nonneg_right (signalPowerCDF_le_one E_s d α (y * x))
    (interferencePlusNoisePDF_nonneg hb hinj hy)

/-- Nonnegativity of `shiftedSinrPDF E_s N_0 d_E α b_E y` for $y > 1$. -/
theorem shiftedSinrPDF_nonneg_of_gt_one {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_E α : ℝ} {b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdE : 0 < 1 + d_E ^ α)
    (hbE : ∀ j, 0 < b_E j) (hinjE : Function.Injective b_E) {y : ℝ} (hy : 1 < y) :
    0 ≤ shiftedSinrPDF E_s N_0 d_E α b_E y := by
  have hmono : MonotoneOn (shiftedSinrCDF E_s N_0 d_E α b_E) (Ici 1) := by
    intro u (hu : 1 ≤ u) v (hv : 1 ≤ v) huv
    rw [shiftedSinrCDF_apply, shiftedSinrCDF_apply]
    exact monotoneOn_sinrCDF_Ici hEs hN0 hdE hbE hinjE
      (show (0 : ℝ) ≤ u - 1 by linarith) (show (0 : ℝ) ≤ v - 1 by linarith) (by linarith)
  have hderiv := hasDerivAt_shiftedSinrCDF (N_0 := N_0) hEs.ne' fun j ↦
    (add_pos_of_pos_of_nonneg hEs
      (mul_nonneg (mul_nonneg hdE.le (hbE j).le) (sub_pos.mpr hy).le)).ne'
  refine ge_of_tendsto hderiv.tendsto_slope_zero_right
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hy1 : y ∈ Ici (1 : ℝ) := hy.le
  have hyt1 : y + t ∈ Ici (1 : ℝ) := show (1 : ℝ) ≤ y + t by linarith
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (hmono hy1 hyt1 (by linarith)))

private lemma integrableOn_shiftedSinrCDF_mul_shiftedSinrPDF_Ioi {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) :
    IntegrableOn
      (fun y : ℝ ↦
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y)
      (Ioi (1 : ℝ)) := by
  refine (integrableOn_shiftedSinrPDF_Ioi hEs hN0 hdE hbE).bdd_mul (c := 1)
    (Measurable.aestronglyMeasurable
      (by simp_rw [shiftedSinrCDF_apply, sinrCDF_apply]; fun_prop) |>.restrict)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_)
  have h2ge : 1 ≤ (2 : ℝ) ^ r_s := Real.one_le_rpow one_le_two hrs
  have hyx : 0 ≤ (2 : ℝ) ^ r_s * y - 1 := by nlinarith
  have hnn : 0 ≤ shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) := by
    rw [shiftedSinrCDF_apply]
    exact le_trans (signalPowerCDF_nonneg hEs hdB (mul_nonneg hN0.le hyx))
      (sinrCDF_ge_signalPowerCDF_mul_noise hEs hN0 hdB hbB hinjB hyx)
  rw [Real.norm_of_nonneg hnn, shiftedSinrCDF_apply]
  exact sinrCDF_le_one hEs hN0 hdB hbB hinjB hyx

/-- **Monotonicity of the integral SOP in $r_s \in [0, \infty)$** (Section IV, Figures 1–3):
as the target secrecy rate $r_s \ge 0$ increases,
$\int_1^\infty F_X(2^{r_s} y) f_Y(y)\,dy$ increases. -/
theorem monotoneOn_secrecyOutageIntegral_rate {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_B d_E α : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E) :
    MonotoneOn
      (fun r_s : ℝ ↦
        ∫ y in Ioi (1 : ℝ),
          shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
            shiftedSinrPDF E_s N_0 d_E α b_E y)
      (Ici 0) := by
  intro r₁ (hr₁ : 0 ≤ r₁) r₂ (hr₂ : 0 ≤ r₂) hr
  refine setIntegral_mono_on
    (integrableOn_shiftedSinrCDF_mul_shiftedSinrPDF_Ioi hEs hN0 hdB hdE hr₁ hbB hbE hinjB)
    (integrableOn_shiftedSinrCDF_mul_shiftedSinrPDF_Ioi hEs hN0 hdB hdE hr₂ hbB hbE hinjB)
    measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
  have h2_le : (2 : ℝ) ^ r₁ ≤ (2 : ℝ) ^ r₂ := Real.rpow_le_rpow_of_exponent_le one_le_two hr
  have h2_ge1 : 1 ≤ (2 : ℝ) ^ r₁ := Real.one_le_rpow one_le_two hr₁
  refine mul_le_mul_of_nonneg_right ?_ (shiftedSinrPDF_nonneg_of_gt_one hEs hN0 hdE hbE hinjE hy)
  rw [shiftedSinrCDF_apply, shiftedSinrCDF_apply]
  exact monotoneOn_sinrCDF_Ici hEs hN0 hdB hbB hinjB
    (show (0 : ℝ) ≤ (2 : ℝ) ^ r₁ * y - 1 by nlinarith)
    (show (0 : ℝ) ≤ (2 : ℝ) ^ r₂ * y - 1 by nlinarith)
    (by nlinarith)

/-- **Quantitative exponential lower bound on the SOP integral**: for every $r_s \ge 0$,
$$1 - \exp\left(-\frac{(1 + d_B^\alpha) N_0}{E_s} (2^{r_s} - 1)\right) \le
  \int_1^\infty F_X(2^{r_s} y) f_Y(y)\,dy.$$ -/
theorem secrecyOutageIntegral_ge_one_sub_exp {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E) :
    signalPowerCDF E_s d_B α (N_0 * ((2 : ℝ) ^ r_s - 1)) ≤
      ∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y := by
  have h1 := integral_Ioi_shiftedSinrPDF_eq_one hEs hN0 hdE hbE hinjE
  have h2ge : 1 ≤ (2 : ℝ) ^ r_s := Real.one_le_rpow one_le_two hrs
  calc signalPowerCDF E_s d_B α (N_0 * ((2 : ℝ) ^ r_s - 1))
    _ = signalPowerCDF E_s d_B α (N_0 * ((2 : ℝ) ^ r_s - 1)) *
        ∫ y in Ioi (1 : ℝ), shiftedSinrPDF E_s N_0 d_E α b_E y := by rw [h1, mul_one]
    _ = ∫ y in Ioi (1 : ℝ),
        signalPowerCDF E_s d_B α (N_0 * ((2 : ℝ) ^ r_s - 1)) *
          shiftedSinrPDF E_s N_0 d_E α b_E y := by rw [← integral_const_mul]
    _ ≤ ∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y := by
      refine setIntegral_mono_on
        ((integrableOn_shiftedSinrPDF_Ioi hEs hN0 hdE hbE).const_mul _)
        (integrableOn_shiftedSinrCDF_mul_shiftedSinrPDF_Ioi hEs hN0 hdB hdE hrs hbB hbE hinjB)
        measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_
        (shiftedSinrPDF_nonneg_of_gt_one hEs hN0 hdE hbE hinjE hy)
      rw [shiftedSinrCDF_apply]
      exact le_trans
        (sinrCDF_ge_signalPowerCDF_mul_noise hEs hN0 hdB hbB hinjB (sub_nonneg.mpr h2ge))
        (monotoneOn_sinrCDF_Ici hEs hN0 hdB hbB hinjB
          (show (0 : ℝ) ≤ (2 : ℝ) ^ r_s - 1 by linarith)
          (show (0 : ℝ) ≤ (2 : ℝ) ^ r_s * y - 1 by nlinarith)
          (by nlinarith))

/-- **Upper bound on the SOP integral**: for every $r_s \ge 0$,
$$\int_1^\infty F_X(2^{r_s} y) f_Y(y)\,dy \le 1.$$ -/
theorem secrecyOutageIntegral_le_one {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E) :
    (∫ y in Ioi (1 : ℝ),
        shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
          shiftedSinrPDF E_s N_0 d_E α b_E y) ≤ 1 := by
  conv_rhs => rw [← integral_Ioi_shiftedSinrPDF_eq_one hEs hN0 hdE hbE hinjE]
  have h2ge : 1 ≤ (2 : ℝ) ^ r_s := Real.one_le_rpow one_le_two hrs
  refine setIntegral_mono_on
    (integrableOn_shiftedSinrCDF_mul_shiftedSinrPDF_Ioi hEs hN0 hdB hdE hrs hbB hbE hinjB)
    (integrableOn_shiftedSinrPDF_Ioi hEs hN0 hdE hbE)
    measurableSet_Ioi fun y (hy : 1 < y) ↦ ?_
  rw [shiftedSinrCDF_apply]
  simpa using mul_le_mul_of_nonneg_right
    (sinrCDF_le_one hEs hN0 hdB hbB hinjB (by nlinarith))
    (shiftedSinrPDF_nonneg_of_gt_one hEs hN0 hdE hbE hinjE hy)

/-- **High-rate limit $\lim_{r_s \to +\infty} P_o(r_s) = 1$** (Section IV Figure 2 discussion,
`manuscript.tex` line 237): as the target secrecy rate $r_s \to +\infty$, the secrecy outage
probability integral $\int_1^\infty F_X(2^{r_s} y) f_Y(y)\,dy$ converges to $1$. -/
theorem tendsto_secrecyOutageIntegral_rate_atTop {M : ℕ} [Nonempty (Fin M)]
    {E_s N_0 d_B d_E α : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E) :
    Tendsto
      (fun r_s : ℝ ↦
        ∫ y in Ioi (1 : ℝ),
          shiftedSinrCDF E_s N_0 d_B α b_B ((2 : ℝ) ^ r_s * y) *
            shiftedSinrPDF E_s N_0 d_E α b_E y)
      atTop (𝓝 1) := by
  have hlow : Tendsto
      (fun r_s : ℝ ↦ signalPowerCDF E_s d_B α (N_0 * ((2 : ℝ) ^ r_s - 1)))
      atTop (𝓝 1) := by
    have hdef : (fun r_s : ℝ ↦ signalPowerCDF E_s d_B α (N_0 * ((2 : ℝ) ^ r_s - 1))) =
        fun r_s : ℝ ↦ 1 - Real.exp (-(((1 + d_B ^ α) / E_s * N_0) * ((2 : ℝ) ^ r_s - 1))) := by
      ext r_s; rw [signalPowerCDF_apply]; ring_nf
    rw [hdef]
    have hc : 0 < (1 + d_B ^ α) / E_s * N_0 := mul_pos (div_pos hdB hEs) hN0
    have h2top : Tendsto (fun r_s : ℝ ↦ (2 : ℝ) ^ r_s - 1) atTop atTop :=
      (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).atTop_add tendsto_const_nhds
    have hexp0 : Tendsto
        (fun r_s : ℝ ↦ Real.exp (-(((1 + d_B ^ α) / E_s * N_0) * ((2 : ℝ) ^ r_s - 1))))
        atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hc h2top)
    simpa using tendsto_const_nhds.sub hexp0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r_s hrs
    exact secrecyOutageIntegral_ge_one_sub_exp hEs hN0 hdB hdE hrs hbB hbE hinjB hinjE
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r_s hrs
    exact secrecyOutageIntegral_le_one hEs hN0 hdB hdE hrs hbB hbE hinjB hinjE

/-- **Monotonicity of desired-signal power CDF in transmit energy $E_s$** (Section IV, Figures 1–3):
for $1 + d^\alpha > 0$ and $x \ge 0$, `E_s ↦ signalPowerCDF E_s d α x` is antitone on $(0, \infty)$
(higher transmit energy yields a stochastically larger desired-signal power). -/
theorem antitoneOn_signalPowerCDF_energy {d α x : ℝ} (hd : 0 < 1 + d ^ α) (hx : 0 ≤ x) :
    AntitoneOn (fun E_s : ℝ ↦ signalPowerCDF E_s d α x) (Ioi 0) := by
  intro E₁ (hE₁ : 0 < E₁) E₂ (_ : 0 < E₂) hE
  dsimp only
  rw [signalPowerCDF_apply, signalPowerCDF_apply]
  have hdiv : (1 + d ^ α) / E₂ * x ≤ (1 + d ^ α) / E₁ * x :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le hE₁ hE) hx
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hdiv)) 1

/-- **Monotonicity of the SINR CDF in transmit energy $E_s$** (Section IV, Figures 1–3):
for $M \ge 1$, $N_0 > 0$, $1 + d^\alpha > 0$, pairwise distinct $b_i > 0$, and $x \ge 0$,
`E_s ↦ sinrCDF E_s N_0 d α b x` is antitone on $(0, \infty)$. -/
theorem antitoneOn_sinrCDF_energy {M : ℕ} [Nonempty (Fin M)]
    {N_0 d α x : ℝ} {b : Fin M → ℝ}
    (hN0 : 0 < N_0) (hd : 0 < 1 + d ^ α) (hb : ∀ i, 0 < b i) (hinj : Function.Injective b)
    (hx : 0 ≤ x) :
    AntitoneOn (fun E_s : ℝ ↦ sinrCDF E_s N_0 d α b x) (Ioi 0) := by
  intro E₁ (hE₁ : 0 < E₁) E₂ (hE₂ : 0 < E₂) hE
  dsimp only
  rw [← integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hE₂ hd hb hinj hx,
    ← integral_signalPowerCDF_mul_interferencePlusNoisePDF_eq_sinrCDF hE₁ hd hb hinj hx]
  refine setIntegral_mono_on
    (integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi hE₂ hN0 hd hb hx)
    (integrableOn_signalPowerCDF_mul_interferencePlusNoisePDF_Ioi hE₁ hN0 hd hb hx)
    measurableSet_Ioi fun y (hy : N_0 < y) ↦ ?_
  have hyx : 0 ≤ y * x := mul_nonneg (hN0.trans hy).le hx
  exact mul_le_mul_of_nonneg_right
    (antitoneOn_signalPowerCDF_energy hd hyx hE₁ hE₂ hE)
    (interferencePlusNoisePDF_nonneg hb hinj hy)

/-- **Monotonicity of desired-signal power in distance $d$** (Section IV, Figure 4, line 264):
for $E_s \ge 0$, $\alpha \ge 0$, and $\gamma_0 \ge 0$, `d ↦ signalPowerReal E_s d α γ0` is
antitone on $[0, \infty)$. -/
theorem antitoneOn_signalPowerReal_distance {E_s α γ0 : ℝ}
    (hEs : 0 ≤ E_s) (hα : 0 ≤ α) (hγ0 : 0 ≤ γ0) :
    AntitoneOn (fun d : ℝ ↦ signalPowerReal E_s d α γ0) (Ici 0) := by
  intro d₁ (hd₁ : 0 ≤ d₁) d₂ (_ : 0 ≤ d₂) hd
  dsimp only
  rw [signalPowerReal_apply, signalPowerReal_apply]
  have hd_pow : d₁ ^ α ≤ d₂ ^ α := Real.rpow_le_rpow hd₁ hd hα
  have hd1_pos : 0 < 1 + d₁ ^ α := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hd₁ α)
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hEs hd1_pos (by linarith)) hγ0

/-- **Comparative statics of the SOP with respect to Bob's and Eve's SINRs** (Section IV,
Figures 1 and 4, lines 233 and 264): if Bob's SINR increases ($\gamma_{B,1} \le \gamma_{B,2}$ a.s.)
and Eve's SINR decreases ($-1 < \gamma_{E,2} \le \gamma_{E,1}$ a.s., as occurs when Eve moves
further from Alice and closer to the interferers), then the secrecy outage probability decreases:
$$P_o(\gamma_{B,2}, \gamma_{E,2}; r_s) \le P_o(\gamma_{B,1}, \gamma_{E,1}; r_s).$$ -/
theorem secrecyOutageProb_le_of_sinr_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {γ_B1 γ_B2 γ_E1 γ_E2 : Ω → ℝ} (r_s : ℝ)
    (hB_gt : ∀ᵐ ω ∂P, -1 < γ_B1 ω)
    (hE_gt : ∀ᵐ ω ∂P, -1 < γ_E2 ω)
    (hB_le : ∀ᵐ ω ∂P, γ_B1 ω ≤ γ_B2 ω)
    (hE_le : ∀ᵐ ω ∂P, γ_E2 ω ≤ γ_E1 ω) :
    secrecyOutageProb P γ_B2 γ_E2 r_s ≤ secrecyOutageProb P γ_B1 γ_E1 r_s := by
  have hB2_gt : ∀ᵐ ω ∂P, -1 < γ_B2 ω := by
    filter_upwards [hB_gt, hB_le] with ω h1 h2; linarith
  have hE1_gt : ∀ᵐ ω ∂P, -1 < γ_E1 ω := by
    filter_upwards [hE_gt, hE_le] with ω h1 h2; linarith
  rw [secrecyOutageProb_eq_ratio_le_rpow P r_s hB2_gt hE_gt,
    secrecyOutageProb_eq_ratio_le_rpow P r_s hB_gt hE1_gt]
  have hae : ({ω | (γ_B2 ω + 1) / (γ_E2 ω + 1) ≤ (2 : ℝ) ^ r_s} : Set Ω) ≤ᵐ[P]
      {ω | (γ_B1 ω + 1) / (γ_E1 ω + 1) ≤ (2 : ℝ) ^ r_s} := by
    filter_upwards [hB_gt, hE_gt, hB_le, hE_le] with ω hB1 hE2 hBle hEle
      (hω : (γ_B2 ω + 1) / (γ_E2 ω + 1) ≤ (2 : ℝ) ^ r_s)
    have hq : (γ_B1 ω + 1) / (γ_E1 ω + 1) ≤ (γ_B2 ω + 1) / (γ_E2 ω + 1) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    exact le_trans hq hω
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae)

/-! ### Section IV High-Interference Asymptotic Collapse as $E_{sI} \to +\infty$ (Figure 3) -/

/-- Factoring out the common interferer transmit energy $E_{sI}$ from
`interferencePlusNoisePower N_0 α (fun _ ↦ E_sI) d_i g_i`:
$$N_0 + \sum_{i=1}^M |g_{\mathcal{X}i}|^2 \frac{E_{sI}}{1 + d_{\mathcal{X}i}^\alpha} =
  N_0 + E_{sI} \sum_{i=1}^M \frac{|g_{\mathcal{X}i}|^2}{1 + d_{\mathcal{X}i}^\alpha}.$$ -/
lemma interferencePlusNoisePower_const_interfererEnergy {M : ℕ}
    (N_0 α E_sI : ℝ) (d_i : Fin M → ℝ) (g_i : Fin M → ℂ) :
    interferencePlusNoisePower N_0 α (fun _ ↦ E_sI) d_i g_i =
      N_0 + E_sI * ∑ i : Fin M, Complex.normSq (g_i i) / (1 + d_i i ^ α) := by
  rw [interferencePlusNoisePower_apply, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- **High-interference SINR collapse** (Section IV, Figure 3 discussion, `manuscript.tex`
line 261): when the interferers transmit with common energy $E_{sI}$ and the total path-loss
weighted interferer channel gain
$\sum_{i=1}^M \frac{|g_{\mathcal{X}i}|^2}{1 + d_{\mathcal{X}i}^\alpha}$
is strictly positive, the instantaneous SINR $\gamma_{\mathcal{X}}(E_{sI})$ tends to $0$ as
$E_{sI} \to +\infty$. -/
theorem tendsto_instantaneousSINR_interfererEnergy_atTop {M : ℕ}
    (E_s N_0 d α : ℝ) (d_i : Fin M → ℝ) (g : ℂ) (g_i : Fin M → ℂ)
    (hI : 0 < ∑ i : Fin M, Complex.normSq (g_i i) / (1 + d_i i ^ α)) :
    Tendsto
      (fun E_sI : ℝ ↦ instantaneousSINR E_s N_0 d α (fun _ ↦ E_sI) d_i g g_i)
      atTop (𝓝 0) := by
  have hrew :
      (fun E_sI : ℝ ↦ instantaneousSINR E_s N_0 d α (fun _ ↦ E_sI) d_i g g_i) =
        fun E_sI : ℝ ↦
          signalPower E_s d α g *
            (N_0 + (∑ i : Fin M, Complex.normSq (g_i i) / (1 + d_i i ^ α)) * E_sI)⁻¹ := by
    ext E_sI
    rw [instantaneousSINR_apply, interferencePlusNoisePower_const_interfererEnergy,
      div_eq_mul_inv, mul_comm E_sI]
  rw [hrew]
  have hden : Tendsto
      (fun E_sI : ℝ ↦
        (N_0 + (∑ i : Fin M, Complex.normSq (g_i i) / (1 + d_i i ^ α)) * E_sI)⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hI tendsto_id))
  simpa using hden.const_mul (signalPower E_s d α g)

/-- **High-interference link capacity collapse** (Section IV, Figure 3 discussion, `manuscript.tex`
line 261): as the common interferer transmit energy $E_{sI} \to +\infty$, the link capacity
$C_{\mathcal{X}}(E_{sI}) = \log_2(\gamma_{\mathcal{X}}(E_{sI}) + 1)$ tends to $0$. -/
theorem tendsto_linkCapacity_interfererEnergy_atTop {M : ℕ}
    (E_s N_0 d α : ℝ) (d_i : Fin M → ℝ) (g : ℂ) (g_i : Fin M → ℂ)
    (hI : 0 < ∑ i : Fin M, Complex.normSq (g_i i) / (1 + d_i i ^ α)) :
    Tendsto
      (fun E_sI : ℝ ↦ linkCapacity (instantaneousSINR E_s N_0 d α (fun _ ↦ E_sI) d_i g g_i))
      atTop (𝓝 0) := by
  have hcont : ContinuousAt linkCapacity 0 := by
    rw [linkCapacity_def]
    have h1 : (0 : ℝ) + 1 ≠ 0 := by norm_num
    fun_prop (disch := exact h1)
  have h0 : linkCapacity 0 = 0 := by
    rw [linkCapacity_apply, zero_add, Real.logb_one]
  rw [← h0]
  exact hcont.tendsto.comp
    (tendsto_instantaneousSINR_interfererEnergy_atTop E_s N_0 d α d_i g g_i hI)

/-- **High-interference secrecy capacity collapse** (Section IV, Figure 3 discussion,
`manuscript.tex` line 261): as the common interferer transmit energy $E_{sI} \to +\infty$, both
Alice–Bob and Alice–Eve link capacities tend to $0$, and consequently the secrecy capacity
$C_B(E_{sI}) - C_E(E_{sI})$ tends to $0$. -/
theorem tendsto_secrecyCapacity_interfererEnergy_atTop {M : ℕ}
    (E_s N_0 d_B d_E α : ℝ) (d_Bi d_Ei : Fin M → ℝ) (g_B g_E : ℂ) (g_Bi g_Ei : Fin M → ℂ)
    (hIB : 0 < ∑ i : Fin M, Complex.normSq (g_Bi i) / (1 + d_Bi i ^ α))
    (hIE : 0 < ∑ i : Fin M, Complex.normSq (g_Ei i) / (1 + d_Ei i ^ α)) :
    Tendsto
      (fun E_sI : ℝ ↦
        secrecyCapacity
          (instantaneousSINR E_s N_0 d_B α (fun _ ↦ E_sI) d_Bi g_B g_Bi)
          (instantaneousSINR E_s N_0 d_E α (fun _ ↦ E_sI) d_Ei g_E g_Ei))
      atTop (𝓝 0) := by
  have hrew :
      (fun E_sI : ℝ ↦
        secrecyCapacity
          (instantaneousSINR E_s N_0 d_B α (fun _ ↦ E_sI) d_Bi g_B g_Bi)
          (instantaneousSINR E_s N_0 d_E α (fun _ ↦ E_sI) d_Ei g_E g_Ei)) =
        fun E_sI : ℝ ↦
          linkCapacity (instantaneousSINR E_s N_0 d_B α (fun _ ↦ E_sI) d_Bi g_B g_Bi) -
            linkCapacity (instantaneousSINR E_s N_0 d_E α (fun _ ↦ E_sI) d_Ei g_E g_Ei) := by
    ext E_sI; rfl
  rw [hrew]
  simpa using
    (tendsto_linkCapacity_interfererEnergy_atTop E_s N_0 d_B α d_Bi g_B g_Bi hIB).sub
      (tendsto_linkCapacity_interfererEnergy_atTop E_s N_0 d_E α d_Ei g_E g_Ei hIE)

/-! ### Canonical Product Fading Probability Space & Section IV Benchmarks (Figures 1–5) -/

/-- The canonical sample space $\Omega = (\mathbb{R} \times \mathbb{R}) \times
(\mathbb{R} \times \mathbb{R})$ carrying the four independent aggregate fading random variables
$((A_B, I_B), (A_E, I_E))$. -/
abbrev CanonicalFadingSpace : Type := (ℝ × ℝ) × (ℝ × ℝ)

/-- Bob's desired-signal power coordinate $A_B((a_B, i_B), (a_E, i_E)) = a_B$ on
`CanonicalFadingSpace`. -/
def canonicalBobSignal (ω : CanonicalFadingSpace) : ℝ := ω.1.1

/-- Definitional unfolding lemma for `canonicalBobSignal`. -/
lemma canonicalBobSignal_def :
    canonicalBobSignal = fun ω : CanonicalFadingSpace ↦ ω.1.1 := rfl

/-- Pointwise evaluation of `canonicalBobSignal`. -/
@[simp, grind =]
lemma canonicalBobSignal_apply (ω : CanonicalFadingSpace) :
    canonicalBobSignal ω = ω.1.1 := rfl

/-- Bob's total interference power coordinate $I_B((a_B, i_B), (a_E, i_E)) = i_B$ on
`CanonicalFadingSpace`. -/
def canonicalBobInterference (ω : CanonicalFadingSpace) : ℝ := ω.1.2

/-- Definitional unfolding lemma for `canonicalBobInterference`. -/
lemma canonicalBobInterference_def :
    canonicalBobInterference = fun ω : CanonicalFadingSpace ↦ ω.1.2 := rfl

/-- Pointwise evaluation of `canonicalBobInterference`. -/
@[simp, grind =]
lemma canonicalBobInterference_apply (ω : CanonicalFadingSpace) :
    canonicalBobInterference ω = ω.1.2 := rfl

/-- Eve's desired-signal power coordinate $A_E((a_B, i_B), (a_E, i_E)) = a_E$ on
`CanonicalFadingSpace`. -/
def canonicalEveSignal (ω : CanonicalFadingSpace) : ℝ := ω.2.1

/-- Definitional unfolding lemma for `canonicalEveSignal`. -/
lemma canonicalEveSignal_def :
    canonicalEveSignal = fun ω : CanonicalFadingSpace ↦ ω.2.1 := rfl

/-- Pointwise evaluation of `canonicalEveSignal`. -/
@[simp, grind =]
lemma canonicalEveSignal_apply (ω : CanonicalFadingSpace) :
    canonicalEveSignal ω = ω.2.1 := rfl

/-- Eve's total interference power coordinate $I_E((a_B, i_B), (a_E, i_E)) = i_E$ on
`CanonicalFadingSpace`. -/
def canonicalEveInterference (ω : CanonicalFadingSpace) : ℝ := ω.2.2

/-- Definitional unfolding lemma for `canonicalEveInterference`. -/
lemma canonicalEveInterference_def :
    canonicalEveInterference = fun ω : CanonicalFadingSpace ↦ ω.2.2 := rfl

/-- Pointwise evaluation of `canonicalEveInterference`. -/
@[simp, grind =]
lemma canonicalEveInterference_apply (ω : CanonicalFadingSpace) :
    canonicalEveInterference ω = ω.2.2 := rfl

/-- The canonical product probability measure
$$P = \left(\mathrm{Exp}\left(\frac{1 + d_B^\alpha}{E_s}\right) \otimes
  \mathrm{Hypoexp}(b_{Bi}^{-1})\right) \otimes
  \left(\mathrm{Exp}\left(\frac{1 + d_E^\alpha}{E_s}\right) \otimes
  \mathrm{Hypoexp}(b_{Ej}^{-1})\right)$$
on `CanonicalFadingSpace`. -/
noncomputable def canonicalFadingMeasure {M : ℕ}
    (E_s d_B d_E α : ℝ) (b_B b_E : Fin M → ℝ) : Measure CanonicalFadingSpace :=
  ((expMeasure ((1 + d_B ^ α) / E_s)).prod
      (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b_B i)⁻¹))).prod
    ((expMeasure ((1 + d_E ^ α) / E_s)).prod
      (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)))

/-- Definitional unfolding lemma for `canonicalFadingMeasure`. -/
lemma canonicalFadingMeasure_def {M : ℕ} :
    canonicalFadingMeasure (M := M) =
      fun E_s d_B d_E α b_B b_E ↦
        ((expMeasure ((1 + d_B ^ α) / E_s)).prod
            (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b_B i)⁻¹))).prod
          ((expMeasure ((1 + d_E ^ α) / E_s)).prod
            (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹))) := rfl

/-- `canonicalFadingMeasure` is a probability measure whenever $E_s > 0$, $1 + d_B^\alpha > 0$,
$1 + d_E^\alpha > 0$, and $b_{Bi}, b_{Ej} > 0$. -/
theorem isProbabilityMeasure_canonicalFadingMeasure {M : ℕ}
    {E_s d_B d_E α : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j) :
    IsProbabilityMeasure (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
  rw [canonicalFadingMeasure_def]
  have _ : IsProbabilityMeasure (expMeasure ((1 + d_B ^ α) / E_s)) :=
    isProbabilityMeasure_expMeasure (div_pos hdB hEs)
  have _ : IsProbabilityMeasure (expMeasure ((1 + d_E ^ α) / E_s)) :=
    isProbabilityMeasure_expMeasure (div_pos hdE hEs)
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b_B i)⁻¹)) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      (fun i ↦ inv_pos.mpr (hbB i))
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)) :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      (fun j ↦ inv_pos.mpr (hbE j))
  infer_instance

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t : Set (α × β)) = s ×ˢ t := rfl
  have h2 : (Prod.fst ⁻¹' s : Set (α × β)) = s ×ˢ univ := by ext ⟨a, b⟩; simp
  have h3 : (Prod.snd ⁻¹' t : Set (α × β)) = univ ×ˢ t := by ext ⟨a, b⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

/-- **Concrete instantiation of Section III Theorem 1 on `canonicalFadingMeasure`**: for any
$M \ge 1$ and any positive physical parameters $E_s, N_0 > 0$, $1 + d_B^\alpha > 0$,
$1 + d_E^\alpha > 0$, $r_s \ge 0$, pairwise distinct $b_{Bi} > 0$, pairwise distinct $b_{Ej} > 0$,
and $L_{Bi} \ne L_{Ej}$, the coordinate random variables on `CanonicalFadingSpace` jointly satisfy
every probabilistic hypothesis of `secrecyOutageProb_eq_secrecyOutageClosedForm`, and the secrecy
outage probability equals `secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E`. -/
theorem secrecyOutageProb_canonicalFadingMeasure_eq_secrecyOutageClosedForm
    {M : ℕ} [Nonempty (Fin M)] {E_s N_0 d_B d_E α r_s : ℝ} {b_B b_E : Fin M → ℝ}
    (hEs : 0 < E_s) (hN0 : 0 < N_0) (hdB : 0 < 1 + d_B ^ α) (hdE : 0 < 1 + d_E ^ α)
    (hrs : 0 ≤ r_s) (hbB : ∀ i, 0 < b_B i) (hbE : ∀ j, 0 < b_E j)
    (hinjB : Function.Injective b_B) (hinjE : Function.Injective b_E)
    (hneL : ∀ i j, bobShiftParam E_s d_B α r_s (b_B i) ≠ eveShiftParam E_s d_E α (b_E j)) :
    secrecyOutageProb (canonicalFadingMeasure E_s d_B d_E α b_B b_E)
      (fun ω ↦ canonicalBobSignal ω / (N_0 + canonicalBobInterference ω))
      (fun ω ↦ canonicalEveSignal ω / (N_0 + canonicalEveInterference ω)) r_s =
      secrecyOutageClosedForm E_s N_0 d_B d_E α r_s b_B b_E := by
  let μAB := expMeasure ((1 + d_B ^ α) / E_s)
  let μIB := TauCeti.Probability.hypoexponentialMeasure (fun i ↦ (b_B i)⁻¹)
  let μAE := expMeasure ((1 + d_E ^ α) / E_s)
  let μIE := TauCeti.Probability.hypoexponentialMeasure (fun j ↦ (b_E j)⁻¹)
  let PB := μAB.prod μIB
  let PE := μAE.prod μIE
  have _ : IsProbabilityMeasure μAB := isProbabilityMeasure_expMeasure (div_pos hdB hEs)
  have _ : IsProbabilityMeasure μAE := isProbabilityMeasure_expMeasure (div_pos hdE hEs)
  have _ : IsProbabilityMeasure μIB :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      (fun i ↦ inv_pos.mpr (hbB i))
  have _ : IsProbabilityMeasure μIE :=
    TauCeti.Probability.isProbabilityMeasure_hypoexponentialMeasure
      (fun j ↦ inv_pos.mpr (hbE j))
  have _ : IsProbabilityMeasure (canonicalFadingMeasure E_s d_B d_E α b_B b_E) :=
    isProbabilityMeasure_canonicalFadingMeasure hEs hdB hdE hbB hbE
  have hfst_map : Measure.map Prod.fst (canonicalFadingMeasure E_s d_B d_E α b_B b_E) = PB := by
    rw [canonicalFadingMeasure_def, Measure.map_fst_prod]
    simp [PB, μAB, μIB, μAE, μIE]
  have hsnd_map : Measure.map Prod.snd (canonicalFadingMeasure E_s d_B d_E α b_B b_E) = PE := by
    rw [canonicalFadingMeasure_def, Measure.map_snd_prod]
    simp [PE, μAB, μIB, μAE, μIE]
  have hAB : HasLaw canonicalBobSignal μAB (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    refine ⟨(measurable_fst.comp measurable_fst).aemeasurable, ?_⟩
    change Measure.map (Prod.fst ∘ Prod.fst) (canonicalFadingMeasure E_s d_B d_E α b_B b_E) = μAB
    rw [← Measure.map_map measurable_fst measurable_fst, hfst_map, Measure.map_fst_prod]
    simp [μIB]
  have hIB : HasLaw canonicalBobInterference μIB
      (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    refine ⟨(measurable_snd.comp measurable_fst).aemeasurable, ?_⟩
    change Measure.map (Prod.snd ∘ Prod.fst) (canonicalFadingMeasure E_s d_B d_E α b_B b_E) = μIB
    rw [← Measure.map_map measurable_snd measurable_fst, hfst_map, Measure.map_snd_prod]
    simp [μAB]
  have hAE : HasLaw canonicalEveSignal μAE (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
    change Measure.map (Prod.fst ∘ Prod.snd) (canonicalFadingMeasure E_s d_B d_E α b_B b_E) = μAE
    rw [← Measure.map_map measurable_fst measurable_snd, hsnd_map, Measure.map_fst_prod]
    simp [μIE]
  have hIE : HasLaw canonicalEveInterference μIE
      (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    refine ⟨(measurable_snd.comp measurable_snd).aemeasurable, ?_⟩
    change Measure.map (Prod.snd ∘ Prod.snd) (canonicalFadingMeasure E_s d_B d_E α b_B b_E) = μIE
    rw [← Measure.map_map measurable_snd measurable_snd, hsnd_map, Measure.map_snd_prod]
    simp [μAE]
  have hindepB : IndepFun canonicalBobSignal canonicalBobInterference
      (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : (canonicalBobSignal ⁻¹' s ∩ canonicalBobInterference ⁻¹' t :
        Set CanonicalFadingSpace) = (s ×ˢ t) ×ˢ univ := by
      ext ⟨⟨aB, iB⟩, ⟨aE, iE⟩⟩; simp [canonicalBobSignal, canonicalBobInterference]
    have h2 : (canonicalBobSignal ⁻¹' s : Set CanonicalFadingSpace) =
        (s ×ˢ univ) ×ˢ univ := by
      ext ⟨⟨aB, iB⟩, ⟨aE, iE⟩⟩; simp [canonicalBobSignal]
    have h3 : (canonicalBobInterference ⁻¹' t : Set CanonicalFadingSpace) =
        (univ ×ˢ t) ×ˢ univ := by
      ext ⟨⟨aB, iB⟩, ⟨aE, iE⟩⟩; simp [canonicalBobInterference]
    change (PB.prod PE) (canonicalBobSignal ⁻¹' s ∩ canonicalBobInterference ⁻¹' t) =
      (PB.prod PE) (canonicalBobSignal ⁻¹' s) * (PB.prod PE) (canonicalBobInterference ⁻¹' t)
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, measure_univ, mul_one, mul_one, mul_one, mul_one, one_mul]
  have hindepE : IndepFun canonicalEveSignal canonicalEveInterference
      (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : (canonicalEveSignal ⁻¹' s ∩ canonicalEveInterference ⁻¹' t :
        Set CanonicalFadingSpace) = univ ×ˢ (s ×ˢ t) := by
      ext ⟨⟨aB, iB⟩, ⟨aE, iE⟩⟩; simp [canonicalEveSignal, canonicalEveInterference]
    have h2 : (canonicalEveSignal ⁻¹' s : Set CanonicalFadingSpace) =
        univ ×ˢ (s ×ˢ univ) := by
      ext ⟨⟨aB, iB⟩, ⟨aE, iE⟩⟩; simp [canonicalEveSignal]
    have h3 : (canonicalEveInterference ⁻¹' t : Set CanonicalFadingSpace) =
        univ ×ˢ (univ ×ˢ t) := by
      ext ⟨⟨aB, iB⟩, ⟨aE, iE⟩⟩; simp [canonicalEveInterference]
    change (PB.prod PE) (canonicalEveSignal ⁻¹' s ∩ canonicalEveInterference ⁻¹' t) =
      (PB.prod PE) (canonicalEveSignal ⁻¹' s) * (PB.prod PE) (canonicalEveInterference ⁻¹' t)
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, measure_univ, one_mul, one_mul, one_mul, mul_one, one_mul]
  have hindepBE : IndepFun
      (fun ω : CanonicalFadingSpace ↦ canonicalBobSignal ω / (N_0 + canonicalBobInterference ω))
      (fun ω : CanonicalFadingSpace ↦ canonicalEveSignal ω / (N_0 + canonicalEveInterference ω))
      (canonicalFadingMeasure E_s d_B d_E α b_B b_E) := by
    have htop : IndepFun (Prod.fst : CanonicalFadingSpace → ℝ × ℝ)
        (Prod.snd : CanonicalFadingSpace → ℝ × ℝ)
        (canonicalFadingMeasure E_s d_B d_E α b_B b_E) :=
      indepFun_fst_snd_prod PB PE
    exact htop.comp
      (measurable_fst.div (measurable_snd.const_add N_0))
      (measurable_fst.div (measurable_snd.const_add N_0))
  exact secrecyOutageProb_eq_secrecyOutageClosedForm hEs hN0 hdB hdE hrs hbB hbE hinjB hinjE
    hneL hindepB hindepE hindepBE hAB hIB hAE hIE

/-! ### Section IV Concrete 3-Interferer Benchmark (Figures 1–3, `manuscript.tex` lines 215–216) -/

/-- Default Alice–Bob distance $d_B = 2.5\text{ m}$ in Section IV (`manuscript.tex` line 215). -/
noncomputable def defaultBobDistance : ℝ := 5 / 2

/-- Definitional unfolding lemma for `defaultBobDistance`. -/
lemma defaultBobDistance_def : defaultBobDistance = 5 / 2 := rfl

/-- Default Alice–Eve distance $d_E = 25\text{ m}$ in Section IV (`manuscript.tex` line 215). -/
def defaultEveDistance : ℝ := 25

/-- Definitional unfolding lemma for `defaultEveDistance`. -/
lemma defaultEveDistance_def : defaultEveDistance = 25 := rfl

/-- Default normalized distances $(10, 20, 25)$ of the $M = 3$ interfering BSs from Bob in
Section IV (`manuscript.tex` line 215). -/
def defaultBobInterfererDist : Fin 3 → ℝ := ![10, 20, 25]

/-- Definitional unfolding lemma for `defaultBobInterfererDist`. -/
lemma defaultBobInterfererDist_def :
    defaultBobInterfererDist = ![10, 20, 25] := rfl

/-- Default normalized distances $(15, 10, 5)$ of the $M = 3$ interfering BSs from Eve in
Section IV (`manuscript.tex` line 215). -/
def defaultEveInterfererDist : Fin 3 → ℝ := ![15, 10, 5]

/-- Definitional unfolding lemma for `defaultEveInterfererDist`. -/
lemma defaultEveInterfererDist_def :
    defaultEveInterfererDist = ![15, 10, 5] := rfl

/-- **Section IV Figure 3 spatial-placement verification** (`manuscript.tex` line 261: *"because the
interferers are, on average, closer to Eve than to Bob"*): in the Section IV 3-interferer scenario,
the mean distance of the interferers to Eve is $10\text{ m}$, which is strictly smaller than their
mean distance to Bob ($55/3\text{ m}$). -/
theorem defaultEveInterfererAvgDist_lt_defaultBobInterfererAvgDist :
    (∑ i : Fin 3, defaultEveInterfererDist i) / 3 <
      (∑ i : Fin 3, defaultBobInterfererDist i) / 3 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three,
    defaultEveInterfererDist_def, defaultBobInterfererDist_def]
  norm_num

/-- Bob's interferer scale vector $b_{Bi} = \frac{E_{sI}}{2(1 + d_{Bi}^\alpha)}$ in the Section IV
3-interferer scenario. -/
noncomputable def defaultBobScale (E_sI α : ℝ) (i : Fin 3) : ℝ :=
  interfererScale E_sI (defaultBobInterfererDist i) α

/-- Definitional unfolding lemma for `defaultBobScale`. -/
lemma defaultBobScale_def :
    defaultBobScale = fun E_sI α i ↦ interfererScale E_sI (defaultBobInterfererDist i) α := rfl

/-- Pointwise evaluation of `defaultBobScale`. -/
@[simp, grind =]
lemma defaultBobScale_apply (E_sI α : ℝ) (i : Fin 3) :
    defaultBobScale E_sI α i = interfererScale E_sI (defaultBobInterfererDist i) α := rfl

/-- Eve's interferer scale vector $b_{Ei} = \frac{E_{sI}}{2(1 + d_{Ei}^\alpha)}$ in the Section IV
3-interferer scenario. -/
noncomputable def defaultEveScale (E_sI α : ℝ) (i : Fin 3) : ℝ :=
  interfererScale E_sI (defaultEveInterfererDist i) α

/-- Definitional unfolding lemma for `defaultEveScale`. -/
lemma defaultEveScale_def :
    defaultEveScale = fun E_sI α i ↦ interfererScale E_sI (defaultEveInterfererDist i) α := rfl

/-- Pointwise evaluation of `defaultEveScale`. -/
@[simp, grind =]
lemma defaultEveScale_apply (E_sI α : ℝ) (i : Fin 3) :
    defaultEveScale E_sI α i = interfererScale E_sI (defaultEveInterfererDist i) α := rfl

/-- Strict positivity of `defaultBobScale E_sI α i` for $E_{sI} > 0$. -/
lemma defaultBobScale_pos {E_sI : ℝ} (hE : 0 < E_sI) (α : ℝ) (i : Fin 3) :
    0 < defaultBobScale E_sI α i := by
  have hd : 0 < defaultBobInterfererDist i := by
    fin_cases i <;> simp [defaultBobInterfererDist_def]
  exact interfererScale_pos hE (add_pos one_pos (Real.rpow_pos_of_pos hd α))

/-- Strict positivity of `defaultEveScale E_sI α i` for $E_{sI} > 0$. -/
lemma defaultEveScale_pos {E_sI : ℝ} (hE : 0 < E_sI) (α : ℝ) (i : Fin 3) :
    0 < defaultEveScale E_sI α i := by
  have hd : 0 < defaultEveInterfererDist i := by
    fin_cases i <;> simp [defaultEveInterfererDist_def]
  exact interfererScale_pos hE (add_pos one_pos (Real.rpow_pos_of_pos hd α))

/-- Pairwise distinctness of Bob's interferer scales in the Section IV 3-interferer scenario for
$E_{sI} > 0$ and $\alpha = 3$. -/
lemma injective_defaultBobScale_three {E_sI : ℝ} (hE : 0 < E_sI) :
    Function.Injective (defaultBobScale E_sI 3) := by
  intro i j hij
  have hEne : E_sI ≠ 0 := hE.ne'
  fin_cases i <;> fin_cases j <;>
    revert hij <;>
    simp [defaultBobScale_apply, interfererScale_apply, defaultBobInterfererDist_def,
      div_eq_mul_inv, hEne]

/-- Pairwise distinctness of Eve's interferer scales in the Section IV 3-interferer scenario for
$E_{sI} > 0$ and $\alpha = 3$. -/
lemma injective_defaultEveScale_three {E_sI : ℝ} (hE : 0 < E_sI) :
    Function.Injective (defaultEveScale E_sI 3) := by
  intro i j hij
  have hEne : E_sI ≠ 0 := hE.ne'
  fin_cases i <;> fin_cases j <;>
    revert hij <;>
    simp [defaultEveScale_apply, interfererScale_apply, defaultEveInterfererDist_def,
      div_eq_mul_inv, hEne]

/-- **Intended-domain joint non-vacuity of Section III Theorem 1 on the Section IV 3-interferer
wireless benchmark** (Figures 1–3, `manuscript.tex` lines 215–216, with $M = 3$,
$d_B = 2.5\text{ m}$, $d_E = 25\text{ m}$, $d_{Bi} = (10, 20, 25)$, $d_{Ei} = (15, 10, 5)$,
$\alpha = 3$, $E_s = 1$, $N_0 = 1$, $E_{sI} = 1$, $r_s = 1$): all hypotheses of Theorem 1 hold
simultaneously on `canonicalFadingMeasure`, and the secrecy outage probability equals the
closed-form formula `secrecyOutageClosedForm`. -/
theorem theorem1_defaultThreeInterferer_benchmark :
    secrecyOutageProb
      (canonicalFadingMeasure 1 defaultBobDistance defaultEveDistance 3
        (defaultBobScale 1 3) (defaultEveScale 1 3))
      (fun ω ↦ canonicalBobSignal ω / (1 + canonicalBobInterference ω))
      (fun ω ↦ canonicalEveSignal ω / (1 + canonicalEveInterference ω)) 1 =
      secrecyOutageClosedForm 1 1 defaultBobDistance defaultEveDistance 3 1
        (defaultBobScale 1 3) (defaultEveScale 1 3) := by
  refine secrecyOutageProb_canonicalFadingMeasure_eq_secrecyOutageClosedForm
    one_pos one_pos
    (by rw [defaultBobDistance_def]; norm_num)
    (by rw [defaultEveDistance_def]; norm_num)
    zero_le_one
    (defaultBobScale_pos one_pos 3)
    (defaultEveScale_pos one_pos 3)
    (injective_defaultBobScale_three one_pos)
    (injective_defaultEveScale_three one_pos)
    ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bobShiftParam_apply, eveShiftParam_apply, defaultBobScale_apply, defaultEveScale_apply,
      interfererScale_apply, defaultBobDistance_def, defaultEveDistance_def,
      defaultBobInterfererDist_def, defaultEveInterfererDist_def] <;>
    norm_num

/-! ### Section IV Collinear Multi-Interferer Benchmark (Figure 5, `manuscript.tex` line 266) -/

/-- Alice–Bob distance $d_B = 1\text{ m}$ in the Section IV collinear multi-interferer scenario
(Figure 5, `manuscript.tex` line 266). -/
def collinearBobDistance : ℝ := 1

/-- Definitional unfolding lemma for `collinearBobDistance`. -/
lemma collinearBobDistance_def : collinearBobDistance = 1 := rfl

/-- Alice–Eve distance $d_E = 10\text{ m}$ in the Section IV collinear multi-interferer scenario
(Figure 5, `manuscript.tex` line 266). -/
def collinearEveDistance : ℝ := 10

/-- Definitional unfolding lemma for `collinearEveDistance`. -/
lemma collinearEveDistance_def : collinearEveDistance = 10 := rfl

/-- Distance $d_{Bi} = (15 - i) - d_B = 14 - i$ from the $i$-th collinear interfering BS
($0$-indexed) to Bob in the Section IV Figure 5 scenario (`manuscript.tex` line 266: *"The distance
of the first interfering BS from Alice was $15\text{ m}$, and each consecutive BS was placed
$1\text{ m}$ closer to Alice"*). -/
def collinearBobInterfererDist (i : ℕ) : ℝ := 14 - (i : ℝ)

/-- Definitional unfolding lemma for `collinearBobInterfererDist`. -/
lemma collinearBobInterfererDist_def :
    collinearBobInterfererDist = fun i : ℕ ↦ 14 - (i : ℝ) := rfl

/-- Pointwise evaluation of `collinearBobInterfererDist`. -/
@[simp, grind =]
lemma collinearBobInterfererDist_apply (i : ℕ) :
    collinearBobInterfererDist i = 14 - (i : ℝ) := rfl

/-- Distance $d_{Ei} = (15 - i) - d_E = 5 - i$ from the $i$-th collinear interfering BS
($0$-indexed) to Eve in the Section IV Figure 5 scenario (`manuscript.tex` line 266). -/
def collinearEveInterfererDist (i : ℕ) : ℝ := 5 - (i : ℝ)

/-- Definitional unfolding lemma for `collinearEveInterfererDist`. -/
lemma collinearEveInterfererDist_def :
    collinearEveInterfererDist = fun i : ℕ ↦ 5 - (i : ℝ) := rfl

/-- Pointwise evaluation of `collinearEveInterfererDist`. -/
@[simp, grind =]
lemma collinearEveInterfererDist_apply (i : ℕ) :
    collinearEveInterfererDist i = 5 - (i : ℝ) := rfl

/-- Bob's interferer scale vector in the Section IV Figure 5 collinear $M$-interferer scenario. -/
noncomputable def collinearBobScale {M : ℕ} (E_sI α : ℝ) (i : Fin M) : ℝ :=
  interfererScale E_sI (collinearBobInterfererDist i.1) α

/-- Definitional unfolding lemma for `collinearBobScale`. -/
lemma collinearBobScale_def {M : ℕ} :
    collinearBobScale (M := M) =
      fun E_sI α i ↦ interfererScale E_sI (collinearBobInterfererDist i.1) α := rfl

/-- Pointwise evaluation of `collinearBobScale`. -/
@[simp, grind =]
lemma collinearBobScale_apply {M : ℕ} (E_sI α : ℝ) (i : Fin M) :
    collinearBobScale E_sI α i = interfererScale E_sI (collinearBobInterfererDist i.1) α := rfl

/-- Eve's interferer scale vector in the Section IV Figure 5 collinear $M$-interferer scenario. -/
noncomputable def collinearEveScale {M : ℕ} (E_sI α : ℝ) (i : Fin M) : ℝ :=
  interfererScale E_sI (collinearEveInterfererDist i.1) α

/-- Definitional unfolding lemma for `collinearEveScale`. -/
lemma collinearEveScale_def {M : ℕ} :
    collinearEveScale (M := M) =
      fun E_sI α i ↦ interfererScale E_sI (collinearEveInterfererDist i.1) α := rfl

/-- Pointwise evaluation of `collinearEveScale`. -/
@[simp, grind =]
lemma collinearEveScale_apply {M : ℕ} (E_sI α : ℝ) (i : Fin M) :
    collinearEveScale E_sI α i = interfererScale E_sI (collinearEveInterfererDist i.1) α := rfl

/-- **Intended-domain joint non-vacuity of Section III Theorem 1 on the Section IV Figure 5
collinear 4-interferer benchmark** (`manuscript.tex` line 266, with $M = 4$, $d_B = 1\text{ m}$,
$d_E = 10\text{ m}$, $d_{Bi} = (14, 13, 12, 11)$, $d_{Ei} = (5, 4, 3, 2)$, $\alpha = 3$,
$E_s = 1$, $N_0 = 1$, $E_{sI} = 1$, $r_s = 1$): all hypotheses of Theorem 1 hold simultaneously on
`canonicalFadingMeasure`, and the secrecy outage probability equals `secrecyOutageClosedForm`. -/
theorem theorem1_collinearInterferer_benchmark :
    secrecyOutageProb
      (canonicalFadingMeasure 1 collinearBobDistance collinearEveDistance 3
        (collinearBobScale (M := 4) 1 3) (collinearEveScale (M := 4) 1 3))
      (fun ω ↦ canonicalBobSignal ω / (1 + canonicalBobInterference ω))
      (fun ω ↦ canonicalEveSignal ω / (1 + canonicalEveInterference ω)) 1 =
      secrecyOutageClosedForm 1 1 collinearBobDistance collinearEveDistance 3 1
        (collinearBobScale (M := 4) 1 3) (collinearEveScale (M := 4) 1 3) := by
  refine secrecyOutageProb_canonicalFadingMeasure_eq_secrecyOutageClosedForm
    one_pos one_pos
    (by rw [collinearBobDistance_def]; norm_num)
    (by rw [collinearEveDistance_def]; norm_num)
    zero_le_one
    (fun i ↦ by
      fin_cases i <;>
        simp [collinearBobScale_apply, interfererScale_apply, collinearBobInterfererDist_apply] <;>
        norm_num)
    (fun j ↦ by
      fin_cases j <;>
        simp [collinearEveScale_apply, interfererScale_apply, collinearEveInterfererDist_apply] <;>
        norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        revert hij <;>
        simp [collinearBobScale_apply, interfererScale_apply,
          collinearBobInterfererDist_apply] <;>
        norm_num)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        revert hij <;>
        simp [collinearEveScale_apply, interfererScale_apply,
          collinearEveInterfererDist_apply] <;>
        norm_num)
    ?_
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bobShiftParam_apply, eveShiftParam_apply, collinearBobScale_apply,
      collinearEveScale_apply, interfererScale_apply, collinearBobDistance_def,
      collinearEveDistance_def, collinearBobInterfererDist_apply,
      collinearEveInterfererDist_apply] <;>
    norm_num

end Papers.arxiv_1803_09090
