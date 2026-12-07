module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simin Wan, Feng Shu, Jinhui Lu, Guan Gui,
   Jun Wang, Guiyang Xia, Yijin Zhang, Jun Li, Jiangzhou Wang, "Power Allocation Strategy of
   Maximizing Secrecy Rate for Secure Directional Modulation Networks", arXiv:1802.01061 (v2),
   https://arxiv.org/abs/1802.01061. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Directional Modulation Wiretap System Model

This module formalizes the directional modulation (DM) physical-layer security system model
with artificial noise (AN) injection in the presence of a legitimate receiver (Bob) and a
single-antenna eavesdropper (Eve).

## Main declarations

* `Papers.arxiv_1802_01061.pathLoss`: free-space / exponential path-loss coefficient
  $\alpha / d^c$.
* `Papers.arxiv_1802_01061.beamGainSq`: directional beamforming power gain
  $\lvert \mathbf{h}^H \mathbf{v}_b \rvert^2$.
* `Papers.arxiv_1802_01061.anLeakageSq`: artificial-noise leakage power gain
  $\Vert \mathbf{h}^H \mathbf{P}_{AN} \Vert_2^2$.
* `Papers.arxiv_1802_01061.txSignal`: transmitted baseband signal vector combining the
  beamformed confidential message and projected artificial noise.
* `Papers.arxiv_1802_01061.rxSignal`: scalar received baseband signal at a receiver with
  channel vector $\mathbf{h}$ and path-loss coefficient $g$.
* `Papers.arxiv_1802_01061.achievableRateBob`, `Papers.arxiv_1802_01061.achievableRateEve`:
  base-2 achievable transmission rates at Bob and Eve.
* `Papers.arxiv_1802_01061.secrecyRate`: achievable secrecy rate
  $\max\{0, R(\theta_b) - R(\theta_e)\}$.

## Source correspondence

* `arXiv:1802.01061v2` (`Power_Allocation.tex`), Section II, Eqs. (1)–(6).
-/

public section

namespace Papers.arxiv_1802_01061

open scoped Matrix Matrix.Norms.Frobenius

/-- Path-loss coefficient $g = \alpha / d^c$ at distance $d$ with reference attenuation $\alpha$
and path-loss exponent $c$. -/
noncomputable def pathLoss (α d c : ℝ) : ℝ :=
  α / d ^ c

lemma pathLoss_def (α d c : ℝ) : pathLoss α d c = α / d ^ c := by
  rw [pathLoss]

/-- Positivity of the path-loss coefficient for positive reference attenuation and distance. -/
theorem pathLoss_pos {α d c : ℝ} (hα : 0 < α) (hd : 0 < d) : 0 < pathLoss α d c := by
  rw [pathLoss_def]
  exact div_pos hα (Real.rpow_pos_of_pos hd c)

/-- Nonnegativity of the path-loss coefficient for nonnegative reference attenuation and positive
distance. -/
theorem pathLoss_nonneg {α d c : ℝ} (hα : 0 ≤ α) (hd : 0 < d) : 0 ≤ pathLoss α d c := by
  rw [pathLoss_def]
  exact div_nonneg hα (Real.rpow_nonneg hd.le c)

/-- Directional beamforming power gain $\lvert \mathbf{h}^H \mathbf{v}_b \rvert^2$ for a channel
column vector $\mathbf{h} \in \mathbb{C}^{N \times 1}$ and beamforming vector
$\mathbf{v}_b \in \mathbb{C}^{N \times 1}$. -/
noncomputable def beamGainSq {N : ℕ} (h v_b : Matrix (Fin N) (Fin 1) ℂ) : ℝ :=
  ‖(hᴴ * v_b) 0 0‖ ^ 2

lemma beamGainSq_def {N : ℕ} (h v_b : Matrix (Fin N) (Fin 1) ℂ) :
    beamGainSq h v_b = ‖(hᴴ * v_b) 0 0‖ ^ 2 := by
  rw [beamGainSq]

/-- Nonnegativity of the directional beamforming power gain. -/
@[simp]
theorem beamGainSq_nonneg {N : ℕ} (h v_b : Matrix (Fin N) (Fin 1) ℂ) :
    0 ≤ beamGainSq h v_b := by
  rw [beamGainSq_def]
  exact sq_nonneg _

/-- Artificial-noise leakage power gain $\Vert \mathbf{h}^H \mathbf{P}_{AN} \Vert_2^2$ for a
channel column vector $\mathbf{h} \in \mathbb{C}^{N \times 1}$ and artificial-noise projection
matrix $\mathbf{P}_{AN} \in \mathbb{C}^{N \times N}$. -/
noncomputable def anLeakageSq {N : ℕ} (h : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ‖hᴴ * P_AN‖ ^ 2

lemma anLeakageSq_def {N : ℕ} (h : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    anLeakageSq h P_AN = ‖hᴴ * P_AN‖ ^ 2 := by
  rw [anLeakageSq]

/-- Nonnegativity of the artificial-noise leakage power gain. -/
@[simp]
theorem anLeakageSq_nonneg {N : ℕ} (h : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ anLeakageSq h P_AN := by
  rw [anLeakageSq_def]
  exact sq_nonneg _

/-- Explicit coordinate sum formula for the artificial-noise leakage power gain. -/
theorem anLeakageSq_eq_sum {N : ℕ} (h : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    anLeakageSq h P_AN = ∑ j : Fin N, ‖(hᴴ * P_AN) 0 j‖ ^ 2 := by
  rw [anLeakageSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : 0 ≤ ∑ i : Fin 1, ∑ j : Fin N, ‖(hᴴ * P_AN) i j‖ ^ (2 : ℝ) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.sq_sqrt hsum]
  simp

/-- Transmitted baseband signal vector
$\mathbf{s} = \sqrt{\beta P_s}\,\mathbf{v}_b x + \sqrt{(1-\beta)P_s}\,\mathbf{P}_{AN}\mathbf{z}$
from an $N$-antenna transmitter with total power $P_s$ and power allocation factor $\beta$. -/
noncomputable def txSignal {N : ℕ} (P_s β : ℝ) (v_b : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) (x : ℂ) (z : Matrix (Fin N) (Fin 1) ℂ) :
    Matrix (Fin N) (Fin 1) ℂ :=
  ((Real.sqrt (β * P_s) : ℂ) • (x • v_b)) +
    ((Real.sqrt ((1 - β) * P_s) : ℂ) • (P_AN * z))

lemma txSignal_def {N : ℕ} (P_s β : ℝ) (v_b : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) (x : ℂ) (z : Matrix (Fin N) (Fin 1) ℂ) :
    txSignal P_s β v_b P_AN x z =
      ((Real.sqrt (β * P_s) : ℂ) • (x • v_b)) +
        ((Real.sqrt ((1 - β) * P_s) : ℂ) • (P_AN * z)) := by
  rw [txSignal]

/-- Scalar received baseband signal $y = \sqrt{g}\,\mathbf{h}^H \mathbf{s} + n$ at a
single-antenna receiver with path-loss coefficient $g$, channel vector $\mathbf{h}$, transmitted
signal $\mathbf{s}$, and additive noise $n$. -/
noncomputable def rxSignal {N : ℕ} (g : ℝ) (h s : Matrix (Fin N) (Fin 1) ℂ) (n : ℂ) : ℂ :=
  (Real.sqrt g : ℂ) * ((hᴴ * s) 0 0) + n

lemma rxSignal_def {N : ℕ} (g : ℝ) (h s : Matrix (Fin N) (Fin 1) ℂ) (n : ℂ) :
    rxSignal g h s n = (Real.sqrt g : ℂ) * ((hᴴ * s) 0 0) + n := by
  rw [rxSignal]

/-- Expansion of the received baseband signal into desired confidential-message component,
artificial-noise interference component, and receiver noise, for $g \ge 0$, $P_s \ge 0$, and
$\beta \in [0, 1]$. -/
theorem rxSignal_eq_expand {N : ℕ} {g : ℝ} (hg : 0 ≤ g) (P_s β : ℝ)
    (h v_b : Matrix (Fin N) (Fin 1) ℂ)
    (P_AN : Matrix (Fin N) (Fin N) ℂ) (x n : ℂ) (z : Matrix (Fin N) (Fin 1) ℂ) :
    rxSignal g h (txSignal P_s β v_b P_AN x z) n =
      (Real.sqrt (g * β * P_s) : ℂ) * ((hᴴ * v_b) 0 0) * x +
        (Real.sqrt (g * (1 - β) * P_s) : ℂ) * ((hᴴ * P_AN * z) 0 0) + n := by
  rw [rxSignal_def, txSignal_def, Matrix.mul_add, Matrix.add_apply,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc]
  have h1 : Real.sqrt (g * β * P_s) = Real.sqrt g * Real.sqrt (β * P_s) := by
    rw [mul_assoc, Real.sqrt_mul hg]
  have h2 : Real.sqrt (g * (1 - β) * P_s) = Real.sqrt g * Real.sqrt ((1 - β) * P_s) := by
    rw [mul_assoc, Real.sqrt_mul hg]
  rw [h1, h2, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- Achievable information rate $R(\theta_b)$ (in bits/s/Hz) along the legitimate receiver
direction $\theta_b$. -/
noncomputable def achievableRateBob {N : ℕ} (g_ab P_s β σSq : ℝ)
    (h_b v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.logb 2
    (1 + g_ab * β * P_s * beamGainSq h_b v_b /
      (g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq))

lemma achievableRateBob_def {N : ℕ} (g_ab P_s β σSq : ℝ)
    (h_b v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    achievableRateBob g_ab P_s β σSq h_b v_b P_AN =
      Real.logb 2
        (1 + g_ab * β * P_s * beamGainSq h_b v_b /
          (g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq)) := by
  rw [achievableRateBob]

/-- Achievable information rate $R(\theta_e)$ (in bits/s/Hz) along the eavesdropper direction
$\theta_e$. -/
noncomputable def achievableRateEve {N : ℕ} (g_ae P_s β σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  Real.logb 2
    (1 + g_ae * β * P_s * beamGainSq h_e v_b /
      (g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq))

lemma achievableRateEve_def {N : ℕ} (g_ae P_s β σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    achievableRateEve g_ae P_s β σSq h_e v_b P_AN =
      Real.logb 2
        (1 + g_ae * β * P_s * beamGainSq h_e v_b /
          (g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq)) := by
  rw [achievableRateEve]

/-- Achievable secrecy rate $R_s = \max\{0, R(\theta_b) - R(\theta_e)\}$. -/
noncomputable def secrecyRate {N : ℕ} (g_ab g_ae P_s β σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  max 0 (achievableRateBob g_ab P_s β σSq h_b v_b P_AN -
    achievableRateEve g_ae P_s β σSq h_e v_b P_AN)

lemma secrecyRate_def {N : ℕ} (g_ab g_ae P_s β σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    secrecyRate g_ab g_ae P_s β σSq h_b h_e v_b P_AN =
      max 0 (achievableRateBob g_ab P_s β σSq h_b v_b P_AN -
        achievableRateEve g_ae P_s β σSq h_e v_b P_AN) := by
  rw [secrecyRate]

/-- Nonnegativity of the achievable secrecy rate. -/
@[simp]
theorem secrecyRate_nonneg {N : ℕ} (g_ab g_ae P_s β σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ secrecyRate g_ab g_ae P_s β σSq h_b h_e v_b P_AN := by
  rw [secrecyRate_def]
  exact le_max_left 0 _

/-- When all transmit power is allocated to artificial noise ($\beta = 0$), both achievable
rates vanish and the secrecy rate is $0$. -/
@[simp]
theorem secrecyRate_beta_zero {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    secrecyRate g_ab g_ae P_s 0 σSq h_b h_e v_b P_AN = 0 := by
  rw [secrecyRate_def, achievableRateBob_def, achievableRateEve_def]
  simp

end Papers.arxiv_1802_01061

end
