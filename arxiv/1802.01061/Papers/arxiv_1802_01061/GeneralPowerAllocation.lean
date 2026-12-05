module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simin Wan, Feng Shu, Jinhui Lu, Guan Gui,
   Jun Wang, Guiyang Xia, Yijin Zhang, Jun Li, Jiangzhou Wang, "Power Allocation Strategy of
   Maximizing Secrecy Rate for Secure Directional Modulation Networks", arXiv:1802.01061 (v1),
   https://arxiv.org/abs/1802.01061. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_01061.SystemModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# General Max-SR Power Allocation Strategy

This module formalizes the general closed-form optimal power allocation (Max-SR PA) strategy for
secure directional modulation networks with fixed beamforming vector $\mathbf{v}_b$ and
artificial-noise projection matrix $\mathbf{P}_{AN}$.

## Main declarations

* `Papers.arxiv_1802_01061.coeffI`, `coeffJ`, `coeffK`, `coeffL`, `coeffM`: quadratic
  coefficients in the numerator and denominator of the SINR ratio $\phi(\beta) = a(\beta)/b(\beta)$.
* `Papers.arxiv_1802_01061.quadNum`, `Papers.arxiv_1802_01061.quadDen`,
  `Papers.arxiv_1802_01061.rateRatio`: quadratic numerator $a(\beta)$, denominator $b(\beta)$,
  and ratio $\phi(\beta) = a(\beta)/b(\beta)$ satisfying
  $R(\theta_b) - R(\theta_e) = \log_2 \phi(\beta)$.
* `Papers.arxiv_1802_01061.hasDerivAt_rateRatio`, `Papers.arxiv_1802_01061.deriv_rateRatio`:
  exact quotient-rule derivative of $\phi(\beta)$.
* `Papers.arxiv_1802_01061.discriminant`, `beta1`, `beta2`, `beta3`: discriminant $\Delta$ and
  stationary-point candidates for $\phi'(\beta) = 0$.
* `Papers.arxiv_1802_01061.optimalBeta`: closed-form optimal power allocation factor
  $\beta^* \in [0, 1]$ selecting the global maximizer over $[0, 1]$.
* `Papers.arxiv_1802_01061.secrecyRate_le_secrecyRate_optimalBeta`: global optimality of
  $\beta^*$ for the secrecy rate $R_s(\beta)$ on $[0, 1]$.

## Source correspondence

* `arXiv:1802.01061v1` (`Power_Allocation.tex`), Section III.A, Eqs. (7)–(20), Cases 1–3, and
  Algorithm 1.
-/

public section

namespace Papers.arxiv_1802_01061

/-- Quadratic coefficient $I$ in the numerator $a(\beta) = I\beta^2 + J\beta + K$ of $\phi(\beta)$.
-/
noncomputable def coeffI {N : ℕ} (g_ab g_ae P_s : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  g_ab * g_ae * P_s ^ 2 * anLeakageSq h_e P_AN * (anLeakageSq h_b P_AN - beamGainSq h_b v_b)

lemma coeffI_def {N : ℕ} (g_ab g_ae P_s : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    coeffI g_ab g_ae P_s h_b h_e v_b P_AN =
      g_ab * g_ae * P_s ^ 2 * anLeakageSq h_e P_AN *
        (anLeakageSq h_b P_AN - beamGainSq h_b v_b) := by
  rw [coeffI]

/-- Linear coefficient $J$ in the numerator $a(\beta) = I\beta^2 + J\beta + K$ of $\phi(\beta)$.
-/
noncomputable def coeffJ {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  g_ab * P_s * (beamGainSq h_b v_b - anLeakageSq h_b P_AN) *
      (g_ae * P_s * anLeakageSq h_e P_AN + σSq) -
    g_ae * P_s * anLeakageSq h_e P_AN * (g_ab * P_s * anLeakageSq h_b P_AN + σSq)

lemma coeffJ_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      g_ab * P_s * (beamGainSq h_b v_b - anLeakageSq h_b P_AN) *
          (g_ae * P_s * anLeakageSq h_e P_AN + σSq) -
        g_ae * P_s * anLeakageSq h_e P_AN * (g_ab * P_s * anLeakageSq h_b P_AN + σSq) := by
  rw [coeffJ]

/-- Constant coefficient $K$ shared by $a(\beta)$ and $b(\beta)$ in $\phi(\beta)$. -/
noncomputable def coeffK {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (g_ab * P_s * anLeakageSq h_b P_AN + σSq) * (g_ae * P_s * anLeakageSq h_e P_AN + σSq)

lemma coeffK_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    coeffK g_ab g_ae P_s σSq h_b h_e P_AN =
      (g_ab * P_s * anLeakageSq h_b P_AN + σSq) *
        (g_ae * P_s * anLeakageSq h_e P_AN + σSq) := by
  rw [coeffK]

/-- Quadratic coefficient $L$ in the denominator $b(\beta) = L\beta^2 + M\beta + K$ of
$\phi(\beta)$. -/
noncomputable def coeffL {N : ℕ} (g_ab g_ae P_s : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  g_ab * g_ae * P_s ^ 2 * anLeakageSq h_b P_AN * (anLeakageSq h_e P_AN - beamGainSq h_e v_b)

lemma coeffL_def {N : ℕ} (g_ab g_ae P_s : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    coeffL g_ab g_ae P_s h_b h_e v_b P_AN =
      g_ab * g_ae * P_s ^ 2 * anLeakageSq h_b P_AN *
        (anLeakageSq h_e P_AN - beamGainSq h_e v_b) := by
  rw [coeffL]

/-- Linear coefficient $M$ in the denominator $b(\beta) = L\beta^2 + M\beta + K$ of $\phi(\beta)$.
-/
noncomputable def coeffM {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  g_ae * P_s * (beamGainSq h_e v_b - anLeakageSq h_e P_AN) *
      (g_ab * P_s * anLeakageSq h_b P_AN + σSq) -
    g_ab * P_s * anLeakageSq h_b P_AN * (g_ae * P_s * anLeakageSq h_e P_AN + σSq)

lemma coeffM_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      g_ae * P_s * (beamGainSq h_e v_b - anLeakageSq h_e P_AN) *
          (g_ab * P_s * anLeakageSq h_b P_AN + σSq) -
        g_ab * P_s * anLeakageSq h_b P_AN * (g_ae * P_s * anLeakageSq h_e P_AN + σSq) := by
  rw [coeffM]

/-- Positivity of the constant coefficient $K$ when $g_{ab}, g_{ae}, P_s \ge 0$ and $\sigma^2 > 0$.
-/
theorem coeffK_pos {N : ℕ} {g_ab g_ae P_s σSq : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (h_b h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    0 < coeffK g_ab g_ae P_s σSq h_b h_e P_AN := by
  rw [coeffK_def]
  have hb : 0 ≤ g_ab * P_s * anLeakageSq h_b P_AN :=
    mul_nonneg (mul_nonneg hg_ab hP) (anLeakageSq_nonneg h_b P_AN)
  have he : 0 ≤ g_ae * P_s * anLeakageSq h_e P_AN :=
    mul_nonneg (mul_nonneg hg_ae hP) (anLeakageSq_nonneg h_e P_AN)
  exact mul_pos (by linarith) (by linarith)

/-- Quadratic numerator $a(\beta) = I\beta^2 + J\beta + K$ of $\phi(\beta)$. -/
noncomputable def quadNum {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) : ℝ :=
  coeffI g_ab g_ae P_s h_b h_e v_b P_AN * β ^ 2 +
    coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * β +
    coeffK g_ab g_ae P_s σSq h_b h_e P_AN

lemma quadNum_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      coeffI g_ab g_ae P_s h_b h_e v_b P_AN * β ^ 2 +
        coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * β +
        coeffK g_ab g_ae P_s σSq h_b h_e P_AN := by
  rw [quadNum]

/-- Quadratic denominator $b(\beta) = L\beta^2 + M\beta + K$ of $\phi(\beta)$. -/
noncomputable def quadDen {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) : ℝ :=
  coeffL g_ab g_ae P_s h_b h_e v_b P_AN * β ^ 2 +
    coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN * β +
    coeffK g_ab g_ae P_s σSq h_b h_e P_AN

lemma quadDen_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      coeffL g_ab g_ae P_s h_b h_e v_b P_AN * β ^ 2 +
        coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN * β +
        coeffK g_ab g_ae P_s σSq h_b h_e P_AN := by
  rw [quadDen]

/-- Factored form of $a(\beta)$ in terms of Bob's total received power and Eve's
interference-plus-noise power. -/
theorem quadNum_eq_prod {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      (g_ab * β * P_s * beamGainSq h_b v_b +
          g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) *
        (g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) := by
  rw [quadNum_def, coeffI_def, coeffJ_def, coeffK_def]
  ring

/-- Factored form of $b(\beta)$ in terms of Eve's total received power and Bob's
interference-plus-noise power. -/
theorem quadDen_eq_prod {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      (g_ae * β * P_s * beamGainSq h_e v_b +
          g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) *
        (g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) := by
  rw [quadDen_def, coeffL_def, coeffM_def, coeffK_def]
  ring

/-- Strict positivity of $a(\beta)$ across the entire power-allocation interval $\beta \in [0, 1]$,
showing that $a(\beta) = 0$ has no roots in $[0, 1]$. -/
theorem quadNum_pos {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    0 < quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β := by
  rw [quadNum_eq_prod]
  have h1 : 0 ≤ g_ab * β * P_s * beamGainSq h_b v_b :=
    mul_nonneg (mul_nonneg (mul_nonneg hg_ab hβ0) hP) (beamGainSq_nonneg h_b v_b)
  have h2 : 0 ≤ g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN :=
    mul_nonneg (mul_nonneg (mul_nonneg hg_ab (sub_nonneg.mpr hβ1)) hP)
      (anLeakageSq_nonneg h_b P_AN)
  have h3 : 0 ≤ g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN :=
    mul_nonneg (mul_nonneg (mul_nonneg hg_ae (sub_nonneg.mpr hβ1)) hP)
      (anLeakageSq_nonneg h_e P_AN)
  exact mul_pos (by linarith) (by linarith)

/-- Strict positivity of $b(\beta)$ across the entire power-allocation interval $\beta \in [0, 1]$,
showing that $b(\beta) = 0$ has no roots in $[0, 1]$. -/
theorem quadDen_pos {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    0 < quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β := by
  rw [quadDen_eq_prod]
  have h1 : 0 ≤ g_ae * β * P_s * beamGainSq h_e v_b :=
    mul_nonneg (mul_nonneg (mul_nonneg hg_ae hβ0) hP) (beamGainSq_nonneg h_e v_b)
  have h2 : 0 ≤ g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN :=
    mul_nonneg (mul_nonneg (mul_nonneg hg_ae (sub_nonneg.mpr hβ1)) hP)
      (anLeakageSq_nonneg h_e P_AN)
  have h3 : 0 ≤ g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN :=
    mul_nonneg (mul_nonneg (mul_nonneg hg_ab (sub_nonneg.mpr hβ1)) hP)
      (anLeakageSq_nonneg h_b P_AN)
  exact mul_pos (by linarith) (by linarith)

/-- Rational quadratic SINR ratio $\phi(\beta) = a(\beta) / b(\beta)$. -/
noncomputable def rateRatio {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) : ℝ :=
  quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β /
    quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β

lemma rateRatio_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β /
        quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β := by
  rw [rateRatio]

/-- Strict positivity of $\phi(\beta)$ on $\beta \in [0, 1]$. -/
theorem rateRatio_pos {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    0 < rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN β := by
  rw [rateRatio_def]
  exact div_pos
    (quadNum_pos hg_ab hg_ae hP hσ hβ0 hβ1 h_b h_e v_b P_AN)
    (quadDen_pos hg_ab hg_ae hP hσ hβ0 hβ1 h_b h_e v_b P_AN)

/-- At $\beta = 0$, $\phi(0) = 1$ whenever $K \ne 0$. -/
theorem rateRatio_zero {N : ℕ} {g_ab g_ae P_s σSq : ℝ}
    {h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ} {P_AN : Matrix (Fin N) (Fin N) ℂ}
    (hK : coeffK g_ab g_ae P_s σSq h_b h_e P_AN ≠ 0) :
    rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN 0 = 1 := by
  rw [rateRatio_def, quadNum_def, quadDen_def]
  simp [div_self hK]

/-- Exact representation of the rate difference $R(\theta_b) - R(\theta_e) = \log_2 \phi(\beta)$
for all $\beta \in [0, 1]$. -/
theorem rate_diff_eq_logb_rateRatio {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    achievableRateBob g_ab P_s β σSq h_b v_b P_AN -
      achievableRateEve g_ae P_s β σSq h_e v_b P_AN =
        Real.logb 2 (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN β) := by
  have hb_den : 0 < g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq := by
    have : 0 ≤ g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN :=
      mul_nonneg (mul_nonneg (mul_nonneg hg_ab (sub_nonneg.mpr hβ1)) hP)
        (anLeakageSq_nonneg h_b P_AN)
    linarith
  have he_den : 0 < g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq := by
    have : 0 ≤ g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN :=
      mul_nonneg (mul_nonneg (mul_nonneg hg_ae (sub_nonneg.mpr hβ1)) hP)
        (anLeakageSq_nonneg h_e P_AN)
    linarith
  have hb_num : 0 < g_ab * β * P_s * beamGainSq h_b v_b +
      g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq := by
    have : 0 ≤ g_ab * β * P_s * beamGainSq h_b v_b :=
      mul_nonneg (mul_nonneg (mul_nonneg hg_ab hβ0) hP) (beamGainSq_nonneg h_b v_b)
    linarith
  have he_num : 0 < g_ae * β * P_s * beamGainSq h_e v_b +
      g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq := by
    have : 0 ≤ g_ae * β * P_s * beamGainSq h_e v_b :=
      mul_nonneg (mul_nonneg (mul_nonneg hg_ae hβ0) hP) (beamGainSq_nonneg h_e v_b)
    linarith
  have h1 : 1 + g_ab * β * P_s * beamGainSq h_b v_b /
      (g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) =
      (g_ab * β * P_s * beamGainSq h_b v_b +
        g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) /
      (g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) := by
    rw [one_add_div hb_den.ne']
    ring
  have h2 : 1 + g_ae * β * P_s * beamGainSq h_e v_b /
      (g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) =
      (g_ae * β * P_s * beamGainSq h_e v_b +
        g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) /
      (g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) := by
    rw [one_add_div he_den.ne']
    ring
  have hq1 : 0 < (g_ab * β * P_s * beamGainSq h_b v_b +
      g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) /
      (g_ab * (1 - β) * P_s * anLeakageSq h_b P_AN + σSq) :=
    div_pos hb_num hb_den
  have hq2 : 0 < (g_ae * β * P_s * beamGainSq h_e v_b +
      g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) /
      (g_ae * (1 - β) * P_s * anLeakageSq h_e P_AN + σSq) :=
    div_pos he_num he_den
  rw [achievableRateBob_def, achievableRateEve_def, h1, h2,
    ← Real.logb_div hq1.ne' hq2.ne', rateRatio_def, quadNum_eq_prod, quadDen_eq_prod]
  congr 1
  field_simp [hb_den.ne', he_den.ne']

/-- Secrecy rate expressed directly in terms of $\phi(\beta)$. -/
theorem secrecyRate_eq_max_zero_logb_rateRatio {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    secrecyRate g_ab g_ae P_s β σSq h_b h_e v_b P_AN =
      max 0 (Real.logb 2 (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN β)) := by
  rw [secrecyRate_def, rate_diff_eq_logb_rateRatio hg_ab hg_ae hP hσ hβ0 hβ1]

/-- Numerator quadratic $(IM - JL)\beta^2 + 2K(I - L)\beta + K(J - M)$ in the derivative
$\phi'(\beta)$. -/
noncomputable def rateRatioDerivNum {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) : ℝ :=
  let I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  let J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  let K := coeffK g_ab g_ae P_s σSq h_b h_e P_AN
  let L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  let M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  (I * M - J * L) * β ^ 2 + 2 * K * (I - L) * β + K * (J - M)

lemma rateRatioDerivNum_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) *
          β ^ 2 +
        2 * coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
          (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN) * β +
        coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
          (coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN -
            coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  rw [rateRatioDerivNum]

/-- Quotient-rule derivative of $\phi(\beta)$ at any point where $b(\beta) \ne 0$. -/
theorem hasDerivAt_rateRatio {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) {β : ℝ}
    (hb : quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β ≠ 0) :
    HasDerivAt (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN)
      (rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β /
        quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β ^ 2) β := by
  set I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  set J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  set K := coeffK g_ab g_ae P_s σSq h_b h_e P_AN
  set L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  set M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  have ha_deriv : HasDerivAt (quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN)
      (2 * I * β + J) β := by
    have hfn : quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN =
        fun x ↦ I * x ^ 2 + J * x + K := by
      ext x; rw [quadNum_def]
    rw [hfn]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_pow 2 β).const_mul I).add ((hasDerivAt_id β).const_mul J)).add_const K
  have hb_deriv : HasDerivAt (quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN)
      (2 * L * β + M) β := by
    have hfn : quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN =
        fun x ↦ L * x ^ 2 + M * x + K := by
      ext x; rw [quadDen_def]
    rw [hfn]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_pow 2 β).const_mul L).add ((hasDerivAt_id β).const_mul M)).add_const K
  have hfn_ratio : rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      fun x ↦ quadNum g_ab g_ae P_s σSq h_b h_e v_b P_AN x /
        quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN x := by
    ext x; rw [rateRatio_def]
  rw [hfn_ratio]
  convert ha_deriv.div hb_deriv hb using 2
  rw [rateRatioDerivNum_def, quadNum_def, quadDen_def]
  dsimp [I, J, K, L, M]
  ring

/-- Derivative of $\phi(\beta)$ via `deriv` at any point where $b(\beta) \ne 0$. -/
theorem deriv_rateRatio {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) {β : ℝ}
    (hb : quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β ≠ 0) :
    deriv (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN) β =
      rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β /
        quadDen g_ab g_ae P_s σSq h_b h_e v_b P_AN β ^ 2 :=
  (hasDerivAt_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hb).deriv

/-- Discriminant $\Delta = K^2(I - L)^2 - K(IM - JL)(J - M)$ of the stationary-point quadratic. -/
noncomputable def discriminant {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  let J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  let K := coeffK g_ab g_ae P_s σSq h_b h_e P_AN
  let L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  let M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  K ^ 2 * (I - L) ^ 2 - K * (I * M - J * L) * (J - M)

lemma discriminant_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      coeffK g_ab g_ae P_s σSq h_b h_e P_AN ^ 2 *
          (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN) ^ 2 -
        coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
          (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
            coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) *
          (coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN -
            coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  rw [discriminant]

/-- First stationary-point candidate $\beta_1 = \frac{-K(I - L) + \sqrt{\Delta}}{IM - JL}$. -/
noncomputable def beta1 {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  let J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  let K := coeffK g_ab g_ae P_s σSq h_b h_e P_AN
  let L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  let M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  (-K * (I - L) + Real.sqrt (discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN)) /
    (I * M - J * L)

lemma beta1_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      (-coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
            (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN) +
          Real.sqrt (discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN)) /
        (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) := by
  rw [beta1]

/-- Second stationary-point candidate $\beta_2 = \frac{-K(I - L) - \sqrt{\Delta}}{IM - JL}$. -/
noncomputable def beta2 {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  let J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  let K := coeffK g_ab g_ae P_s σSq h_b h_e P_AN
  let L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  let M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  (-K * (I - L) - Real.sqrt (discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN)) /
    (I * M - J * L)

lemma beta2_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      (-coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
            (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN) -
          Real.sqrt (discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN)) /
        (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) := by
  rw [beta2]

/-- Degenerate stationary-point candidate $\beta_3 = \frac{M - J}{2(I - L)}$ when $IM - JL = 0$.
-/
noncomputable def beta3 {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  let J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  let L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  let M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  (M - J) / (2 * (I - L))

lemma beta3_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      (coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN - coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN) /
        (2 * (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN)) := by
  rw [beta3]

/-- Quadratic factorization of the derivative numerator when $IM - JL \ne 0$ and $\Delta \ge 0$. -/
theorem rateRatioDerivNum_eq_mul_roots {N : ℕ} {g_ab g_ae P_s σSq : ℝ}
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ)
    (hA : coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0)
    (hΔ : 0 ≤ discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN) (β : ℝ) :
    rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) *
        (β - beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN) *
        (β - beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  have hsq : Real.sqrt (discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN) ^ 2 =
      discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN :=
    Real.sq_sqrt hΔ
  rw [rateRatioDerivNum_def, beta1_def, beta2_def]
  field_simp [hA]
  ring_nf
  rw [hsq, discriminant_def]
  ring

/-- Linear factorization of the derivative numerator when $IM - JL = 0$ and $I - L \ne 0$. -/
theorem rateRatioDerivNum_eq_linear_root {N : ℕ} {g_ab g_ae P_s σSq : ℝ}
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ)
    (hA : coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN = 0)
    (hIL : coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0)
    (β : ℝ) :
    rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      2 * coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
        (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN) *
        (β - beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  rw [rateRatioDerivNum_def, beta3_def, hA]
  field_simp [hIL]
  ring

/-- Completing-the-square identity for the derivative numerator:
$4(IM - JL) P(\beta) = (2(IM - JL)\beta + 2K(I - L))^2 - 4\Delta$. -/
theorem four_mul_lead_mul_rateRatioDerivNum {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) (β : ℝ) :
    4 * (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) *
        rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β =
      (2 * (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
            coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) * β +
          2 * coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
            (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN)) ^ 2 -
        4 * discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN := by
  rw [rateRatioDerivNum_def, discriminant_def]
  ring

/-- When $\Delta < 0$ and $IM - JL > 0$ (Case 1), $\phi(\beta)$ is strictly increasing on
$[0, 1]$, so $\beta^* = 1$ uniquely maximizes $\phi(\beta)$ on $[0, 1]$. -/
theorem rateRatio_strictMonoOn_of_disc_neg {N : ℕ} {g_ab g_ae P_s σSq : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ)
    (hΔ : discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN < 0)
    (hA : 0 < coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN) :
    StrictMonoOn (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
  · intro β hβ
    have hden := (quadDen_pos hg_ab hg_ae hP hσ hβ.1 hβ.2 h_b h_e v_b P_AN).ne'
    exact (hasDerivAt_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN
      hden).continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Icc] at hβ
    have hden := quadDen_pos hg_ab hg_ae hP hσ hβ.1.le hβ.2.le h_b h_e v_b P_AN
    rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne']
    refine div_pos ?_ (sq_pos_of_pos hden)
    have hsq := four_mul_lead_mul_rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β
    have hnonneg : 0 ≤ (2 *
        (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
            coeffL g_ab g_ae P_s h_b h_e v_b P_AN) * β +
        2 * coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
          (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN)) ^ 2 :=
      sq_nonneg _
    nlinarith

/-- When $\Delta < 0$ and $IM - JL < 0$ (Case 3), $\phi(\beta)$ is strictly decreasing on
$[0, 1]$, so $\beta^* = 0$ uniquely maximizes $\phi(\beta)$ on $[0, 1]$ and $R_s^* = 0$. -/
theorem rateRatio_strictAntiOn_of_disc_neg {N : ℕ} {g_ab g_ae P_s σSq : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ)
    (hΔ : discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN < 0)
    (hA : coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN < 0) :
    StrictAntiOn (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ ?_
  · intro β hβ
    have hden := (quadDen_pos hg_ab hg_ae hP hσ hβ.1 hβ.2 h_b h_e v_b P_AN).ne'
    exact (hasDerivAt_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN
      hden).continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Icc] at hβ
    have hden := quadDen_pos hg_ab hg_ae hP hσ hβ.1.le hβ.2.le h_b h_e v_b P_AN
    rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne']
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hden)
    have hsq := four_mul_lead_mul_rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN β
    have hnonneg : 0 ≤ (2 *
        (coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
            coeffL g_ab g_ae P_s h_b h_e v_b P_AN) * β +
        2 * coeffK g_ab g_ae P_s σSq h_b h_e P_AN *
          (coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN)) ^ 2 :=
      sq_nonneg _
    nlinarith

/-- Pick the point from a nonempty list maximizing a real-valued objective `f`, breaking
ties toward the earlier element. -/
noncomputable def argmaxList (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: xs =>
    let y := argmaxList f xs
    if f x ≥ f y then x else y

private lemma argmaxList_mem {f : ℝ → ℝ} : ∀ {xs : List ℝ}, xs ≠ [] → argmaxList f xs ∈ xs
  | [], h => absurd rfl h
  | [x], _ => by simp [argmaxList]
  | x :: y :: xs, _ => by
    simp only [argmaxList]
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (argmaxList_mem (List.cons_ne_nil y xs))

private lemma le_argmaxList {f : ℝ → ℝ} :
    ∀ {xs : List ℝ} {z : ℝ}, z ∈ xs → f z ≤ f (argmaxList f xs)
  | [], _, hz => by simp at hz
  | [x], z, hz => by
    simp only [List.mem_singleton] at hz
    subst hz
    simp [argmaxList]
  | x :: y :: xs, z, hz => by
    simp only [argmaxList]
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz'
    · split_ifs with h
      · exact le_rfl
      · linarith
    · have h1 := @le_argmaxList f (y :: xs) z (by simpa using hz')
      split_ifs with h
      · exact h1.trans h
      · exact h1

/-- Candidate list of power allocation factors in $[0, 1]$ constructed by the general Max-SR
strategy (endpoints $0, 1$ together with any interior stationary points). -/
noncomputable def generalCandidates {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : List ℝ :=
  if coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN = 0 then
    if coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
        0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
        beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
      [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1]
    else
      [0, 1]
  else if 0 ≤ discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN then
    [0] ++
      (if 0 < beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
          beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
        [beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN]
      else []) ++
      (if 0 < beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
          beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
        [beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN]
      else []) ++ [1]
  else if 0 < coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN then
    [1]
  else
    [0]

lemma generalCandidates_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      if coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN = 0 then
        if coeffI g_ab g_ae P_s h_b h_e v_b P_AN - coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
            0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
            beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
          [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1]
        else
          [0, 1]
      else if 0 ≤ discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN then
        [0] ++
          (if 0 < beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
              beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
            [beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN]
          else []) ++
          (if 0 < beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
              beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
            [beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN]
          else []) ++ [1]
      else if 0 < coeffI g_ab g_ae P_s h_b h_e v_b P_AN *
            coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
            coeffL g_ab g_ae P_s h_b h_e v_b P_AN then
        [1]
      else
        [0] := by
  rw [generalCandidates]

/-- Closed-form optimal power allocation factor $\beta^* \in [0, 1]$ for maximizing secrecy rate
with fixed beamforming vector $\mathbf{v}_b$ and artificial-noise projection matrix
$\mathbf{P}_{AN}$. -/
noncomputable def optimalBeta {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  argmaxList (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN)
    (generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN)

lemma optimalBeta_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    optimalBeta g_ab g_ae P_s σSq h_b h_e v_b P_AN =
      argmaxList (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN)
        (generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  rw [optimalBeta]

private lemma generalCandidates_nonempty {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN ≠ [] := by
  rw [generalCandidates_def]
  split_ifs <;> simp

private lemma generalCandidates_mem_Icc {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) {x : ℝ}
    (hx : x ∈ generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [generalCandidates_def] at hx
  by_cases hA : coeffI g_ab g_ae P_s h_b h_e v_b P_AN * coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN * coeffL g_ab g_ae P_s h_b h_e v_b P_AN = 0
  · simp only [hA, ↓reduceIte] at hx
    by_cases hlin : coeffI g_ab g_ae P_s h_b h_e v_b P_AN -
        coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
        0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
        beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1
    · rw [show (if coeffI g_ab g_ae P_s h_b h_e v_b P_AN -
          coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
          0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
          beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
        [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1] else [0, 1]) =
        [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1] from
          ite_eq_left_iff.mpr fun h ↦ absurd hlin h] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨hlin.2.1.le, hlin.2.2.le⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · rw [show (if coeffI g_ab g_ae P_s h_b h_e v_b P_AN -
          coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
          0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
          beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
        [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1] else [0, 1]) =
        [0, 1] from ite_eq_right_iff.mpr fun h ↦ absurd h hlin] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
  · simp only [hA, ↓reduceIte] at hx
    by_cases hΔ : 0 ≤ discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN
    · simp only [hΔ, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
      rcases hx with ((rfl | h1) | h2) | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · by_cases hb1 : 0 < beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
            beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1
        · simp only [hb1, and_self, ↓reduceIte, List.mem_singleton] at h1
          subst h1; exact ⟨hb1.1.le, hb1.2.le⟩
        · simp only [hb1, ↓reduceIte, List.not_mem_nil] at h1
      · by_cases hb2 : 0 < beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
            beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1
        · simp only [hb2, and_self, ↓reduceIte, List.mem_singleton] at h2
          subst h2; exact ⟨hb2.1.le, hb2.2.le⟩
        · simp only [hb2, ↓reduceIte, List.not_mem_nil] at h2
      · exact ⟨zero_le_one, le_rfl⟩
    · simp only [hΔ, ↓reduceIte] at hx
      by_cases hApos : 0 < coeffI g_ab g_ae P_s h_b h_e v_b P_AN *
          coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
          coeffL g_ab g_ae P_s h_b h_e v_b P_AN
      · simp only [hApos, ↓reduceIte, List.mem_singleton] at hx
        subst hx; exact ⟨zero_le_one, le_rfl⟩
      · simp only [hApos, ↓reduceIte, List.mem_singleton] at hx
        subst hx; exact ⟨le_rfl, zero_le_one⟩

/-- Feasibility of the optimal power allocation factor: $\beta^* \in [0, 1]$. -/
theorem optimalBeta_mem_Icc {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    optimalBeta g_ab g_ae P_s σSq h_b h_e v_b P_AN ∈ Set.Icc (0 : ℝ) 1 := by
  unfold optimalBeta
  exact generalCandidates_mem_Icc g_ab g_ae P_s σSq h_b h_e v_b P_AN
    (argmaxList_mem (generalCandidates_nonempty g_ab g_ae P_s σSq h_b h_e v_b P_AN))

/-- Every candidate in `generalCandidates` has SINR ratio at most $\phi(\beta^*)$. -/
theorem rateRatio_le_rateRatio_optimalBeta_of_mem {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) {c : ℝ}
    (hc : c ∈ generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN) :
    rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN c ≤
      rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN
        (optimalBeta g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  unfold optimalBeta
  exact le_argmaxList hc

private lemma endpoint_bound_of_deriv_const_sign {f : ℝ → ℝ} {u v : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc u v))
    (hf_deriv : ∀ x ∈ Set.Ioo u v, HasDerivAt f (deriv f x) x)
    (hsign : (∀ x ∈ Set.Ioo u v, 0 ≤ deriv f x) ∨ (∀ x ∈ Set.Ioo u v, deriv f x ≤ 0)) :
    ∀ x ∈ Set.Icc u v, f x ≤ max (f u) (f v) := by
  intro x hx
  rcases hsign with hpos | hneg
  · have hmono : MonotoneOn f (Set.Icc u v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u v) hf_cont ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hf_deriv y hy).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy; exact hpos y hy
    exact (hmono hx ⟨hx.1.trans hx.2, le_rfl⟩ hx.2).trans (le_max_right _ _)
  · have hanti : AntitoneOn f (Set.Icc u v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u v) hf_cont ?_ ?_
      · intro y hy
        rw [interior_Icc] at hy
        exact (hf_deriv y hy).differentiableAt.differentiableWithinAt
      · intro y hy; rw [interior_Icc] at hy; exact hneg y hy
    exact (hanti ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1).trans (le_max_left _ _)

private lemma interval_split_one {f : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ x ∈ Set.Icc 0 c, f x ≤ max (f 0) (f c))
    (h2 : ∀ x ∈ Set.Icc c 1, f x ≤ max (f c) (f 1)) :
    ∀ x ∈ Set.Icc 0 1, f x ≤ max (max (f 0) (f c)) (f 1) := by
  intro x hx
  rcases le_total x c with hxc | hcx
  · exact (h1 x ⟨hx.1, hxc⟩).trans (le_max_left _ _)
  · have := h2 x ⟨hcx, hx.2⟩
    exact this.trans (max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _))

/-- Global optimality of $\beta^*$ for the SINR ratio $\phi(\beta)$ over $[0, 1]$. -/
theorem rateRatio_le_rateRatio_optimalBeta {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN β ≤
      rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN
        (optimalBeta g_ab g_ae P_s σSq h_b h_e v_b P_AN) := by
  set φ := rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN
  set I := coeffI g_ab g_ae P_s h_b h_e v_b P_AN
  set J := coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN
  set K := coeffK g_ab g_ae P_s σSq h_b h_e P_AN
  set L := coeffL g_ab g_ae P_s h_b h_e v_b P_AN
  set M := coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN
  set A := I * M - J * L
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    intro x hx
    have hden := (quadDen_pos hg_ab hg_ae hP hσ hx.1 hx.2 h_b h_e v_b P_AN).ne'
    exact (hasDerivAt_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN
      hden).continuousAt.continuousWithinAt
  have hφ_hasDeriv : ∀ {u v : ℝ}, 0 ≤ u → v ≤ 1 →
      ∀ x ∈ Set.Ioo u v, HasDerivAt φ (deriv φ x) x := by
    intro u v hu hv x hx
    have hden := (quadDen_pos hg_ab hg_ae hP hσ (hu.trans hx.1.le) (hx.2.le.trans hv)
      h_b h_e v_b P_AN).ne'
    have hd := hasDerivAt_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden
    rwa [hd.deriv]
  suffices hcand : ∃ c ∈ generalCandidates g_ab g_ae P_s σSq h_b h_e v_b P_AN, φ β ≤ φ c by
    rcases hcand with ⟨c, hc_mem, hc_le⟩
    exact hc_le.trans
      (rateRatio_le_rateRatio_optimalBeta_of_mem g_ab g_ae P_s σSq h_b h_e v_b P_AN hc_mem)
  rw [generalCandidates_def]
  by_cases hA : A = 0
  · simp only [show coeffI g_ab g_ae P_s h_b h_e v_b P_AN *
        coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
        coeffL g_ab g_ae P_s h_b h_e v_b P_AN = 0 from hA,
      ↓reduceIte]
    have hKpos := coeffK_pos hg_ab hg_ae hP hσ h_b h_e P_AN
    by_cases hlin : I - L ≠ 0 ∧ 0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
        beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1
    · rw [show (if coeffI g_ab g_ae P_s h_b h_e v_b P_AN -
          coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
          0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
          beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
        [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1] else [0, 1]) =
        [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1] from
          ite_eq_left_iff.mpr fun h ↦ absurd hlin h]
      set b3 := beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN
      have hbound : φ β ≤ max (max (φ 0) (φ b3)) (φ 1) := by
        refine interval_split_one ?_ ?_ β hβ
        · refine endpoint_bound_of_deriv_const_sign
            (hφ_cont.mono (Set.Icc_subset_Icc_right hlin.2.2.le))
            (hφ_hasDeriv le_rfl hlin.2.2.le) ?_
          rcases lt_or_gt_of_ne hlin.1 with hIL | hIL
          · left; intro x hx
            have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le (hx.2.le.trans hlin.2.2.le)
              h_b h_e v_b P_AN
            rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
              rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hlin.1]
            exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hIL.le) (sub_nonpos.mpr hx.2.le))
              (sq_nonneg _)
          · right; intro x hx
            have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le (hx.2.le.trans hlin.2.2.le)
              h_b h_e v_b P_AN
            rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
              rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hlin.1]
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
              (by positivity) (sub_nonpos.mpr hx.2.le)) (sq_nonneg _)
        · refine endpoint_bound_of_deriv_const_sign
            (hφ_cont.mono (Set.Icc_subset_Icc_left hlin.2.1.le))
            (hφ_hasDeriv hlin.2.1.le le_rfl) ?_
          rcases lt_or_gt_of_ne hlin.1 with hIL | hIL
          · right; intro x hx
            have hden := quadDen_pos hg_ab hg_ae hP hσ (hlin.2.1.le.trans hx.1.le) hx.2.le
              h_b h_e v_b P_AN
            rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
              rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hlin.1]
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hIL.le) (sub_nonneg.mpr hx.1.le))
              (sq_nonneg _)
          · left; intro x hx
            have hden := quadDen_pos hg_ab hg_ae hP hσ (hlin.2.1.le.trans hx.1.le) hx.2.le
              h_b h_e v_b P_AN
            rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
              rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hlin.1]
            exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx.1.le)) (sq_nonneg _)
      rcases le_max_iff.mp hbound with h03 | h1
      · rcases le_max_iff.mp h03 with h0 | h3
        · exact ⟨0, by simp, h0⟩
        · exact ⟨b3, by simp, h3⟩
      · exact ⟨1, by simp, h1⟩
    · rw [show (if coeffI g_ab g_ae P_s h_b h_e v_b P_AN -
          coeffL g_ab g_ae P_s h_b h_e v_b P_AN ≠ 0 ∧
          0 < beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN ∧
          beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN < 1 then
        [0, beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN, 1] else [0, 1]) =
        [0, 1] from ite_eq_right_iff.mpr fun h ↦ absurd h hlin]
      have hbound : φ β ≤ max (φ 0) (φ 1) := by
        refine endpoint_bound_of_deriv_const_sign hφ_cont (hφ_hasDeriv le_rfl le_rfl) ?_ β hβ
        by_cases hIL : I - L = 0
        · have hconst : ∀ x, rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN x =
              K * (J - M) := by
            intro x
            rw [rateRatioDerivNum_def]
            dsimp [A, I, J, K, L, M] at hA hIL ⊢
            rw [hA, hIL]
            ring
          rcases le_total 0 (K * (J - M)) with hpos | hneg
          · left; intro x hx
            have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le hx.2.le h_b h_e v_b P_AN
            rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne', hconst]
            exact div_nonneg hpos (sq_nonneg _)
          · right; intro x hx
            have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le hx.2.le h_b h_e v_b P_AN
            rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne', hconst]
            exact div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)
        · push Not at hlin
          set b3 := beta3 g_ab g_ae P_s σSq h_b h_e v_b P_AN
          have hb3_out : b3 ≤ 0 ∨ 1 ≤ b3 := by
            rcases le_or_gt b3 0 with hle | hgt
            · exact Or.inl hle
            · exact Or.inr (hlin hIL hgt)
          rcases hb3_out with hb3_le0 | hb3_ge1
          · rcases lt_or_gt_of_ne hIL with hILlt | hILgt
            · right; intro x hx
              have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le hx.2.le h_b h_e v_b P_AN
              rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
                rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hIL]
              have hxb : 0 ≤ x - b3 := by linarith [hx.1]
              exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by positivity) hILlt.le) hxb) (sq_nonneg _)
            · left; intro x hx
              have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le hx.2.le h_b h_e v_b P_AN
              rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
                rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hIL]
              have hxb : 0 ≤ x - b3 := by linarith [hx.1]
              exact div_nonneg (mul_nonneg (by positivity) hxb) (sq_nonneg _)
          · rcases lt_or_gt_of_ne hIL with hILlt | hILgt
            · left; intro x hx
              have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le hx.2.le h_b h_e v_b P_AN
              rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
                rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hIL]
              have hxb : x - b3 ≤ 0 := by linarith [hx.2]
              exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos
                (mul_nonpos_of_nonneg_of_nonpos (by positivity) hILlt.le) hxb) (sq_nonneg _)
            · right; intro x hx
              have hden := quadDen_pos hg_ab hg_ae hP hσ hx.1.le hx.2.le h_b h_e v_b P_AN
              rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hden.ne',
                rateRatioDerivNum_eq_linear_root h_b h_e v_b P_AN hA hIL]
              have hxb : x - b3 ≤ 0 := by linarith [hx.2]
              exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
                (by positivity) hxb) (sq_nonneg _)
      rcases le_max_iff.mp hbound with h0 | h1
      · exact ⟨0, by simp, h0⟩
      · exact ⟨1, by simp, h1⟩
  · simp only [show ¬(coeffI g_ab g_ae P_s h_b h_e v_b P_AN *
        coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
      coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
        coeffL g_ab g_ae P_s h_b h_e v_b P_AN = 0) from hA,
      ↓reduceIte]
    by_cases hΔ : 0 ≤ discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN
    · simp only [hΔ, ↓reduceIte]
      set b1 := beta1 g_ab g_ae P_s σSq h_b h_e v_b P_AN
      set b2 := beta2 g_ab g_ae P_s σSq h_b h_e v_b P_AN
      set rmin := min b1 b2
      set rmax := max b1 b2
      have hprod_sign : ∀ x, rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN x =
          A * (x - rmin) * (x - rmax) := by
        intro x
        rw [rateRatioDerivNum_eq_mul_roots h_b h_e v_b P_AN hA hΔ]
        dsimp [A, b1, b2, rmin, rmax]
        rcases le_total b1 b2 with h12 | h21
        · rw [min_eq_left h12, max_eq_right h12]
        · rw [min_eq_right h21, max_eq_left h21]
          ring
      have hsub_mono : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 →
          (∀ x ∈ Set.Ioo u v, x ≠ rmin ∧ x ≠ rmax) →
          ∀ x ∈ Set.Icc u v, φ x ≤ max (φ u) (φ v) := by
        intro u v hu _ hv hno_root
        refine endpoint_bound_of_deriv_const_sign
          (hφ_cont.mono (Set.Icc_subset_Icc hu hv)) (hφ_hasDeriv hu hv) ?_
        have hsame_sign : ∀ x ∈ Set.Ioo u v, ∀ y ∈ Set.Ioo u v,
            0 ≤ rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN x *
              rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN y := by
          intro x hx y hy
          rw [hprod_sign x, hprod_sign y]
          have hr1 : (x < rmin ∧ y < rmin) ∨ (rmin < x ∧ rmin < y) := by
            rcases lt_or_gt_of_ne (hno_root x hx).1 with hxr | hxr
            · left; refine ⟨hxr, ?_⟩
              by_contra hyr
              push Not at hyr
              have hmem : rmin ∈ Set.Ioo u v :=
                ⟨hx.1.trans hxr, (hyr.lt_of_ne (hno_root y hy).1.symm).trans hy.2⟩
              exact (hno_root rmin hmem).1 rfl
            · right; refine ⟨hxr, ?_⟩
              by_contra hyr
              push Not at hyr
              have hmem : rmin ∈ Set.Ioo u v :=
                ⟨hy.1.trans (hyr.lt_of_ne (hno_root y hy).1), hxr.trans hx.2⟩
              exact (hno_root rmin hmem).1 rfl
          have hr2 : (x < rmax ∧ y < rmax) ∨ (rmax < x ∧ rmax < y) := by
            rcases lt_or_gt_of_ne (hno_root x hx).2 with hxr | hxr
            · left; refine ⟨hxr, ?_⟩
              by_contra hyr
              push Not at hyr
              have hmem : rmax ∈ Set.Ioo u v :=
                ⟨hx.1.trans hxr, (hyr.lt_of_ne (hno_root y hy).2.symm).trans hy.2⟩
              exact (hno_root rmax hmem).2 rfl
            · right; refine ⟨hxr, ?_⟩
              by_contra hyr
              push Not at hyr
              have hmem : rmax ∈ Set.Ioo u v :=
                ⟨hy.1.trans (hyr.lt_of_ne (hno_root y hy).2), hxr.trans hx.2⟩
              exact (hno_root rmax hmem).2 rfl
          have h1 : 0 ≤ (x - rmin) * (y - rmin) := by
            rcases hr1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.le) (sub_nonpos.mpr h2.le)
            · exact mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2.le)
          have h2 : 0 ≤ (x - rmax) * (y - rmax) := by
            rcases hr2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.le) (sub_nonpos.mpr h2.le)
            · exact mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2.le)
          have hsq : 0 ≤ A ^ 2 := sq_nonneg A
          calc 0 ≤ A ^ 2 * ((x - rmin) * (y - rmin)) * ((x - rmax) * (y - rmax)) := by positivity
            _ = (A * (x - rmin) * (x - rmax)) * (A * (y - rmin) * (y - rmax)) := by ring
        by_cases hex : ∃ y ∈ Set.Ioo u v, 0 < deriv φ y
        · rcases hex with ⟨y, hy, hdy⟩
          left; intro x hx
          have hdenx := quadDen_pos hg_ab hg_ae hP hσ (hu.trans hx.1.le) (hx.2.le.trans hv)
            h_b h_e v_b P_AN
          have hdeny := quadDen_pos hg_ab hg_ae hP hσ (hu.trans hy.1.le) (hy.2.le.trans hv)
            h_b h_e v_b P_AN
          rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hdeny.ne'] at hdy
          have hnumy : 0 < rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN y :=
            (div_pos_iff_of_pos_right (sq_pos_of_pos hdeny)).mp hdy
          have hnumx : 0 ≤ rateRatioDerivNum g_ab g_ae P_s σSq h_b h_e v_b P_AN x :=
            nonneg_of_mul_nonneg_left (hsame_sign x hx y hy) hnumy
          rw [deriv_rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN hdenx.ne']
          exact div_nonneg hnumx (sq_nonneg _)
        · push Not at hex
          right; exact hex
      have hmem_cand : ∀ {c : ℝ},
          c = 0 ∨ c = 1 ∨ (c = rmin ∧ 0 < rmin ∧ rmin < 1) ∨
            (c = rmax ∧ 0 < rmax ∧ rmax < 1) →
          c ∈ ([0] ++ (if 0 < b1 ∧ b1 < 1 then [b1] else []) ++
            (if 0 < b2 ∧ b2 < 1 then [b2] else []) ++ [1]) := by
        intro c hc
        rcases hc with rfl | rfl | ⟨rfl, hr0, hr1⟩ | ⟨rfl, hr0, hr1⟩
        · simp
        · simp
        · dsimp [rmin] at hr0 hr1 ⊢
          rcases le_total b1 b2 with h12 | h21
          · rw [min_eq_left h12] at hr0 hr1 ⊢
            simp [hr0, hr1]
          · rw [min_eq_right h21] at hr0 hr1 ⊢
            simp [hr0, hr1]
        · dsimp [rmax] at hr0 hr1 ⊢
          rcases le_total b1 b2 with h12 | h21
          · rw [max_eq_right h12] at hr0 hr1 ⊢
            simp [hr0, hr1]
          · rw [max_eq_left h21] at hr0 hr1 ⊢
            simp [hr0, hr1]
      by_cases h1_in : 0 < rmin ∧ rmin < 1
      · by_cases h2_in : 0 < rmax ∧ rmax < 1
        · have hr_le : rmin ≤ rmax := min_le_max
          have hb1 := hsub_mono le_rfl h1_in.1.le h1_in.2.le
            (fun x hx ↦ ⟨hx.2.ne, (hx.2.trans_le hr_le).ne⟩)
          have hb2 := hsub_mono h1_in.1.le hr_le h2_in.2.le
            (fun x hx ↦ ⟨hx.1.ne', hx.2.ne⟩)
          have hb3 := hsub_mono h2_in.1.le h2_in.2.le le_rfl
            (fun x hx ↦ ⟨(hr_le.trans_lt hx.1).ne', hx.1.ne'⟩)
          have htot : φ β ≤ max (max (max (φ 0) (φ rmin)) (φ rmax)) (φ 1) := by
            rcases le_total β rmin with hβ1 | hβ1
            · exact (hb1 β ⟨hβ.1, hβ1⟩).trans
                ((le_max_left _ _).trans (le_max_left _ _))
            · rcases le_total β rmax with hβ2 | hβ2
              · have := hb2 β ⟨hβ1, hβ2⟩
                exact this.trans (max_le
                  ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
                  ((le_max_right _ _).trans (le_max_left _ _)))
              · have := hb3 β ⟨hβ2, hβ.2⟩
                exact this.trans (max_le
                  ((le_max_right _ _).trans (le_max_left _ _))
                  (le_max_right _ _))
          rcases le_max_iff.mp htot with h012 | h3
          · rcases le_max_iff.mp h012 with h01 | h2
            · rcases le_max_iff.mp h01 with h0 | h1
              · exact ⟨0, hmem_cand (Or.inl rfl), h0⟩
              · exact ⟨rmin, hmem_cand (Or.inr (Or.inr (Or.inl ⟨rfl, h1_in.1, h1_in.2⟩))), h1⟩
            · exact ⟨rmax, hmem_cand (Or.inr (Or.inr (Or.inr ⟨rfl, h2_in.1, h2_in.2⟩))), h2⟩
          · exact ⟨1, hmem_cand (Or.inr (Or.inl rfl)), h3⟩
        · have hrmax_ge1 : 1 ≤ rmax := by
            push Not at h2_in
            exact h2_in (h1_in.1.trans_le min_le_max)
          have hb1 := hsub_mono le_rfl h1_in.1.le h1_in.2.le
            (fun x hx ↦ ⟨hx.2.ne, (hx.2.trans (h1_in.2.trans_le hrmax_ge1)).ne⟩)
          have hb2 := hsub_mono h1_in.1.le h1_in.2.le le_rfl
            (fun x hx ↦ ⟨hx.1.ne', (hx.2.trans_le hrmax_ge1).ne⟩)
          have htot := interval_split_one hb1 hb2 β hβ
          rcases le_max_iff.mp htot with h01 | h2
          · rcases le_max_iff.mp h01 with h0 | h1
            · exact ⟨0, hmem_cand (Or.inl rfl), h0⟩
            · exact ⟨rmin, hmem_cand (Or.inr (Or.inr (Or.inl ⟨rfl, h1_in.1, h1_in.2⟩))), h1⟩
          · exact ⟨1, hmem_cand (Or.inr (Or.inl rfl)), h2⟩
      · by_cases h2_in : 0 < rmax ∧ rmax < 1
        · have hrmin_le0 : rmin ≤ 0 := by
            push Not at h1_in
            by_contra hpos
            push Not at hpos
            have h1_le : 1 ≤ rmin := h1_in hpos
            have hrm : rmin ≤ rmax := min_le_max
            linarith [h2_in.2]
          have hb1 := hsub_mono le_rfl h2_in.1.le h2_in.2.le
            (fun x hx ↦ ⟨(hrmin_le0.trans_lt hx.1).ne', hx.2.ne⟩)
          have hb2 := hsub_mono h2_in.1.le h2_in.2.le le_rfl
            (fun x hx ↦ ⟨(hrmin_le0.trans_lt (h2_in.1.trans hx.1)).ne', hx.1.ne'⟩)
          have htot := interval_split_one hb1 hb2 β hβ
          rcases le_max_iff.mp htot with h02 | h1
          · rcases le_max_iff.mp h02 with h0 | h2
            · exact ⟨0, hmem_cand (Or.inl rfl), h0⟩
            · exact ⟨rmax, hmem_cand (Or.inr (Or.inr (Or.inr ⟨rfl, h2_in.1, h2_in.2⟩))), h2⟩
          · exact ⟨1, hmem_cand (Or.inr (Or.inl rfl)), h1⟩
        · have hb := hsub_mono le_rfl zero_le_one le_rfl (fun x hx ↦ by
            refine ⟨?_, ?_⟩
            · intro hEq; subst hEq; exact h1_in ⟨hx.1, hx.2⟩
            · intro hEq; subst hEq; exact h2_in ⟨hx.1, hx.2⟩) β hβ
          rcases le_max_iff.mp hb with h0 | h1
          · exact ⟨0, hmem_cand (Or.inl rfl), h0⟩
          · exact ⟨1, hmem_cand (Or.inr (Or.inl rfl)), h1⟩
    · simp only [hΔ, ↓reduceIte]
      have hΔlt : discriminant g_ab g_ae P_s σSq h_b h_e v_b P_AN < 0 := lt_of_not_ge hΔ
      by_cases hApos : 0 < A
      · simp only [show 0 < coeffI g_ab g_ae P_s h_b h_e v_b P_AN *
            coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
            coeffL g_ab g_ae P_s h_b h_e v_b P_AN from hApos, ↓reduceIte]
        have hmono :=
          rateRatio_strictMonoOn_of_disc_neg hg_ab hg_ae hP hσ h_b h_e v_b P_AN hΔlt hApos
        exact ⟨1, by simp, hmono.monotoneOn hβ ⟨zero_le_one, le_rfl⟩ hβ.2⟩
      · simp only [show ¬(0 < coeffI g_ab g_ae P_s h_b h_e v_b P_AN *
            coeffM g_ab g_ae P_s σSq h_b h_e v_b P_AN -
          coeffJ g_ab g_ae P_s σSq h_b h_e v_b P_AN *
            coeffL g_ab g_ae P_s h_b h_e v_b P_AN) from hApos, ↓reduceIte]
        have hAlt : A < 0 := lt_of_le_of_ne (le_of_not_gt hApos) hA
        have hanti :=
          rateRatio_strictAntiOn_of_disc_neg hg_ab hg_ae hP hσ h_b h_e v_b P_AN hΔlt hAlt
        exact ⟨0, by simp, hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hβ hβ.1⟩

/-- Main global optimality theorem for the general Max-SR power allocation strategy:
for all $\beta \in [0, 1]$, $R_s(\beta) \le R_s(\beta^*)$. -/
theorem secrecyRate_le_secrecyRate_optimalBeta {N : ℕ} {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (h_b h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    secrecyRate g_ab g_ae P_s β σSq h_b h_e v_b P_AN ≤
      secrecyRate g_ab g_ae P_s
        (optimalBeta g_ab g_ae P_s σSq h_b h_e v_b P_AN) σSq h_b h_e v_b P_AN := by
  have hopt_mem := optimalBeta_mem_Icc g_ab g_ae P_s σSq h_b h_e v_b P_AN
  rw [secrecyRate_eq_max_zero_logb_rateRatio hg_ab hg_ae hP hσ hβ.1 hβ.2,
    secrecyRate_eq_max_zero_logb_rateRatio hg_ab hg_ae hP hσ hopt_mem.1 hopt_mem.2]
  refine max_le_max le_rfl ?_
  have hpos := rateRatio_pos hg_ab hg_ae hP hσ hβ.1 hβ.2 h_b h_e v_b P_AN
  have hle := rateRatio_le_rateRatio_optimalBeta hg_ab hg_ae hP hσ hβ h_b h_e v_b P_AN
  exact (Real.strictMonoOn_logb one_lt_two).monotoneOn hpos (hpos.trans_le hle) hle

end Papers.arxiv_1802_01061

end
