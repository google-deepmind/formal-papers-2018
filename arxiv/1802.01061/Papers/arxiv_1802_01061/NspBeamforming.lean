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

public import Papers.arxiv_1802_01061.GeneralPowerAllocation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Null-Space Projection (NSP) Max-SR Power Allocation Strategy

This module formalizes the uniform linear array (ULA) steering vector, null-space projection
(NSP) beamforming vector $\mathbf{v}_b$, artificial-noise projection matrix $\mathbf{P}_{AN}$,
and simplified closed-form Max-SR power allocation strategy.

## Main declarations

* `Papers.arxiv_1802_01061.steeringPhase`, `Papers.arxiv_1802_01061.steeringVec`:
  ULA phase function $\Psi_\theta(n)$ and array steering vector $\mathbf{h}(\theta)$.
* `Papers.arxiv_1802_01061.orthoProjMat`, `Papers.arxiv_1802_01061.nspBeamformingVec`,
  `Papers.arxiv_1802_01061.nspProjectionMat`: orthogonal complement projector
  $\mathbf{I}_N - \frac{1}{N}\mathbf{h}(\theta_b)\mathbf{h}^H(\theta_b)$, normalized NSP
  beamforming vector $\mathbf{v}_b$, and Frobenius-normalized AN projection matrix
  $\mathbf{P}_{AN}$.
* `Papers.arxiv_1802_01061.beamGainSq_bob_nsp`,
  `Papers.arxiv_1802_01061.anLeakageSq_bob_nsp`: unit-norm main-beam gain $N$ and exact
  null-space AN cancellation $\Vert \mathbf{h}^H(\theta_b)\mathbf{P}_{AN} \Vert_2^2 = 0$.
* `Papers.arxiv_1802_01061.nspCoeffI`, `nspCoeffJ`, `nspCoeffK`, `nspCoeffM`: simplified NSP
  rational-derivative coefficients with $L = 0$.
* `Papers.arxiv_1802_01061.deriv_rateRatio_nsp`, `nspBeta1`, `nspBeta2`, `nspBeta3`,
  `nspOptimalBeta`: simplified first derivative, stationary points, and NSP optimal power
  allocation factor $\beta^*$.
* `Papers.arxiv_1802_01061.nsp_secrecyRate_le_secrecyRate_nspOptimalBeta`: global optimality
  of the NSP power allocation factor over $[0, 1]$.

## Source correspondence

* `arXiv:1802.01061v2` (`Power_Allocation.tex`), Section III.B, Eqs. (21)–(32), and Section IV
  benchmark parameters.
-/

public section

namespace Papers.arxiv_1802_01061

open scoped Matrix Matrix.Norms.Frobenius

/-- Phase function $\Psi_\theta(n) = -\frac{(n - (N+1)/2) d \cos\theta}{\lambda}$ for the $n$-th
antenna ($n = i + 1 \in \{1, \dots, N\}$) of an $N$-element uniform linear array with element
spacing $d$ and wavelength $\lambda$. -/
noncomputable def steeringPhase (N : ℕ) (d lam θ : ℝ) (i : Fin N) : ℝ :=
  -(((i.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d * Real.cos θ / lam)

lemma steeringPhase_def (N : ℕ) (d lam θ : ℝ) (i : Fin N) :
    steeringPhase N d lam θ i =
      -(((i.1 + 1 : ℝ) - ((N : ℝ) + 1) / 2) * d * Real.cos θ / lam) := by
  rw [steeringPhase]

/-- Uniform linear array steering column vector
$\mathbf{h}(\theta) = [e^{j 2\pi \Psi_\theta(1)}, \dots, e^{j 2\pi \Psi_\theta(N)}]^T$. -/
noncomputable def steeringVec (N : ℕ) (d lam θ : ℝ) : Matrix (Fin N) (Fin 1) ℂ :=
  fun i _ ↦ Complex.exp (Complex.I * (2 * Real.pi * steeringPhase N d lam θ i : ℝ))

lemma steeringVec_apply (N : ℕ) (d lam θ : ℝ) (i : Fin N) (j : Fin 1) :
    steeringVec N d lam θ i j =
      Complex.exp (Complex.I * (2 * Real.pi * steeringPhase N d lam θ i : ℝ)) := by
  rw [steeringVec]

private lemma conj_exp_I_mul_ofReal_mul_self (x : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) *
      Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have hzero : -Complex.I * (x : ℂ) + Complex.I * (x : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero]

/-- Hermitian inner product $\mathbf{h}^H(\theta)\mathbf{h}(\theta) = N \cdot \mathbf{1}_1$ of a
uniform linear array steering vector. -/
theorem steeringVec_conjTranspose_mul_self (N : ℕ) (d lam θ : ℝ) :
    (steeringVec N d lam θ)ᴴ * steeringVec N d lam θ =
      (N : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, steeringVec_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hterm : ∀ x : Fin N,
      (starRingEnd ℂ)
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (steeringPhase N d lam θ x : ℂ)))) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (steeringPhase N d lam θ x : ℂ))) = 1 := by
    intro x
    simpa [Complex.ofReal_mul] using
      conj_exp_I_mul_ofReal_mul_self (2 * Real.pi * steeringPhase N d lam θ x)
  simp [hterm]

/-- Entry `(0, 0)` of $\mathbf{h}^H(\theta)\mathbf{h}(\theta)$ equals $N$. -/
theorem steeringVec_conjTranspose_mul_self_apply (N : ℕ) (d lam θ : ℝ) :
    ((steeringVec N d lam θ)ᴴ * steeringVec N d lam θ) 0 0 = (N : ℂ) := by
  rw [steeringVec_conjTranspose_mul_self]
  simp

/-- Orthogonal complement projector
$\mathbf{Q} = \mathbf{I}_N - \frac{1}{N}\mathbf{h}(\theta_b)\mathbf{h}^H(\theta_b)$ onto the
null space of $\mathbf{h}^H(\theta_b)$. -/
noncomputable def orthoProjMat (N : ℕ) (d lam θ_b : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 - ((1 / (N : ℂ)) • (steeringVec N d lam θ_b * (steeringVec N d lam θ_b)ᴴ))

lemma orthoProjMat_def (N : ℕ) (d lam θ_b : ℝ) :
    orthoProjMat N d lam θ_b =
      1 - ((1 / (N : ℂ)) • (steeringVec N d lam θ_b * (steeringVec N d lam θ_b)ᴴ)) := by
  rw [orthoProjMat]

/-- The orthogonal complement projector $\mathbf{Q}$ is Hermitian: $\mathbf{Q}^H = \mathbf{Q}$. -/
theorem orthoProjMat_conjTranspose (N : ℕ) (d lam θ_b : ℝ) :
    (orthoProjMat N d lam θ_b)ᴴ = orthoProjMat N d lam θ_b := by
  rw [orthoProjMat_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp

/-- Idempotence $\mathbf{Q}^2 = \mathbf{Q}$ of the orthogonal complement projector for $N \ge 1$.
-/
theorem orthoProjMat_mul_self {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    orthoProjMat N d lam θ_b * orthoProjMat N d lam θ_b = orthoProjMat N d lam θ_b := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set h := steeringVec N d lam θ_b
  have hhh : h * (hᴴ * h) * hᴴ = (N : ℂ) • (h * hᴴ) := by
    rw [steeringVec_conjTranspose_mul_self, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [orthoProjMat_def]
  calc (1 - (1 / (N : ℂ)) • (h * hᴴ)) * (1 - (1 / (N : ℂ)) • (h * hᴴ))
      = 1 - (1 / (N : ℂ)) • (h * hᴴ) - (1 / (N : ℂ)) • (h * hᴴ) +
          ((1 / (N : ℂ)) * (1 / (N : ℂ))) • ((h * (hᴴ * h)) * hᴴ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        rw [smul_sub]
        simp only [smul_smul]
        abel
    _ = 1 - (1 / (N : ℂ)) • (h * hᴴ) := by
        rw [hhh, smul_smul]
        have hcoef : (1 / (N : ℂ)) * (1 / (N : ℂ)) * (N : ℂ) = 1 / (N : ℂ) := by
          field_simp [hN0]
        rw [hcoef]
        abel

/-- Trace of the orthogonal complement projector: $\mathrm{tr}(\mathbf{Q}) = N - 1$ for
$N \ge 1$. -/
theorem trace_orthoProjMat {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    Matrix.trace (orthoProjMat N d lam θ_b) = (N : ℂ) - 1 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [orthoProjMat_def, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_smul, Matrix.trace_mul_comm, steeringVec_conjTranspose_mul_self,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    Nat.cast_one, mul_one]
  field_simp [hN0]

/-- Frobenius norm squared of the orthogonal complement projector:
$\Vert \mathbf{Q} \Vert_F^2 = N - 1$ for $N \ge 1$. -/
theorem norm_orthoProjMat_sq {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    ‖orthoProjMat N d lam θ_b‖ ^ 2 = (N : ℝ) - 1 := by
  set Q := orthoProjMat N d lam θ_b
  have hnorm_sq : ((‖Q‖ ^ 2 : ℝ) : ℂ) = Matrix.trace (Qᴴ * Q) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, ‖Q i j‖ ^ (2 : ℝ) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      exact Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.sq_sqrt hsum_nonneg]
    simp only [Real.rpow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    push_cast
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hstar : star (Q i j) = (starRingEnd ℂ) (Q i j) := rfl
    rw [hstar, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hQQ : Qᴴ * Q = Q := by
    rw [orthoProjMat_conjTranspose, orthoProjMat_mul_self hN]
  rw [hQQ, trace_orthoProjMat hN] at hnorm_sq
  have hre := congrArg Complex.re hnorm_sq
  rw [Complex.ofReal_re] at hre
  simpa using hre

/-- Frobenius norm of the orthogonal complement projector:
$\Vert \mathbf{Q} \Vert_F = \sqrt{N - 1}$ for $N \ge 1$. -/
theorem norm_orthoProjMat {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    ‖orthoProjMat N d lam θ_b‖ = Real.sqrt ((N : ℝ) - 1) := by
  have hsq := norm_orthoProjMat_sq hN d lam θ_b
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Null-space annihilation property $\mathbf{h}^H(\theta_b)\mathbf{Q} = 0$ for $N \ge 1$. -/
theorem steeringVec_conjTranspose_mul_orthoProjMat {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    (steeringVec N d lam θ_b)ᴴ * orthoProjMat N d lam θ_b = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set h := steeringVec N d lam θ_b
  rw [orthoProjMat_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
    steeringVec_conjTranspose_mul_self, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have hcoef : (1 / (N : ℂ)) * (N : ℂ) = 1 := by field_simp [hN0]
  rw [hcoef, one_smul, sub_self]

/-- Normalized NSP beamforming vector $\mathbf{v}_b = \frac{1}{\sqrt{N}}\mathbf{h}(\theta_b)$. -/
noncomputable def nspBeamformingVec (N : ℕ) (d lam θ_b : ℝ) : Matrix (Fin N) (Fin 1) ℂ :=
  ((1 / Real.sqrt N : ℝ) : ℂ) • steeringVec N d lam θ_b

lemma nspBeamformingVec_def (N : ℕ) (d lam θ_b : ℝ) :
    nspBeamformingVec N d lam θ_b = ((1 / Real.sqrt N : ℝ) : ℂ) • steeringVec N d lam θ_b := by
  rw [nspBeamformingVec]

/-- Frobenius-normalized NSP artificial-noise projection matrix
$\mathbf{P}_{AN} = \frac{\mathbf{I}_N - \frac{1}{N}\mathbf{h}(\theta_b)\mathbf{h}^H(\theta_b)}
{\Vert \mathbf{I}_N - \frac{1}{N}\mathbf{h}(\theta_b)\mathbf{h}^H(\theta_b) \Vert_F}$. -/
noncomputable def nspProjectionMat (N : ℕ) (d lam θ_b : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ((1 / ‖orthoProjMat N d lam θ_b‖ : ℝ) : ℂ) • orthoProjMat N d lam θ_b

lemma nspProjectionMat_def (N : ℕ) (d lam θ_b : ℝ) :
    nspProjectionMat N d lam θ_b =
      ((1 / ‖orthoProjMat N d lam θ_b‖ : ℝ) : ℂ) • orthoProjMat N d lam θ_b := by
  rw [nspProjectionMat]

/-- Unit Frobenius norm $\Vert \mathbf{v}_b \Vert_F^2 = 1$ of the NSP beamforming vector for
$N \ge 1$. -/
theorem nspBeamformingVec_norm_sq {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    ‖nspBeamformingVec N d lam θ_b‖ ^ 2 = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [nspBeamformingVec_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, one_div, inv_pow, Real.sq_sqrt hNpos.le]
  have hh_sq : ‖steeringVec N d lam θ_b‖ ^ 2 = (N : ℝ) := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin 1, ‖steeringVec N d lam θ_b i j‖ ^ (2 : ℝ) := by
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      exact Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.sq_sqrt hsum_nonneg]
    have hentry : ∀ i : Fin N, ‖steeringVec N d lam θ_b i 0‖ ^ 2 = 1 := by
      intro i
      have h1 : ((‖steeringVec N d lam θ_b i 0‖ ^ 2 : ℝ) : ℂ) =
          (starRingEnd ℂ) (steeringVec N d lam θ_b i 0) * steeringVec N d lam θ_b i 0 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [steeringVec_apply, conj_exp_I_mul_ofReal_mul_self] at h1
      exact Complex.ofReal_inj.mp h1
    simp [hentry]
  rw [hh_sq]
  field_simp [hNpos.ne']

/-- Unit Frobenius norm $\Vert \mathbf{P}_{AN} \Vert_F^2 = 1$ of the NSP artificial-noise
projection matrix for $N \ge 2$. -/
theorem nspProjectionMat_norm_sq {N : ℕ} (hN : 2 ≤ N) (d lam θ_b : ℝ) :
    ‖nspProjectionMat N d lam θ_b‖ ^ 2 = 1 := by
  have hN1 : 1 ≤ N := by omega
  have hQ_sq := norm_orthoProjMat_sq hN1 d lam θ_b
  have hQ_pos : 0 < ‖orthoProjMat N d lam θ_b‖ := by
    have hN_gt : (1 : ℝ) < N := Nat.one_lt_cast.mpr (by omega)
    have hsq_pos : 0 < ‖orthoProjMat N d lam θ_b‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hsq_pos))
  rw [nspProjectionMat_def, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, one_div, inv_pow]
  field_simp [hQ_pos.ne']

/-- Main-beam directional power gain at Bob under NSP beamforming:
$\lvert \mathbf{h}^H(\theta_b)\mathbf{v}_b \rvert^2 = N$ for $N \ge 1$. -/
theorem beamGainSq_bob_nsp {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    beamGainSq (steeringVec N d lam θ_b) (nspBeamformingVec N d lam θ_b) = (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [beamGainSq_def, nspBeamformingVec_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
    steeringVec_conjTranspose_mul_self_apply, norm_mul, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
    Real.sq_sqrt hNpos.le]
  field_simp [hNpos.ne']

/-- Exact null-space cancellation of artificial noise at Bob under NSP beamforming:
$\Vert \mathbf{h}^H(\theta_b)\mathbf{P}_{AN} \Vert_2^2 = 0$ for $N \ge 1$. -/
@[simp]
theorem anLeakageSq_bob_nsp {N : ℕ} (hN : 1 ≤ N) (d lam θ_b : ℝ) :
    anLeakageSq (steeringVec N d lam θ_b) (nspProjectionMat N d lam θ_b) = 0 := by
  rw [anLeakageSq_def, nspProjectionMat_def, Matrix.mul_smul,
    steeringVec_conjTranspose_mul_orthoProjMat hN, smul_zero, norm_zero, sq, mul_zero]

/-- Simplified NSP coefficient $I = -N g_{ab} g_{ae} P_s^2
\Vert \mathbf{h}^H(\theta_e)\mathbf{P}_{AN} \Vert_2^2$. -/
noncomputable def nspCoeffI {N : ℕ} (g_ab g_ae P_s : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  -((N : ℝ) * g_ab * g_ae * P_s ^ 2 * anLeakageSq h_e P_AN)

lemma nspCoeffI_def {N : ℕ} (g_ab g_ae P_s : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspCoeffI g_ab g_ae P_s h_e P_AN =
      -((N : ℝ) * g_ab * g_ae * P_s ^ 2 * anLeakageSq h_e P_AN) := by
  rw [nspCoeffI]

/-- Simplified NSP coefficient
$J = N g_{ab} P_s (g_{ae} P_s \Vert \mathbf{h}^H(\theta_e)\mathbf{P}_{AN} \Vert_2^2 + \sigma^2) -
g_{ae} P_s \sigma^2 \Vert \mathbf{h}^H(\theta_e)\mathbf{P}_{AN} \Vert_2^2$. -/
noncomputable def nspCoeffJ {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (N : ℝ) * g_ab * P_s * (g_ae * P_s * anLeakageSq h_e P_AN + σSq) -
    g_ae * P_s * σSq * anLeakageSq h_e P_AN

lemma nspCoeffJ_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspCoeffJ g_ab g_ae P_s σSq h_e P_AN =
      (N : ℝ) * g_ab * P_s * (g_ae * P_s * anLeakageSq h_e P_AN + σSq) -
        g_ae * P_s * σSq * anLeakageSq h_e P_AN := by
  rw [nspCoeffJ]

/-- Simplified NSP constant coefficient
$K = \sigma^2 (g_{ae} P_s \Vert \mathbf{h}^H(\theta_e)\mathbf{P}_{AN} \Vert_2^2 + \sigma^2)$. -/
noncomputable def nspCoeffK {N : ℕ} (g_ae P_s σSq : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  σSq * (g_ae * P_s * anLeakageSq h_e P_AN + σSq)

lemma nspCoeffK_def {N : ℕ} (g_ae P_s σSq : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspCoeffK g_ae P_s σSq h_e P_AN =
      σSq * (g_ae * P_s * anLeakageSq h_e P_AN + σSq) := by
  rw [nspCoeffK]

/-- Simplified NSP denominator slope coefficient
$M = g_{ae} P_s \sigma^2 (\lvert \mathbf{h}^H(\theta_e)\mathbf{v}_b \rvert^2 -
\Vert \mathbf{h}^H(\theta_e)\mathbf{P}_{AN} \Vert_2^2)$. -/
noncomputable def nspCoeffM {N : ℕ} (g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  g_ae * P_s * σSq * (beamGainSq h_e v_b - anLeakageSq h_e P_AN)

lemma nspCoeffM_def {N : ℕ} (g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspCoeffM g_ae P_s σSq h_e v_b P_AN =
      g_ae * P_s * σSq * (beamGainSq h_e v_b - anLeakageSq h_e P_AN) := by
  rw [nspCoeffM]

/-- Under NSP beamforming ($N \ge 1$), the quadratic denominator coefficient $L$ vanishes:
$L = 0$. -/
theorem coeffL_nsp_eq_zero {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    coeffL g_ab g_ae P_s (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) = 0 := by
  rw [coeffL_def, anLeakageSq_bob_nsp hN]
  ring

/-- Reduction of general coefficient $I$ to `nspCoeffI` under NSP beamforming ($N \ge 1$). -/
theorem coeffI_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    coeffI g_ab g_ae P_s (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspCoeffI g_ab g_ae P_s h_e (nspProjectionMat N d lam θ_b) := by
  rw [coeffI_def, nspCoeffI_def, anLeakageSq_bob_nsp hN, beamGainSq_bob_nsp hN]
  ring

/-- Reduction of general coefficient $J$ to `nspCoeffJ` under NSP beamforming ($N \ge 1$). -/
theorem coeffJ_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    coeffJ g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspCoeffJ g_ab g_ae P_s σSq h_e (nspProjectionMat N d lam θ_b) := by
  rw [coeffJ_def, nspCoeffJ_def, anLeakageSq_bob_nsp hN, beamGainSq_bob_nsp hN]
  ring

/-- Reduction of general coefficient $K$ to `nspCoeffK` under NSP beamforming ($N \ge 1$). -/
theorem coeffK_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    coeffK g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspProjectionMat N d lam θ_b) =
      nspCoeffK g_ae P_s σSq h_e (nspProjectionMat N d lam θ_b) := by
  rw [coeffK_def, nspCoeffK_def, anLeakageSq_bob_nsp hN]
  ring

/-- Reduction of general coefficient $M$ to `nspCoeffM` under NSP beamforming ($N \ge 1$). -/
theorem coeffM_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    coeffM g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspCoeffM g_ae P_s σSq h_e (nspBeamformingVec N d lam θ_b)
        (nspProjectionMat N d lam θ_b) := by
  rw [coeffM_def, nspCoeffM_def, anLeakageSq_bob_nsp hN]
  ring

/-- Simplified NSP derivative of $\phi(\beta)$ for $N \ge 1$:
$\frac{\partial\phi(\beta)}{\partial\beta} =
\frac{IM\beta^2 + 2KI\beta + K(J - M)}{(M\beta + K)^2}$. -/
theorem deriv_rateRatio_nsp {N : ℕ} (hN : 1 ≤ N) {g_ab g_ae P_s σSq β : ℝ}
    (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s) (hσ : 0 < σSq)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    deriv (rateRatio g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b)) β =
      let I := nspCoeffI g_ab g_ae P_s h_e (nspProjectionMat N d lam θ_b)
      let J := nspCoeffJ g_ab g_ae P_s σSq h_e (nspProjectionMat N d lam θ_b)
      let K := nspCoeffK g_ae P_s σSq h_e (nspProjectionMat N d lam θ_b)
      let M := nspCoeffM g_ae P_s σSq h_e (nspBeamformingVec N d lam θ_b)
        (nspProjectionMat N d lam θ_b)
      (I * M * β ^ 2 + 2 * K * I * β + K * (J - M)) / (M * β + K) ^ 2 := by
  have hden := (quadDen_pos hg_ab hg_ae hP hσ hβ0 hβ1 (steeringVec N d lam θ_b) h_e
    (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b)).ne'
  rw [deriv_rateRatio g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
    (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) hden,
    rateRatioDerivNum_def, quadDen_def,
    coeffI_nsp_eq hN, coeffJ_nsp_eq hN, coeffK_nsp_eq hN,
    coeffL_nsp_eq_zero hN, coeffM_nsp_eq hN]
  dsimp only
  ring

/-- Simplified NSP discriminant $\Delta_{\mathrm{NSP}} = K^2 I^2 - K I M (J - M)$. -/
noncomputable def nspDiscriminant {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := nspCoeffI g_ab g_ae P_s h_e P_AN
  let J := nspCoeffJ g_ab g_ae P_s σSq h_e P_AN
  let K := nspCoeffK g_ae P_s σSq h_e P_AN
  let M := nspCoeffM g_ae P_s σSq h_e v_b P_AN
  K ^ 2 * I ^ 2 - K * I * M * (J - M)

lemma nspDiscriminant_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN =
      nspCoeffK g_ae P_s σSq h_e P_AN ^ 2 * nspCoeffI g_ab g_ae P_s h_e P_AN ^ 2 -
        nspCoeffK g_ae P_s σSq h_e P_AN * nspCoeffI g_ab g_ae P_s h_e P_AN *
          nspCoeffM g_ae P_s σSq h_e v_b P_AN *
          (nspCoeffJ g_ab g_ae P_s σSq h_e P_AN -
            nspCoeffM g_ae P_s σSq h_e v_b P_AN) := by
  rw [nspDiscriminant]

/-- First simplified NSP stationary point
$\beta_1 = \frac{-KI + \sqrt{K^2 I^2 - KIM(J - M)}}{IM}$. -/
noncomputable def nspBeta1 {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := nspCoeffI g_ab g_ae P_s h_e P_AN
  let K := nspCoeffK g_ae P_s σSq h_e P_AN
  let M := nspCoeffM g_ae P_s σSq h_e v_b P_AN
  (-K * I + Real.sqrt (nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN)) / (I * M)

lemma nspBeta1_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN =
      (-nspCoeffK g_ae P_s σSq h_e P_AN * nspCoeffI g_ab g_ae P_s h_e P_AN +
          Real.sqrt (nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN)) /
        (nspCoeffI g_ab g_ae P_s h_e P_AN *
          nspCoeffM g_ae P_s σSq h_e v_b P_AN) := by
  rw [nspBeta1]

/-- Second simplified NSP stationary point
$\beta_2 = \frac{-KI - \sqrt{K^2 I^2 - KIM(J - M)}}{IM}$. -/
noncomputable def nspBeta2 {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := nspCoeffI g_ab g_ae P_s h_e P_AN
  let K := nspCoeffK g_ae P_s σSq h_e P_AN
  let M := nspCoeffM g_ae P_s σSq h_e v_b P_AN
  (-K * I - Real.sqrt (nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN)) / (I * M)

lemma nspBeta2_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN =
      (-nspCoeffK g_ae P_s σSq h_e P_AN * nspCoeffI g_ab g_ae P_s h_e P_AN -
          Real.sqrt (nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN)) /
        (nspCoeffI g_ab g_ae P_s h_e P_AN *
          nspCoeffM g_ae P_s σSq h_e v_b P_AN) := by
  rw [nspBeta2]

/-- Degenerate simplified NSP stationary point $\beta_3 = \frac{M - J}{2I}$ when $IM = 0$. -/
noncomputable def nspBeta3 {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  let I := nspCoeffI g_ab g_ae P_s h_e P_AN
  let J := nspCoeffJ g_ab g_ae P_s σSq h_e P_AN
  let M := nspCoeffM g_ae P_s σSq h_e v_b P_AN
  (M - J) / (2 * I)

lemma nspBeta3_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN =
      (nspCoeffM g_ae P_s σSq h_e v_b P_AN -
          nspCoeffJ g_ab g_ae P_s σSq h_e P_AN) /
        (2 * nspCoeffI g_ab g_ae P_s h_e P_AN) := by
  rw [nspBeta3]

/-- Agreement of the general discriminant with `nspDiscriminant` under NSP beamforming. -/
theorem discriminant_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    discriminant g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspDiscriminant g_ab g_ae P_s σSq h_e (nspBeamformingVec N d lam θ_b)
        (nspProjectionMat N d lam θ_b) := by
  rw [discriminant_def, nspDiscriminant_def,
    coeffI_nsp_eq hN, coeffJ_nsp_eq hN, coeffK_nsp_eq hN,
    coeffL_nsp_eq_zero hN, coeffM_nsp_eq hN]
  ring

/-- Agreement of general `beta1` with `nspBeta1` under NSP beamforming. -/
theorem beta1_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    beta1 g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspBeta1 g_ab g_ae P_s σSq h_e (nspBeamformingVec N d lam θ_b)
        (nspProjectionMat N d lam θ_b) := by
  rw [beta1_def, nspBeta1_def, discriminant_nsp_eq hN,
    coeffI_nsp_eq hN, coeffK_nsp_eq hN, coeffL_nsp_eq_zero hN, coeffM_nsp_eq hN]
  ring

/-- Agreement of general `beta2` with `nspBeta2` under NSP beamforming. -/
theorem beta2_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    beta2 g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspBeta2 g_ab g_ae P_s σSq h_e (nspBeamformingVec N d lam θ_b)
        (nspProjectionMat N d lam θ_b) := by
  rw [beta2_def, nspBeta2_def, discriminant_nsp_eq hN,
    coeffI_nsp_eq hN, coeffK_nsp_eq hN, coeffL_nsp_eq_zero hN, coeffM_nsp_eq hN]
  ring

/-- Agreement of general `beta3` with `nspBeta3` under NSP beamforming. -/
theorem beta3_nsp_eq {N : ℕ} (hN : 1 ≤ N) (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    beta3 g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      nspBeta3 g_ab g_ae P_s σSq h_e (nspBeamformingVec N d lam θ_b)
        (nspProjectionMat N d lam θ_b) := by
  rw [beta3_def, nspBeta3_def,
    coeffI_nsp_eq hN, coeffJ_nsp_eq hN, coeffL_nsp_eq_zero hN, coeffM_nsp_eq hN]
  ring

/-- Simplified NSP candidate list for Algorithm 1. -/
noncomputable def nspCandidates {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) : List ℝ :=
  let I := nspCoeffI g_ab g_ae P_s h_e P_AN
  let M := nspCoeffM g_ae P_s σSq h_e v_b P_AN
  if I * M = 0 then
    if I ≠ 0 ∧ 0 < nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN ∧
        nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN < 1 then
      [0, nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN, 1]
    else
      [0, 1]
  else if 0 ≤ nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN then
    [0] ++
      (if 0 < nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN ∧
          nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN < 1 then
        [nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN]
      else []) ++
      (if 0 < nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN ∧
          nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN < 1 then
        [nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN]
      else []) ++ [1]
  else if 0 < I * M then
    [1]
  else
    [0]

lemma nspCandidates_def {N : ℕ} (g_ab g_ae P_s σSq : ℝ)
    (h_e v_b : Matrix (Fin N) (Fin 1) ℂ) (P_AN : Matrix (Fin N) (Fin N) ℂ) :
    nspCandidates g_ab g_ae P_s σSq h_e v_b P_AN =
      let I := nspCoeffI g_ab g_ae P_s h_e P_AN
      let M := nspCoeffM g_ae P_s σSq h_e v_b P_AN
      if I * M = 0 then
        if I ≠ 0 ∧ 0 < nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN ∧
            nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN < 1 then
          [0, nspBeta3 g_ab g_ae P_s σSq h_e v_b P_AN, 1]
        else
          [0, 1]
      else if 0 ≤ nspDiscriminant g_ab g_ae P_s σSq h_e v_b P_AN then
        [0] ++
          (if 0 < nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN ∧
              nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN < 1 then
            [nspBeta1 g_ab g_ae P_s σSq h_e v_b P_AN]
          else []) ++
          (if 0 < nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN ∧
              nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN < 1 then
            [nspBeta2 g_ab g_ae P_s σSq h_e v_b P_AN]
          else []) ++ [1]
      else if 0 < I * M then
        [1]
      else
        [0] := by
  rw [nspCandidates]

/-- Closed-form optimal power allocation factor $\beta^*_{\mathrm{NSP}}$ under the NSP
beamforming scheme. -/
noncomputable def nspOptimalBeta {N : ℕ} (g_ab g_ae P_s σSq d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) : ℝ :=
  let h_b := steeringVec N d lam θ_b
  let v_b := nspBeamformingVec N d lam θ_b
  let P_AN := nspProjectionMat N d lam θ_b
  argmaxList (rateRatio g_ab g_ae P_s σSq h_b h_e v_b P_AN)
    (nspCandidates g_ab g_ae P_s σSq h_e v_b P_AN)

/-- Exact equivalence between `nspCandidates` and `generalCandidates` for $N \ge 1$. -/
theorem nspCandidates_eq_generalCandidates {N : ℕ} (hN : 1 ≤ N)
    (g_ab g_ae P_s σSq d lam θ_b : ℝ) (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    nspCandidates g_ab g_ae P_s σSq h_e
      (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) =
      generalCandidates g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
        (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) := by
  rw [nspCandidates_def, generalCandidates_def]
  dsimp only
  rw [coeffI_nsp_eq hN, coeffJ_nsp_eq hN, coeffL_nsp_eq_zero hN, coeffM_nsp_eq hN,
    discriminant_nsp_eq hN, beta1_nsp_eq hN, beta2_nsp_eq hN, beta3_nsp_eq hN]
  simp only [mul_zero, sub_zero]

/-- Exact equivalence between the simplified NSP optimal power allocation factor and the
general optimal power allocation factor for $N \ge 1$. -/
theorem nspOptimalBeta_eq_optimalBeta {N : ℕ} (hN : 1 ≤ N)
    (g_ab g_ae P_s σSq d lam θ_b : ℝ) (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    nspOptimalBeta g_ab g_ae P_s σSq d lam θ_b h_e =
      optimalBeta g_ab g_ae P_s σSq (steeringVec N d lam θ_b) h_e
        (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) := by
  rw [nspOptimalBeta, optimalBeta_def, nspCandidates_eq_generalCandidates hN]

/-- Main global optimality theorem for the NSP Max-SR power allocation strategy:
for all $N \ge 1$ and $\beta \in [0, 1]$, $R_s(\beta) \le R_s(\beta^*_{\mathrm{NSP}})$. -/
theorem nsp_secrecyRate_le_secrecyRate_nspOptimalBeta {N : ℕ} (hN : 1 ≤ N)
    {g_ab g_ae P_s σSq β : ℝ} (hg_ab : 0 ≤ g_ab) (hg_ae : 0 ≤ g_ae) (hP : 0 ≤ P_s)
    (hσ : 0 < σSq) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (d lam θ_b : ℝ)
    (h_e : Matrix (Fin N) (Fin 1) ℂ) :
    secrecyRate g_ab g_ae P_s β σSq (steeringVec N d lam θ_b) h_e
        (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) ≤
      secrecyRate g_ab g_ae P_s (nspOptimalBeta g_ab g_ae P_s σSq d lam θ_b h_e) σSq
        (steeringVec N d lam θ_b) h_e
        (nspBeamformingVec N d lam θ_b) (nspProjectionMat N d lam θ_b) := by
  rw [nspOptimalBeta_eq_optimalBeta hN]
  exact secrecyRate_le_secrecyRate_optimalBeta hg_ab hg_ae hP hσ hβ
    (steeringVec N d lam θ_b) h_e (nspBeamformingVec N d lam θ_b)
    (nspProjectionMat N d lam θ_b)

/-- Non-vacuity instantiation on the Section IV benchmark configuration ($N = 4$, $d = \lambda/2$,
$d_{ab} = d_{ae} = 500$, $c = 2$, $\theta_b = \pi/6$, $\theta_e = \pi/4$), verifying jointly
unit-norm NSP precoders, null-space AN cancellation at Bob, feasibility
$\beta^*_{\mathrm{NSP}} \in [0, 1]$, and nonnegative optimal secrecy rate. -/
theorem nsp_benchmark_configuration_sound :
    let N := 4
    let d : ℝ := 1 / 2
    let lam : ℝ := 1
    let θ_b : ℝ := Real.pi / 6
    let θ_e : ℝ := Real.pi / 4
    let g_ab := pathLoss 1 500 2
    let g_ae := pathLoss 1 500 2
    let P_s : ℝ := 10000
    let σSq : ℝ := 1
    let h_b := steeringVec N d lam θ_b
    let h_e := steeringVec N d lam θ_e
    let v_b := nspBeamformingVec N d lam θ_b
    let P_AN := nspProjectionMat N d lam θ_b
    let β_opt := nspOptimalBeta g_ab g_ae P_s σSq d lam θ_b h_e
    ‖v_b‖ ^ 2 = 1 ∧
      ‖P_AN‖ ^ 2 = 1 ∧
      anLeakageSq h_b P_AN = 0 ∧
      β_opt ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ secrecyRate g_ab g_ae P_s β_opt σSq h_b h_e v_b P_AN := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact nspBeamformingVec_norm_sq (by omega) _ _ _
  · exact nspProjectionMat_norm_sq (by omega) _ _ _
  · exact anLeakageSq_bob_nsp (by omega) _ _ _
  · rw [nspOptimalBeta_eq_optimalBeta (by omega)]
    exact optimalBeta_mem_Icc _ _ _ _ _ _ _ _
  · exact secrecyRate_nonneg _ _ _ _ _ _ _ _ _

end Papers.arxiv_1802_01061

end
