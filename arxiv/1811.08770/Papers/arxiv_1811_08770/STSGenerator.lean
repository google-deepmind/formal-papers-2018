module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Findlay, "A Dual Construction of the
   Isotropic Landau-Lifshitz Model", arXiv:1811.08770v2 (Physica D 398, 13-22 (2019),
   DOI: https://doi.org/10.1016/j.physd.2019.06.003), https://arxiv.org/abs/1811.08770.
   Original paper copyright (c) 2018 Iain Findlay, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1811_08770.RMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Semenov-Tian-Shansky (STS) Lax-Pair Generators and Diagonalization Reductions

This file formalizes the periodic and open-boundary Semenov-Tian-Shansky (STS) Lax-pair
generators, their exact zero-curvature derivative identities, and their standard-picture and
dual-picture diagonalization reductions for the isotropic Landau-Lifshitz model and its dual
construction.

## Main declarations

- `stsPeriodicGen`, `stsPeriodicGen_eq`,
  `stsPeriodicGen_zeroCurvature`, `stsPeriodicGen_diag_eq`,
  `stsPeriodicGen_factor_half_ne`: periodic STS generator, auxiliary-space
  partial-trace evaluation, zero-curvature derivative identity, diagonalization reduction, and
  documentation of the missing factor of $1/2$ in Eq. (2.16).
- `stsOpenBulkGen`, `stsOpenPlusGen`,
  `stsOpenMinusGen`, `stsOpenBulkGen_zeroCurvature`:
  open-boundary bulk and positive/negative boundary STS generators and bulk zero-curvature
  derivative identity.
- `openTransfer_standard_diag_eq`, `openTransfer_dual_diag_eq`,
  `stsOpenBulkGen_standard_diag_eq`, `stsOpenBulkGen_dual_diag_eq`,
  `stsOpenPlusGen_standard_diag_eq`,
  `stsOpenMinusGen_standard_diag_eq`,
  `stsOpenPlusGen_dual_diag_eq`,
  `stsOpenMinusGen_dual_diag_eq`: standard-open ($e^{Z(\mu)} \sim e_{11}$,
  $e^{-Z(-\mu)} \sim e_{11}$) and dual-open ($e^{Z(\mu)} \sim e_{11}$,
  $e^{-Z(-\mu)} \sim e_{22}$) diagonalization reductions.

## Source correspondence

Formalizes the periodic and open-boundary STS Lax-pair generator identities from Iain Findlay,
"A Dual Construction of the Isotropic Landau-Lifshitz Model", `arXiv:1811.08770v2`:
- Eq. (2.15), Eq. (2.16), Eq. (3.19), Eq. (3.20) ->
  `stsPeriodicGen`, `stsPeriodicGen_zeroCurvature`, `stsPeriodicGen_diag_eq`,
  `stsPeriodicGen_factor_half_ne`
- Eq. (2.23), Eq. (2.24), Eq. (2.25) ->
  `stsOpenBulkGen`, `stsOpenPlusGen`, `stsOpenMinusGen`, `stsOpenBulkGen_zeroCurvature`,
  `stsOpenBulkGen_standard_diag_eq`, `stsOpenPlusGen_standard_diag_eq`,
  `stsOpenMinusGen_standard_diag_eq`
- Eq. (3.32), Eq. (3.33), Eq. (3.38),
  Eq. (3.39), Eq. (3.41), Eq. (3.42),
  Eq. (3.43) ->
  `openTransfer_dual_diag_eq`, `stsOpenBulkGen_dual_diag_eq`, `stsOpenPlusGen_dual_diag_eq`,
  `stsOpenMinusGen_dual_diag_eq`

## Implementation notes

In `arXiv:1811.08770v2`, Eq. (2.16) omits the factor of `1/2` coming from
`r(μ - λ) = (1 / (2(μ - λ))) P`, writing `1 / (μ - λ)` instead of `1 / (2(μ - λ))` (whereas
the dual-picture formula Eq. (3.20) includes `1 / (2(μ - λ))` and the subsequent
expansion Eq. (2.17) uses the `1/2` factor). See `stsPeriodicGen_diag_eq` and
`stsPeriodicGen_factor_half_ne`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_1811_08770

private lemma hasDerivAt_matrix_smul (c : ℂ)
    {f : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {f' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun ξ ↦ c • f ξ) (c • f') x := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ c • M
        map_add' := smul_add c
        map_smul' := fun r M ↦ by simpa using smul_comm c (r : ℂ) M }
  exact L.hasFDerivAt.comp_hasDerivAt x hf

/-! ### Periodic STS Generator Identities -/

/-- Periodic Semenov-Tian-Shansky (STS) Lax-pair generator:
$\mathbb{V}_b(x; \lambda, \mu) = \mathfrak{t}^{-1}(\mu) \, \mathrm{tr}_a(T_{\mathrm{right}, a} \,
r_{ab}(\mu - \lambda) \, T_{\mathrm{left}, a})$. -/
noncomputable def stsPeriodicGen
    (Tright Tleft : Matrix (Fin 2) (Fin 2) ℂ) (tScale lam mu : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  tScale⁻¹ • partialTraceA (matA Tright * yangianR (mu - lam) * matA Tleft)

lemma stsPeriodicGen_def (Tright Tleft : Matrix (Fin 2) (Fin 2) ℂ) (tScale lam mu : ℂ) :
    stsPeriodicGen Tright Tleft tScale lam mu =
      tScale⁻¹ • partialTraceA (matA Tright * yangianR (mu - lam) * matA Tleft) := rfl

/-- Evaluation of the periodic STS generator in the single auxiliary space:
$\mathbb{V}(x; \lambda, \mu) = \frac{1}{2 t (\mu - \lambda)} T_{\mathrm{left}} T_{\mathrm{right}}$.
-/
theorem stsPeriodicGen_eq (Tright Tleft : Matrix (Fin 2) (Fin 2) ℂ) (tScale lam mu : ℂ) :
    stsPeriodicGen Tright Tleft tScale lam mu =
      (tScale⁻¹ * (1 / (2 * (mu - lam)))) • (Tleft * Tright) := by
  rw [stsPeriodicGen_def, partialTraceA_matA_mul_yangianR_mul_matA, smul_smul]

private lemma partialTraceA_yangianR_comm_eval
    (A B L1 L2 : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    partialTraceA (matA A *
      (yangianR z * (matA L1 + matB L2) - (matA L1 + matB L2) * yangianR z) * matA B) =
    (1 / (2 * z)) • (L1 * (B * A) - (B * A) * L1) +
      ((1 / (2 * z)) • (B * A)) * L2 - L2 * ((1 / (2 * z)) • (B * A)) := by
  have e1 : partialTraceA (matA A * (yangianR z * matA L1) * matA B) =
      (1 / (2 * z)) • (L1 * (B * A)) := by
    have : matA A * (yangianR z * matA L1) * matA B =
        matA A * yangianR z * matA (L1 * B) := by
      rw [matA_mul]; simp only [Matrix.mul_assoc]
    rw [this, partialTraceA_matA_mul_yangianR_mul_matA, Matrix.mul_assoc]
  have e2 : partialTraceA (matA A * (matA L1 * yangianR z) * matA B) =
      (1 / (2 * z)) • ((B * A) * L1) := by
    have : matA A * (matA L1 * yangianR z) * matA B =
        matA (A * L1) * yangianR z * matA B := by
      rw [matA_mul]; simp only [Matrix.mul_assoc]
    rw [this, partialTraceA_matA_mul_yangianR_mul_matA, Matrix.mul_assoc]
  have e3 : partialTraceA (matA A * (yangianR z * matB L2) * matA B) =
      ((1 / (2 * z)) • (B * A)) * L2 := by
    have : matA A * (yangianR z * matB L2) * matA B =
        (matA A * yangianR z * matA B) * matB L2 := by
      calc
        matA A * (yangianR z * matB L2) * matA B
            = matA A * yangianR z * (matB L2 * matA B) := by simp only [Matrix.mul_assoc]
        _ = matA A * yangianR z * (matA B * matB L2) := by rw [← matA_mul_matB_comm]
        _ = (matA A * yangianR z * matA B) * matB L2 := by simp only [Matrix.mul_assoc]
    rw [this, partialTraceA_mul_matB, partialTraceA_matA_mul_yangianR_mul_matA]
  have e4 : partialTraceA (matA A * (matB L2 * yangianR z) * matA B) =
      L2 * ((1 / (2 * z)) • (B * A)) := by
    have : matA A * (matB L2 * yangianR z) * matA B =
        matB L2 * (matA A * yangianR z * matA B) := by
      calc
        matA A * (matB L2 * yangianR z) * matA B
            = (matA A * matB L2) * yangianR z * matA B := by simp only [Matrix.mul_assoc]
        _ = (matB L2 * matA A) * yangianR z * matA B := by rw [matA_mul_matB_comm]
        _ = matB L2 * (matA A * yangianR z * matA B) := by simp only [Matrix.mul_assoc]
    rw [this, partialTraceA_matB_mul, partialTraceA_matA_mul_yangianR_mul_matA]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    partialTraceA_add, partialTraceA_sub, e1, e2, e3, e4, smul_sub]
  abel

/-- Exact STS zero-curvature derivative identity: for a transport matrix $T$ of $L(\cdot; \mu)$,
the spatial/temporal derivative of $\mathbb{V}(x; \lambda, \mu)$ satisfies
$\partial_x \mathbb{V}(x) - [L(x; \lambda), \mathbb{V}(x)] = \mathfrak{t}^{-1} \mathrm{tr}_a(
T_a(b, x; \mu) [r_{ab}(\mu - \lambda), L_a(x; \mu) + L_b(x; \lambda)] T_a(x, a; \mu))$. -/
theorem stsPeriodicGen_zeroCurvature
    {L : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {T : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {a b x : ℝ} {tScale lam mu : ℂ}
    (hT : IsTransportMatrix (fun ξ ↦ L ξ mu) (fun u v ↦ T u v mu)) :
    HasDerivAt (fun ξ ↦ stsPeriodicGen (T b ξ mu) (T ξ a mu) tScale lam mu)
      (L x lam * stsPeriodicGen (T b x mu) (T x a mu) tScale lam mu -
        stsPeriodicGen (T b x mu) (T x a mu) tScale lam mu * L x lam +
        tScale⁻¹ • partialTraceA (
          matA (T b x mu) *
            (yangianR (mu - lam) * (matA (L x mu) + matB (L x lam)) -
              (matA (L x mu) + matB (L x lam)) * yangianR (mu - lam)) *
            matA (T x a mu))) x := by
  rw [isTransportMatrix_iff] at hT
  have hfn : (fun ξ ↦ stsPeriodicGen (T b ξ mu) (T ξ a mu) tScale lam mu) =
      (fun ξ ↦ (tScale⁻¹ * (1 / (2 * (mu - lam)))) • (T ξ a mu * T b ξ mu)) := by
    funext ξ; exact stsPeriodicGen_eq _ _ _ _ _
  have hmul' :
      HasDerivAt (fun ξ ↦ T ξ a mu * T b ξ mu)
        (L x mu * (T x a mu * T b x mu) - (T x a mu * T b x mu) * L x mu) x := by
    refine ((hT.2.1 x a).mul (hT.2.2.1 b x)).congr_deriv ?_
    simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  rw [hfn]
  refine (hasDerivAt_matrix_smul _ hmul').congr_deriv ?_
  rw [partialTraceA_yangianR_comm_eval, stsPeriodicGen_eq]
  simp only [smul_add, smul_sub, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
  abel

/-- Diagonalization reduction of the periodic STS generator: when
$T_{\mathrm{right}} = (I + W_{\mathrm{end}}) D_1 (I + W_x)^{-1}$,
$T_{\mathrm{left}} = (I + W_x) D_2 (I + W_{\mathrm{end}})^{-1}$, and $D_2 D_1 = d e_{11}$ with
$d \neq 0$ and $I + W_{\mathrm{end}}$ invertible, the periodic STS generator reduces to
$\frac{1}{2(\mu - \lambda)} (I + W_x) e_{11} (I + W_x)^{-1}$. -/
theorem stsPeriodicGen_diag_eq
    {W_end W_x D₁ D₂ : Matrix (Fin 2) (Fin 2) ℂ} {d lam mu : ℂ}
    (hWend : IsUnit (1 + W_end).det)
    (hD : D₂ * D₁ = d • e11) (hd : d ≠ 0) :
    stsPeriodicGen ((1 + W_end) * D₁ * (1 + W_x)⁻¹) ((1 + W_x) * D₂ * (1 + W_end)⁻¹) d lam mu =
      (1 / (2 * (mu - lam))) • ((1 + W_x) * e11 * (1 + W_x)⁻¹) := by
  rw [stsPeriodicGen_eq]
  have hprod :
      ((1 + W_x) * D₂ * (1 + W_end)⁻¹) * ((1 + W_end) * D₁ * (1 + W_x)⁻¹) =
        d • ((1 + W_x) * e11 * (1 + W_x)⁻¹) := by
    calc
      ((1 + W_x) * D₂ * (1 + W_end)⁻¹) * ((1 + W_end) * D₁ * (1 + W_x)⁻¹)
          = (1 + W_x) * D₂ * ((1 + W_end)⁻¹ * (1 + W_end)) * D₁ * (1 + W_x)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (1 + W_x) * (D₂ * D₁) * (1 + W_x)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hWend, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = d • ((1 + W_x) * e11 * (1 + W_x)⁻¹) := by
            rw [hD, Matrix.mul_smul, Matrix.smul_mul]
  rw [hprod, smul_smul]
  congr 1
  field_simp [hd]

/-- Discrepancy witness for Eq. (2.16) in `arXiv:1811.08770v2`: at $W_x = 0$, the
exact periodic STS generator evaluates to $\frac{1}{2(\mu - \lambda)} e_{11}$, which differs
from $\frac{1}{\mu - \lambda} e_{11}$ whenever $\mu \neq \lambda$. -/
theorem stsPeriodicGen_factor_half_ne {lam mu : ℂ} (h : mu ≠ lam) :
    stsPeriodicGen 1 e11 1 lam mu ≠ (1 / (mu - lam)) • e11 := by
  intro heq
  rw [stsPeriodicGen_eq, Matrix.mul_one, inv_one, one_mul] at heq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  simp only [Matrix.smul_apply, smul_eq_mul, e11_def, Matrix.single_apply, and_self, ↓reduceIte,
    mul_one] at h00
  have hsub : mu - lam ≠ 0 := sub_ne_zero.mpr h
  have h2 : (1 : ℂ) = 2 := by
    have := congr_arg (fun z : ℂ ↦ z * (2 * (mu - lam))) h00
    field_simp [hsub] at this
    exact this
  norm_num at h2

/-! ### Open-Boundary STS Generators and Diagonalization Reductions -/

/-- Open-boundary bulk STS generator (applicable to both Eq. (2.23) and
Eq. (3.38)). -/
noncomputable def stsOpenBulkGen
    (Kp Km TrightP TleftP TfullP TleftMInv TrightMInv TfullMInv : Matrix (Fin 2) (Fin 2) ℂ)
    (tBar lam mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  tBar⁻¹ • partialTraceA (
    matA (Kp * TrightP) * yangianR (mu - lam) * matA (TleftP * Km * TfullMInv) +
    matA (Kp * TfullP * Km * TleftMInv) * yangianR (mu + lam) * matA TrightMInv)

/-- Open-boundary positive-endpoint STS generator (applicable to both Eq. (2.24)
and Eq. (3.41)). -/
noncomputable def stsOpenPlusGen
    (Kp Km TfullP TfullMInv : Matrix (Fin 2) (Fin 2) ℂ) (tBar lam mu : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  tBar⁻¹ • partialTraceA (
    matA (Km * TfullMInv * Kp) * yangianR (mu - lam) * matA TfullP +
    matA (Km * TfullMInv) * yangianR (mu + lam) * matA (Kp * TfullP))

/-- Open-boundary negative-endpoint STS generator (applicable to both Eq. (2.25)
and Eq. (3.41)). -/
noncomputable def stsOpenMinusGen
    (Kp Km TfullP TfullMInv : Matrix (Fin 2) (Fin 2) ℂ) (tBar lam mu : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  tBar⁻¹ • partialTraceA (
    matA (Kp * TfullP) * yangianR (mu - lam) * matA (Km * TfullMInv) +
    matA (Kp * TfullP * Km) * yangianR (mu + lam) * matA TfullMInv)

lemma stsOpenBulkGen_def
    (Kp Km TrightP TleftP TfullP TleftMInv TrightMInv TfullMInv : Matrix (Fin 2) (Fin 2) ℂ)
    (tBar lam mu : ℂ) :
    stsOpenBulkGen Kp Km TrightP TleftP TfullP TleftMInv TrightMInv TfullMInv tBar lam mu =
      tBar⁻¹ • partialTraceA (
        matA (Kp * TrightP) * yangianR (mu - lam) * matA (TleftP * Km * TfullMInv) +
        matA (Kp * TfullP * Km * TleftMInv) * yangianR (mu + lam) * matA TrightMInv) := rfl

lemma stsOpenPlusGen_def (Kp Km TfullP TfullMInv : Matrix (Fin 2) (Fin 2) ℂ) (tBar lam mu : ℂ) :
    stsOpenPlusGen Kp Km TfullP TfullMInv tBar lam mu =
      tBar⁻¹ • partialTraceA (
        matA (Km * TfullMInv * Kp) * yangianR (mu - lam) * matA TfullP +
        matA (Km * TfullMInv) * yangianR (mu + lam) * matA (Kp * TfullP)) := rfl

lemma stsOpenMinusGen_def (Kp Km TfullP TfullMInv : Matrix (Fin 2) (Fin 2) ℂ) (tBar lam mu : ℂ) :
    stsOpenMinusGen Kp Km TfullP TfullMInv tBar lam mu =
      tBar⁻¹ • partialTraceA (
        matA (Kp * TfullP) * yangianR (mu - lam) * matA (Km * TfullMInv) +
        matA (Kp * TfullP * Km) * yangianR (mu + lam) * matA TfullMInv) := rfl

/-- Evaluation of the open-boundary bulk STS generator in the single auxiliary space. -/
theorem stsOpenBulkGen_eq
    (Kp Km TrightP TleftP TfullP TleftMInv TrightMInv TfullMInv : Matrix (Fin 2) (Fin 2) ℂ)
    (tBar lam mu : ℂ) :
    stsOpenBulkGen Kp Km TrightP TleftP TfullP TleftMInv TrightMInv TfullMInv tBar lam mu =
      (tBar⁻¹ * (1 / (2 * (mu - lam)))) • (TleftP * Km * TfullMInv * Kp * TrightP) +
      (tBar⁻¹ * (1 / (2 * (mu + lam)))) • (TrightMInv * Kp * TfullP * Km * TleftMInv) := by
  rw [stsOpenBulkGen_def, partialTraceA_add, partialTraceA_matA_mul_yangianR_mul_matA,
    partialTraceA_matA_mul_yangianR_mul_matA, smul_add, smul_smul, smul_smul]
  simp only [Matrix.mul_assoc]

/-- Evaluation of the open-boundary positive-endpoint STS generator in the single auxiliary space.
-/
theorem stsOpenPlusGen_eq
    (Kp Km TfullP TfullMInv : Matrix (Fin 2) (Fin 2) ℂ) (tBar lam mu : ℂ) :
    stsOpenPlusGen Kp Km TfullP TfullMInv tBar lam mu =
      (tBar⁻¹ * (1 / (2 * (mu - lam)))) • (TfullP * Km * TfullMInv * Kp) +
      (tBar⁻¹ * (1 / (2 * (mu + lam)))) • (Kp * TfullP * Km * TfullMInv) := by
  rw [stsOpenPlusGen_def, partialTraceA_add, partialTraceA_matA_mul_yangianR_mul_matA,
    partialTraceA_matA_mul_yangianR_mul_matA, smul_add, smul_smul, smul_smul]
  simp only [Matrix.mul_assoc]

/-- Evaluation of the open-boundary negative-endpoint STS generator in the single auxiliary space.
-/
theorem stsOpenMinusGen_eq
    (Kp Km TfullP TfullMInv : Matrix (Fin 2) (Fin 2) ℂ) (tBar lam mu : ℂ) :
    stsOpenMinusGen Kp Km TfullP TfullMInv tBar lam mu =
      (tBar⁻¹ * (1 / (2 * (mu - lam)))) • (Km * TfullMInv * Kp * TfullP) +
      (tBar⁻¹ * (1 / (2 * (mu + lam)))) • (TfullMInv * Kp * TfullP * Km) := by
  rw [stsOpenMinusGen_def, partialTraceA_add, partialTraceA_matA_mul_yangianR_mul_matA,
    partialTraceA_matA_mul_yangianR_mul_matA, smul_add, smul_smul, smul_smul]
  simp only [Matrix.mul_assoc]

/-- Exact zero-curvature derivative identity for the open-boundary bulk STS generator:
for transport matrices $T(\cdot, \cdot; \pm \mu)$ of $L(\cdot; \pm \mu)$ (where
$T^{-1}(x, a; -\mu) = T(a, x; -\mu)$ and $T^{-1}(b, x; -\mu) = T(x, b; -\mu)$), the bulk
derivative $\partial_x \bar{\mathbb{V}}_{\mathrm{B}}(x) - [L(x; \lambda),
\bar{\mathbb{V}}_{\mathrm{B}}(x)]$ matches the Poisson bracket contribution
$\bar{\mathfrak{t}}^{-1} \mathrm{tr}_a\{\bar{M}_a(\mu), L_b(x; \lambda)\}$. -/
theorem stsOpenBulkGen_zeroCurvature
    {L : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {T : ℝ → ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Kp Km : Matrix (Fin 2) (Fin 2) ℂ}
    {a b x : ℝ} {tBar lam mu : ℂ}
    (hTp : IsTransportMatrix (fun ξ ↦ L ξ mu) (fun u v ↦ T u v mu))
    (hTm : IsTransportMatrix (fun ξ ↦ L ξ (-mu)) (fun u v ↦ T u v (-mu))) :
    HasDerivAt
      (fun ξ ↦ stsOpenBulkGen Kp Km (T b ξ mu) (T ξ a mu) (T b a mu)
        (T a ξ (-mu)) (T ξ b (-mu)) (T a b (-mu)) tBar lam mu)
      (L x lam * stsOpenBulkGen Kp Km (T b x mu) (T x a mu) (T b a mu)
          (T a x (-mu)) (T x b (-mu)) (T a b (-mu)) tBar lam mu -
        stsOpenBulkGen Kp Km (T b x mu) (T x a mu) (T b a mu)
          (T a x (-mu)) (T x b (-mu)) (T a b (-mu)) tBar lam mu * L x lam +
        tBar⁻¹ • partialTraceA (
          matA (Kp * T b x mu) *
            (yangianR (mu - lam) * (matA (L x mu) + matB (L x lam)) -
              (matA (L x mu) + matB (L x lam)) * yangianR (mu - lam)) *
            matA (T x a mu * Km * T a b (-mu)) +
          matA (Kp * T b a mu * Km * T a x (-mu)) *
            (yangianR (mu + lam) * (matA (L x (-mu)) + matB (L x lam)) -
              (matA (L x (-mu)) + matB (L x lam)) * yangianR (mu + lam)) *
            matA (T x b (-mu)))) x := by
  rw [isTransportMatrix_iff] at hTp hTm
  let M1 := Km * T a b (-mu) * Kp
  let M2 := Kp * T b a mu * Km
  have hfn :
      (fun ξ ↦ stsOpenBulkGen Kp Km (T b ξ mu) (T ξ a mu) (T b a mu)
        (T a ξ (-mu)) (T ξ b (-mu)) (T a b (-mu)) tBar lam mu) =
      (fun ξ ↦
        (tBar⁻¹ * (1 / (2 * (mu - lam)))) • (T ξ a mu * M1 * T b ξ mu) +
        (tBar⁻¹ * (1 / (2 * (mu + lam)))) • (T ξ b (-mu) * M2 * T a ξ (-mu))) := by
    funext ξ; rw [stsOpenBulkGen_eq]; simp only [M1, M2, Matrix.mul_assoc]
  have hd1 :
      HasDerivAt (fun ξ ↦ T ξ a mu * M1 * T b ξ mu)
        (L x mu * (T x a mu * M1 * T b x mu) - (T x a mu * M1 * T b x mu) * L x mu) x := by
    refine (((hTp.2.1 x a).mul_const M1).mul (hTp.2.2.1 b x)).congr_deriv ?_
    simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  have hd2 :
      HasDerivAt (fun ξ ↦ T ξ b (-mu) * M2 * T a ξ (-mu))
        (L x (-mu) * (T x b (-mu) * M2 * T a x (-mu)) -
          (T x b (-mu) * M2 * T a x (-mu)) * L x (-mu)) x := by
    refine (((hTm.2.1 x b).mul_const M2).mul (hTm.2.2.1 a x)).congr_deriv ?_
    simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
  rw [hfn]
  refine ((hasDerivAt_matrix_smul (tBar⁻¹ * (1 / (2 * (mu - lam)))) hd1).add
    (hasDerivAt_matrix_smul (tBar⁻¹ * (1 / (2 * (mu + lam)))) hd2)).congr_deriv ?_
  rw [partialTraceA_add, partialTraceA_yangianR_comm_eval, partialTraceA_yangianR_comm_eval,
    stsOpenBulkGen_eq]
  simp only [M1, M2, Matrix.mul_add, Matrix.add_mul, smul_add, smul_sub, smul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  abel

/-- Trace factorization for the standard open transfer matrix when $e^{Z(\mu)} \sim d_1 e_{11}$
and $e^{-Z(-\mu)} \sim d_2 e_{11}$. -/
theorem openTransfer_standard_diag_eq
    {Kp Km G_bP G_aP G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ : ℂ} :
    (Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹)).trace =
      d₁ * d₂ * ((G_bM⁻¹ * Kp * G_bP) 0 0) * ((G_aP⁻¹ * Km * G_aM) 0 0) := by
  have h1 := Matrix.trace_mul_comm (Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km *
    (G_aM * (d₂ • e11))) G_bM⁻¹
  have h2 :
      G_bM⁻¹ * (Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11))) =
        (d₁ * d₂) • ((G_bM⁻¹ * Kp * G_bP) * (e11 * (G_aP⁻¹ * Km * G_aM) * e11)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm d₂ d₁]
  have h3 :
      Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹) =
        Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11)) * G_bM⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h3, h1, h2, e11_mul_matrix_mul_e11, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, trace_mul_e11]
  ring

/-- Trace factorization for the dual open transfer matrix when $e^{Z(\mu)} \sim d_1 e_{11}$
and $e^{-Z(-\mu)} \sim d_2 e_{22}$ (Eq. (3.32), Eq. (3.33)). -/
theorem openTransfer_dual_diag_eq
    {Kp Km G_bP G_aP G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ : ℂ} :
    (Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹)).trace =
      d₁ * d₂ * ((G_bM⁻¹ * Kp * G_bP) 1 0) * ((G_aP⁻¹ * Km * G_aM) 0 1) := by
  have h1 := Matrix.trace_mul_comm (Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km *
    (G_aM * (d₂ • e22))) G_bM⁻¹
  have h2 :
      G_bM⁻¹ * (Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22))) =
        (d₁ * d₂) • ((G_bM⁻¹ * Kp * G_bP) * (e11 * (G_aP⁻¹ * Km * G_aM) * e22)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm d₂ d₁]
  have h3 :
      Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹) =
        Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22)) * G_bM⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h3, h1, h2, e11_mul_matrix_mul_e22, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, trace_mul_e12]
  ring

/-- Standard-picture open-boundary bulk STS reduction: when both $e^{Z(\mu)} \sim e_{11}$ and
$e^{-Z(-\mu)} \sim e_{11}$, the bulk generator reduces to
$\frac{1}{2(\mu - \lambda)} G_x^+ e_{11} (G_x^+)^{-1} +
\frac{1}{2(\mu + \lambda)} G_x^- e_{11} (G_x^-)^{-1}$. -/
theorem stsOpenBulkGen_standard_diag_eq
    {Kp Km G_xP G_bP G_aP G_xM G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ}
    {d1R d1L d2R d2L lam mu : ℂ}
    (hd1R : d1R ≠ 0) (hd1L : d1L ≠ 0) (hd2R : d2R ≠ 0) (hd2L : d2L ≠ 0)
    (hWp : (G_bM⁻¹ * Kp * G_bP) 0 0 ≠ 0) (hWm : (G_aP⁻¹ * Km * G_aM) 0 0 ≠ 0) :
    let tBar :=
      (d1R * d1L) * (d2R * d2L) * ((G_bM⁻¹ * Kp * G_bP) 0 0) * ((G_aP⁻¹ * Km * G_aM) 0 0)
    stsOpenBulkGen Kp Km
      (G_bP * (d1R • e11) * G_xP⁻¹) (G_xP * (d1L • e11) * G_aP⁻¹)
      (G_bP * ((d1R * d1L) • e11) * G_aP⁻¹)
      (G_aM * (d2L • e11) * G_xM⁻¹) (G_xM * (d2R • e11) * G_bM⁻¹)
      (G_aM * ((d2R * d2L) • e11) * G_bM⁻¹) tBar lam mu =
      (1 / (2 * (mu - lam))) • (G_xP * e11 * G_xP⁻¹) +
      (1 / (2 * (mu + lam))) • (G_xM * e11 * G_xM⁻¹) := by
  intro tBar
  rw [stsOpenBulkGen_eq]
  set Mp := G_bM⁻¹ * Kp * G_bP
  set Mm := G_aP⁻¹ * Km * G_aM
  have h1 :
      (G_xP * (d1L • e11) * G_aP⁻¹) * Km * (G_aM * ((d2R * d2L) • e11) * G_bM⁻¹) * Kp *
          (G_bP * (d1R • e11) * G_xP⁻¹) =
        tBar • (G_xP * e11 * G_xP⁻¹) := by
    have hmid : e11 * Mm * e11 * Mp * e11 = (Mm 0 0 * Mp 0 0) • e11 := by
      rw [e11_mul_matrix_mul_e11, Matrix.smul_mul, Matrix.smul_mul, e11_mul_matrix_mul_e11,
        smul_smul]
    calc
      (G_xP * (d1L • e11) * G_aP⁻¹) * Km * (G_aM * ((d2R * d2L) • e11) * G_bM⁻¹) * Kp *
          (G_bP * (d1R • e11) * G_xP⁻¹)
          = (d1L * (d2R * d2L) * d1R) • (G_xP * (e11 * Mm * e11 * Mp * e11) * G_xP⁻¹) := by
            simp only [Mp, Mm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            congr 1; ring
      _ = tBar • (G_xP * e11 * G_xP⁻¹) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            congr 1; dsimp [tBar, Mp, Mm]; ring
  have h2 :
      (G_xM * (d2R • e11) * G_bM⁻¹) * Kp * (G_bP * ((d1R * d1L) • e11) * G_aP⁻¹) * Km *
          (G_aM * (d2L • e11) * G_xM⁻¹) =
        tBar • (G_xM * e11 * G_xM⁻¹) := by
    have hmid : e11 * Mp * e11 * Mm * e11 = (Mp 0 0 * Mm 0 0) • e11 := by
      rw [e11_mul_matrix_mul_e11, Matrix.smul_mul, Matrix.smul_mul, e11_mul_matrix_mul_e11,
        smul_smul]
    calc
      (G_xM * (d2R • e11) * G_bM⁻¹) * Kp * (G_bP * ((d1R * d1L) • e11) * G_aP⁻¹) * Km *
          (G_aM * (d2L • e11) * G_xM⁻¹)
          = (d2R * (d1R * d1L) * d2L) • (G_xM * (e11 * Mp * e11 * Mm * e11) * G_xM⁻¹) := by
            simp only [Mp, Mm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            congr 1; ring
      _ = tBar • (G_xM * e11 * G_xM⁻¹) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            congr 1; dsimp [tBar, Mp, Mm]; ring
  have htBar : tBar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1R hd1L) (mul_ne_zero hd2R hd2L)) hWp) hWm
  rw [h1, h2, smul_smul, smul_smul]
  congr 1 <;> (congr 1; field_simp [htBar])

/-- Dual-picture open-boundary bulk STS reduction (Eq. (3.39)): when
$e^{Z(\mu)} \sim e_{11}$ and $e^{-Z(-\mu)} \sim e_{22}$, the bulk generator reduces to
$\frac{1}{2(\mu - \lambda)} G_t^+ e_{11} (G_t^+)^{-1} +
\frac{1}{2(\mu + \lambda)} G_t^- e_{22} (G_t^-)^{-1}$. -/
theorem stsOpenBulkGen_dual_diag_eq
    {Kp Km G_tP G_bP G_aP G_tM G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ}
    {d1R d1L d2R d2L lam mu : ℂ}
    (hd1R : d1R ≠ 0) (hd1L : d1L ≠ 0) (hd2R : d2R ≠ 0) (hd2L : d2L ≠ 0)
    (hWp : (G_bM⁻¹ * Kp * G_bP) 1 0 ≠ 0) (hWm : (G_aP⁻¹ * Km * G_aM) 0 1 ≠ 0) :
    let tBar :=
      (d1R * d1L) * (d2R * d2L) * ((G_bM⁻¹ * Kp * G_bP) 1 0) * ((G_aP⁻¹ * Km * G_aM) 0 1)
    stsOpenBulkGen Kp Km
      (G_bP * (d1R • e11) * G_tP⁻¹) (G_tP * (d1L • e11) * G_aP⁻¹)
      (G_bP * ((d1R * d1L) • e11) * G_aP⁻¹)
      (G_aM * (d2L • e22) * G_tM⁻¹) (G_tM * (d2R • e22) * G_bM⁻¹)
      (G_aM * ((d2R * d2L) • e22) * G_bM⁻¹) tBar lam mu =
      (1 / (2 * (mu - lam))) • (G_tP * e11 * G_tP⁻¹) +
      (1 / (2 * (mu + lam))) • (G_tM * e22 * G_tM⁻¹) := by
  intro tBar
  rw [stsOpenBulkGen_eq]
  set Mp := G_bM⁻¹ * Kp * G_bP
  set Mm := G_aP⁻¹ * Km * G_aM
  have h1 :
      (G_tP * (d1L • e11) * G_aP⁻¹) * Km * (G_aM * ((d2R * d2L) • e22) * G_bM⁻¹) * Kp *
          (G_bP * (d1R • e11) * G_tP⁻¹) =
        tBar • (G_tP * e11 * G_tP⁻¹) := by
    have hmid : e11 * Mm * e22 * Mp * e11 = (Mm 0 1 * Mp 1 0) • e11 := by
      rw [e11_mul_matrix_mul_e22, Matrix.smul_mul, Matrix.smul_mul, e12_mul_matrix_mul_e11,
        smul_smul]
    calc
      (G_tP * (d1L • e11) * G_aP⁻¹) * Km * (G_aM * ((d2R * d2L) • e22) * G_bM⁻¹) * Kp *
          (G_bP * (d1R • e11) * G_tP⁻¹)
          = (d1L * (d2R * d2L) * d1R) • (G_tP * (e11 * Mm * e22 * Mp * e11) * G_tP⁻¹) := by
            simp only [Mp, Mm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            congr 1; ring
      _ = tBar • (G_tP * e11 * G_tP⁻¹) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            congr 1; dsimp [tBar, Mp, Mm]; ring
  have h2 :
      (G_tM * (d2R • e22) * G_bM⁻¹) * Kp * (G_bP * ((d1R * d1L) • e11) * G_aP⁻¹) * Km *
          (G_aM * (d2L • e22) * G_tM⁻¹) =
        tBar • (G_tM * e22 * G_tM⁻¹) := by
    have hmid : e22 * Mp * e11 * Mm * e22 = (Mp 1 0 * Mm 0 1) • e22 := by
      rw [e22_mul_matrix_mul_e11, Matrix.smul_mul, Matrix.smul_mul, e21_mul_matrix_mul_e22,
        smul_smul]
    calc
      (G_tM * (d2R • e22) * G_bM⁻¹) * Kp * (G_bP * ((d1R * d1L) • e11) * G_aP⁻¹) * Km *
          (G_aM * (d2L • e22) * G_tM⁻¹)
          = (d2R * (d1R * d1L) * d2L) • (G_tM * (e22 * Mp * e11 * Mm * e22) * G_tM⁻¹) := by
            simp only [Mp, Mm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            congr 1; ring
      _ = tBar • (G_tM * e22 * G_tM⁻¹) := by
            rw [hmid, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
            congr 1; dsimp [tBar, Mp, Mm]; ring
  have htBar : tBar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1R hd1L) (mul_ne_zero hd2R hd2L)) hWp) hWm
  rw [h1, h2, smul_smul, smul_smul]
  congr 1 <;> (congr 1; field_simp [htBar])

private lemma sts_boundary_scalar_cancel {d₁ d₂ w1 w2 z : ℂ}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hw2 : w2 ≠ 0) :
    (d₁ * d₂ * w1 * w2)⁻¹ * (1 / (2 * z)) * (d₁ * d₂ * w2) = 1 / (2 * w1) * (1 / z) := by
  have hd12 : d₁ * d₂ ≠ 0 := mul_ne_zero hd1 hd2
  calc
    (d₁ * d₂ * w1 * w2)⁻¹ * (1 / (2 * z)) * (d₁ * d₂ * w2)
        = ((d₁ * d₂ * w2) * (d₁ * d₂ * w2)⁻¹) * (w1⁻¹ * (1 / (2 * z))) := by
          rw [_root_.mul_inv_rev, _root_.mul_inv_rev, _root_.mul_inv_rev]; ring
    _ = 1 * (w1⁻¹ * (1 / (2 * z))) := by
          rw [mul_inv_cancel₀ (mul_ne_zero hd12 hw2)]
    _ = 1 / (2 * w1) * (1 / z) := by
          rw [one_mul, one_div, one_div, one_div, _root_.mul_inv_rev, _root_.mul_inv_rev]; ring

private lemma sts_boundary_scalar_cancel' {d₁ d₂ w1 w2 z : ℂ}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0) (hw1 : w1 ≠ 0) :
    (d₁ * d₂ * w1 * w2)⁻¹ * (1 / (2 * z)) * (d₁ * d₂ * w1) = 1 / (2 * w2) * (1 / z) := by
  have heq : d₁ * d₂ * w1 * w2 = d₁ * d₂ * w2 * w1 := by ring
  rw [heq]
  exact sts_boundary_scalar_cancel hd1 hd2 hw1

/-- Standard-picture positive-boundary STS reduction (Eq. (2.24)). -/
theorem stsOpenPlusGen_standard_diag_eq
    {Kp Km G_bP G_aP G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ lam mu : ℂ}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0)
    (hWm : (G_aP⁻¹ * Km * G_aM) 0 0 ≠ 0) :
    let wP := (G_bM⁻¹ * Kp * G_bP) 0 0
    let tBar := d₁ * d₂ * wP * ((G_aP⁻¹ * Km * G_aM) 0 0)
    stsOpenPlusGen Kp Km (G_bP * (d₁ • e11) * G_aP⁻¹) (G_aM * (d₂ • e11) * G_bM⁻¹) tBar lam mu =
      (1 / (2 * wP)) • (
        (1 / (mu - lam)) • (G_bP * e11 * G_bM⁻¹ * Kp) +
        (1 / (mu + lam)) • (Kp * G_bP * e11 * G_bM⁻¹)) := by
  intro wP tBar
  rw [stsOpenPlusGen_eq]
  set Mm := G_aP⁻¹ * Km * G_aM
  have hM : (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹) =
      (d₁ * d₂ * Mm 0 0) • (G_bP * e11 * G_bM⁻¹) := by
    calc
      (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹)
          = (d₁ * d₂) • (G_bP * (e11 * Mm * e11) * G_bM⁻¹) := by
            simp only [Mm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            rw [mul_comm d₂ d₁]
      _ = (d₁ * d₂ * Mm 0 0) • (G_bP * e11 * G_bM⁻¹) := by
            rw [e11_mul_matrix_mul_e11, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹) * Kp =
      (d₁ * d₂ * Mm 0 0) • (G_bP * e11 * G_bM⁻¹ * Kp) := by rw [hM, Matrix.smul_mul]
  have h2 : Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹) =
      (d₁ * d₂ * Mm 0 0) • (Kp * G_bP * e11 * G_bM⁻¹) := by
    have : Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹) =
        Kp * ((G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e11) * G_bM⁻¹)) := by
      simp only [Matrix.mul_assoc]
    rw [this, hM, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> (congr 1; exact sts_boundary_scalar_cancel hd1 hd2 hWm)

/-- Standard-picture negative-boundary STS reduction (Eq. (2.25)). -/
theorem stsOpenMinusGen_standard_diag_eq
    {Kp Km G_bP G_aP G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ lam mu : ℂ}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0)
    (hWp : (G_bM⁻¹ * Kp * G_bP) 0 0 ≠ 0) :
    let wM := (G_aP⁻¹ * Km * G_aM) 0 0
    let tBar := d₁ * d₂ * ((G_bM⁻¹ * Kp * G_bP) 0 0) * wM
    stsOpenMinusGen Kp Km (G_bP * (d₁ • e11) * G_aP⁻¹) (G_aM * (d₂ • e11) * G_bM⁻¹) tBar lam mu =
      (1 / (2 * wM)) • (
        (1 / (mu - lam)) • (Km * G_aM * e11 * G_aP⁻¹) +
        (1 / (mu + lam)) • (G_aM * e11 * G_aP⁻¹ * Km)) := by
  intro wM tBar
  rw [stsOpenMinusGen_eq]
  set Mp := G_bM⁻¹ * Kp * G_bP
  have hM : (G_aM * (d₂ • e11) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) =
      (d₁ * d₂ * Mp 0 0) • (G_aM * e11 * G_aP⁻¹) := by
    calc
      (G_aM * (d₂ • e11) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹)
          = (d₁ * d₂) • (G_aM * (e11 * Mp * e11) * G_aP⁻¹) := by
            simp only [Mp, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = (d₁ * d₂ * Mp 0 0) • (G_aM * e11 * G_aP⁻¹) := by
            rw [e11_mul_matrix_mul_e11, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : Km * (G_aM * (d₂ • e11) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) =
      (d₁ * d₂ * Mp 0 0) • (Km * G_aM * e11 * G_aP⁻¹) := by
    have : Km * (G_aM * (d₂ • e11) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) =
        Km * ((G_aM * (d₂ • e11) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹)) := by
      simp only [Matrix.mul_assoc]
    rw [this, hM, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  have h2 : (G_aM * (d₂ • e11) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km =
      (d₁ * d₂ * Mp 0 0) • (G_aM * e11 * G_aP⁻¹ * Km) := by rw [hM, Matrix.smul_mul]
  rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> (congr 1; exact sts_boundary_scalar_cancel' hd1 hd2 hWp)

/-- Dual-picture positive-boundary STS reduction (Eq. (3.42)):
$\bar{\mathbb{U}}_+(\lambda, \mu) = \frac{1}{2\mathbb{W}_+(\mu)} \big(
\frac{1}{\mu - \lambda} G_\tau^+ e_{12} (G_\tau^-)^{-1} K_+(\mu) +
\frac{1}{\mu + \lambda} K_+(\mu) G_\tau^+ e_{12} (G_\tau^-)^{-1} \big)$. -/
theorem stsOpenPlusGen_dual_diag_eq
    {Kp Km G_bP G_aP G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ lam mu : ℂ}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0)
    (hWm : (G_aP⁻¹ * Km * G_aM) 0 1 ≠ 0) :
    let wP := (G_bM⁻¹ * Kp * G_bP) 1 0
    let tBar := d₁ * d₂ * wP * ((G_aP⁻¹ * Km * G_aM) 0 1)
    stsOpenPlusGen Kp Km (G_bP * (d₁ • e11) * G_aP⁻¹) (G_aM * (d₂ • e22) * G_bM⁻¹) tBar lam mu =
      (1 / (2 * wP)) • (
        (1 / (mu - lam)) • (G_bP * e12 * G_bM⁻¹ * Kp) +
        (1 / (mu + lam)) • (Kp * G_bP * e12 * G_bM⁻¹)) := by
  intro wP tBar
  rw [stsOpenPlusGen_eq]
  set Mm := G_aP⁻¹ * Km * G_aM
  have hM : (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹) =
      (d₁ * d₂ * Mm 0 1) • (G_bP * e12 * G_bM⁻¹) := by
    calc
      (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹)
          = (d₁ * d₂) • (G_bP * (e11 * Mm * e22) * G_bM⁻¹) := by
            simp only [Mm, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            rw [mul_comm d₂ d₁]
      _ = (d₁ * d₂ * Mm 0 1) • (G_bP * e12 * G_bM⁻¹) := by
            rw [e11_mul_matrix_mul_e22, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹) * Kp =
      (d₁ * d₂ * Mm 0 1) • (G_bP * e12 * G_bM⁻¹ * Kp) := by rw [hM, Matrix.smul_mul]
  have h2 : Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹) =
      (d₁ * d₂ * Mm 0 1) • (Kp * G_bP * e12 * G_bM⁻¹) := by
    have : Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹) =
        Kp * ((G_bP * (d₁ • e11) * G_aP⁻¹) * Km * (G_aM * (d₂ • e22) * G_bM⁻¹)) := by
      simp only [Matrix.mul_assoc]
    rw [this, hM, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> (congr 1; exact sts_boundary_scalar_cancel hd1 hd2 hWm)

/-- Dual-picture negative-boundary STS reduction (Eq. (3.43)):
$\bar{\mathbb{U}}_-(\lambda, \mu) = \frac{1}{2\mathbb{W}_-(\mu)} \big(
\frac{1}{\mu - \lambda} K_-(\mu) G_{-\tau}^- e_{21} (G_{-\tau}^+)^{-1} +
\frac{1}{\mu + \lambda} G_{-\tau}^- e_{21} (G_{-\tau}^+)^{-1} K_-(\mu) \big)$. -/
theorem stsOpenMinusGen_dual_diag_eq
    {Kp Km G_bP G_aP G_bM G_aM : Matrix (Fin 2) (Fin 2) ℂ} {d₁ d₂ lam mu : ℂ}
    (hd1 : d₁ ≠ 0) (hd2 : d₂ ≠ 0)
    (hWp : (G_bM⁻¹ * Kp * G_bP) 1 0 ≠ 0) :
    let wM := (G_aP⁻¹ * Km * G_aM) 0 1
    let tBar := d₁ * d₂ * ((G_bM⁻¹ * Kp * G_bP) 1 0) * wM
    stsOpenMinusGen Kp Km (G_bP * (d₁ • e11) * G_aP⁻¹) (G_aM * (d₂ • e22) * G_bM⁻¹) tBar lam mu =
      (1 / (2 * wM)) • (
        (1 / (mu - lam)) • (Km * G_aM * e21 * G_aP⁻¹) +
        (1 / (mu + lam)) • (G_aM * e21 * G_aP⁻¹ * Km)) := by
  intro wM tBar
  rw [stsOpenMinusGen_eq]
  set Mp := G_bM⁻¹ * Kp * G_bP
  have hM : (G_aM * (d₂ • e22) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) =
      (d₁ * d₂ * Mp 1 0) • (G_aM * e21 * G_aP⁻¹) := by
    calc
      (G_aM * (d₂ • e22) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹)
          = (d₁ * d₂) • (G_aM * (e22 * Mp * e11) * G_aP⁻¹) := by
            simp only [Mp, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = (d₁ * d₂ * Mp 1 0) • (G_aM * e21 * G_aP⁻¹) := by
            rw [e22_mul_matrix_mul_e11, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have h1 : Km * (G_aM * (d₂ • e22) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) =
      (d₁ * d₂ * Mp 1 0) • (Km * G_aM * e21 * G_aP⁻¹) := by
    have : Km * (G_aM * (d₂ • e22) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) =
        Km * ((G_aM * (d₂ • e22) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹)) := by
      simp only [Matrix.mul_assoc]
    rw [this, hM, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
  have h2 : (G_aM * (d₂ • e22) * G_bM⁻¹) * Kp * (G_bP * (d₁ • e11) * G_aP⁻¹) * Km =
      (d₁ * d₂ * Mp 1 0) • (G_aM * e21 * G_aP⁻¹ * Km) := by rw [hM, Matrix.smul_mul]
  rw [h1, h2, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> (congr 1; exact sts_boundary_scalar_cancel' hd1 hd2 hWp)

end Papers.arxiv_1811_08770
