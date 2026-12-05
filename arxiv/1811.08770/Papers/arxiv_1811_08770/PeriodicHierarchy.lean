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

public import Papers.arxiv_1811_08770.Basic
public import Papers.arxiv_1811_08770.RMatrix
public import Papers.arxiv_1811_08770.STSGenerator

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Riccati Diagonalization, Conserved Charges, and Hierarchy Lax Matrices

This file formalizes the Riccati/gauge diagonalization of transport matrices, the series
expansions of $W_S, Z_S$ and $W_T, Z_T$, the local conserved charges $\mathcal{G}_S^{(k)}$ and
$\mathcal{G}_T^{(k)}$, the standard and dual Hamiltonians $P_S, H_S, H_T$, and the explicit
series coefficients $\mathbb{V}^{(0)}, \mathbb{V}^{(1)}, \mathbb{V}^{(2)}$ and
$\mathbb{U}^{(0)}, \mathbb{U}^{(1)}, \mathbb{U}^{(2)}$ of the periodic STS generators from
Iain Findlay, *A Dual Construction of the Isotropic Landau-Lifshitz Model*, `arXiv:1811.08770v2`
(Physica D 398, 13-22 (2019)).

## Main declarations

- Riccati diagonalization (Eq. (2.9), Eq. (2.10), Eq. (3.9),
  Eq. (3.13)):
  `diagPart`, `antiDiagPart`, `antiDiagMat`, `riccati_gauge_compatibility`,
  `hasDerivAt_riccatiTransport`, `trace_riccatiMonodromy_eq`.
- Standard-picture Riccati series & charges (Eq. (2.11), Eq. (2.12),
  Eq. (2.13), Eq. (2.17)):
  `stdRiccatiW0`, `stdRiccatiW1`, `stdRiccatiW2`,
  `stdRiccati_order_neg1`, `stdRiccati_order_0`, `stdRiccati_order_1`,
  `stdRiccati_Z_neg1_deriv`, `stdRiccati_Z0_deriv_00`, `stdRiccati_Z1_deriv_00`,
  `stdConserved0`, `stdConserved1`, `stdConserved0_eq_of_periodic`,
  `stdConserved1_eq_of_periodic`, `stdMomentum`, `stdHamiltonian`,
  `stsStdV0`, `stsStdV1`, `stsStdV2`, `stsProjector_series_identities`,
  `stsStdV0_eq`, `stsStdV1_eq`, `stsStdV2_eq`,
  `stsStdV0_to_laxU`, `stsStdV1_to_laxV`.
- Dual-picture Riccati series & charges (Eq. (3.13), Eq. (3.14), Eq. (3.15),
  Eq. (3.16), Eq. (3.21)):
  `dualRiccatiW0`, `dualRiccatiW1`, `dualRiccatiW2`,
  `dualRiccati_order_neg1`, `dualRiccati_order_0`, `dualRiccati_Z_neg1_deriv`,
  `dualRiccati_Z0_deriv_00`, `dualRiccati_Z0_deriv_11`,
  `dualRiccati_Z0_deriv_11_source_sign_discrepancy`,
  `dualConserved0`, `dualHamiltonian`, `dualHamiltonian_integrand_eq`,
  `stsDualU0`, `stsDualU1`, `stsDualU2`, `stsDualU0_eq`, `stsDualU1_eq`, `stsDualU2_eq`,
  `stsDualU0_to_laxU`, `stsDualU1_to_laxV`.

## Source correspondence

- Eq. (2.9), Eq. (2.10), Eq. (3.9), Eq. (3.13) ->
  `riccati_gauge_compatibility`, `hasDerivAt_riccatiTransport`, `trace_riccatiMonodromy_eq`,
  `stdRiccati_order_neg1`, `stdRiccati_order_0`, `stdRiccati_order_1`,
  `dualRiccati_order_neg1`, `dualRiccati_order_0`
- Eq. (2.11), Eq. (2.12), Eq. (2.13) ->
  `stdRiccati_Z_neg1_deriv`, `stdConserved0_eq_of_periodic`, `stdConserved1_eq_of_periodic`,
  `stdMomentum`, `stdHamiltonian`
- Eq. (2.17) -> `stsStdV0_eq`, `stsStdV1_eq`, `stsStdV2_eq`, `stsStdV0_to_laxU`, `stsStdV1_to_laxV`
- Eq. (3.14), Eq. (3.15), Eq. (3.16) ->
  `dualRiccati_Z_neg1_deriv`, `dualRiccati_Z0_deriv_00`, `dualRiccati_Z0_deriv_11`,
  `dualHamiltonian_integrand_eq`
- Eq. (3.21) -> `stsDualU0_eq`, `stsDualU1_eq`, `stsDualU2_eq`,
  `stsDualU0_to_laxU`, `stsDualU1_to_laxV`

## Implementation notes

1. In `arXiv:1811.08770v2`, the `(2, 2)` entry of Eq. (3.14) is printed with
   $-(c - S_z) \dot{S}_+ / S_+$ instead of $+(c - S_z) \dot{S}_+ / S_+$. The verified sign is
   proved in `dualRiccati_Z0_deriv_11` and witnessed by
   `dualRiccati_Z0_deriv_11_source_sign_discrepancy`.
2. In `arXiv:1811.08770v2`, Eq. (3.16) writes the integration limits as $\int_{-L}^{L} \cdots
   \mathrm{d}t$ (copying the spatial interval $[-L, L]$ from Section 2) rather than the temporal
   interval $[-\tau, \tau]$ introduced at the start of Subsection 3.2 and used in Eq. (3.14) and
   Eq. (3.15). `dualHamiltonian` uses the temporal interval $[-\tau, \tau]$.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.Operator

namespace Papers.arxiv_1811_08770

noncomputable section

/-! ### 1. Riccati / Gauge Diagonalization of Transport Matrices (Eq. (2.9),
Eq. (2.10)) -/

section RiccatiGauge

/-- Diagonal projection of a $2 \times 2$ complex matrix. -/
def diagPart (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![M 0 0, 0], ![0, M 1 1]]

/-- Anti-diagonal projection of a $2 \times 2$ complex matrix. -/
def antiDiagPart (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, M 0 1], ![M 1 0, 0]]

/-- Anti-diagonal $2 \times 2$ matrix with off-diagonal entries $w_{12}, w_{21}$. -/
def antiDiagMat (w12 w21 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, w12], ![w21, 0]]

theorem diagPart_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagPart M = Matrix.of ![![M 0 0, 0], ![0, M 1 1]] := rfl

theorem antiDiagPart_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    antiDiagPart M = Matrix.of ![![0, M 0 1], ![M 1 0, 0]] := rfl

theorem antiDiagMat_def (w12 w21 : ℂ) :
    antiDiagMat w12 w21 = Matrix.of ![![0, w12], ![w21, 0]] := rfl

@[simp, grind =] theorem antiDiagMat_00 (w12 w21 : ℂ) : antiDiagMat w12 w21 0 0 = 0 := rfl
@[simp, grind =] theorem antiDiagMat_01 (w12 w21 : ℂ) : antiDiagMat w12 w21 0 1 = w12 := rfl
@[simp, grind =] theorem antiDiagMat_10 (w12 w21 : ℂ) : antiDiagMat w12 w21 1 0 = w21 := rfl
@[simp, grind =] theorem antiDiagMat_11 (w12 w21 : ℂ) : antiDiagMat w12 w21 1 1 = 0 := rfl

/-- Every $2 \times 2$ matrix splits as `diagPart M + antiDiagPart M`. -/
@[simp] theorem diagPart_add_antiDiagPart (M : Matrix (Fin 2) (Fin 2) ℂ) :
    diagPart M + antiDiagPart M = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagPart_def, antiDiagPart_def]

/-- **Riccati-gauge compatibility identity** (Eq. (2.10), Eq. (3.13)):
if $L = L_D + L_A$, $W' + [W, L_D] + W L_A W - L_A = 0$, and $Z' = L_D + L_A W$, then
$W' + (I + W) Z' = L (I + W)$. -/
theorem riccati_gauge_compatibility
    (L_D L_A W W' Z' : Matrix (Fin 2) (Fin 2) ℂ)
    (hW : W' + matComm W L_D + W * L_A * W - L_A = 0)
    (hZ : Z' = L_D + L_A * W) :
    W' + (1 + W) * Z' = (L_D + L_A) * (1 + W) := by
  have hW' : W' = L_A - W * L_D + L_D * W - W * L_A * W := by
    rw [matComm_def] at hW
    calc
      W' = (W' + (W * L_D - L_D * W) + W * L_A * W - L_A) +
            (L_A - W * L_D + L_D * W - W * L_A * W) := by abel
      _ = L_A - W * L_D + L_D * W - W * L_A * W := by rw [hW, zero_add]
  rw [hW', hZ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- **Transport ODE from Riccati diagonalization** (Eq. (2.9), Eq. (3.9)):
when $W$ and $Z'$ solve the Riccati system Eq. (2.10), the gauge-transformed product
$T(x, y) = (I + W(x)) E(x, y) (I + W(y))^{-1}$ solves $\partial_x T(x, y) = L(x) T(x, y)$. -/
theorem hasDerivAt_riccatiTransport
    {W E : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {W' Z' L_D L_A Wy : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hW_deriv : HasDerivAt W W' x)
    (hE_deriv : HasDerivAt E (Z' * E x) x)
    (hW : W' + matComm (W x) L_D + W x * L_A * W x - L_A = 0)
    (hZ : Z' = L_D + L_A * W x) :
    HasDerivAt (fun ξ ↦ (1 + W ξ) * E ξ * (1 + Wy)⁻¹)
      ((L_D + L_A) * ((1 + W x) * E x * (1 + Wy)⁻¹)) x := by
  have h1W : HasDerivAt (fun ξ ↦ 1 + W ξ) W' x := by
    rw [hasDerivAt_matrix_iff_entrywise] at hW_deriv ⊢
    intro i j
    exact ((hasDerivAt_const x ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).add
      (hW_deriv i j)).congr_deriv (zero_add _)
  have h1WE : HasDerivAt (fun ξ ↦ (1 + W ξ) * E ξ) (W' * E x + (1 + W x) * (Z' * E x)) x :=
    hasDerivAt_matrix_mul h1W hE_deriv
  have hconst : HasDerivAt (fun _ : ℝ ↦ (1 + Wy)⁻¹) 0 x := hasDerivAt_const x ((1 + Wy)⁻¹)
  have hprod : HasDerivAt (fun ξ ↦ (1 + W ξ) * E ξ * (1 + Wy)⁻¹)
      ((W' * E x + (1 + W x) * (Z' * E x)) * (1 + Wy)⁻¹ + ((1 + W x) * E x) * 0) x :=
    hasDerivAt_matrix_mul h1WE hconst
  refine hprod.congr_deriv ?_
  have hcompat := riccati_gauge_compatibility L_D L_A (W x) W' Z' hW hZ
  calc
    (W' * E x + (1 + W x) * (Z' * E x)) * (1 + Wy)⁻¹ + ((1 + W x) * E x) * 0
        = (W' + (1 + W x) * Z') * E x * (1 + Wy)⁻¹ := by
          simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_assoc]
    _ = ((L_D + L_A) * (1 + W x)) * E x * (1 + Wy)⁻¹ := by rw [hcompat]
    _ = (L_D + L_A) * ((1 + W x) * E x * (1 + Wy)⁻¹) := by simp only [Matrix.mul_assoc]

/-- Under periodic boundary conditions $W(b) = W(a)$ with $I + W(a)$ invertible, the trace of the
monodromy matrix equals $\mathrm{tr}(E(b, a))$. -/
theorem trace_riccatiMonodromy_eq
    {W_b W_a E : Matrix (Fin 2) (Fin 2) ℂ}
    (hper : W_b = W_a) (hinv : IsUnit (1 + W_a).det) :
    ((1 + W_b) * E * (1 + W_a)⁻¹).trace = E.trace := by
  rw [hper, Matrix.trace_mul_comm ((1 + W_a) * E) _, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hinv, Matrix.one_mul]

end RiccatiGauge

/-! ### 2. Standard-Picture Riccati Series, Charges, and $\mathbb{V}^{(k)}$
(Subsection 2.2) -/

section StandardHierarchy

/-- Leading Riccati matrix $W_S^{(0)}$ for the spatial Lax operator
$U(\lambda) = \frac{1}{2\lambda} S$. -/
def stdRiccatiW0 (c : ℂ) (S : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  antiDiagMat (-(spinMinus S / (c + spinZ S))) (spinPlus S / (c + spinZ S))

/-- First-order Riccati matrix $W_S^{(1)}$ for $U(\lambda) = \frac{1}{2\lambda} S$. -/
def stdRiccatiW1 (c : ℂ) (S S_x : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let h := c + spinZ S
  antiDiagMat
    ((spinMinus S * spinZ S_x - spinMinus S_x * h) / (c * h ^ 2))
    ((spinPlus S * spinZ S_x - spinPlus S_x * h) / (c * h ^ 2))

/-- Spatial derivative $(W_S^{(1)})'$ of $W_S^{(1)}$. -/
def stdRiccatiW1Deriv (c : ℂ) (S S_x S_xx : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let h := c + spinZ S
  antiDiagMat
    (((spinMinus S * spinZ S_xx - spinMinus S_xx * h) * h -
        2 * spinZ S_x * (spinMinus S * spinZ S_x - spinMinus S_x * h)) / (c * h ^ 3))
    (((spinPlus S * spinZ S_xx - spinPlus S_xx * h) * h -
        2 * spinZ S_x * (spinPlus S * spinZ S_x - spinPlus S_x * h)) / (c * h ^ 3))

/-- Second-order Riccati matrix $W_S^{(2)}$ for $U(\lambda) = \frac{1}{2\lambda} S$. -/
def stdRiccatiW2 (c : ℂ) (S S_x S_xx : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let dW1 := stdRiccatiW1Deriv c S S_x S_xx
  let W1 := stdRiccatiW1 c S S_x
  antiDiagMat
    ((1 / c) * (dW1 0 1 + (1 / 2) * spinPlus S * W1 0 1 ^ 2))
    (-(1 / c) * (dW1 1 0 + (1 / 2) * spinMinus S * W1 1 0 ^ 2))

/-- Order $\lambda^{-1}$ Riccati equation:
$[W_S^{(0)}, S_D] + W_S^{(0)} S_A W_S^{(0)} - S_A = 0$. -/
theorem stdRiccati_order_neg1 {c : ℂ} {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let S_D := diagPart (spinMat S);
    let S_A := antiDiagPart (spinMat S);
    let W0 := stdRiccatiW0 c S;
    matComm W0 S_D + W0 * S_A * W0 - S_A = 0 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm_def, diagPart_def, antiDiagPart_def, stdRiccatiW0, antiDiagMat_def] <;>
    field_simp [hcz] <;>
    (ring_nf; grind)

/-- Order $\lambda^0$ Riccati equation:
$(W_S^{(0)})' + \frac{1}{2}([W_S^{(1)}, S_D] + W_S^{(1)} S_A W_S^{(0)} +
W_S^{(0)} S_A W_S^{(1)}) = 0$. -/
theorem stdRiccati_order_0 {c : ℂ} (hc : c ≠ 0) {S S_x : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let S_D := diagPart (spinMat S);
    let S_A := antiDiagPart (spinMat S);
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let dW0 := antiDiagMat (c * W1 0 1) (-(c * W1 1 0));
    dW0 + (1 / 2 : ℂ) •
      (matComm W1 S_D + W1 * S_A * W0 + W0 * S_A * W1) = 0 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm_def, diagPart_def, antiDiagPart_def, stdRiccatiW0,
      stdRiccatiW1, antiDiagMat_def] <;>
    field_simp [hc, hcz] <;>
    (ring_nf; grind)

/-- Order $\lambda^1$ Riccati equation:
$(W_S^{(1)})' + \frac{1}{2}([W_S^{(2)}, S_D] + W_S^{(2)} S_A W_S^{(0)} +
W_S^{(1)} S_A W_S^{(1)} + W_S^{(0)} S_A W_S^{(2)}) = 0$. -/
theorem stdRiccati_order_1 {c : ℂ} (hc : c ≠ 0) {S S_x S_xx : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let S_D := diagPart (spinMat S);
    let S_A := antiDiagPart (spinMat S);
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let dW1 := stdRiccatiW1Deriv c S S_x S_xx;
    let W2 := stdRiccatiW2 c S S_x S_xx;
    dW1 + (1 / 2 : ℂ) •
      (matComm W2 S_D + W2 * S_A * W0 + W1 * S_A * W1 + W0 * S_A * W2) = 0 := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm_def, diagPart_def, antiDiagPart_def, stdRiccatiW0, stdRiccatiW1,
      stdRiccatiW1Deriv, stdRiccatiW2, antiDiagMat_def] <;>
    field_simp [hc, hcz] <;>
    grind

/-- Leading diagonal density $(Z_S^{(-1)})' = \frac{1}{2}(S_D + S_A W_S^{(0)}) =
\frac{c}{2}\mathrm{diag}(1, -1)$ (Eq. (2.11)). -/
theorem stdRiccati_Z_neg1_deriv {c : ℂ} {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    (1 / 2 : ℂ) • (diagPart (spinMat S) + antiDiagPart (spinMat S) * stdRiccatiW0 c S) =
      Matrix.of ![![c / 2, 0], ![0, -(c / 2)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagPart_def, antiDiagPart_def, stdRiccatiW0, antiDiagMat_def] <;>
    field_simp [hcz] <;>
    grind

/-- Order $\lambda^0$ diagonal density $(Z_{11,S}^{(0)})' = \frac{1}{2}(S_A W_S^{(1)})_{11}$
equals $\frac{1}{4c}\frac{S_+ S_-' - S_+' S_-}{c + S_z} + \frac{S_z'}{2(c + S_z)}$
(Eq. (2.11)). -/
theorem stdRiccati_Z0_deriv_00 {c : ℂ} (hc : c ≠ 0) {S S_x : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0)
    (hcz : c + spinZ S ≠ 0) :
    ((1 / 2 : ℂ) • (antiDiagPart (spinMat S) * stdRiccatiW1 c S S_x)) 0 0 =
      (1 / (4 * c)) * ((spinPlus S * spinMinus S_x - spinPlus S_x * spinMinus S) / (c + spinZ S)) +
        spinZ S_x / (2 * (c + spinZ S)) := by
  simp only [Matrix.smul_apply, smul_eq_mul, antiDiagPart_def, stdRiccatiW1, antiDiagMat_def,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    spinMat_01, zero_mul, zero_add]
  field_simp [hc, hcz]
  linear_combination 4 * spinZ S_x * hS - 2 * (c + spinZ S) * hSx

/-- Order $\lambda^1$ diagonal density $(Z_{11,S}^{(1)})' = \frac{1}{2}(S_A W_S^{(2)})_{11}$
decomposes as $-\frac{1}{4c^3}(S_+' S_-' + (S_z')^2)$ plus the exact spatial derivative of
$\frac{S_- S_+' - (c - S_z) S_z'}{2 c^2 (c + S_z)}$ (Eq. (2.11)). -/
theorem stdRiccati_Z1_deriv_00 {c : ℂ} (hc : c ≠ 0) {S S_x S_xx : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0)
    (hcz : c + spinZ S ≠ 0) :
    ((1 / 2 : ℂ) • (antiDiagPart (spinMat S) * stdRiccatiW2 c S S_x S_xx)) 0 0 =
      -(1 / (4 * c ^ 3)) * (spinPlus S_x * spinMinus S_x + spinZ S_x ^ 2) +
        (((spinMinus S_x * spinPlus S_x + spinMinus S * spinPlus S_xx +
            spinZ S_x ^ 2 - (c - spinZ S) * spinZ S_xx) * (c + spinZ S) -
          (spinMinus S * spinPlus S_x - (c - spinZ S) * spinZ S_x) * spinZ S_x) /
          (2 * c ^ 2 * (c + spinZ S) ^ 2)) := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  simp only [Matrix.smul_apply, smul_eq_mul, antiDiagPart_def, stdRiccatiW2, stdRiccatiW1Deriv,
    stdRiccatiW1, antiDiagMat_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, spinMat_01, zero_mul, zero_add]
  field_simp [hc3, hcz]
  grind

/-- First local conserved charge $\mathcal{G}_S^{(0)} = \frac{1}{4c}\int_{-L}^L
\frac{S_+ S_-' - S_+' S_-}{c + S_z} dx$ (Eq. (2.12)). -/
def stdConserved0 (c : ℂ) (S S_x : ℝ → Fin 3 → ℂ) (L : ℝ) : ℂ :=
  (1 / (4 * c)) * ∫ x in (-L)..L,
    (spinPlus (S x) * spinMinus (S_x x) - spinPlus (S_x x) * spinMinus (S x)) /
      (c + spinZ (S x))

/-- Second local conserved charge $\mathcal{G}_S^{(1)} = -\frac{1}{4c^3}\int_{-L}^L
(S_+' S_-' + (S_z')^2) dx$ (Eq. (2.12)). -/
def stdConserved1 (c : ℂ) (S_x : ℝ → Fin 3 → ℂ) (L : ℝ) : ℂ :=
  -(1 / (4 * c ^ 3)) * ∫ x in (-L)..L,
    (spinPlus (S_x x) * spinMinus (S_x x) + spinZ (S_x x) ^ 2)

/-- Total momentum $P_S = -2c \mathcal{G}_S^{(0)}$ (Eq. (2.13)). -/
def stdMomentum (c : ℂ) (S S_x : ℝ → Fin 3 → ℂ) (L : ℝ) : ℂ :=
  -2 * c * stdConserved0 c S S_x L

/-- Standard Hamiltonian $H_S = -2c \mathcal{G}_S^{(1)}$ (Eq. (2.13)). -/
def stdHamiltonian (c : ℂ) (S_x : ℝ → Fin 3 → ℂ) (L : ℝ) : ℂ :=
  -2 * c * stdConserved1 c S_x L

/-- Under periodic boundary conditions where a primitive of $\frac{S_z'}{2(c + S_z)}$ is
periodic on $[-L, L]$, the integral of $(Z_{11,S}^{(0)})'$ over $[-L, L]$ equals
$\mathcal{G}_S^{(0)}$ (Eq. (2.11), Eq. (2.12)). -/
theorem stdConserved0_eq_of_periodic {c : ℂ} (hc : c ≠ 0) {S S_x : ℝ → Fin 3 → ℂ} {F : ℝ → ℂ}
    {L : ℝ}
    (hS : ∀ x, spinZ (S x) ^ 2 + spinPlus (S x) * spinMinus (S x) = c ^ 2)
    (hSx : ∀ x, 2 * spinZ (S x) * spinZ (S_x x) + spinPlus (S x) * spinMinus (S_x x) +
      spinMinus (S x) * spinPlus (S_x x) = 0)
    (hcz : ∀ x, c + spinZ (S x) ≠ 0)
    (hderiv : ∀ x, HasDerivAt F (spinZ (S_x x) / (2 * (c + spinZ (S x)))) x)
    (hint : IntervalIntegrable (fun x ↦
      (1 / (4 * c)) * ((spinPlus (S x) * spinMinus (S_x x) -
        spinPlus (S_x x) * spinMinus (S x)) / (c + spinZ (S x)))) MeasureTheory.volume (-L) L)
    (hint_sz : IntervalIntegrable (fun x ↦ spinZ (S_x x) / (2 * (c + spinZ (S x))))
      MeasureTheory.volume (-L) L)
    (hper : F L = F (-L)) :
    (∫ x in (-L)..L, ((1 / 2 : ℂ) • (antiDiagPart (spinMat (S x)) *
      stdRiccatiW1 c (S x) (S_x x))) 0 0) = stdConserved0 c S S_x L := by
  have hfn : (fun x ↦ ((1 / 2 : ℂ) • (antiDiagPart (spinMat (S x)) *
      stdRiccatiW1 c (S x) (S_x x))) 0 0) =
      fun x ↦ (1 / (4 * c)) * ((spinPlus (S x) * spinMinus (S_x x) -
        spinPlus (S_x x) * spinMinus (S x)) / (c + spinZ (S x))) +
        spinZ (S_x x) / (2 * (c + spinZ (S x))) :=
    funext fun x ↦ stdRiccati_Z0_deriv_00 hc (hS x) (hSx x) (hcz x)
  rw [hfn, intervalIntegral.integral_add hint hint_sz,
    intervalIntegral.integral_const_mul, stdConserved0]
  have hftc : (∫ x in (-L)..L, spinZ (S_x x) / (2 * (c + spinZ (S x)))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint_sz,
      hper, sub_self]
  rw [hftc, add_zero]

/-- Under periodic boundary conditions $S(L) = S(-L)$, $S'(L) = S'(-L)$, the integral of
$(Z_{11,S}^{(1)})'$ over $[-L, L]$ equals $\mathcal{G}_S^{(1)}$ (Eq. (2.11),
Eq. (2.12)). -/
theorem stdConserved1_eq_of_periodic {c : ℂ} (hc : c ≠ 0) {S S_x S_xx : ℝ → Fin 3 → ℂ} {L : ℝ}
    (hS : ∀ x, spinZ (S x) ^ 2 + spinPlus (S x) * spinMinus (S x) = c ^ 2)
    (hSx : ∀ x, 2 * spinZ (S x) * spinZ (S_x x) + spinPlus (S x) * spinMinus (S_x x) +
      spinMinus (S x) * spinPlus (S_x x) = 0)
    (hcz : ∀ x, c + spinZ (S x) ≠ 0)
    (hderiv : ∀ x, HasDerivAt
      (fun y ↦ (spinMinus (S y) * spinPlus (S_x y) - (c - spinZ (S y)) * spinZ (S_x y)) /
        (2 * c ^ 2 * (c + spinZ (S y))))
      (((spinMinus (S_x x) * spinPlus (S_x x) + spinMinus (S x) * spinPlus (S_xx x) +
          spinZ (S_x x) ^ 2 - (c - spinZ (S x)) * spinZ (S_xx x)) * (c + spinZ (S x)) -
        (spinMinus (S x) * spinPlus (S_x x) - (c - spinZ (S x)) * spinZ (S_x x)) * spinZ (S_x x)) /
        (2 * c ^ 2 * (c + spinZ (S x)) ^ 2)) x)
    (hint : IntervalIntegrable (fun x ↦
      -(1 / (4 * c ^ 3)) * (spinPlus (S_x x) * spinMinus (S_x x) + spinZ (S_x x) ^ 2))
      MeasureTheory.volume (-L) L)
    (hint_tot : IntervalIntegrable (fun x ↦
      ((spinMinus (S_x x) * spinPlus (S_x x) + spinMinus (S x) * spinPlus (S_xx x) +
          spinZ (S_x x) ^ 2 - (c - spinZ (S x)) * spinZ (S_xx x)) * (c + spinZ (S x)) -
        (spinMinus (S x) * spinPlus (S_x x) - (c - spinZ (S x)) * spinZ (S_x x)) * spinZ (S_x x)) /
        (2 * c ^ 2 * (c + spinZ (S x)) ^ 2)) MeasureTheory.volume (-L) L)
    (hperS : S L = S (-L)) (hperSx : S_x L = S_x (-L)) :
    (∫ x in (-L)..L, ((1 / 2 : ℂ) • (antiDiagPart (spinMat (S x)) *
      stdRiccatiW2 c (S x) (S_x x) (S_xx x))) 0 0) = stdConserved1 c S_x L := by
  have hfn : (fun x ↦ ((1 / 2 : ℂ) • (antiDiagPart (spinMat (S x)) *
      stdRiccatiW2 c (S x) (S_x x) (S_xx x))) 0 0) =
      fun x ↦ -(1 / (4 * c ^ 3)) * (spinPlus (S_x x) * spinMinus (S_x x) + spinZ (S_x x) ^ 2) +
        (((spinMinus (S_x x) * spinPlus (S_x x) + spinMinus (S x) * spinPlus (S_xx x) +
            spinZ (S_x x) ^ 2 - (c - spinZ (S x)) * spinZ (S_xx x)) * (c + spinZ (S x)) -
          (spinMinus (S x) * spinPlus (S_x x) -
            (c - spinZ (S x)) * spinZ (S_x x)) * spinZ (S_x x)) /
          (2 * c ^ 2 * (c + spinZ (S x)) ^ 2)) :=
    funext fun x ↦ stdRiccati_Z1_deriv_00 hc (hS x) (hSx x) (hcz x)
  rw [hfn, intervalIntegral.integral_add hint hint_tot,
    intervalIntegral.integral_const_mul, stdConserved1]
  have hftc : (∫ x in (-L)..L,
      ((spinMinus (S_x x) * spinPlus (S_x x) + spinMinus (S x) * spinPlus (S_xx x) +
          spinZ (S_x x) ^ 2 - (c - spinZ (S x)) * spinZ (S_xx x)) * (c + spinZ (S x)) -
        (spinMinus (S x) * spinPlus (S_x x) - (c - spinZ (S x)) * spinZ (S_x x)) * spinZ (S_x x)) /
        (2 * c ^ 2 * (c + spinZ (S x)) ^ 2)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint_tot,
      hperS, hperSx, sub_self]
  rw [hftc, add_zero]

/-- Series expansion coefficients $\mathbb{V}^{(0)}, \mathbb{V}^{(1)}, \mathbb{V}^{(2)}$ of the
periodic STS generator $\mathbb{V}(x; \lambda, \mu) = \frac{1}{2(\mu - \lambda)}
(I + W_S(x; \mu)) e_{11} (I + W_S(x; \mu))^{-1}$ (Eq. (2.17)). -/
def stsStdV0 (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam)) • spinMat S

/-- Order $\mu^1$ periodic STS generator $\mathbb{V}^{(1)}(\lambda)$ (Eq. (2.17)). -/
def stsStdV1 (c : ℂ) (S S_x : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 2)) • spinMat S +
    (1 / (4 * c ^ 3 * lam)) • (spinMat S_x * spinMat S)

/-- Order $\mu^2$ periodic STS generator $\mathbb{V}^{(2)}(\lambda)$ (Eq. (2.17)). -/
def stsStdV2 (c : ℂ) (S S_x S_xx : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 3)) • spinMat S +
    (1 / (4 * c ^ 3 * lam ^ 2)) • (spinMat S_x * spinMat S) -
    (1 / (4 * c ^ 3 * lam)) • spinMat S_xx -
    (3 / (8 * c ^ 5 * lam)) • ((spinMat S_x * spinMat S_x) * spinMat S)

/-- Leading projector $(I + W_S^{(0)}) e_{11} (I + W_S^{(0)})^{-1} =
\frac{1}{2}(I + \frac{1}{c} S)$, giving $\mathbb{V}^{(0)} = -\frac{1}{4\lambda} I -
\frac{1}{4c\lambda} S$ (Eq. (2.17)). -/
theorem stsStdV0_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    -(1 / (2 * lam)) • ((1 + W0) * e11 * (1 + W0)⁻¹) = stsStdV0 c S lam := by
  dsimp only
  have hdet : (1 + stdRiccatiW0 c S).det = 2 * c / (c + spinZ S) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, stdRiccatiW0, antiDiagMat_00, antiDiagMat_01,
      antiDiagMat_10, antiDiagMat_11, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add]
    field_simp [hcz]
    grind
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, hdet]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stsStdV0, stdRiccatiW0, antiDiagMat_def, e11_apply,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc, hcz] <;>
    grind

private lemma inv_one_add_stdRiccatiW0_eq {c : ℂ} {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    (1 + stdRiccatiW0 c S)⁻¹ =
      Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                  ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] := by
  have hdet : (1 + stdRiccatiW0 c S).det = 2 * c / (c + spinZ S) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply, stdRiccatiW0, antiDiagMat_00, antiDiagMat_01,
      antiDiagMat_10, antiDiagMat_11, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero, zero_add]
    field_simp [hcz]
    grind
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, hdet]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stdRiccatiW0, antiDiagMat_def] <;>
    field_simp [hcz]

private lemma stdProjector0_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let W0 := stdRiccatiW0 c S;
    (1 + W0) * e11 * (1 + W0)⁻¹ = (1 / 2 : ℂ) • (1 + (1 / c) • spinMat S) := by
  have h0 := stsStdV0_eq hc hS hcz 1
  dsimp only [stsStdV0] at h0 ⊢
  ext i j
  have hij := congrFun (congrFun h0 i) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    smul_eq_mul, mul_one] at hij ⊢
  linear_combination -2 * hij

/-- Order $\mu^1$ coefficient $\mathbb{V}^{(1)}$ derived from $W_S^{(0)}, W_S^{(1)}$
(Eq. (2.17)). -/
theorem stsStdV1_eq {c : ℂ} (hc : c ≠ 0) {S S_x : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let P1 := W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹;
    -(1 / (2 * lam ^ 2)) • P0 - (1 / (2 * lam)) • P1 = stsStdV1 c S S_x lam := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  dsimp only
  rw [stdProjector0_eq hc hS hcz, inv_one_add_stdRiccatiW0_eq hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
       Matrix.mul_apply, Fin.sum_univ_two];
     simp [stsStdV1, stdRiccatiW1, antiDiagMat_def, e11_apply, Matrix.mul_apply,
       Fin.sum_univ_two]) <;>
    field_simp [hc3, hcz] <;>
    grind

/-- Projector expansion identity up to order $\mu^2$: the matrices `P0`, `P1`, `P2` satisfy the
exact linear recurrence of $(I + W(\mu)) e_{11} (I + W(\mu))^{-1}$ for
$W(\mu) = W_0 + \mu W_1 + \mu^2 W_2$. -/
theorem stsProjector_series_identities
    {W0 W1 W2 : Matrix (Fin 2) (Fin 2) ℂ} (hinv : IsUnit (1 + W0).det) :
    let A0 := (1 + W0)⁻¹;
    let P0 := (1 + W0) * e11 * A0;
    let P1 := W1 * e11 * A0 - P0 * W1 * A0;
    let P2 := W2 * e11 * A0 - P0 * W2 * A0 - P1 * W1 * A0;
    P0 * (1 + W0) = (1 + W0) * e11 ∧
      P1 * (1 + W0) + P0 * W1 = W1 * e11 ∧
      P2 * (1 + W0) + P1 * W1 + P0 * W2 = W2 * e11 := by
  dsimp only
  have hmul : (1 + W0)⁻¹ * (1 + W0) = 1 := Matrix.nonsing_inv_mul _ hinv
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.mul_assoc, hmul, Matrix.mul_one]
  · simp only [Matrix.sub_mul, Matrix.mul_assoc, hmul, Matrix.mul_one, sub_add_cancel]
  · simp only [Matrix.sub_mul, Matrix.mul_assoc, hmul, Matrix.mul_one]
    abel

private lemma fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma stdProjector1_eq {c : ℂ} (hc : c ≠ 0) {S S_x : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0)
    (hcz : c + spinZ S ≠ 0) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹ =
      -(1 / (2 * c ^ 3)) • (spinMat S_x * spinMat S) := by
  have h1 := stsStdV1_eq hc hS hSx hcz 1
  have h0 := stdProjector0_eq hc hS hcz
  dsimp only [stsStdV1] at h1 ⊢
  rw [h0] at h1 ⊢
  ext i j
  have hij := congrFun (congrFun h1 i) j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, one_pow, mul_one] at hij ⊢
  linear_combination -2 * hij

/-- Order $\mu^2$ coefficient $\mathbb{V}^{(2)}$ derived from
$W_S^{(0)}, W_S^{(1)}, W_S^{(2)}$ (Eq. (2.17)). -/
theorem stsStdV2_eq {c : ℂ} (hc : c ≠ 0) {S S_x S_xx : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0)
    (hSxx : 2 * spinZ S * spinZ S_xx + spinPlus S * spinMinus S_xx +
      spinMinus S * spinPlus S_xx + 2 * (spinZ S_x ^ 2 + spinPlus S_x * spinMinus S_x) = 0)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let W2 := stdRiccatiW2 c S S_x S_xx;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let P1 := W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹;
    let P2 := W2 * e11 * (1 + W0)⁻¹ - P0 * W2 * (1 + W0)⁻¹ - P1 * W1 * (1 + W0)⁻¹;
    -(1 / (2 * lam ^ 3)) • P0 - (1 / (2 * lam ^ 2)) • P1 - (1 / (2 * lam)) • P2 =
      stsStdV2 c S S_x S_xx lam := by
  have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc
  have hP0 := stdProjector0_eq hc hS hcz
  have hP1 := stdProjector1_eq hc hS hSx hcz
  have hinv := inv_one_add_stdRiccatiW0_eq hS hcz
  dsimp only
  rw [hP1, hP0, hinv]
  have hP2 :
      stdRiccatiW2 c S S_x S_xx * e11 *
          Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                      ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] -
        (1 / 2 : ℂ) • (1 + (1 / c) • spinMat S) * stdRiccatiW2 c S S_x S_xx *
          Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                      ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] -
        -(1 / (2 * c ^ 3)) • (spinMat S_x * spinMat S) * stdRiccatiW1 c S S_x *
          Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                      ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] =
      (1 / (2 * c ^ 3)) • spinMat S_xx +
        (3 / (4 * c ^ 5)) • ((spinMat S_x * spinMat S_x) * spinMat S) := by
    apply fin2_ext <;>
      (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
         smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, stdRiccatiW2, stdRiccatiW1Deriv,
         stdRiccatiW1, antiDiagMat_def, e11_apply, Matrix.of_apply, Matrix.cons_val_zero,
         Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
         spinMat_00, spinMat_01, spinMat_10, spinMat_11, zero_ne_one, one_ne_zero, ↓reduceIte];
       field_simp [hc, hc5, hcz];
       clear hc hc5 hcz hP0 hP1 hinv;
       grind)
  rw [hP2]
  apply fin2_ext <;>
    (simp only [stsStdV2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
       Matrix.one_apply, smul_eq_mul];
     ring)

/-- Recovering the spatial Lax matrix $U = -2c(\mathbb{V}^{(0)} + \frac{1}{4\lambda} I)$
(Eq. (2.17)). -/
theorem stsStdV0_to_laxU {c : ℂ} (hc : c ≠ 0) (S : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (stsStdV0 c S lam + (1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      laxU S lam := by
  rw [stsStdV0, laxU_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc] <;> ring

/-- Recovering the temporal Lax matrix $V = -2c(\mathbb{V}^{(1)} + \frac{1}{4\lambda^2} I)$
(Eq. (2.17)). -/
theorem stsStdV1_to_laxV {c : ℂ} (hc : c ≠ 0) (S S_x : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (stsStdV1 c S S_x lam + (1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      laxV c S S_x lam := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  rw [stsStdV1, laxV_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hc3] <;> ring

end StandardHierarchy

/-! ### 3. Dual-Picture Riccati Series, Charges, and $\mathbb{U}^{(k)}$
(Subsection 3.2) -/

section DualHierarchy

/-- Leading Riccati matrix $W_T^{(0)}$ for the temporal Lax operator
$V(\lambda) = \frac{1}{2\lambda^2} S - \frac{1}{2c^2\lambda} \Sigma S$. -/
def dualRiccatiW0 (c : ℂ) (S : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stdRiccatiW0 c S

/-- First-order Riccati matrix $W_T^{(1)}$ for $V(\lambda)$. -/
def dualRiccatiW1 (c : ℂ) (S sig : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let h := c + spinZ S
  antiDiagMat
    ((spinMinus S * spinZ sig - spinMinus sig * h) / (c * h ^ 2))
    ((spinPlus S * spinZ sig - spinPlus sig * h) / (c * h ^ 2))

/-- Second-order Riccati matrix $W_T^{(2)}$ for $V(\lambda)$, determined by the order $\lambda^0$
Riccati equation $(W_T^{(0)})' + [W_T, V_D] + W_T V_A W_T - V_A = 0$. -/
def dualRiccatiW2 (c : ℂ) (S S_t sig : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let h := c + spinZ S
  let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S)
  let V1_D := diagPart V1
  let V1_A := antiDiagPart V1
  let W0 := dualRiccatiW0 c S
  let W1 := dualRiccatiW1 c S sig
  let dW0_01 := (spinMinus S * spinZ S_t - spinMinus S_t * h) / h ^ 2
  let dW0_10 := -(spinPlus S * spinZ S_t - spinPlus S_t * h) / h ^ 2
  let mix := matComm W1 V1_D + W1 * V1_A * W0 + W0 * V1_A * W1 +
    (1 / 2 : ℂ) • (W1 * antiDiagPart (spinMat S) * W1)
  antiDiagMat ((1 / c) * (dW0_01 + mix 0 1)) (-(1 / c) * (dW0_10 + mix 1 0))

/-- Order $\lambda^{-1}$ dual Riccati equation (Eq. (3.13)). -/
theorem dualRiccati_order_neg1 {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) :
    let V0_D := (1 / 2 : ℂ) • diagPart (spinMat S);
    let V0_A := (1 / 2 : ℂ) • antiDiagPart (spinMat S);
    let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S);
    let V1_D := diagPart V1;
    let V1_A := antiDiagPart V1;
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    matComm W1 V0_D + matComm W0 V1_D + W1 * V0_A * W0 + W0 * V0_A * W1 +
      W0 * V1_A * W0 - V1_A = 0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matComm_def, diagPart_def, antiDiagPart_def, dualRiccatiW0, stdRiccatiW0,
      dualRiccatiW1, antiDiagMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc2, hcz] <;>
    grind

/-- Order $\lambda^0$ dual Riccati equation (Eq. (3.13)):
$\dot{W}_T^{(0)} + [W_T^{(2)}, V_{0,D}] + [W_T^{(1)}, V_{1,D}] + W_T^{(2)} V_{0,A} W_T^{(0)} +
W_T^{(1)} V_{0,A} W_T^{(1)} + W_T^{(0)} V_{0,A} W_T^{(2)} + W_T^{(1)} V_{1,A} W_T^{(0)} +
W_T^{(0)} V_{1,A} W_T^{(1)} = 0$. -/
theorem dualRiccati_order_0 {c : ℂ} (hc : c ≠ 0) {S S_t sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) :
    let h := c + spinZ S;
    let V0_D := (1 / 2 : ℂ) • diagPart (spinMat S);
    let V0_A := (1 / 2 : ℂ) • antiDiagPart (spinMat S);
    let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S);
    let V1_D := diagPart V1;
    let V1_A := antiDiagPart V1;
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let W2 := dualRiccatiW2 c S S_t sig;
    let dW0 := antiDiagMat
      ((spinMinus S * spinZ S_t - spinMinus S_t * h) / h ^ 2)
      (-((spinPlus S * spinZ S_t - spinPlus S_t * h) / h ^ 2));
    dW0 + matComm W2 V0_D + matComm W1 V1_D +
      W2 * V0_A * W0 + W1 * V0_A * W1 + W0 * V0_A * W2 +
      W1 * V1_A * W0 + W0 * V1_A * W1 = 0 := by
  dsimp only
  apply fin2_ext
  · simp [matComm_def, diagPart_def, antiDiagPart_def, dualRiccatiW0, stdRiccatiW0,
      dualRiccatiW1, dualRiccatiW2, antiDiagMat_def, Matrix.mul_apply, Fin.sum_univ_two]
  · set V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S)
    set mix := matComm (dualRiccatiW1 c S sig) (diagPart V1) +
      dualRiccatiW1 c S sig * antiDiagPart V1 * dualRiccatiW0 c S +
      dualRiccatiW0 c S * antiDiagPart V1 * dualRiccatiW1 c S sig +
      (1 / 2 : ℂ) • (dualRiccatiW1 c S sig * antiDiagPart (spinMat S) * dualRiccatiW1 c S sig)
    have hmix :
        (matComm (dualRiccatiW1 c S sig) (diagPart V1) +
          dualRiccatiW1 c S sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW1 c S sig +
          dualRiccatiW1 c S sig * antiDiagPart V1 * dualRiccatiW0 c S +
          dualRiccatiW0 c S * antiDiagPart V1 * dualRiccatiW1 c S sig) 0 1 = mix 0 1 := by
      simp only [mix, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul]
      ring
    simp only [Matrix.add_apply, Matrix.zero_apply]
    have hrearr :
        antiDiagMat
            ((spinMinus S * spinZ S_t - spinMinus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)
            (-((spinPlus S * spinZ S_t - spinPlus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)) 0 1 +
          matComm (dualRiccatiW2 c S S_t sig) ((1 / 2 : ℂ) • diagPart (spinMat S)) 0 1 +
          matComm (dualRiccatiW1 c S sig) (diagPart V1) 0 1 +
          (dualRiccatiW2 c S S_t sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW0 c S) 0 1 +
          (dualRiccatiW1 c S sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW1 c S sig) 0 1 +
          (dualRiccatiW0 c S * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW2 c S S_t sig) 0 1 +
          (dualRiccatiW1 c S sig * antiDiagPart V1 * dualRiccatiW0 c S) 0 1 +
          (dualRiccatiW0 c S * antiDiagPart V1 * dualRiccatiW1 c S sig) 0 1 =
        (antiDiagMat
            ((spinMinus S * spinZ S_t - spinMinus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)
            (-((spinPlus S * spinZ S_t - spinPlus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)) 0 1 +
          mix 0 1) +
        (matComm (dualRiccatiW2 c S S_t sig) ((1 / 2 : ℂ) • diagPart (spinMat S)) 0 1 +
          (dualRiccatiW2 c S S_t sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW0 c S) 0 1 +
          (dualRiccatiW0 c S * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW2 c S S_t sig) 0 1) := by
      rw [← hmix]; simp only [Matrix.add_apply]; ring
    rw [hrearr]
    have hW2_01 : dualRiccatiW2 c S S_t sig 0 1 =
        (1 / c) * ((spinMinus S * spinZ S_t - spinMinus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2 +
          mix 0 1) := rfl
    simp only [matComm_def, diagPart_def, antiDiagPart_def, dualRiccatiW0, stdRiccatiW0,
      antiDiagMat_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinMat_00, spinMat_01, spinMat_10, spinMat_11, hW2_01]
    field_simp [hc, hcz]
    grind
  · set V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S)
    set mix := matComm (dualRiccatiW1 c S sig) (diagPart V1) +
      dualRiccatiW1 c S sig * antiDiagPart V1 * dualRiccatiW0 c S +
      dualRiccatiW0 c S * antiDiagPart V1 * dualRiccatiW1 c S sig +
      (1 / 2 : ℂ) • (dualRiccatiW1 c S sig * antiDiagPart (spinMat S) * dualRiccatiW1 c S sig)
    have hmix :
        (matComm (dualRiccatiW1 c S sig) (diagPart V1) +
          dualRiccatiW1 c S sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW1 c S sig +
          dualRiccatiW1 c S sig * antiDiagPart V1 * dualRiccatiW0 c S +
          dualRiccatiW0 c S * antiDiagPart V1 * dualRiccatiW1 c S sig) 1 0 = mix 1 0 := by
      simp only [mix, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
        smul_eq_mul]
      ring
    simp only [Matrix.add_apply, Matrix.zero_apply]
    have hrearr :
        antiDiagMat
            ((spinMinus S * spinZ S_t - spinMinus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)
            (-((spinPlus S * spinZ S_t - spinPlus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)) 1 0 +
          matComm (dualRiccatiW2 c S S_t sig) ((1 / 2 : ℂ) • diagPart (spinMat S)) 1 0 +
          matComm (dualRiccatiW1 c S sig) (diagPart V1) 1 0 +
          (dualRiccatiW2 c S S_t sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW0 c S) 1 0 +
          (dualRiccatiW1 c S sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW1 c S sig) 1 0 +
          (dualRiccatiW0 c S * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW2 c S S_t sig) 1 0 +
          (dualRiccatiW1 c S sig * antiDiagPart V1 * dualRiccatiW0 c S) 1 0 +
          (dualRiccatiW0 c S * antiDiagPart V1 * dualRiccatiW1 c S sig) 1 0 =
        (antiDiagMat
            ((spinMinus S * spinZ S_t - spinMinus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)
            (-((spinPlus S * spinZ S_t - spinPlus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2)) 1 0 +
          mix 1 0) +
        (matComm (dualRiccatiW2 c S S_t sig) ((1 / 2 : ℂ) • diagPart (spinMat S)) 1 0 +
          (dualRiccatiW2 c S S_t sig * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW0 c S) 1 0 +
          (dualRiccatiW0 c S * ((1 / 2 : ℂ) • antiDiagPart (spinMat S)) *
            dualRiccatiW2 c S S_t sig) 1 0) := by
      rw [← hmix]; simp only [Matrix.add_apply]; ring
    rw [hrearr]
    have hW2_10 : dualRiccatiW2 c S S_t sig 1 0 =
        -(1 / c) * (-(spinPlus S * spinZ S_t - spinPlus S_t * (c + spinZ S)) / (c + spinZ S) ^ 2 +
          mix 1 0) := rfl
    simp only [matComm_def, diagPart_def, antiDiagPart_def, dualRiccatiW0, stdRiccatiW0,
      antiDiagMat_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      spinMat_00, spinMat_01, spinMat_10, spinMat_11, hW2_10]
    field_simp [hc, hcz]
    grind
  · simp [matComm_def, diagPart_def, antiDiagPart_def, dualRiccatiW0, stdRiccatiW0,
      dualRiccatiW1, dualRiccatiW2, antiDiagMat_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Order $\lambda^{-1}$ dual diagonal density $(Z_T^{(-1)})' = 0$ (Eq. (3.14)). -/
theorem dualRiccati_Z_neg1_deriv {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) :
    let V0_A := (1 / 2 : ℂ) • antiDiagPart (spinMat S);
    let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S);
    V1 + V0_A * dualRiccatiW1 c S sig + antiDiagPart V1 * dualRiccatiW0 c S -
      antiDiagPart V1 = 0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [antiDiagPart_def, dualRiccatiW0, stdRiccatiW0,
      dualRiccatiW1, antiDiagMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hc2, hcz] <;>
    grind

/-- Order $\lambda^0$ dual diagonal density $(Z_{11,T}^{(0)})'$ equals
$\frac{1}{2c}\left(\dot{S}_z + (c - S_z)\frac{\dot{S}_-}{S_-} - \frac{1}{2c^2}(\Sigma_+ \Sigma_- +
\Sigma_z^2)\right)$ (Eq. (3.14), Eq. (3.15)). -/
theorem dualRiccati_Z0_deriv_00 {c : ℂ} (hc : c ≠ 0) {S S_t sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) (hsm : spinMinus S ≠ 0) :
    let V0_A := (1 / 2 : ℂ) • antiDiagPart (spinMat S);
    let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S);
    (V0_A * dualRiccatiW2 c S S_t sig + antiDiagPart V1 * dualRiccatiW1 c S sig) 0 0 =
      (1 / (2 * c)) * (spinZ S_t + (c - spinZ S) * (spinMinus S_t / spinMinus S) -
        (1 / (2 * c ^ 2)) * (spinPlus sig * spinMinus sig + spinZ sig ^ 2)) := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  dsimp only
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    antiDiagPart_def, dualRiccatiW2, dualRiccatiW1, dualRiccatiW0, stdRiccatiW0, antiDiagMat_def,
    diagPart_def, matComm_def, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, spinMat_00, spinMat_01, spinMat_10, spinMat_11]
  field_simp [hc3, hcz, hsm]
  clear hc hc3 hcz hsm
  grind

/-- Order $\lambda^0$ dual diagonal density $(Z_{22,T}^{(0)})'$ (the `(1, 1)` entry in 0-indexed
coordinates) equals
$\frac{1}{2c}\left(\dot{S}_z + (c - S_z)\frac{\dot{S}_+}{S_+} + \frac{1}{2c^2}(\Sigma_+ \Sigma_- +
\Sigma_z^2)\right)$ (Eq. (3.14), correcting the sign of the $\dot{S}_+/S_+$ term). -/
theorem dualRiccati_Z0_deriv_11 {c : ℂ} (hc : c ≠ 0) {S S_t sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) (hsp : spinPlus S ≠ 0) :
    let V0_A := (1 / 2 : ℂ) • antiDiagPart (spinMat S);
    let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S);
    (V0_A * dualRiccatiW2 c S S_t sig + antiDiagPart V1 * dualRiccatiW1 c S sig) 1 1 =
      (1 / (2 * c)) * (spinZ S_t + (c - spinZ S) * (spinPlus S_t / spinPlus S) +
        (1 / (2 * c ^ 2)) * (spinPlus sig * spinMinus sig + spinZ sig ^ 2)) := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  dsimp only
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    antiDiagPart_def, dualRiccatiW2, dualRiccatiW1, dualRiccatiW0, stdRiccatiW0, antiDiagMat_def,
    diagPart_def, matComm_def, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, spinMat_00, spinMat_01, spinMat_10, spinMat_11]
  field_simp [hc3, hcz, hsp]
  clear hc hc3 hcz hsp
  grind

/-- Witness that the printed minus sign on $-\frac{\dot{S}_+}{S_+}$ in the `(2, 2)` entry of
Eq. (3.14) disagrees with the actual dual Riccati density $(Z_{22,T}^{(0)})'$ on the sphere
($c = 5$, $S = (3, 0, 4)$, $\dot{S} = (4, 0, -3)$, $\Sigma = (0, 1, 0)$). -/
theorem dualRiccati_Z0_deriv_11_source_sign_discrepancy :
    let c : ℂ := 5;
    let S : Fin 3 → ℂ := ![3, 0, 4];
    let S_t : Fin 3 → ℂ := ![4, 0, -3];
    let sig : Fin 3 → ℂ := ![0, 1, 0];
    let V0_A := (1 / 2 : ℂ) • antiDiagPart (spinMat S);
    let V1 := -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S);
    (V0_A * dualRiccatiW2 c S S_t sig + antiDiagPart V1 * dualRiccatiW1 c S sig) 1 1 ≠
      (1 / (2 * c)) * (spinZ S_t - (c - spinZ S) * (spinPlus S_t / spinPlus S) +
        (1 / (2 * c ^ 2)) * (spinPlus sig * spinMinus sig + spinZ sig ^ 2)) := by
  dsimp only
  have hS : spinZ ![3, 0, 4] ^ 2 + spinPlus ![3, 0, 4] * spinMinus ![3, 0, 4] = (5 : ℂ) ^ 2 := by
    simp [spinZ_def, spinPlus_def, spinMinus_def]; norm_num
  have hSt : 2 * spinZ ![3, 0, 4] * spinZ ![4, 0, -3] +
      spinPlus ![3, 0, 4] * spinMinus ![4, 0, -3] +
      spinMinus ![3, 0, 4] * spinPlus ![4, 0, -3] = 0 := by
    simp [spinZ_def, spinPlus_def, spinMinus_def]; norm_num
  have hOrth : 2 * spinZ ![3, 0, 4] * spinZ ![0, 1, 0] +
      spinPlus ![3, 0, 4] * spinMinus ![0, 1, 0] +
      spinMinus ![3, 0, 4] * spinPlus ![0, 1, 0] = 0 := by
    simp [spinZ_def, spinPlus_def, spinMinus_def]
  have hcz : (5 : ℂ) + spinZ ![3, 0, 4] ≠ 0 := by simp [spinZ_def]; norm_num
  have hsp : spinPlus ![3, 0, 4] ≠ 0 := by simp [spinPlus_def]
  rw [dualRiccati_Z0_deriv_11 (by norm_num) hS hSt hOrth hcz hsp]
  simp only [spinZ_def, spinPlus_def, spinMinus_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

/-- Dual conserved charge $\mathcal{G}_T^{(0)}$ (Eq. (3.15)). -/
def dualConserved0 (c : ℂ) (S S_t sig : ℝ → Fin 3 → ℂ) (τ : ℝ) : ℂ :=
  (1 / (2 * c)) * ∫ t in (-τ)..τ,
    (spinZ (S_t t) + (c - spinZ (S t)) * (spinMinus (S_t t) / spinMinus (S t)) -
      (1 / (2 * c ^ 2)) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2))

/-- Dual equal-space Hamiltonian $H_T$ (Eq. (3.16), using the temporal interval
$[-\tau, \tau]$ of Subsection 3.2). -/
def dualHamiltonian (c : ℂ) (S S_t sig : ℝ → Fin 3 → ℂ) (τ : ℝ) : ℂ :=
  (1 / 2) * ∫ t in (-τ)..τ,
    ((spinPlus (S_t t) * spinMinus (S t) - spinPlus (S t) * spinMinus (S_t t)) /
      (c + spinZ (S t)) +
      (1 / c ^ 2) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2))

/-- Unfolding lemma for `dualHamiltonian`. -/
theorem dualHamiltonian_def (c : ℂ) (S S_t sig : ℝ → Fin 3 → ℂ) (τ : ℝ) :
    dualHamiltonian c S S_t sig τ =
      (1 / 2) * ∫ t in (-τ)..τ,
        ((spinPlus (S_t t) * spinMinus (S t) - spinPlus (S t) * spinMinus (S_t t)) /
          (c + spinZ (S t)) +
          (1 / c ^ 2) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2)) :=
  rfl

/-- Pointwise total-derivative identity relating the integrand of $-2c \mathcal{G}_T^{(0)}$ to
the integrand of $H_T$ minus the exact derivative $c \frac{\mathrm{d}}{\mathrm{d}t}\ln(c + S_z)$
(Eq. (3.15), Eq. (3.16)). -/
theorem dualHamiltonian_integrand_eq {c : ℂ} (hc : c ≠ 0) {S S_t sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hcz : c + spinZ S ≠ 0) (hsm : spinMinus S ≠ 0) :
    (-2 * c) * ((1 / (2 * c)) *
      (spinZ S_t + (c - spinZ S) * (spinMinus S_t / spinMinus S) -
        (1 / (2 * c ^ 2)) * (spinPlus sig * spinMinus sig + spinZ sig ^ 2))) =
      (1 / 2) * ((spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t) / (c + spinZ S) +
        (1 / c ^ 2) * (spinPlus sig * spinMinus sig + spinZ sig ^ 2)) -
        c * (spinZ S_t / (c + spinZ S)) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2, hcz, hsm]
  grind

/-- Series expansion coefficients $\mathbb{U}^{(0)}, \mathbb{U}^{(1)}, \mathbb{U}^{(2)}$ of the
dual periodic STS generator (Eq. (3.21)). -/
def stsDualU0 (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam)) • spinMat S

/-- Order $\mu^1$ dual periodic STS generator $\mathbb{U}^{(1)}(\lambda)$ (Eq. (3.21)). -/
def stsDualU1 (c : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 2)) • spinMat S +
    (1 / (4 * c ^ 3 * lam)) • (spinMat sig * spinMat S)

/-- Order $\mu^2$ dual periodic STS generator $\mathbb{U}^{(2)}(\lambda)$ (Eq. (3.21)). -/
def stsDualU2 (c : ℂ) (S S_t sig : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 3)) • spinMat S +
    (1 / (4 * c ^ 3 * lam ^ 2)) • (spinMat sig * spinMat S) +
    (1 / (4 * c ^ 3 * lam)) • (spinMat S_t * spinMat S) -
    (1 / (8 * c ^ 5 * lam)) • ((spinMat sig * spinMat sig) * spinMat S)

/-- Leading dual STS generator $\mathbb{U}^{(0)} = -\frac{1}{4\lambda} I - \frac{1}{4c\lambda} S$
(Eq. (3.21)). -/
theorem stsDualU0_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := dualRiccatiW0 c S;
    -(1 / (2 * lam)) • ((1 + W0) * e11 * (1 + W0)⁻¹) = stsDualU0 c S lam :=
  stsStdV0_eq hc hS hcz lam

/-- Order $\mu^1$ dual STS generator $\mathbb{U}^{(1)}$ derived from $W_T^{(0)}, W_T^{(1)}$
(Eq. (3.21)). -/
theorem stsDualU1_eq {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let P1 := W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹;
    -(1 / (2 * lam ^ 2)) • P0 - (1 / (2 * lam)) • P1 = stsDualU1 c S sig lam := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  dsimp only [dualRiccatiW0]
  rw [stdProjector0_eq hc hS hcz, inv_one_add_stdRiccatiW0_eq hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
       Matrix.mul_apply, Fin.sum_univ_two];
     simp [stsDualU1, dualRiccatiW1, antiDiagMat_def, e11_apply, Matrix.mul_apply,
       Fin.sum_univ_two]) <;>
    field_simp [hc3, hcz] <;>
    grind

private lemma dualProjector1_eq {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹ =
      -(1 / (2 * c ^ 3)) • (spinMat sig * spinMat S) :=
  stdProjector1_eq hc hS hOrth hcz

/-- Order $\mu^2$ dual STS generator $\mathbb{U}^{(2)}$ derived from
$W_T^{(0)}, W_T^{(1)}, W_T^{(2)}$ (Eq. (3.21)). -/
theorem stsDualU2_eq {c : ℂ} (hc : c ≠ 0) {S S_t sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let W2 := dualRiccatiW2 c S S_t sig;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let P1 := W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹;
    let P2 := W2 * e11 * (1 + W0)⁻¹ - P0 * W2 * (1 + W0)⁻¹ - P1 * W1 * (1 + W0)⁻¹;
    -(1 / (2 * lam ^ 3)) • P0 - (1 / (2 * lam ^ 2)) • P1 - (1 / (2 * lam)) • P2 =
      stsDualU2 c S S_t sig lam := by
  have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc
  have hP0 := stdProjector0_eq hc hS hcz
  have hP1 := dualProjector1_eq hc hS hOrth hcz
  have hinv := inv_one_add_stdRiccatiW0_eq hS hcz
  dsimp only [dualRiccatiW0] at hP1 ⊢
  rw [hP1, hP0, hinv]
  have hP2 :
      dualRiccatiW2 c S S_t sig * e11 *
          Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                      ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] -
        (1 / 2 : ℂ) • (1 + (1 / c) • spinMat S) * dualRiccatiW2 c S S_t sig *
          Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                      ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] -
        -(1 / (2 * c ^ 3)) • (spinMat sig * spinMat S) * dualRiccatiW1 c S sig *
          Matrix.of ![![(c + spinZ S) / (2 * c), spinMinus S / (2 * c)],
                      ![-(spinPlus S / (2 * c)), (c + spinZ S) / (2 * c)]] =
      -(1 / (2 * c ^ 3)) • (spinMat S_t * spinMat S) +
        (1 / (4 * c ^ 5)) • ((spinMat sig * spinMat sig) * spinMat S) := by
    apply fin2_ext <;>
      (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
         smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, dualRiccatiW2, dualRiccatiW1,
         dualRiccatiW0, stdRiccatiW0, antiDiagMat_def, diagPart_def, antiDiagPart_def,
         matComm_def, e11_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one, Fin.isValue,
         spinMat_00, spinMat_01, spinMat_10, spinMat_11, zero_ne_one, one_ne_zero, ↓reduceIte];
       field_simp [hc, hc5, hcz];
       clear hc hc5 hcz hP0 hP1 hinv;
       grind)
  rw [hP2]
  apply fin2_ext <;>
    (simp only [stsDualU2, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
       Matrix.one_apply, smul_eq_mul];
     ring)

/-- Recovering the spatial Lax matrix $U = -2c(\mathbb{U}^{(0)} + \frac{1}{4\lambda} I)$
(Eq. (3.21)). -/
theorem stsDualU0_to_laxU {c : ℂ} (hc : c ≠ 0) (S : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (stsDualU0 c S lam + (1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      laxU S lam :=
  stsStdV0_to_laxU hc S lam

/-- Recovering the dual temporal Lax matrix $V = -2c(\mathbb{U}^{(1)} + \frac{1}{4\lambda^2} I)$
(Eq. (3.21)). -/
theorem stsDualU1_to_laxV {c : ℂ} (hc : c ≠ 0) (S sig : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (stsDualU1 c S sig lam + (1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      laxV c S sig lam :=
  stsStdV1_to_laxV hc S sig lam

end DualHierarchy

end

end Papers.arxiv_1811_08770
