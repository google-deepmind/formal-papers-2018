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

public import Papers.arxiv_1811_08770.PeriodicHierarchy

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Open Boundary Conditions in the Standard and Dual Pictures

This file formalizes open boundary conditions for the isotropic Landau--Lifshitz model in both
the standard equal-time picture (Subsection 2.3) and the dual equal-space
picture (Subsection 3.4) from Iain Findlay, *A Dual Construction of the
Isotropic Landau-Lifshitz Model*, `arXiv:1811.08770v2` (Physica D 398, 13-22 (2019)).

## Main declarations

- Standard-picture open boundary (Subsection 2.3):
  `openStdCharge1`, `openStdCharge1_eq_two_mul_stdConserved1`, `stdOpenBoundaryFactor_00_eq`,
  `stdOpenBoundaryCharge1_eq`, `openStdBulkV1`, `openStdPlusV1`, `openStdMinusV1`,
  `openStdBulkV1_eq_two_mul_stsStdV1`, `openStdPlusV1_from_sts`, `openStdMinusV1_from_sts`,
  `SatisfiesSpaceBoundaryBC`, `satisfiesSpaceBoundaryBC_iff`, `openStdBulkV1_eq_plus_iff_bc`,
  `openStdBulkV1_eq_minus_iff_bc`.
- Dual-picture open boundary (Subsection 3.4):
  `dualBoundaryWPlus1`, `dualBoundaryWMinus1`, `dualBoundaryWPlus1_eq`,
  `dualBoundaryWMinus1_eq`, `dualBoundaryWPlus_expansion_10`, `dualBoundaryWMinus_expansion_01`,
  `openDualCharge0`, `openDualHamiltonian`, `openDualHamiltonian_eq_neg_mul_openDualCharge0`,
  `openDualBulkU0`, `openDualBulkU0_eq_two_mul_stsDualU0`, `openDualBulkU0_from_sts`,
  `openDualPlusU0`, `openDualMinusU0`, `openDualPlusU0_from_sts`, `openDualMinusU0_from_sts`,
  `SatisfiesTimeBoundaryBC`, `satisfiesTimeBoundaryBC_iff`, `openDualBulkU0_eq_plus_iff_bc`,
  `openDualBulkU0_eq_minus_iff_bc`, `openDualPlusU0_source_sign_discrepancy`.

## Source correspondence

- Eq. (2.22) -> `openStdCharge1`, `openStdCharge1_eq_two_mul_stdConserved1`,
  `stdOpenBoundaryFactor_00_eq`, `stdOpenBoundaryCharge1_eq`
- Eq. (2.26) -> `openStdBulkV1`, `openStdPlusV1`, `openStdMinusV1`,
  `openStdBulkV1_eq_two_mul_stsStdV1`, `openStdPlusV1_from_sts`, `openStdMinusV1_from_sts`
- Eq. (2.27) -> `SatisfiesSpaceBoundaryBC`, `openStdBulkV1_eq_plus_iff_bc`,
  `openStdBulkV1_eq_minus_iff_bc`
- Eq. (3.33), Eq. (3.34) -> `dualBoundaryWPlus1`, `dualBoundaryWMinus1`,
  `dualBoundaryWPlus1_eq`, `dualBoundaryWMinus1_eq`, `dualBoundaryWPlus_expansion_10`,
  `dualBoundaryWMinus_expansion_01`
- Eq. (3.35), Eq. (3.36) -> `openDualCharge0`, `openDualHamiltonian`,
  `openDualHamiltonian_eq_neg_mul_openDualCharge0`
- Eq. (3.40), Eq. (3.44), Eq. (3.45) -> `openDualBulkU0`,
  `openDualBulkU0_eq_two_mul_stsDualU0`, `openDualBulkU0_from_sts`, `openDualPlusU0`,
  `openDualMinusU0`, `openDualPlusU0_from_sts`, `openDualMinusU0_from_sts`
- Eq. (3.37) -> `SatisfiesTimeBoundaryBC`, `openDualBulkU0_eq_plus_iff_bc`,
  `openDualBulkU0_eq_minus_iff_bc`

## Implementation notes

1. In `arXiv:1811.08770v2`, Eq. (3.40) writes
   $\mathbb{U}_{\mathrm{B}}^{(0)} = -\frac{1}{2c\lambda} S = 2\mathbb{U}^{(0)}$, omitting the
   scalar identity offset $-\frac{1}{2\lambda} \mathbb{I}$ present in $2\mathbb{U}^{(0)}$ from
   Eq. (3.21) (which cancels against the second term of Eq. (3.39);
   proved in `openDualBulkU0_eq_two_mul_stsDualU0` and witnessed by
   `openDualBulkU0_ne_two_mul_stsDualU0`).
2. In `arXiv:1811.08770v2`, Eq. (3.44) carries a minus sign $-\frac{1}{2\lambda}$ before the
   second bracketed matrix rather than $+\frac{1}{2\lambda}$ obtained from expanding
   Eq. (3.42) and required for
   $\lim_{t \to +\tau} \mathbb{U}_{\mathrm{B}}^{(0)} = \mathbb{U}_+^{(0)}$ under Eq. (3.37)
   (proved in `openDualPlusU0_source_sign_discrepancy`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_1811_08770

noncomputable section

/-! ### Shared Leading-Order Riccati Inverse and Projector Helpers -/

section RiccatiHelpers

private lemma stdRiccatiW0_eq (c : ℂ) (S : Fin 3 → ℂ) :
    stdRiccatiW0 c S =
      antiDiagMat (-(spinMinus S / (c + spinZ S))) (spinPlus S / (c + spinZ S)) := rfl

private lemma dualRiccatiW0_eq (c : ℂ) (S : Fin 3 → ℂ) :
    dualRiccatiW0 c S = stdRiccatiW0 c S := rfl

private lemma dualRiccatiW1_eq (c : ℂ) (S sig : Fin 3 → ℂ) :
    dualRiccatiW1 c S sig =
      antiDiagMat
        ((spinMinus S * spinZ sig - spinMinus sig * (c + spinZ S)) / (c * (c + spinZ S) ^ 2))
        ((spinPlus S * spinZ sig - spinPlus sig * (c + spinZ S)) / (c * (c + spinZ S) ^ 2)) := rfl

private lemma stdConserved1_eq (c : ℂ) (S_x : ℝ → Fin 3 → ℂ) (L : ℝ) :
    stdConserved1 c S_x L =
      -(1 / (4 * c ^ 3)) * ∫ x in (-L)..L,
        (spinPlus (S_x x) * spinMinus (S_x x) + spinZ (S_x x) ^ 2) := rfl

private lemma stsStdV1_eq_def (c : ℂ) (S S_x : Fin 3 → ℂ) (lam : ℂ) :
    stsStdV1 c S S_x lam =
      -(1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 / (4 * c * lam ^ 2)) • spinMat S +
        (1 / (4 * c ^ 3 * lam)) • (spinMat S_x * spinMat S) := rfl

private lemma dualHamiltonian_eq (c : ℂ) (S S_t sig : ℝ → Fin 3 → ℂ) (τ : ℝ) :
    dualHamiltonian c S S_t sig τ =
      (1 / 2) * ∫ t in (-τ)..τ,
        ((spinPlus (S_t t) * spinMinus (S t) - spinPlus (S t) * spinMinus (S_t t)) /
          (c + spinZ (S t)) +
          (1 / c ^ 2) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2)) := rfl

private lemma stsDualU0_eq_def (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) :
    stsDualU0 c S lam =
      -(1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 / (4 * c * lam)) • spinMat S := rfl

private lemma inv_one_add_stdRiccatiW0_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    (1 + stdRiccatiW0 c S)⁻¹ =
      (1 / (2 * c)) •
        Matrix.of ![![c + spinZ S, spinMinus S], ![-spinPlus S, c + spinZ S]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, stdRiccatiW0_eq, antiDiagMat_def];
     field_simp [hc, hcz]; clear hc hcz; grind)

private lemma stdProjector0_e11_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let W0 := stdRiccatiW0 c S;
    (1 + W0) * e11 * (1 + W0)⁻¹ = (1 / 2 : ℂ) • (1 + (1 / c) • spinMat S) := by
  dsimp only
  rw [inv_one_add_stdRiccatiW0_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, stdRiccatiW0_eq, antiDiagMat_def, e11_apply,
       spinMat_def];
     field_simp [hc, hcz])
  linear_combination hS

private lemma stdProjector0_e22_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let W0 := stdRiccatiW0 c S;
    (1 + W0) * e22 * (1 + W0)⁻¹ = (1 / 2 : ℂ) • (1 - (1 / c) • spinMat S) := by
  dsimp only
  rw [inv_one_add_stdRiccatiW0_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, stdRiccatiW0_eq, antiDiagMat_def, e22_apply,
       spinMat_def];
     field_simp [hc, hcz])
  linear_combination hS

private lemma dualProjector0_e12_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let W0 := dualRiccatiW0 c S;
    (1 + W0) * e12 * (1 + W0)⁻¹ =
      (1 / (2 * c * (c + spinZ S))) •
        Matrix.of ![![-spinPlus S * (c + spinZ S), (c + spinZ S) ^ 2],
                    ![-spinPlus S ^ 2, spinPlus S * (c + spinZ S)]] := by
  dsimp only
  rw [dualRiccatiW0_eq, inv_one_add_stdRiccatiW0_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, stdRiccatiW0_eq, antiDiagMat_def, e12_apply];
     field_simp [hc, hcz])

private lemma dualProjector0_e21_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    let W0 := dualRiccatiW0 c S;
    (1 + W0) * e21 * (1 + W0)⁻¹ =
      (1 / (2 * c * (c + spinZ S))) •
        Matrix.of ![![-spinMinus S * (c + spinZ S), -spinMinus S ^ 2],
                    ![(c + spinZ S) ^ 2, spinMinus S * (c + spinZ S)]] := by
  dsimp only
  rw [dualRiccatiW0_eq, inv_one_add_stdRiccatiW0_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_two, stdRiccatiW0_eq, antiDiagMat_def, e21_apply];
     field_simp [hc, hcz])

end RiccatiHelpers

/-! ### 1. Standard-Picture Open Boundary Conditions (Subsection 2.3) -/

section StandardOpenBoundary

/-- Order $\lambda^1$ conserved charge $\bar{\mathcal{G}}_S^{(1)}$ with open boundary terms at
$x = \pm L$ (Eq. (2.22)). -/
def openStdCharge1 (c α_p β_p γ_p δ_p α_m β_m γ_m δ_m : ℂ)
    (S_x : ℝ → Fin 3 → ℂ) (S_p S_m : Fin 3 → ℂ) (L : ℝ) : ℂ :=
  -(1 / (2 * c ^ 3)) * (∫ x in (-L)..L,
    (spinPlus (S_x x) * spinMinus (S_x x) + spinZ (S_x x) ^ 2)) +
  (1 / (2 * α_p * c)) * (2 * δ_p * spinZ S_p + β_p * spinPlus S_p + γ_p * spinMinus S_p) +
  (1 / (2 * α_m * c)) * (2 * δ_m * spinZ S_m + β_m * spinPlus S_m + γ_m * spinMinus S_m)

/-- Comparison between the open-boundary charge $\bar{\mathcal{G}}_S^{(1)}$ and the periodic
charge $\mathcal{G}_S^{(1)}$ (Eq. (2.22), Eq. (2.12)). -/
theorem openStdCharge1_eq_two_mul_stdConserved1 (c α_p β_p γ_p δ_p α_m β_m γ_m δ_m : ℂ)
    (S_x : ℝ → Fin 3 → ℂ) (S_p S_m : Fin 3 → ℂ) (L : ℝ) :
    openStdCharge1 c α_p β_p γ_p δ_p α_m β_m γ_m δ_m S_x S_p S_m L =
      2 * stdConserved1 c S_x L +
        (1 / (2 * α_p * c)) * (2 * δ_p * spinZ S_p + β_p * spinPlus S_p + γ_p * spinMinus S_p) +
        (1 / (2 * α_m * c)) * (2 * δ_m * spinZ S_m + β_m * spinPlus S_m + γ_m * spinMinus S_m) := by
  rw [openStdCharge1, stdConserved1_eq]; ring_nf

/-- Leading-order boundary conjugation factor
$[(I + W_S^{(0)})^{-1} K(\lambda) (I + W_S^{(0)})]_{11}$ on the Casimir sphere
(Eq. (2.22)). -/
theorem stdOpenBoundaryFactor_00_eq {c α β γ δ : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    ((1 + W0)⁻¹ * reflectionK α β γ δ lam * (1 + W0)) 0 0 =
      α + (lam / (2 * c)) * (2 * δ * spinZ S + β * spinPlus S + γ * spinMinus S) := by
  dsimp only
  rw [inv_one_add_stdRiccatiW0_eq hc hS hcz]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, reflectionK_00, reflectionK_01,
    reflectionK_10, reflectionK_11, Matrix.add_apply, Matrix.one_apply, stdRiccatiW0_eq,
    antiDiagMat_00, antiDiagMat_10, ↓reduceIte, one_ne_zero]
  field_simp [hc, hcz]; clear hc hcz; grind

/-- Dividing the order-$\lambda^1$ coefficient of
$[(I + W_S^{(0)})^{-1} K_\pm(\lambda) (I + W_S^{(0)})]_{11}$ by $\alpha_\pm$ produces the
boundary term $\frac{1}{2\alpha_\pm c}(2\delta_\pm S_z + \beta_\pm S_+ + \gamma_\pm S_-)$ in
Eq. (2.22). -/
theorem stdOpenBoundaryCharge1_eq {c α β γ δ : ℂ} (hc : c ≠ 0) (hα : α ≠ 0) (S : Fin 3 → ℂ) :
    (1 / α) * ((1 / (2 * c)) * (2 * δ * spinZ S + β * spinPlus S + γ * spinMinus S)) =
      (1 / (2 * α * c)) * (2 * δ * spinZ S + β * spinPlus S + γ * spinMinus S) := by
  field_simp [hc, hα]

/-- Order $\mu^1$ open-boundary bulk $V$-matrix $\bar{\mathbb{V}}_{\mathrm{B}}^{(1)}(x; \lambda)$
(Eq. (2.26)). -/
def openStdBulkV1 (c : ℂ) (S S_x : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (2 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (1 / (2 * c * lam ^ 2)) • spinMat S +
    (1 / (2 * c ^ 3 * lam)) • (spinMat S_x * spinMat S)

/-- Order $\mu^1$ positive-boundary $V$-matrix $\bar{\mathbb{V}}_+^{(1)}(\lambda)$
(Eq. (2.26)). -/
def openStdPlusV1 (c α_p β_p γ_p δ_p : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (2 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (1 / (2 * c * lam ^ 2)) • spinMat S +
    (1 / (4 * α_p * c * lam)) •
      Matrix.of ![![β_p * spinPlus S - γ_p * spinMinus S,
                    2 * (δ_p * spinMinus S - β_p * spinZ S)],
                  ![2 * (γ_p * spinZ S - δ_p * spinPlus S),
                    γ_p * spinMinus S - β_p * spinPlus S]]

/-- Order $\mu^1$ negative-boundary $V$-matrix $\bar{\mathbb{V}}_-^{(1)}(\lambda)$
(Eq. (2.26)). -/
def openStdMinusV1 (c α_m β_m γ_m δ_m : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (2 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (1 / (2 * c * lam ^ 2)) • spinMat S -
    (1 / (4 * α_m * c * lam)) •
      Matrix.of ![![β_m * spinPlus S - γ_m * spinMinus S,
                    2 * (δ_m * spinMinus S - β_m * spinZ S)],
                  ![2 * (γ_m * spinZ S - δ_m * spinPlus S),
                    γ_m * spinMinus S - β_m * spinPlus S]]

theorem openStdBulkV1_eq_two_mul_stsStdV1 (c : ℂ) (S S_x : Fin 3 → ℂ) (lam : ℂ) :
    openStdBulkV1 c S S_x lam = (2 : ℂ) • stsStdV1 c S S_x lam := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [openStdBulkV1, stsStdV1_eq_def]; ring)

/-- Order $\mu^1$ extraction of $\bar{\mathbb{V}}_+^{(1)}(\lambda)$ from the simplified
positive-boundary STS generator (Eq. (2.24), Eq. (2.26)). -/
theorem openStdPlusV1_from_sts {c α_p β_p γ_p δ_p : ℂ} (hc : c ≠ 0) (hα : α_p ≠ 0)
    {S S_x : Fin 3 → ℂ} (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let Q1 := W1 * e11 * (1 + W0)⁻¹ + P0 * W1 * (1 + W0)⁻¹;
    let K1 := reflectionK 0 β_p γ_p δ_p 1;
    let N1 := -(α_p / lam ^ 2) • P0 - (1 / lam) • (P0 * K1 + α_p • Q1) -
      (α_p / lam ^ 2) • P0 + (1 / lam) • (K1 * P0 + α_p • Q1);
    (1 / (2 * α_p)) • N1 = openStdPlusV1 c α_p β_p γ_p δ_p S lam := by
  dsimp only
  rw [stdProjector0_e11_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [openStdPlusV1, reflectionK_def, spinMat_def, Matrix.mul_apply, Fin.sum_univ_two];
     field_simp [hc, hα]; ring)

/-- Order $\mu^1$ extraction of $\bar{\mathbb{V}}_-^{(1)}(\lambda)$ from the simplified
negative-boundary STS generator (Eq. (2.25), Eq. (2.26)). -/
theorem openStdMinusV1_from_sts {c α_m β_m γ_m δ_m : ℂ} (hc : c ≠ 0) (hα : α_m ≠ 0)
    {S S_x : Fin 3 → ℂ} (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_x;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let Q1 := W1 * e11 * (1 + W0)⁻¹ + P0 * W1 * (1 + W0)⁻¹;
    let K1 := reflectionK 0 β_m γ_m δ_m 1;
    let N1 := -(α_m / lam ^ 2) • P0 - (1 / lam) • (K1 * P0 + α_m • Q1) -
      (α_m / lam ^ 2) • P0 + (1 / lam) • (P0 * K1 + α_m • Q1);
    (1 / (2 * α_m)) • N1 = openStdMinusV1 c α_m β_m γ_m δ_m S lam := by
  dsimp only
  rw [stdProjector0_e11_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [openStdMinusV1, reflectionK_def, spinMat_def, Matrix.mul_apply, Fin.sum_univ_two];
     field_simp [hc, hα]; ring)

/-- Space-like open boundary conditions at $x = \pm L$ (Eq. (2.27), with `sign = 1` at
$+L$ and `sign = -1` at $-L$). -/
def SatisfiesSpaceBoundaryBC (c α β γ δ sign : ℂ) (S S_x : Fin 3 → ℂ) : Prop :=
  α * (spinPlus S * spinMinus S_x - spinPlus S_x * spinMinus S) =
    sign * c ^ 2 * (β * spinPlus S - γ * spinMinus S) ∧
  α * (spinPlus S * spinZ S_x - spinPlus S_x * spinZ S) =
    sign * c ^ 2 * (δ * spinPlus S - γ * spinZ S) ∧
  α * (spinMinus S * spinZ S_x - spinMinus S_x * spinZ S) =
    sign * c ^ 2 * (δ * spinMinus S - β * spinZ S)

@[simp, grind =]
theorem satisfiesSpaceBoundaryBC_iff (c α β γ δ sign : ℂ) (S S_x : Fin 3 → ℂ) :
    SatisfiesSpaceBoundaryBC c α β γ δ sign S S_x ↔
      α * (spinPlus S * spinMinus S_x - spinPlus S_x * spinMinus S) =
        sign * c ^ 2 * (β * spinPlus S - γ * spinMinus S) ∧
      α * (spinPlus S * spinZ S_x - spinPlus S_x * spinZ S) =
        sign * c ^ 2 * (δ * spinPlus S - γ * spinZ S) ∧
      α * (spinMinus S * spinZ S_x - spinMinus S_x * spinZ S) =
        sign * c ^ 2 * (δ * spinMinus S - β * spinZ S) := Iff.rfl

private lemma openStdBulkV1_eq_signed_boundary_iff {c α β γ δ sign lam : ℂ}
    (hc : c ≠ 0) (hα : α ≠ 0) (hlam : lam ≠ 0) {S S_x : Fin 3 → ℂ}
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0) :
    -(1 / (2 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (1 / (2 * c * lam ^ 2)) • spinMat S +
      (1 / (2 * c ^ 3 * lam)) • (spinMat S_x * spinMat S) =
    -(1 / (2 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      (1 / (2 * c * lam ^ 2)) • spinMat S +
      (sign / (4 * α * c * lam)) •
        Matrix.of ![![β * spinPlus S - γ * spinMinus S,
                      2 * (δ * spinMinus S - β * spinZ S)],
                    ![2 * (γ * spinZ S - δ * spinPlus S),
                      γ * spinMinus S - β * spinPlus S]] ↔
      SatisfiesSpaceBoundaryBC c α β γ δ sign S S_x := by
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero 3 hc
  rw [← Matrix.ext_iff, satisfiesSpaceBoundaryBC_iff]
  constructor
  · intro h
    have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0
    simp [spinMat_def] at h00 h01 h10
    field_simp [hc3, hα, hlam] at h00 h01 h10
    norm_num at h00 h01 h10
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 2 : ℂ) * h00 - α * hSx
    · linear_combination -(1 / 4 : ℂ) * h10
    · linear_combination (1 / 4 : ℂ) * h01
  · rintro ⟨h1, h2, h3⟩ i j
    fin_cases i <;> fin_cases j <;>
      (simp [spinMat_def];
       field_simp [hc3, hα, hlam]; norm_num; clear hc hc3 hα hlam; grind)

/-- Sewing condition $\bar{\mathbb{V}}_{\mathrm{B}}^{(1)}(+L; \lambda) =
\bar{\mathbb{V}}_+^{(1)}(\lambda)$ is equivalent to the space-like boundary conditions
Eq. (2.27) at $x = +L$. -/
theorem openStdBulkV1_eq_plus_iff_bc {c α_p β_p γ_p δ_p lam : ℂ}
    (hc : c ≠ 0) (hα : α_p ≠ 0) (hlam : lam ≠ 0) {S S_x : Fin 3 → ℂ}
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0) :
    openStdBulkV1 c S S_x lam = openStdPlusV1 c α_p β_p γ_p δ_p S lam ↔
      SatisfiesSpaceBoundaryBC c α_p β_p γ_p δ_p 1 S S_x := by
  unfold openStdBulkV1 openStdPlusV1
  have h := openStdBulkV1_eq_signed_boundary_iff (α := α_p) (β := β_p) (γ := γ_p) (δ := δ_p)
    (sign := 1) (lam := lam) hc hα hlam hSx
  convert h using 2

/-- Sewing condition $\bar{\mathbb{V}}_{\mathrm{B}}^{(1)}(-L; \lambda) =
\bar{\mathbb{V}}_-^{(1)}(\lambda)$ is equivalent to the space-like boundary conditions
Eq. (2.27) at $x = -L$. -/
theorem openStdBulkV1_eq_minus_iff_bc {c α_m β_m γ_m δ_m lam : ℂ}
    (hc : c ≠ 0) (hα : α_m ≠ 0) (hlam : lam ≠ 0) {S S_x : Fin 3 → ℂ}
    (hSx : 2 * spinZ S * spinZ S_x + spinPlus S * spinMinus S_x + spinMinus S * spinPlus S_x = 0) :
    openStdBulkV1 c S S_x lam = openStdMinusV1 c α_m β_m γ_m δ_m S lam ↔
      SatisfiesSpaceBoundaryBC c α_m β_m γ_m δ_m (-1) S S_x := by
  unfold openStdBulkV1 openStdMinusV1
  have h := openStdBulkV1_eq_signed_boundary_iff (α := α_m) (β := β_m) (γ := γ_m) (δ := δ_m)
    (sign := -1) (lam := lam) hc hα hlam hSx
  convert h using 2
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
       smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
       Fin.mk_one, spinMat_def]; ring)

end StandardOpenBoundary

/-! ### 2. Dual-Picture Open Boundary Conditions (Subsection 3.4) -/

section DualOpenBoundary

/-- Leading order-$\lambda^1$ dual boundary scalar $\mathbb{W}_+^{(1)}$ at $t = +\tau$
(Eq. (3.34)). -/
def dualBoundaryWPlus1 (c α_p β_p γ_p δ_p : ℂ) (S sig : Fin 3 → ℂ) : ℂ :=
  (1 / (2 * c)) *
    ((2 * α_p / c) * (spinPlus S * spinZ sig / (spinZ S + c) - spinPlus sig) -
      2 * δ_p * spinPlus S -
      β_p * (spinPlus S * spinPlus S / (spinZ S + c)) -
      γ_p * (spinMinus S * spinPlus S / (spinZ S - c)))

/-- Leading order-$\lambda^1$ dual boundary scalar $\mathbb{W}_-^{(1)}$ at $t = -\tau$
(Eq. (3.34)). -/
def dualBoundaryWMinus1 (c α_m β_m γ_m δ_m : ℂ) (S sig : Fin 3 → ℂ) : ℂ :=
  (1 / (2 * c)) *
    ((-2 * α_m / c) * (spinMinus S * spinZ sig / (spinZ S + c) - spinMinus sig) -
      2 * δ_m * spinMinus S -
      β_m * (spinPlus S * spinMinus S / (spinZ S - c)) -
      γ_m * (spinMinus S * spinMinus S / (spinZ S + c)))

/-- Order-$\lambda^1$ coefficient of
$[(I + W_T(\tau; -\lambda))^{-1} K_+(\lambda) (I + W_T(\tau; \lambda))]_{21}$ equals
$\mathbb{W}_+^{(1)}$ on the Casimir shell (Eq. (3.33), Eq. (3.34)). -/
theorem dualBoundaryWPlus1_eq {c α_p β_p γ_p δ_p : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let K1 := reflectionK 0 β_p γ_p δ_p 1;
    ((1 + W0)⁻¹ * K1 * (1 + W0) + α_p • ((1 + W0)⁻¹ * W1 + W1 * (1 + W0)⁻¹)) 1 0 =
      dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hzc : spinZ S + c ≠ 0 := add_comm c (spinZ S) ▸ hcz
  have hzcm : spinZ S - c ≠ 0 := neg_ne_zero.mp (by convert hcm using 1; ring)
  dsimp only
  rw [dualRiccatiW0_eq, inv_one_add_stdRiccatiW0_eq hc hS hcz]
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply, one_ne_zero, ↓reduceIte, reflectionK_00, reflectionK_01,
    reflectionK_10, reflectionK_11, stdRiccatiW0_eq, dualRiccatiW1_eq, antiDiagMat_00,
    antiDiagMat_10, antiDiagMat_11, dualBoundaryWPlus1]
  field_simp [hc, hc2, hcz, hzc, hzcm]; clear hc hc2 hcz hcm hzc hzcm; grind

/-- Order-$\lambda^1$ coefficient of
$[(I + W_T(-\tau; \lambda))^{-1} K_-(\lambda) (I + W_T(-\tau; -\lambda))]_{12}$ equals
$\mathbb{W}_-^{(1)}$ on the Casimir shell (Eq. (3.33), Eq. (3.34)). -/
theorem dualBoundaryWMinus1_eq {c α_m β_m γ_m δ_m : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let K1 := reflectionK 0 β_m γ_m δ_m 1;
    ((1 + W0)⁻¹ * K1 * (1 + W0) - α_m • ((1 + W0)⁻¹ * W1 + W1 * (1 + W0)⁻¹)) 0 1 =
      dualBoundaryWMinus1 c α_m β_m γ_m δ_m S sig := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hzc : spinZ S + c ≠ 0 := add_comm c (spinZ S) ▸ hcz
  have hzcm : spinZ S - c ≠ 0 := neg_ne_zero.mp (by convert hcm using 1; ring)
  dsimp only
  rw [dualRiccatiW0_eq, inv_one_add_stdRiccatiW0_eq hc hS hcz]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply, zero_ne_one, ↓reduceIte, reflectionK_00,
    reflectionK_01, reflectionK_10, reflectionK_11, stdRiccatiW0_eq, dualRiccatiW1_eq,
    antiDiagMat_00, antiDiagMat_01, antiDiagMat_11, dualBoundaryWMinus1]
  field_simp [hc, hc2, hcz, hzc, hzcm]; clear hc hc2 hcz hcm hzc hzcm; grind

private lemma dual_conjugation_order1 {A B K1 : Matrix (Fin 2) (Fin 2) ℂ}
    {α s lam : ℂ} (hAinv : A⁻¹ * A = 1) (hinv : IsUnit (A - (s * lam) • B).det) :
    let M := (A - (s * lam) • B)⁻¹ * (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + lam • K1) *
      (A + (s * lam) • B);
    M = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      lam • (A⁻¹ * K1 * A + (2 * s * α) • (A⁻¹ * B)) +
      lam ^ 2 • ((s : ℂ) • (A⁻¹ * K1 * B) +
        (s : ℂ) • (A⁻¹ * B * ((s : ℂ) • (A⁻¹ * B * M) + (s * α) • (A⁻¹ * B) + A⁻¹ * K1 * A +
          (s * lam) • (A⁻¹ * K1 * B)))) := by
  dsimp only
  set M := (A - (s * lam) • B)⁻¹ * (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + lam • K1) *
    (A + (s * lam) • B)
  have hAM : (A - (s * lam) • B) * M =
      (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + lam • K1) * (A + (s * lam) • B) := by
    simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mul]
  have hM1 : M = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      lam • ((s : ℂ) • (A⁻¹ * B * M) + (s * α) • (A⁻¹ * B) + A⁻¹ * K1 * A +
        (s * lam) • (A⁻¹ * K1 * B)) := by
    have h1 : A * M = α • A +
        lam • ((s : ℂ) • (B * M) + (s * α) • B + K1 * A + (s * lam) • (K1 * B)) := by
      calc
        A * M = (A - (s * lam) • B) * M + (s * lam) • (B * M) := by
          simp only [Matrix.sub_mul, Matrix.smul_mul, sub_add_cancel]
        _ = (α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + lam • K1) * (A + (s * lam) • B) +
              (s * lam) • (B * M) := by rw [hAM]
        _ = α • A + lam • ((s : ℂ) • (B * M) + (s * α) • B + K1 * A + (s * lam) • (K1 * B)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
          rw [show s * lam * α = lam * (s * α) by ring,
              show s * lam * lam = lam * (s * lam) by ring,
              show s * lam = lam * s by ring]
          abel
    calc
      M = (A⁻¹ * A) * M := by rw [hAinv, Matrix.one_mul]
      _ = A⁻¹ * (A * M) := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (α • A + lam • ((s : ℂ) • (B * M) + (s * α) • B + K1 * A +
            (s * lam) • (K1 * B))) := by rw [h1]
      _ = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            lam • ((s : ℂ) • (A⁻¹ * B * M) + (s * α) • (A⁻¹ * B) + A⁻¹ * K1 * A +
              (s * lam) • (A⁻¹ * K1 * B)) := by
          simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hAinv]
  conv_lhs => rw [hM1, hM1]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, sq]
  rw [show lam * (2 * s * α) = lam * (s * α) + lam * (s * α) by ring, add_smul,
      show lam * (s * (lam * s)) = lam * lam * (s * s) by ring,
      show lam * (s * (lam * (s * α))) = lam * lam * (s * (s * α)) by ring,
      show lam * (s * lam) = lam * lam * s by ring,
      show lam * (s * (lam * lam * s)) = lam * lam * (s * (s * lam)) by ring]
  abel

private lemma inv_one_add_dualRiccatiW0_mul_self {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) :
    (1 + dualRiccatiW0 c S)⁻¹ * (1 + dualRiccatiW0 c S) = 1 := by
  refine Matrix.nonsing_inv_mul _ ?_
  have hdet : (1 + dualRiccatiW0 c S).det = 2 * c / (c + spinZ S) := by
    rw [Matrix.det_fin_two]
    simp [dualRiccatiW0_eq, stdRiccatiW0_eq, antiDiagMat_def]
    field_simp [hcz]; clear hc hcz; grind
  rw [hdet]
  exact Ne.isUnit (div_ne_zero (mul_ne_zero two_ne_zero hc) hcz)

private lemma inv_one_add_dualRiccatiW0_comm_offdiag {c : ℂ} {S sig : Fin 3 → ℂ} :
    ((1 + dualRiccatiW0 c S)⁻¹ * dualRiccatiW1 c S sig) 1 0 =
      (dualRiccatiW1 c S sig * (1 + dualRiccatiW0 c S)⁻¹) 1 0 ∧
    ((1 + dualRiccatiW0 c S)⁻¹ * dualRiccatiW1 c S sig) 0 1 =
      (dualRiccatiW1 c S sig * (1 + dualRiccatiW0 c S)⁻¹) 0 1 := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  constructor <;>
    (simp [dualRiccatiW0_eq, stdRiccatiW0_eq, dualRiccatiW1_eq, antiDiagMat_def,
      Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Exact $\lambda$-expansion of
$[(I + W_T^{(0)} - \lambda W_T^{(1)})^{-1} K_+(\lambda) (I + W_T^{(0)} + \lambda W_T^{(1)})]_{21}$
isolating $\lambda \mathbb{W}_+^{(1)}$ plus an explicit $O(\lambda^2)$ remainder
(Eq. (3.33), Eq. (3.34)). -/
theorem dualBoundaryWPlus_expansion_10 {c α_p β_p γ_p δ_p : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0)
    {lam : ℂ} (hinv : IsUnit (1 + dualRiccatiW0 c S - lam • dualRiccatiW1 c S sig).det) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let A := 1 + W0;
    let K1 := reflectionK 0 β_p γ_p δ_p 1;
    let M := (A - lam • W1)⁻¹ * reflectionK α_p β_p γ_p δ_p lam * (A + lam • W1);
    M 1 0 = lam * dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig +
      lam ^ 2 *
        ((A⁻¹ * K1 * W1 + A⁻¹ * W1 *
          (A⁻¹ * W1 * M + α_p • (A⁻¹ * W1) + A⁻¹ * K1 * A + lam • (A⁻¹ * K1 * W1))) 1 0) := by
  dsimp only
  have hK : reflectionK α_p β_p γ_p δ_p lam =
      α_p • (1 : Matrix (Fin 2) (Fin 2) ℂ) + lam • reflectionK 0 β_p γ_p δ_p 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reflectionK_def]; ring
  have hinv' : IsUnit (1 + dualRiccatiW0 c S - (1 * lam) • dualRiccatiW1 c S sig).det := by
    simpa only [one_mul] using hinv
  have h := dual_conjugation_order1 (K1 := reflectionK 0 β_p γ_p δ_p 1) (α := α_p) (s := 1)
    (lam := lam) (inv_one_add_dualRiccatiW0_mul_self hc hS hcz) hinv'
  simp only [one_mul, one_smul] at h
  have h10 := congrFun (congrFun h 1) 0
  rw [← hK] at h10
  simp only [h10, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, one_ne_zero, ↓reduceIte,
    smul_eq_mul, mul_zero, zero_add]
  rw [← dualBoundaryWPlus1_eq hc hS hcz hcm]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    inv_one_add_dualRiccatiW0_comm_offdiag.1]
  ring

/-- Exact $\lambda$-expansion of
$[(I + W_T^{(0)} + \lambda W_T^{(1)})^{-1} K_-(\lambda) (I + W_T^{(0)} - \lambda W_T^{(1)})]_{12}$
isolating $\lambda \mathbb{W}_-^{(1)}$ plus an explicit $O(\lambda^2)$ remainder
(Eq. (3.33), Eq. (3.34)). -/
theorem dualBoundaryWMinus_expansion_01 {c α_m β_m γ_m δ_m : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0)
    {lam : ℂ} (hinv : IsUnit (1 + dualRiccatiW0 c S + lam • dualRiccatiW1 c S sig).det) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let A := 1 + W0;
    let K1 := reflectionK 0 β_m γ_m δ_m 1;
    let M := (A + lam • W1)⁻¹ * reflectionK α_m β_m γ_m δ_m lam * (A - lam • W1);
    M 0 1 = lam * dualBoundaryWMinus1 c α_m β_m γ_m δ_m S sig +
      lam ^ 2 * ((-1 : ℂ) • (A⁻¹ * K1 * W1) +
        (-1 : ℂ) • (A⁻¹ * W1 * ((-1 : ℂ) • (A⁻¹ * W1 * M) + (-1 * α_m) • (A⁻¹ * W1) +
          A⁻¹ * K1 * A + (-1 * lam) • (A⁻¹ * K1 * W1)))) 0 1 := by
  dsimp only
  have hK : reflectionK α_m β_m γ_m δ_m lam =
      α_m • (1 : Matrix (Fin 2) (Fin 2) ℂ) + lam • reflectionK 0 β_m γ_m δ_m 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reflectionK_def]; ring
  have hinv' : IsUnit (1 + dualRiccatiW0 c S - (-1 * lam) • dualRiccatiW1 c S sig).det := by
    simpa only [neg_one_mul, neg_smul, sub_neg_eq_add] using hinv
  have h := dual_conjugation_order1 (K1 := reflectionK 0 β_m γ_m δ_m 1) (α := α_m) (s := -1)
    (lam := lam) (inv_one_add_dualRiccatiW0_mul_self hc hS hcz) hinv'
  simp only [neg_one_mul, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] at h
  have h01 := congrFun (congrFun h 0) 1
  rw [← hK] at h01
  simp only [h01, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, zero_ne_one, ↓reduceIte,
    smul_eq_mul, mul_zero, zero_add]
  rw [← dualBoundaryWMinus1_eq hc hS hcz hcm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    inv_one_add_dualRiccatiW0_comm_offdiag.2, neg_one_mul, neg_one_smul, one_smul, ← neg_smul,
    sub_eq_add_neg]
  ring

/-- Dual conserved charge $\bar{\mathcal{G}}_T^{(0)}$ with time-like open boundary terms at
$t = \pm \tau$ (Eq. (3.35)). -/
def openDualCharge0 (c α_p β_p γ_p δ_p α_m β_m γ_m δ_m : ℂ)
    (S S_t sig : ℝ → Fin 3 → ℂ) (S_p sig_p S_m sig_m : Fin 3 → ℂ) (τ : ℝ) : ℂ :=
  (1 / (2 * c)) * (∫ t in (-τ)..τ,
    ((spinPlus (S t) * spinMinus (S_t t) - spinPlus (S_t t) * spinMinus (S t)) /
      (c + spinZ (S t)) -
      (1 / c ^ 2) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2))) +
  Complex.log (dualBoundaryWPlus1 c α_p β_p γ_p δ_p S_p sig_p) +
  Complex.log (dualBoundaryWMinus1 c α_m β_m γ_m δ_m S_m sig_m)

/-- Dual equal-space Hamiltonian $\bar{H}_T$ with time-like open boundary terms at
$t = \pm \tau$ (Eq. (3.36)). -/
def openDualHamiltonian (c α_p β_p γ_p δ_p α_m β_m γ_m δ_m : ℂ)
    (S S_t sig : ℝ → Fin 3 → ℂ) (S_p sig_p S_m sig_m : Fin 3 → ℂ) (τ : ℝ) : ℂ :=
  dualHamiltonian c S S_t sig τ -
  c * Complex.log (dualBoundaryWPlus1 c α_p β_p γ_p δ_p S_p sig_p) -
  c * Complex.log (dualBoundaryWMinus1 c α_m β_m γ_m δ_m S_m sig_m)

/-- Relation $\bar{H}_T = -c \bar{\mathcal{G}}_T^{(0)}$ between the open-boundary dual
Hamiltonian and the order-$\lambda^0$ dual conserved charge (Eq. (3.35),
Eq. (3.36)). -/
theorem openDualHamiltonian_eq_neg_mul_openDualCharge0 {c : ℂ} (hc : c ≠ 0)
    (α_p β_p γ_p δ_p α_m β_m γ_m δ_m : ℂ)
    (S S_t sig : ℝ → Fin 3 → ℂ) (S_p sig_p S_m sig_m : Fin 3 → ℂ) (τ : ℝ) :
    openDualHamiltonian c α_p β_p γ_p δ_p α_m β_m γ_m δ_m S S_t sig S_p sig_p S_m sig_m τ =
      -c * openDualCharge0 c α_p β_p γ_p δ_p α_m β_m γ_m δ_m S S_t sig S_p sig_p S_m sig_m τ := by
  have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  have hint :
      (∫ t in (-τ)..τ,
        ((spinPlus (S_t t) * spinMinus (S t) - spinPlus (S t) * spinMinus (S_t t)) /
          (c + spinZ (S t)) +
          (1 / c ^ 2) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2))) =
      -(∫ t in (-τ)..τ,
        ((spinPlus (S t) * spinMinus (S_t t) - spinPlus (S_t t) * spinMinus (S t)) /
          (c + spinZ (S t)) -
          (1 / c ^ 2) * (spinPlus (sig t) * spinMinus (sig t) + spinZ (sig t) ^ 2))) := by
    rw [← intervalIntegral.integral_neg]; congr 1 with t; ring
  rw [openDualHamiltonian, dualHamiltonian_def, openDualCharge0, hint,
    ← one_mul (∫ t in (-τ)..τ, _), ← mul_one_div_cancel hc2]
  ring_nf
  simp only [← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

/-- Order $\mu^0$ open-boundary bulk $U$-matrix $\mathbb{U}_{\mathrm{B}}^{(0)}(t; \lambda)$
(Eq. (3.40)). -/
def openDualBulkU0 (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (2 * c * lam)) • spinMat S

/-- Exact relationship between $\mathbb{U}_{\mathrm{B}}^{(0)}$ and $2\mathbb{U}^{(0)}$
(Eq. (3.40), Eq. (3.21)). -/
theorem openDualBulkU0_eq_two_mul_stsDualU0 (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) :
    openDualBulkU0 c S lam =
      (2 : ℂ) • stsDualU0 c S lam + (1 / (2 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [openDualBulkU0, stsDualU0_eq_def]; ring)

/-- Counterexample showing that Eq. (3.40) omits the $+\frac{1}{2\lambda}\mathbb{I}$ offset
from $\mathbb{U}_{\mathrm{B}}^{(0)} = 2\mathbb{U}^{(0)} + \frac{1}{2\lambda}\mathbb{I}$ even for a
unit spin vector $S = (0, 0, 1)$ with $c = 1$ and $\lambda = 1$. -/
theorem openDualBulkU0_ne_two_mul_stsDualU0 :
    let S : Fin 3 → ℂ := ![0, 0, 1]
    spinZ S ^ 2 + spinPlus S * spinMinus S = (1 : ℂ) ^ 2 ∧
      openDualBulkU0 1 S 1 ≠ (2 : ℂ) • stsDualU0 1 S 1 := by
  refine ⟨by norm_num [spinZ_def, spinPlus_def, spinMinus_def], fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [openDualBulkU0, stsDualU0_eq_def, spinZ_def, spinMat_def] at h00
  norm_num at h00

/-- Order $\mu^0$ extraction of $\mathbb{U}_{\mathrm{B}}^{(0)}$ from the dual open bulk STS
generator (Eq. (3.39), Eq. (3.40)). -/
theorem openDualBulkU0_from_sts {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := dualRiccatiW0 c S;
    -(1 / (2 * lam)) • ((1 + W0) * e11 * (1 + W0)⁻¹) +
      (1 / (2 * lam)) • ((1 + W0) * e22 * (1 + W0)⁻¹) =
      openDualBulkU0 c S lam := by
  dsimp only
  rw [dualRiccatiW0_eq, stdProjector0_e11_eq hc hS hcz, stdProjector0_e22_eq hc hS hcz]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [openDualBulkU0]; ring)

/-- Order $\mu^0$ positive-boundary $U$-matrix $\mathbb{U}_+^{(0)}(\lambda)$ at $t = +\tau$
(Eq. (3.44)). -/
def openDualPlusU0 (c α_p β_p γ_p δ_p : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let wp1 := dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig
  (1 / (2 * c * (c + spinZ S) * wp1)) •
    ((α_p / lam ^ 2) •
        Matrix.of ![![spinPlus S * (c + spinZ S), -(c + spinZ S) ^ 2],
                    ![spinPlus S ^ 2, -spinPlus S * (c + spinZ S)]] +
      (1 / (2 * lam)) •
        Matrix.of ![![-β_p * spinPlus S ^ 2 - γ_p * (c + spinZ S) ^ 2,
                      2 * (c + spinZ S) * (δ_p * (c + spinZ S) + β_p * spinPlus S)],
                    ![2 * spinPlus S * (δ_p * spinPlus S - γ_p * (c + spinZ S)),
                      β_p * spinPlus S ^ 2 + γ_p * (c + spinZ S) ^ 2]])

/-- Order $\mu^0$ negative-boundary $U$-matrix $\mathbb{U}_-^{(0)}(\lambda)$ at $t = -\tau$
(Eq. (3.45)). -/
def openDualMinusU0 (c α_m β_m γ_m δ_m : ℂ) (S sig : Fin 3 → ℂ) (lam : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let wm1 := dualBoundaryWMinus1 c α_m β_m γ_m δ_m S sig
  (1 / (2 * c * (c + spinZ S) * wm1)) •
    ((α_m / lam ^ 2) •
        Matrix.of ![![spinMinus S * (c + spinZ S), spinMinus S ^ 2],
                    ![-(c + spinZ S) ^ 2, -spinMinus S * (c + spinZ S)]] -
      (1 / (2 * lam)) •
        Matrix.of ![![β_m * (c + spinZ S) ^ 2 + γ_m * spinMinus S ^ 2,
                      -2 * spinMinus S * (δ_m * spinMinus S - β_m * (c + spinZ S))],
                    ![-2 * (c + spinZ S) * (δ_m * (c + spinZ S) + γ_m * spinMinus S),
                      -β_m * (c + spinZ S) ^ 2 - γ_m * spinMinus S ^ 2]])

/-- Order $\mu^0$ extraction of $\mathbb{U}_+^{(0)}(\lambda)$ from the simplified dual
positive-boundary STS generator (Eq. (3.42), Eq. (3.44)). -/
theorem openDualPlusU0_from_sts {c α_p β_p γ_p δ_p : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let E0 := (1 + W0) * e12 * (1 + W0)⁻¹;
    let F1 := W1 * e12 * (1 + W0)⁻¹ + E0 * W1 * (1 + W0)⁻¹;
    let K1 := reflectionK 0 β_p γ_p δ_p 1;
    let N1 := -(α_p / lam ^ 2) • E0 - (1 / lam) • (E0 * K1 + α_p • F1) -
      (α_p / lam ^ 2) • E0 + (1 / lam) • (K1 * E0 + α_p • F1);
    (1 / (2 * dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig)) • N1 =
      openDualPlusU0 c α_p β_p γ_p δ_p S sig lam := by
  dsimp only
  rw [dualProjector0_e12_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [openDualPlusU0, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
       smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, reflectionK_00, reflectionK_01,
       reflectionK_10, reflectionK_11];
     field_simp [hc, hcz]; ring)

/-- Order $\mu^0$ extraction of $\mathbb{U}_-^{(0)}(\lambda)$ from the simplified dual
negative-boundary STS generator (Eq. (3.43), Eq. (3.45)). -/
theorem openDualMinusU0_from_sts {c α_m β_m γ_m δ_m : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := dualRiccatiW0 c S;
    let W1 := dualRiccatiW1 c S sig;
    let E0 := (1 + W0) * e21 * (1 + W0)⁻¹;
    let F1 := W1 * e21 * (1 + W0)⁻¹ + E0 * W1 * (1 + W0)⁻¹;
    let K1 := reflectionK 0 β_m γ_m δ_m 1;
    let N1 := -(α_m / lam ^ 2) • E0 - (1 / lam) • (K1 * E0 + α_m • F1) -
      (α_m / lam ^ 2) • E0 + (1 / lam) • (E0 * K1 + α_m • F1);
    (1 / (2 * dualBoundaryWMinus1 c α_m β_m γ_m δ_m S sig)) • N1 =
      openDualMinusU0 c α_m β_m γ_m δ_m S sig lam := by
  dsimp only
  rw [dualProjector0_e21_eq hc hS hcz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [openDualMinusU0, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
       smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
       Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, reflectionK_00, reflectionK_01,
       reflectionK_10, reflectionK_11];
     field_simp [hc, hcz]; ring)

/-- Time-like open boundary conditions at $t = \pm \tau$ (Eq. (3.37)). -/
def SatisfiesTimeBoundaryBC (α β γ δ : ℂ) (S : Fin 3 → ℂ) : Prop :=
  α = 0 ∧ β * spinPlus S + γ * spinMinus S + 2 * δ * spinZ S = 0

@[simp, grind =]
theorem satisfiesTimeBoundaryBC_iff (α β γ δ : ℂ) (S : Fin 3 → ℂ) :
    SatisfiesTimeBoundaryBC α β γ δ S ↔
      α = 0 ∧ β * spinPlus S + γ * spinMinus S + 2 * δ * spinZ S = 0 := Iff.rfl

/-- Sewing condition $\mathbb{U}_{\mathrm{B}}^{(0)}(+\tau; \lambda) =
\mathbb{U}_+^{(0)}(\lambda)$ for all $\lambda \neq 0$ is equivalent to the time-like boundary
conditions Eq. (3.37) at $t = +\tau$. -/
theorem openDualBulkU0_eq_plus_iff_bc {c α_p β_p γ_p δ_p : ℂ}
    (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0)
    (hw : dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig ≠ 0) :
    (∀ lam ≠ 0, openDualBulkU0 c S lam = openDualPlusU0 c α_p β_p γ_p δ_p S sig lam) ↔
      SatisfiesTimeBoundaryBC α_p β_p γ_p δ_p S := by
  have hzc : spinZ S + c ≠ 0 := by rwa [add_comm]
  have hzcm : spinZ S - c ≠ 0 := fun h ↦ hcm (by linear_combination -h)
  rw [satisfiesTimeBoundaryBC_iff]
  constructor
  · intro h
    have h1 := congrFun (congrFun (h 1 one_ne_zero) 0) 1
    have h2 := congrFun (congrFun (h 2 two_ne_zero) 0) 1
    simp only [openDualBulkU0, openDualPlusU0, dualBoundaryWPlus1, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, spinMat_01] at h1 h2
    have hw' : (1 / (2 * c)) *
        ((2 * α_p / c) * (spinPlus S * spinZ sig / (spinZ S + c) - spinPlus sig) -
          2 * δ_p * spinPlus S - β_p * (spinPlus S * spinPlus S / (spinZ S + c)) -
          γ_p * (spinMinus S * spinPlus S / (spinZ S - c))) ≠ 0 := hw
    have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
    field_simp [hc, hc2, hcz, hzc, hzcm, hw'] at h1 h2
    have hα : α_p = 0 := by
      have hα_div : c ^ 2 * (spinZ S + c) * (spinZ S - c) * (-((c + spinZ S) * α_p)) /
          ((2 * (α_p * (spinPlus S * spinZ sig - (spinZ S + c) * spinPlus sig) -
              c * spinPlus S * (spinZ S + c) * δ_p) -
            c * spinPlus S ^ 2 * β_p) * (spinZ S - c) -
          c * spinMinus S * spinPlus S * (spinZ S + c) * γ_p) = 0 := by
        linear_combination h2 - h1
      rcases div_eq_zero_iff.mp hα_div with hnum | hden
      · simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, and_true, hc, hzc, hzcm, hcz, false_or] at hnum
        exact hnum
      · rw [hden, div_zero] at h1
        have hsm0 : spinMinus S = 0 := neg_eq_zero.mp h1
        have hsz2 : spinZ S ^ 2 - c ^ 2 = 0 := by linear_combination hS - spinPlus S * hsm0
        have hfac : (c + spinZ S) * (c - spinZ S) = 0 := by linear_combination -hsz2
        exact False.elim ((mul_eq_zero.mp hfac).elim hcz hcm)
    refine ⟨hα, ?_⟩
    subst hα
    have hwp_fac : (c + spinZ S) * dualBoundaryWPlus1 c 0 β_p γ_p δ_p S sig =
        (1 / (2 * c)) *
          (-2 * δ_p * spinPlus S * (c + spinZ S) - β_p * spinPlus S ^ 2 +
            γ_p * (c + spinZ S) ^ 2) := by
      simp only [dualBoundaryWPlus1, mul_zero, zero_div]
      field_simp [hc, hc2, hcz, hzc, hzcm]
      clear hc hc2 hcz hcm hzc hzcm h hw hw' h1 h2; grind
    clear hw' h1 h2
    have h01 := congrFun (congrFun (h 1 one_ne_zero) 0) 1
    simp only [openDualBulkU0, openDualPlusU0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, spinMat_01] at h01
    field_simp [hc, hc2, hcz, hw] at h01
    have h01' :
        -spinMinus S * (2 * c * ((c + spinZ S) * dualBoundaryWPlus1 c 0 β_p γ_p δ_p S sig)) =
        2 * c * (c + spinZ S) * (δ_p * (c + spinZ S) + β_p * spinPlus S) := by
      linear_combination 2 * c * (c + spinZ S) * h01
    rw [hwp_fac] at h01'
    field_simp [hc, hc2] at h01'
    have hbc_mul : -(c + spinZ S) ^ 2 *
        (β_p * spinPlus S + γ_p * spinMinus S + 2 * δ_p * spinZ S) = 0 := by
      clear hc hc2 hcz hcm hzc hzcm hw hwp_fac h; grind
    exact (mul_eq_zero.mp hbc_mul).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 hcz))
  · rintro ⟨rfl, hbc⟩ lam hlam
    have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
    have hwp_fac : (c + spinZ S) * dualBoundaryWPlus1 c 0 β_p γ_p δ_p S sig =
        (1 / (2 * c)) *
          (-2 * δ_p * spinPlus S * (c + spinZ S) - β_p * spinPlus S ^ 2 +
            γ_p * (c + spinZ S) ^ 2) := by
      simp only [dualBoundaryWPlus1, mul_zero, zero_div]
      field_simp [hc, hc2, hcz, hzc, hzcm]
      clear hc hc2 hcz hcm hzc hzcm hw hlam hbc; grind
    have hfac : 2 * c * ((c + spinZ S) * dualBoundaryWPlus1 c 0 β_p γ_p δ_p S sig) =
        -2 * δ_p * spinPlus S * (c + spinZ S) - β_p * spinPlus S ^ 2 +
          γ_p * (c + spinZ S) ^ 2 := by
      rw [hwp_fac]; field_simp [hc2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [openDualBulkU0, openDualPlusU0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
         spinMat_def];
       field_simp [hc, hc2, hcz, hw, hlam];
       apply mul_left_cancel₀ (mul_ne_zero hc hcz);
       clear hc hc2 hcz hcm hzc hzcm hw hwp_fac hlam; grind)

/-- Sewing condition $\mathbb{U}_{\mathrm{B}}^{(0)}(-\tau; \lambda) =
\mathbb{U}_-^{(0)}(\lambda)$ for all $\lambda \neq 0$ is equivalent to the time-like boundary
conditions Eq. (3.37) at $t = -\tau$. -/
theorem openDualBulkU0_eq_minus_iff_bc {c α_m β_m γ_m δ_m : ℂ}
    (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0)
    (hw : dualBoundaryWMinus1 c α_m β_m γ_m δ_m S sig ≠ 0) :
    (∀ lam ≠ 0, openDualBulkU0 c S lam = openDualMinusU0 c α_m β_m γ_m δ_m S sig lam) ↔
      SatisfiesTimeBoundaryBC α_m β_m γ_m δ_m S := by
  have hzc : spinZ S + c ≠ 0 := by rwa [add_comm]
  have hzcm : spinZ S - c ≠ 0 := fun h ↦ hcm (by linear_combination -h)
  rw [satisfiesTimeBoundaryBC_iff]
  constructor
  · intro h
    have h1 := congrFun (congrFun (h 1 one_ne_zero) 1) 0
    have h2 := congrFun (congrFun (h 2 two_ne_zero) 1) 0
    simp only [openDualBulkU0, openDualMinusU0, dualBoundaryWMinus1, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, spinMat_10] at h1 h2
    have hw' : (1 / (2 * c)) *
        ((-2 * α_m / c) * (spinMinus S * spinZ sig / (spinZ S + c) - spinMinus sig) -
          2 * δ_m * spinMinus S - β_m * (spinPlus S * spinMinus S / (spinZ S - c)) -
          γ_m * (spinMinus S * spinMinus S / (spinZ S + c))) ≠ 0 := hw
    have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
    field_simp [hc, hc2, hcz, hzc, hzcm, hw'] at h1 h2
    have hα : α_m = 0 := by
      have hα_div : c ^ 2 * (spinZ S + c) * (spinZ S - c) * (-((c + spinZ S) * α_m)) /
          (2 * (-(α_m * (spinMinus S * spinZ sig - (spinZ S + c) * spinMinus sig)) -
              c * spinMinus S * (spinZ S + c) * δ_m) * (spinZ S - c) -
            c * spinPlus S * spinMinus S * (spinZ S + c) * β_m -
          c * spinMinus S ^ 2 * (spinZ S - c) * γ_m) = 0 := by
        linear_combination h2 - h1
      rcases div_eq_zero_iff.mp hα_div with hnum | hden
      · simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, and_true, hc, hzc, hzcm, hcz, false_or] at hnum
        exact hnum
      · rw [hden, div_zero] at h1
        have hsp0 : spinPlus S = 0 := neg_eq_zero.mp h1
        have hsz2 : spinZ S ^ 2 - c ^ 2 = 0 := by linear_combination hS - hsp0 * spinMinus S
        have hfac : (c + spinZ S) * (c - spinZ S) = 0 := by linear_combination -hsz2
        exact False.elim ((mul_eq_zero.mp hfac).elim hcz hcm)
    refine ⟨hα, ?_⟩
    subst hα
    have hwm_fac : (c + spinZ S) * dualBoundaryWMinus1 c 0 β_m γ_m δ_m S sig =
        (1 / (2 * c)) *
          (-2 * δ_m * spinMinus S * (c + spinZ S) + β_m * (c + spinZ S) ^ 2 -
            γ_m * spinMinus S ^ 2) := by
      simp only [dualBoundaryWMinus1, mul_zero, zero_div]
      field_simp [hc, hc2, hcz, hzc, hzcm]
      clear hc hc2 hcz hcm hzc hzcm h hw hw' h1 h2; grind
    clear hw' h1 h2
    have h10 := congrFun (congrFun (h 1 one_ne_zero) 1) 0
    simp only [openDualBulkU0, openDualMinusU0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, spinMat_10] at h10
    field_simp [hc, hc2, hcz, hw] at h10
    have h10' :
        -spinPlus S * (2 * c * ((c + spinZ S) * dualBoundaryWMinus1 c 0 β_m γ_m δ_m S sig)) =
        2 * c * (c + spinZ S) * (δ_m * (c + spinZ S) + γ_m * spinMinus S) := by
      linear_combination 2 * c * (c + spinZ S) * h10
    rw [hwm_fac] at h10'
    field_simp [hc, hc2] at h10'
    have hbc_mul : -(c + spinZ S) ^ 2 *
        (β_m * spinPlus S + γ_m * spinMinus S + 2 * δ_m * spinZ S) = 0 := by
      clear hc hc2 hcz hcm hzc hzcm hw hwm_fac h; grind
    exact (mul_eq_zero.mp hbc_mul).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 hcz))
  · rintro ⟨rfl, hbc⟩ lam hlam
    have hc2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
    have hwm_fac : (c + spinZ S) * dualBoundaryWMinus1 c 0 β_m γ_m δ_m S sig =
        (1 / (2 * c)) *
          (-2 * δ_m * spinMinus S * (c + spinZ S) + β_m * (c + spinZ S) ^ 2 -
            γ_m * spinMinus S ^ 2) := by
      simp only [dualBoundaryWMinus1, mul_zero, zero_div]
      field_simp [hc, hc2, hcz, hzc, hzcm]
      clear hc hc2 hcz hcm hzc hzcm hw hlam hbc; grind
    have hfac : 2 * c * ((c + spinZ S) * dualBoundaryWMinus1 c 0 β_m γ_m δ_m S sig) =
        -2 * δ_m * spinMinus S * (c + spinZ S) + β_m * (c + spinZ S) ^ 2 -
          γ_m * spinMinus S ^ 2 := by
      rw [hwm_fac]; field_simp [hc2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [openDualBulkU0, openDualMinusU0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
         spinMat_def];
       field_simp [hc, hc2, hcz, hw, hlam];
       apply mul_left_cancel₀ (mul_ne_zero hc hcz);
       clear hc hc2 hcz hcm hzc hzcm hw hwm_fac hlam; grind)

/-- Verification of the sign discrepancy in Eq. (3.44): on the time-like boundary
conditions $\alpha_+ = 0, \beta_+ S_+ + \gamma_+ S_- + 2\delta_+ S_z = 0$ with
$\mathbb{W}_+^{(1)} \neq 0$, negating the second term of `openDualPlusU0` (matching the printed
sign in Eq. (3.44)) yields $-\mathbb{U}_{\mathrm{B}}^{(0)}$ rather than
$+\mathbb{U}_{\mathrm{B}}^{(0)}$. -/
theorem openDualPlusU0_source_sign_discrepancy {c α_p β_p γ_p δ_p : ℂ}
    (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hcz : c + spinZ S ≠ 0) (hcm : c - spinZ S ≠ 0)
    (hw : dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig ≠ 0)
    (hbc : SatisfiesTimeBoundaryBC α_p β_p γ_p δ_p S) (lam : ℂ) :
    let wp1 := dualBoundaryWPlus1 c α_p β_p γ_p δ_p S sig;
    (1 / (2 * c * (c + spinZ S) * wp1)) •
      ((α_p / lam ^ 2) •
          Matrix.of ![![spinPlus S * (c + spinZ S), -(c + spinZ S) ^ 2],
                      ![spinPlus S ^ 2, -spinPlus S * (c + spinZ S)]] -
        (1 / (2 * lam)) •
          Matrix.of ![![-β_p * spinPlus S ^ 2 - γ_p * (c + spinZ S) ^ 2,
                        2 * (c + spinZ S) * (δ_p * (c + spinZ S) + β_p * spinPlus S)],
                      ![2 * spinPlus S * (δ_p * spinPlus S - γ_p * (c + spinZ S)),
                        β_p * spinPlus S ^ 2 + γ_p * (c + spinZ S) ^ 2]]) =
      -openDualBulkU0 c S lam := by
  have heq : openDualPlusU0 c α_p β_p γ_p δ_p S sig lam = openDualBulkU0 c S lam := by
    by_cases hlam : lam = 0
    · subst hlam; simp [openDualPlusU0, openDualBulkU0]
    · exact ((openDualBulkU0_eq_plus_iff_bc hc hS hcz hcm hw).mpr hbc lam hlam).symm
  rcases hbc with ⟨rfl, _⟩
  ext i j
  have hij := congrFun (congrFun heq i) j
  simp only [openDualPlusU0, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul, zero_div, zero_smul, zero_add] at hij ⊢
  linear_combination -hij

end DualOpenBoundary

end

end Papers.arxiv_1811_08770
