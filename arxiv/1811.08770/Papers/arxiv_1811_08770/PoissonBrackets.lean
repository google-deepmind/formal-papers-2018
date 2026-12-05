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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equal-Time and Equal-Space Poisson Brackets, Casimirs, and Darboux Coordinates

This file formalizes the ultra-local Poisson brackets in both the standard (equal-time) picture
and the dual (equal-space) picture for the isotropic Landau--Lifshitz (Heisenberg magnet) model
from Iain Findlay, *A Dual Construction of the Isotropic Landau-Lifshitz Model*,
`arXiv:1811.08770v2` (Physica D 398, 13-22 (2019)).

## Main declarations

- Equal-time $\mathfrak{sl}_2$ bracket (Eq. (1.2), Eq. (2.3)):
  `equalTimeBracket`, `equalTimeBracket_sp_sz`, `equalTimeBracket_sm_sz`,
  `equalTimeBracket_sp_sm`, `equalTimeBracket_antisymm`,
  `equalTimeBracket_casimir_left`, `equalTimeBracket_casimir_right`,
  `equalTimeMatBracket`, `equalTimeLaxUBracket_eq_linearR`,
  `equalTimeHamiltonian_eom_components`.
- Equal-space dual bracket (Eq. (3.3), Eq. (3.5), Eq. (3.2),
  Eq. (3.4)):
  `equalSpaceBracket`, `equalSpaceVecBracket`,
  `equalSpaceBracket_eq_vecBracket`,
  `equalSpaceVecBracket_casimir1_left`, `equalSpaceVecBracket_casimir2_left`,
  `equalSpaceLaxVBracket`, `equalSpaceLaxVBracket_eq_linearR`,
  `equalSpaceHamiltonian_eom_S`, `equalSpaceHamiltonian_eom_Sigma`.
- Darboux canonical coordinates (Eq. (3.7), Eq. (3.8)):
  `darbouxPsi1`, `darbouxPhi1`, `darbouxPsi2`, `darbouxPhi2`,
  `darboux_psi1_psi2_bracket`, `darboux_phi1_phi2_bracket`,
  `darboux_psi1_phi1_bracket`, `darboux_psi1_phi2_bracket`,
  `darboux_psi2_phi1_bracket`, `darboux_psi2_phi2_bracket`.

## Source correspondence

- Eq. (1.2) -> `equalTimeBracket`, `equalTimeBracket_sp_sz`,
  `equalTimeBracket_sm_sz`, `equalTimeBracket_sp_sm`
- Eq. (2.3) -> `equalTimeMatBracket`, `equalTimeLaxUBracket_eq_linearR`
- Eq. (2.4) -> `equalTimeBracket_casimir_left`, `equalTimeBracket_casimir_right`,
  `equalSpaceVecBracket_casimir1_left`
- Eq. (2.14), Eq. (2.13) -> `equalTimeHamiltonian_eom_components`
- Eq. (3.2) -> `equalSpaceLaxVBracket`, `equalSpaceLaxVBracket_eq_linearR`
- Eq. (3.3), Eq. (3.5) -> `equalSpaceBracket`, `equalSpaceVecBracket`,
  `equalSpaceBracket_eq_vecBracket`
- Eq. (3.4), Eq. (3.6) -> `equalSpaceVecBracket_casimir2_left`
- Eq. (3.7), Eq. (3.8) -> `darbouxPsi1`, `darbouxPhi1`, `darbouxPsi2`,
  `darbouxPhi2`, `darboux_psi1_phi1_bracket`, `darboux_phi1_phi2_bracket`
- Eq. (3.16), Eq. (3.17) -> `equalSpaceHamiltonian_eom_S`,
  `equalSpaceHamiltonian_eom_Sigma`
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_1811_08770

noncomputable section

/-! ### 1. Equal-Time $\mathfrak{sl}_2$ Poisson Bracket (Subsection 2.1) -/

section EqualTimePoisson

/-- Ultra-local equal-time $\mathfrak{sl}_2$ Poisson bracket $\{F, G\}_S$ evaluated on
light-cone gradients $dF = (\partial F / \partial S_+, \partial F / \partial S_-,
\partial F / \partial S_z)$ and $dG$ at spin vector $S \in \mathbb{C}^3$
(Eq. (1.2)). -/
def equalTimeBracket (S dF dG : Fin 3 → ℂ) : ℂ :=
  spinPlus S * (dF 0 * dG 2 - dF 2 * dG 0) -
  spinMinus S * (dF 1 * dG 2 - dF 2 * dG 1) -
  2 * spinZ S * (dF 0 * dG 1 - dF 1 * dG 0)

theorem equalTimeBracket_def (S dF dG : Fin 3 → ℂ) :
    equalTimeBracket S dF dG =
      spinPlus S * (dF 0 * dG 2 - dF 2 * dG 0) -
      spinMinus S * (dF 1 * dG 2 - dF 2 * dG 1) -
      2 * spinZ S * (dF 0 * dG 1 - dF 1 * dG 0) := rfl

/-- $\{S_+, S_z\}_S = S_+$ (Eq. (1.2)). -/
@[simp] theorem equalTimeBracket_sp_sz (S : Fin 3 → ℂ) :
    equalTimeBracket S ![1, 0, 0] ![0, 0, 1] = spinPlus S := by
  simp [equalTimeBracket_def]

/-- $\{S_-, S_z\}_S = -S_-$ (Eq. (1.2)). -/
@[simp] theorem equalTimeBracket_sm_sz (S : Fin 3 → ℂ) :
    equalTimeBracket S ![0, 1, 0] ![0, 0, 1] = -spinMinus S := by
  simp [equalTimeBracket_def]

/-- $\{S_+, S_-\}_S = -2 S_z$ (Eq. (1.2)). -/
@[simp] theorem equalTimeBracket_sp_sm (S : Fin 3 → ℂ) :
    equalTimeBracket S ![1, 0, 0] ![0, 1, 0] = -2 * spinZ S := by
  simp [equalTimeBracket_def]

/-- Skew-symmetry $\{F, G\}_S = -\{G, F\}_S$. -/
theorem equalTimeBracket_antisymm (S dF dG : Fin 3 → ℂ) :
    equalTimeBracket S dF dG = -equalTimeBracket S dG dF := by
  simp only [equalTimeBracket_def]; ring

/-- The quadratic Casimir $C(S) = S_z^2 + S_+ S_-$ has gradient $(S_-, S_+, 2 S_z)$ and
Poisson-commutes with every observable: $\{C, G\}_S = 0$ (Eq. (2.4)). -/
theorem equalTimeBracket_casimir_left (S dG : Fin 3 → ℂ) :
    equalTimeBracket S ![spinMinus S, spinPlus S, 2 * spinZ S] dG = 0 := by
  simp only [equalTimeBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

/-- Right-hand Casimir commutativity $\{F, C\}_S = 0$. -/
theorem equalTimeBracket_casimir_right (S dF : Fin 3 → ℂ) :
    equalTimeBracket S dF ![spinMinus S, spinPlus S, 2 * spinZ S] = 0 := by
  rw [equalTimeBracket_antisymm, equalTimeBracket_casimir_left, neg_zero]

/-- Light-cone gradient of the $(i, j)$ entry of $S$. -/
def spinEntryLCGrad (i j : Fin 2) : Fin 3 → ℂ :=
  match i, j with
  | 0, 0 => ![0, 0, 1]
  | 0, 1 => ![0, 1, 0]
  | 1, 0 => ![1, 0, 0]
  | 1, 1 => ![0, 0, -1]

/-- Matrix tensor-product Poisson bracket $\{S_a, S_b\}_S$ on $\mathbb{C}^2 \otimes \mathbb{C}^2$,
whose $((i_1, i_2), (j_1, j_2))$ entry is $\{S_{i_1 j_1}, S_{i_2 j_2}\}_S$. -/
def equalTimeMatBracket (S : Fin 3 → ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ equalTimeBracket S (spinEntryLCGrad p.1 q.1) (spinEntryLCGrad p.2 q.2)

theorem equalTimeMatBracket_def (S : Fin 3 → ℂ) :
    equalTimeMatBracket S =
      Matrix.of fun p q ↦
        equalTimeBracket S (spinEntryLCGrad p.1 q.1) (spinEntryLCGrad p.2 q.2) := rfl

/-- **Linear $r$-matrix algebra for $U(\lambda)$** (Eq. (2.3)): the ultra-local
coefficient $\{U_a(\lambda), U_b(\mu)\}_S = \frac{1}{4\lambda\mu}\{S_a, S_b\}_S$ equals
$[r_{ab}(\lambda - \mu), U_a(\lambda) + U_b(\mu)]$. -/
theorem equalTimeLaxUBracket_eq_linearR (S : Fin 3 → ℂ) {lam mu : ℂ}
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hsub : lam - mu ≠ 0) :
    (1 / (4 * lam * mu)) • equalTimeMatBracket S =
      yangianR (lam - mu) * (matA (laxU S lam) + matB (laxU S mu)) -
        (matA (laxU S lam) + matB (laxU S mu)) * yangianR (lam - mu) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [equalTimeMatBracket_def, spinEntryLCGrad, equalTimeBracket_def, yangianR_apply,
      laxU_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    field_simp <;>
    ring

/-- **Standard Hamilton's equations from $H_S$** (Eq. (2.14),
Eq. (2.13) $\implies$ Eq. (1.3)): pairing the variational gradient
$\frac{\delta H_S}{\delta S} = \left(-\frac{1}{2c^2} S_-'', -\frac{1}{2c^2} S_+'',
-\frac{1}{c^2} S_z''\right)$ with $S_+, S_-, S_z$ under $\{\cdot, \cdot\}_S$ yields the
component Landau--Lifshitz equations of motion. -/
theorem equalTimeHamiltonian_eom_components (c : ℂ) (S S_xx : Fin 3 → ℂ) :
    let dH : Fin 3 → ℂ :=
      ![-(1 / (2 * c ^ 2)) * spinMinus S_xx,
        -(1 / (2 * c ^ 2)) * spinPlus S_xx,
        -(1 / c ^ 2) * spinZ S_xx]
    equalTimeBracket S dH ![1, 0, 0] =
      (1 / c ^ 2) * (spinPlus S * spinZ S_xx - spinPlus S_xx * spinZ S) ∧
    equalTimeBracket S dH ![0, 1, 0] =
      -(1 / c ^ 2) * (spinMinus S * spinZ S_xx - spinMinus S_xx * spinZ S) ∧
    equalTimeBracket S dH ![0, 0, 1] =
      (1 / (2 * c ^ 2)) * (spinPlus S_xx * spinMinus S - spinPlus S * spinMinus S_xx) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> simp only [equalTimeBracket_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one] <;> ring

end EqualTimePoisson

/-! ### 2. Equal-Space Dual Poisson Bracket (Subsection 3.1) -/

section EqualSpacePoisson

/-- Ultra-local equal-space Poisson bracket $\{F, G\}_T$ in light-cone gradients
$dF = (dF_S, dF_\Sigma)$ with $dF_S = (\partial F/\partial S_+, \partial F/\partial S_-,
\partial F/\partial S_z)$ and $dF_\Sigma = (\partial F/\partial \Sigma_+,
\partial F/\partial \Sigma_-, \partial F/\partial \Sigma_z)$ (Eq. (3.3)). -/
def equalSpaceBracket (S sig dF_S dF_sig dG_S dG_sig : Fin 3 → ℂ) : ℂ :=
  let sp := spinPlus S; let sm := spinMinus S; let sz := spinZ S
  let sigp := spinPlus sig; let sigm := spinMinus sig; let sigz := spinZ sig
  let cross (a b : ℂ) : ℂ := a - b
  (sp * sz) * (cross (dF_S 0 * dG_sig 2) (dF_sig 2 * dG_S 0)) +
  (sm * sz) * (cross (dF_S 1 * dG_sig 2) (dF_sig 2 * dG_S 1)) +
  (sp * sz) * (cross (dF_S 2 * dG_sig 0) (dF_sig 0 * dG_S 2)) +
  (sm * sz) * (cross (dF_S 2 * dG_sig 1) (dF_sig 1 * dG_S 2)) +
  (-sp * sm) * (cross (dF_S 2 * dG_sig 2) (dF_sig 2 * dG_S 2)) +
  (sp ^ 2) * (cross (dF_S 0 * dG_sig 0) (dF_sig 0 * dG_S 0)) +
  (sm ^ 2) * (cross (dF_S 1 * dG_sig 1) (dF_sig 1 * dG_S 1)) +
  (-(2 * sz ^ 2 + sp * sm)) * (cross (dF_S 0 * dG_sig 1) (dF_sig 1 * dG_S 0)) +
  (-(2 * sz ^ 2 + sp * sm)) * (cross (dF_S 1 * dG_sig 0) (dF_sig 0 * dG_S 1)) +
  (sp * sigz - sigp * sz) * (cross (dF_sig 0 * dG_sig 2) (dF_sig 2 * dG_sig 0)) +
  (sm * sigz - sigm * sz) * (cross (dF_sig 1 * dG_sig 2) (dF_sig 2 * dG_sig 1)) +
  (sp * sigm - sigp * sm) * (cross (dF_sig 0 * dG_sig 1) (dF_sig 1 * dG_sig 0))

theorem equalSpaceBracket_def (S sig dF_S dF_sig dG_S dG_sig : Fin 3 → ℂ) :
    equalSpaceBracket S sig dF_S dF_sig dG_S dG_sig =
      let sp := spinPlus S; let sm := spinMinus S; let sz := spinZ S
      let sigp := spinPlus sig; let sigm := spinMinus sig; let sigz := spinZ sig
      let cross (a b : ℂ) : ℂ := a - b
      (sp * sz) * (cross (dF_S 0 * dG_sig 2) (dF_sig 2 * dG_S 0)) +
      (sm * sz) * (cross (dF_S 1 * dG_sig 2) (dF_sig 2 * dG_S 1)) +
      (sp * sz) * (cross (dF_S 2 * dG_sig 0) (dF_sig 0 * dG_S 2)) +
      (sm * sz) * (cross (dF_S 2 * dG_sig 1) (dF_sig 1 * dG_S 2)) +
      (-sp * sm) * (cross (dF_S 2 * dG_sig 2) (dF_sig 2 * dG_S 2)) +
      (sp ^ 2) * (cross (dF_S 0 * dG_sig 0) (dF_sig 0 * dG_S 0)) +
      (sm ^ 2) * (cross (dF_S 1 * dG_sig 1) (dF_sig 1 * dG_S 1)) +
      (-(2 * sz ^ 2 + sp * sm)) * (cross (dF_S 0 * dG_sig 1) (dF_sig 1 * dG_S 0)) +
      (-(2 * sz ^ 2 + sp * sm)) * (cross (dF_S 1 * dG_sig 0) (dF_sig 0 * dG_S 1)) +
      (sp * sigz - sigp * sz) * (cross (dF_sig 0 * dG_sig 2) (dF_sig 2 * dG_sig 0)) +
      (sm * sigz - sigm * sz) * (cross (dF_sig 1 * dG_sig 2) (dF_sig 2 * dG_sig 1)) +
      (sp * sigm - sigp * sm) * (cross (dF_sig 0 * dG_sig 1) (dF_sig 1 * dG_sig 0)) := rfl

/-- Ultra-local equal-space Poisson bracket $\{F, G\}_T$ in Cartesian vector gradients
$(\nabla_S F, \nabla_\Sigma F)$ and $(\nabla_S G, \nabla_\Sigma G)$ (Eq. (3.5)):
$\{S_i, S_j\}_T = 0$, $\{S_i, \Sigma_j\}_T = S_i S_j - c^2 \delta_{ij}$,
$\{\Sigma_i, \Sigma_j\}_T = S_i \Sigma_j - S_j \Sigma_i$. -/
def equalSpaceVecBracket (c : ℂ) (S sig gF_S gF_sig gG_S gG_sig : Fin 3 → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    ((S i * S j - (if i = j then c ^ 2 else 0)) * (gF_S i * gG_sig j - gF_sig j * gG_S i) +
      (S i * sig j - S j * sig i) * (gF_sig i * gG_sig j))

theorem equalSpaceVecBracket_def (c : ℂ) (S sig gF_S gF_sig gG_S gG_sig : Fin 3 → ℂ) :
    equalSpaceVecBracket c S sig gF_S gF_sig gG_S gG_sig =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((S i * S j - (if i = j then c ^ 2 else 0)) * (gF_S i * gG_sig j - gF_sig j * gG_S i) +
          (S i * sig j - S j * sig i) * (gF_sig i * gG_sig j)) := rfl

/-- Conversion from light-cone gradient $(\partial_+, \partial_-, \partial_z)$ to Cartesian
gradient $(\partial_x, \partial_y, \partial_z)$. -/
def lcToCartGrad (d : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![d 0 + d 1, Complex.I * (d 0 - d 1), d 2]

/-- **Equivalence of light-cone and Cartesian equal-space Poisson brackets**
(Eq. (3.3) $\leftrightarrow$ Eq. (3.5)): on the Casimir sphere
$\vec{S} \cdot \vec{S} = c^2$, the light-cone bracket `equalSpaceBracket` and Cartesian bracket
`equalSpaceVecBracket` agree identically for all smooth observables. -/
theorem equalSpaceBracket_eq_vecBracket {c : ℂ} {S : Fin 3 → ℂ} (hS : dotProduct S S = c ^ 2)
    (sig dF_S dF_sig dG_S dG_sig : Fin 3 → ℂ) :
    equalSpaceBracket S sig dF_S dF_sig dG_S dG_sig =
      equalSpaceVecBracket c S sig
        (lcToCartGrad dF_S) (lcToCartGrad dF_sig) (lcToCartGrad dG_S) (lcToCartGrad dG_sig) := by
  have hc2 : c ^ 2 = S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 := by
    rw [← hS, vec3_dotProduct]; ring
  simp only [equalSpaceBracket_def, equalSpaceVecBracket_def, lcToCartGrad, Fin.sum_univ_three,
    spinPlus_def, spinMinus_def, spinZ_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, hc2, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Skew-symmetry of `equalSpaceVecBracket`. -/
theorem equalSpaceVecBracket_antisymm (c : ℂ) (S sig gF_S gF_sig gG_S gG_sig : Fin 3 → ℂ) :
    equalSpaceVecBracket c S sig gF_S gF_sig gG_S gG_sig =
      -equalSpaceVecBracket c S sig gG_S gG_sig gF_S gF_sig := by
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three]
  ring

/-- **First Casimir of $\{\cdot, \cdot\}_T$** (Eq. (3.6)): on the Casimir shell
$\vec{S} \cdot \vec{S} = c^2$, the first Casimir $C_1 = \vec{S} \cdot \vec{S}$ (gradient
$(2\vec{S}, 0)$) Poisson-commutes with every observable. -/
theorem equalSpaceVecBracket_casimir1_left {c : ℂ} {S : Fin 3 → ℂ} (hS : dotProduct S S = c ^ 2)
    (sig gG_S gG_sig : Fin 3 → ℂ) :
    equalSpaceVecBracket c S sig (2 • S) 0 gG_S gG_sig = 0 := by
  have h1 : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 - c ^ 2 = 0 := by
    rw [← hS, vec3_dotProduct]; ring
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, Pi.smul_apply, Pi.zero_apply,
    zero_mul, sub_zero, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  linear_combination 2 * (S 0 * gG_sig 0 + S 1 * gG_sig 1 + S 2 * gG_sig 2) * h1

/-- **Second Casimir of $\{\cdot, \cdot\}_T$** (Eq. (3.4), Eq. (3.6)):
on the Casimir shell $\vec{S} \cdot \vec{S} = c^2$, $\vec{S} \cdot \vec{\Sigma} = 0$, the second
Casimir $\tilde{c} = 2 (\vec{S} \cdot \vec{\Sigma})$ (gradient $(2\vec{\Sigma}, 2\vec{S})$)
Poisson-commutes with every observable. -/
theorem equalSpaceVecBracket_casimir2_left {c : ℂ} {S sig : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hOrth : dotProduct S sig = 0)
    (gG_S gG_sig : Fin 3 → ℂ) :
    equalSpaceVecBracket c S sig (2 • sig) (2 • S) gG_S gG_sig = 0 := by
  have h1 : S 0 ^ 2 + S 1 ^ 2 + S 2 ^ 2 - c ^ 2 = 0 := by
    rw [← hS, vec3_dotProduct]; ring
  have h2 : S 0 * sig 0 + S 1 * sig 1 + S 2 * sig 2 = 0 := by
    rw [← hOrth, vec3_dotProduct]
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, Pi.smul_apply,
    ↓reduceIte, Fin.isValue, Fin.reduceEq]
  linear_combination
    -2 * (S 0 * gG_S 0 + S 1 * gG_S 1 + S 2 * gG_S 2) * h1 +
    2 * (sig 0 * gG_sig 0 + sig 1 * gG_sig 1 + sig 2 * gG_sig 2) * h1

/-- Light-cone $S$-gradient of the $(i, j)$ entry of $V(\lambda)$. -/
def laxVEntryLCGradS (c lam : ℂ) (sig : Fin 3 → ℂ) (i j : Fin 2) : Fin 3 → ℂ :=
  let a := 1 / (2 * lam ^ 2)
  let b := 1 / (2 * c ^ 2 * lam)
  match i, j with
  | 0, 0 => ![-b * spinMinus sig, 0, a - b * spinZ sig]
  | 0, 1 => ![0, a - b * spinZ sig, b * spinMinus sig]
  | 1, 0 => ![a + b * spinZ sig, 0, -b * spinPlus sig]
  | 1, 1 => ![0, -b * spinPlus sig, -(a + b * spinZ sig)]

/-- Light-cone $\Sigma$-gradient of the $(i, j)$ entry of $V(\lambda)$. -/
def laxVEntryLCGradSig (c lam : ℂ) (S : Fin 3 → ℂ) (i j : Fin 2) : Fin 3 → ℂ :=
  let b := 1 / (2 * c ^ 2 * lam)
  match i, j with
  | 0, 0 => ![0, -b * spinPlus S, -b * spinZ S]
  | 0, 1 => ![0, b * spinZ S, -b * spinMinus S]
  | 1, 0 => ![-b * spinZ S, 0, b * spinPlus S]
  | 1, 1 => ![-b * spinMinus S, 0, -b * spinZ S]

/-- Matrix tensor-product Poisson bracket $\{V_a(\lambda), V_b(\mu)\}_T$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$, whose $((i_1, i_2), (j_1, j_2))$ entry is the equal-space
bracket $\{V_{i_1 j_1}(\lambda), V_{i_2 j_2}(\mu)\}_T$. -/
def equalSpaceLaxVBracket (c : ℂ) (S sig : Fin 3 → ℂ) (lam mu : ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦
    equalSpaceBracket S sig
      (laxVEntryLCGradS c lam sig p.1 q.1) (laxVEntryLCGradSig c lam S p.1 q.1)
      (laxVEntryLCGradS c mu sig p.2 q.2) (laxVEntryLCGradSig c mu S p.2 q.2)

theorem equalSpaceLaxVBracket_def (c : ℂ) (S sig : Fin 3 → ℂ) (lam mu : ℂ) :
    equalSpaceLaxVBracket c S sig lam mu =
      Matrix.of fun p q ↦
        equalSpaceBracket S sig
          (laxVEntryLCGradS c lam sig p.1 q.1) (laxVEntryLCGradSig c lam S p.1 q.1)
          (laxVEntryLCGradS c mu sig p.2 q.2) (laxVEntryLCGradSig c mu S p.2 q.2) := rfl

private lemma equalSpaceLaxVBracket_row0_eq {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (h1 : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (h2 : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hsub : lam - mu ≠ 0)
    (i₂ j₁ j₂ : Fin 2) :
    equalSpaceLaxVBracket c S sig lam mu (0, i₂) (j₁, j₂) =
      (yangianR (lam - mu) * (matA (laxV c S sig lam) + matB (laxV c S sig mu)) -
        (matA (laxV c S sig lam) + matB (laxV c S sig mu)) * yangianR (lam - mu))
        (0, i₂) (j₁, j₂) := by
  have hpm1 : spinPlus S * spinMinus S = c ^ 2 - spinZ S ^ 2 := by linear_combination h1
  have hpm2 : spinMinus S * spinPlus S = c ^ 2 - spinZ S ^ 2 := by linear_combination h1
  have hpms1 : spinPlus S * spinMinus sig =
      -(2 * spinZ S * spinZ sig + spinMinus S * spinPlus sig) := by linear_combination h2
  have hpms2 : spinMinus sig * spinPlus S =
      -(2 * spinZ S * spinZ sig + spinMinus S * spinPlus sig) := by linear_combination h2
  fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [equalSpaceLaxVBracket_def, laxVEntryLCGradS, laxVEntryLCGradSig,
      equalSpaceBracket_def, yangianR_apply, laxV_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    field_simp [hc, hlam, hmu, hsub, two_ne_zero] <;>
    (clear hc hlam hmu hsub hpm1 hpm2 hpms1 hpms2; grind)

private lemma equalSpaceLaxVBracket_row1_eq {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (h1 : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (h2 : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hsub : lam - mu ≠ 0)
    (i₂ j₁ j₂ : Fin 2) :
    equalSpaceLaxVBracket c S sig lam mu (1, i₂) (j₁, j₂) =
      (yangianR (lam - mu) * (matA (laxV c S sig lam) + matB (laxV c S sig mu)) -
        (matA (laxV c S sig lam) + matB (laxV c S sig mu)) * yangianR (lam - mu))
        (1, i₂) (j₁, j₂) := by
  have hpm1 : spinPlus S * spinMinus S = c ^ 2 - spinZ S ^ 2 := by linear_combination h1
  have hpm2 : spinMinus S * spinPlus S = c ^ 2 - spinZ S ^ 2 := by linear_combination h1
  have hpms1 : spinPlus S * spinMinus sig =
      -(2 * spinZ S * spinZ sig + spinMinus S * spinPlus sig) := by linear_combination h2
  have hpms2 : spinMinus sig * spinPlus S =
      -(2 * spinZ S * spinZ sig + spinMinus S * spinPlus sig) := by linear_combination h2
  fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [equalSpaceLaxVBracket_def, laxVEntryLCGradS, laxVEntryLCGradSig,
      equalSpaceBracket_def, yangianR_apply, laxV_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    field_simp [hc, hlam, hmu, hsub, two_ne_zero] <;>
    (clear hc hlam hmu hsub hpm1 hpm2 hpms1 hpms2; grind (ringSteps := 500000))

/-- **Dual linear $r$-matrix algebra for $V(\lambda)$** (Eq. (3.2)): on the dual
Casimir shell $\vec{S} \cdot \vec{S} = c^2$, $\vec{S} \cdot \vec{\Sigma} = 0$, the equal-space
bracket $\{V_a(\lambda), V_b(\mu)\}_T$ equals
$[r_{ab}(\lambda - \mu), V_a(\lambda) + V_b(\mu)]$. -/
theorem equalSpaceLaxVBracket_eq_linearR {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hOrth : dotProduct S sig = 0)
    {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hsub : lam - mu ≠ 0) :
    equalSpaceLaxVBracket c S sig lam mu =
      yangianR (lam - mu) * (matA (laxV c S sig lam) + matB (laxV c S sig mu)) -
        (matA (laxV c S sig lam) + matB (laxV c S sig mu)) * yangianR (lam - mu) := by
  have h1 : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2 := by rw [spin_casimir_eq, hS]
  have h2 :
      2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0 := by
    rw [spin_tangentCasimir_eq, hOrth, mul_zero]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁
  · exact equalSpaceLaxVBracket_row0_eq hc h1 h2 hlam hmu hsub i₂ j₁ j₂
  · exact equalSpaceLaxVBracket_row1_eq hc h1 h2 hlam hmu hsub i₂ j₁ j₂

/-- **Dual Hamilton's equations for $S_\sigma$** (Eq. (3.16)): pairing the variational
gradient of $H_T$ with $S_+, S_-, S_z$ under $\{\cdot, \cdot\}_T$ recovers
$S_\sigma' = \Sigma_\sigma$. -/
theorem equalSpaceHamiltonian_eom_S {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (dH_S : Fin 3 → ℂ) :
    let dH_sig : Fin 3 → ℂ :=
      ![(1 / (2 * c ^ 2)) * spinMinus sig,
        (1 / (2 * c ^ 2)) * spinPlus sig,
        (1 / c ^ 2) * spinZ sig]
    equalSpaceBracket S sig dH_S dH_sig ![1, 0, 0] 0 = spinPlus sig ∧
    equalSpaceBracket S sig dH_S dH_sig ![0, 1, 0] 0 = spinMinus sig ∧
    equalSpaceBracket S sig dH_S dH_sig ![0, 0, 1] 0 = spinZ sig := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [equalSpaceBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.zero_apply]
    field_simp [hc2]; linear_combination 2 * spinPlus sig * hS - spinPlus S * hOrth
  · simp only [equalSpaceBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.zero_apply]
    field_simp [hc2]; linear_combination 2 * spinMinus sig * hS - spinMinus S * hOrth
  · simp only [equalSpaceBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.zero_apply]
    field_simp [hc2]; linear_combination 2 * spinZ sig * hS - spinZ S * hOrth

/-- **Dual Hamilton's equations for $\Sigma_\sigma$** (Eq. (3.16) $\implies$
Eq. (3.17)): pairing the variational gradient of $H_T$ with $\Sigma_+, \Sigma_-,
\Sigma_z$ under $\{\cdot, \cdot\}_T$ yields the dual space-evolution equations. -/
theorem equalSpaceHamiltonian_eom_Sigma {c : ℂ} (hc : c ≠ 0) {S sig S_t : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hOrth : 2 * spinZ S * spinZ sig + spinPlus S * spinMinus sig + spinMinus S * spinPlus sig = 0)
    (hcz : c + spinZ S ≠ 0) :
    let dH_S : Fin 3 → ℂ :=
      ![-(spinMinus S_t / (c + spinZ S)) +
          spinMinus S * spinZ S_t / (2 * (c + spinZ S) ^ 2),
        spinPlus S_t / (c + spinZ S) -
          spinPlus S * spinZ S_t / (2 * (c + spinZ S) ^ 2),
        -(spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t) / (2 * (c + spinZ S) ^ 2)]
    let dH_sig : Fin 3 → ℂ :=
      ![(1 / (2 * c ^ 2)) * spinMinus sig,
        (1 / (2 * c ^ 2)) * spinPlus sig,
        (1 / c ^ 2) * spinZ sig]
    equalSpaceBracket S sig dH_S dH_sig 0 ![1, 0, 0] =
      (spinPlus S * spinZ S_t - spinPlus S_t * spinZ S) -
        (1 / c ^ 2) * spinPlus S * (spinPlus sig * spinMinus sig + spinZ sig ^ 2) ∧
    equalSpaceBracket S sig dH_S dH_sig 0 ![0, 1, 0] =
      -(spinMinus S * spinZ S_t - spinMinus S_t * spinZ S) -
        (1 / c ^ 2) * spinMinus S * (spinPlus sig * spinMinus sig + spinZ sig ^ 2) ∧
    equalSpaceBracket S sig dH_S dH_sig 0 ![0, 0, 1] =
      (1 / 2) * (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t) -
        (1 / c ^ 2) * spinZ S * (spinPlus sig * spinMinus sig + spinZ sig ^ 2) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hcz2 : (c + spinZ S) ^ 2 ≠ 0 := pow_ne_zero 2 hcz
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [equalSpaceBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.zero_apply]
    field_simp [hc2, hcz2]
    linear_combination
      (c + spinZ S) ^ 2 * spinPlus sig * hOrth -
        c ^ 2 * spinPlus S * (2 * c + spinZ S) * hSt -
        2 * c ^ 2 * (spinZ S * spinPlus S_t - spinPlus S * spinZ S_t) * hS
  · simp only [equalSpaceBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.zero_apply]
    field_simp [hc2, hcz2]
    linear_combination
      (c + spinZ S) ^ 2 * spinMinus sig * hOrth +
        c ^ 2 * spinMinus S * (2 * c + spinZ S) * hSt +
        2 * c ^ 2 * (spinZ S * spinMinus S_t - spinMinus S * spinZ S_t) * hS
  · simp only [equalSpaceBracket_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Pi.zero_apply]
    field_simp [hc2, hcz2]
    linear_combination
      (c + spinZ S) ^ 2 * spinZ sig * hOrth -
        c ^ 2 * (spinPlus S * spinMinus S_t - spinMinus S * spinPlus S_t) * hS

end EqualSpacePoisson

/-! ### 3. Darboux Canonical Coordinates (Eq. (3.7), Eq. (3.8)) -/

section DarbouxCoordinates

/-- First canonical position coordinate $\psi_1 = S_x^2$ (Eq. (3.7)). -/
def darbouxPsi1 (S : Fin 3 → ℂ) : ℂ := S 0 ^ 2
theorem darbouxPsi1_def (S : Fin 3 → ℂ) : darbouxPsi1 S = S 0 ^ 2 := rfl

/-- First canonical momentum coordinate
$\phi_1 = \frac{1}{2c^2}\left(\frac{\Sigma_z}{S_z} - \frac{\Sigma_x}{S_x}\right)$
(Eq. (3.7)). -/
def darbouxPhi1 (c : ℂ) (S sig : Fin 3 → ℂ) : ℂ :=
  (1 / (2 * c ^ 2)) * (sig 2 / S 2 - sig 0 / S 0)
theorem darbouxPhi1_def (c : ℂ) (S sig : Fin 3 → ℂ) :
    darbouxPhi1 c S sig = (1 / (2 * c ^ 2)) * (sig 2 / S 2 - sig 0 / S 0) := rfl

/-- Second canonical position coordinate $\psi_2 = S_y^2$ (Eq. (3.7)). -/
def darbouxPsi2 (S : Fin 3 → ℂ) : ℂ := S 1 ^ 2
theorem darbouxPsi2_def (S : Fin 3 → ℂ) : darbouxPsi2 S = S 1 ^ 2 := rfl

/-- Second canonical momentum coordinate
$\phi_2 = \frac{1}{2c^2}\left(\frac{\Sigma_z}{S_z} - \frac{\Sigma_y}{S_y}\right)$
(Eq. (3.7)). -/
def darbouxPhi2 (c : ℂ) (S sig : Fin 3 → ℂ) : ℂ :=
  (1 / (2 * c ^ 2)) * (sig 2 / S 2 - sig 1 / S 1)
theorem darbouxPhi2_def (c : ℂ) (S sig : Fin 3 → ℂ) :
    darbouxPhi2 c S sig = (1 / (2 * c ^ 2)) * (sig 2 / S 2 - sig 1 / S 1) := rfl

/-- Gradient $\nabla_S \psi_1 = (2 S_x, 0, 0)$ of the first Darboux coordinate. -/
def gradPsi1 (S : Fin 3 → ℂ) : Fin 3 → ℂ := ![2 * S 0, 0, 0]

/-- Gradient $\nabla_S \psi_2 = (0, 2 S_y, 0)$ of the second Darboux coordinate. -/
def gradPsi2 (S : Fin 3 → ℂ) : Fin 3 → ℂ := ![0, 2 * S 1, 0]

/-- Gradient $\nabla_S \phi_1$ of the first conjugate Darboux momentum. -/
def gradPhi1S (c : ℂ) (S sig : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(1 / (2 * c ^ 2)) * (sig 0 / S 0 ^ 2), 0, -(1 / (2 * c ^ 2)) * (sig 2 / S 2 ^ 2)]

/-- Gradient $\nabla_\Sigma \phi_1$ of the first conjugate Darboux momentum. -/
def gradPhi1Sig (c : ℂ) (S : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-(1 / (2 * c ^ 2)) * (1 / S 0), 0, (1 / (2 * c ^ 2)) * (1 / S 2)]

/-- Gradient $\nabla_S \phi_2$ of the second conjugate Darboux momentum. -/
def gradPhi2S (c : ℂ) (S sig : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![0, (1 / (2 * c ^ 2)) * (sig 1 / S 1 ^ 2), -(1 / (2 * c ^ 2)) * (sig 2 / S 2 ^ 2)]

/-- Gradient $\nabla_\Sigma \phi_2$ of the second conjugate Darboux momentum. -/
def gradPhi2Sig (c : ℂ) (S : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![0, -(1 / (2 * c ^ 2)) * (1 / S 1), (1 / (2 * c ^ 2)) * (1 / S 2)]

/-- $\{\psi_1, \psi_2\}_T = 0$ (Eq. (3.8)). -/
theorem darboux_psi1_psi2_bracket (c : ℂ) (S sig : Fin 3 → ℂ) :
    equalSpaceVecBracket c S sig (gradPsi1 S) 0 (gradPsi2 S) 0 = 0 := by
  simp [equalSpaceVecBracket_def]

/-- $\{\phi_1, \phi_2\}_T = 0$ (Eq. (3.8)). -/
theorem darboux_phi1_phi2_bracket {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hx : S 0 ≠ 0) (hy : S 1 ≠ 0) (hz : S 2 ≠ 0) :
    equalSpaceVecBracket c S sig (gradPhi1S c S sig) (gradPhi1Sig c S)
      (gradPhi2S c S sig) (gradPhi2Sig c S) = 0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    gradPhi1S, gradPhi1Sig, gradPhi2S, gradPhi2Sig, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  field_simp [hc2, hx, hy, hz]
  ring

/-- $\{\psi_1, \phi_1\}_T = 1$ (Eq. (3.8)). -/
theorem darboux_psi1_phi1_bracket {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hx : S 0 ≠ 0) (hz : S 2 ≠ 0) :
    equalSpaceVecBracket c S sig (gradPsi1 S) 0
      (gradPhi1S c S sig) (gradPhi1Sig c S) = 1 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, Pi.zero_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, gradPsi1, gradPhi1S, gradPhi1Sig, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  field_simp [hc2, hx, hz]
  ring

/-- $\{\psi_1, \phi_2\}_T = 0$ (Eq. (3.8)). -/
theorem darboux_psi1_phi2_bracket {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hy : S 1 ≠ 0) (hz : S 2 ≠ 0) :
    equalSpaceVecBracket c S sig (gradPsi1 S) 0 (gradPhi2S c S sig) (gradPhi2Sig c S) = 0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, Pi.zero_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, gradPsi1, gradPhi2S, gradPhi2Sig, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  field_simp [hc2, hy, hz]
  ring

/-- $\{\psi_2, \phi_1\}_T = 0$ (Eq. (3.8)). -/
theorem darboux_psi2_phi1_bracket {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hx : S 0 ≠ 0) (hz : S 2 ≠ 0) :
    equalSpaceVecBracket c S sig (gradPsi2 S) 0 (gradPhi1S c S sig) (gradPhi1Sig c S) = 0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, Pi.zero_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, gradPsi2, gradPhi1S, gradPhi1Sig, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  field_simp [hc2, hx, hz]
  ring

/-- $\{\psi_2, \phi_2\}_T = 1$ (Eq. (3.8)). -/
theorem darboux_psi2_phi2_bracket {c : ℂ} (hc : c ≠ 0) {S sig : Fin 3 → ℂ}
    (hy : S 1 ≠ 0) (hz : S 2 ≠ 0) :
    equalSpaceVecBracket c S sig (gradPsi2 S) 0
      (gradPhi2S c S sig) (gradPhi2Sig c S) = 1 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  simp only [equalSpaceVecBracket_def, Fin.sum_univ_three, Pi.zero_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, gradPsi2, gradPhi2S, gradPhi2Sig, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one]
  field_simp [hc2, hy, hz]
  ring

end DarbouxCoordinates

end

end Papers.arxiv_1811_08770
