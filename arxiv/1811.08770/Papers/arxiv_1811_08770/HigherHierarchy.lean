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
public import Papers.arxiv_1811_08770.PeriodicHierarchy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Order Dual System, Early Hierarchy Commutativity, and Space-Time Swap

Formalization of Subsection 3.3 and Section 4
of Iain Findlay, *A Dual Construction of the Isotropic Landau-Lifshitz Model*, `arXiv:1811.08770v2`
(Physica D 398, 13-22 (2019)) under standard Lean axioms.

## Main declarations

- Order-$\mu^2$ dual Lax matrix (Eq. (3.22)): `higherLaxU2`, `stsDualU2_to_higherLaxU2`,
  `hasDerivAt_higherLaxU2`.
- Higher dual space-evolution equations (Eq. (3.23), Eq. (3.24),
  Eq. (3.25)): `SatisfiesHigherU2Components`, `SatisfiesHigherU2Vec`,
  `higherU2_eom_vec_iff_components`.
- Zero-curvature equivalence (Eq. (3.22), Eq. (3.25)):
  `higherU2ZCCExpr`, `higherU2_zeroCurvature_eq`, `higherU2_zeroCurvature_of_eom`,
  `higherU2_zeroCurvature_iff_eom`, `higherU2_zeroCurvature_iff_components`,
  `higherU2_zeroCurvature_iff_eom_pde`.
- Base Lax pair and early ($n < 3$) dual hierarchy commutativity (Eq. (3.26),
  Eq. (3.27), Eq. (3.28), Eq. (3.29)):
  `baseLaxU`, `baseLaxV`, `baseLax_zeroCurvature_iff`, `baseDualU0`, `baseDualU1`, `baseDualU2`,
  `baseDualU0_eq`, `baseDualU1_eq`, `baseDualU2_eq`, `baseDualU0_to_baseLaxU`,
  `baseDualU1_to_commLaxV1`, `baseDualU2_to_commLaxU2`, `baseDualU2_source_coeff_discrepancy`,
  `commLaxU2`, `commLaxV1`, `commLaxU2_eq_higherLaxU2_of_pp`, `hasDerivAt_commLax_pp`,
  `commLaxZCCExpr`, `commLax_zeroCurvature_iff`.
- Space-time coordinate swap (Section 4, Eq. (4.1),
  Eq. (4.2)):
  `SatisfiesTimeEvoHigherVec`, `SatisfiesDualEoMVec`, `SatisfiesTimeEvoDualVec`,
  `timeEvoHigher_iff_dualSwap`, `timeEvoHigher_pde_iff_dualSwap`,
  `timeEvoDual_iff_dualSwap`, `timeEvoDual_pde_iff_dualSwap`.

## Implementation notes

In `arXiv:1811.08770v2`, Eq. (3.27) prints $-\frac{1}{8c^5\lambda}(\dot{S})^2 S$ in
$\mathbb{U}^{(2)}$ instead of $-\frac{3}{8c^5\lambda}(\dot{S})^2 S$ (the space-time swap of
Eq. (2.17), which yields the $+\frac{3}{4c^4\lambda} P^2 S$ term in Eq. (3.28) upon rescaling
by $-2c$). `baseDualU2` uses $-\frac{3}{8c^5\lambda}$, proved via `baseDualU2_eq` and
`baseDualU2_to_commLaxU2` and contrasted against the printed coefficient in
`baseDualU2_source_coeff_discrepancy`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_1811_08770

noncomputable section

private lemma fin2_mat_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma fin3_ext {u v : Fin 3 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma hasDerivAt_matrix_add {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' B' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s + B s) (A' + B') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hA hB ⊢; exact fun i j ↦ (hA i j).add (hB i j)

private lemma hasDerivAt_matrix_sub {n : ℕ} {A B : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' B' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s - B s) (A' - B') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hA hB ⊢; exact fun i j ↦ (hA i j).sub (hB i j)

private lemma hasDerivAt_matrix_const_smul {n : ℕ} (c : ℂ) {A : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {A' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s ↦ c • A s) (c • A') t := by
  rw [hasDerivAt_matrix_iff_entrywise] at hA ⊢; exact fun i j ↦ (hA i j).const_mul c

private lemma matrix_deriv_of_hasDerivAt {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℂ} {A' : Matrix (Fin m) (Fin n) ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) : deriv A t = A' := by
  simpa [deriv] using
    congrArg (fun L : ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℂ ↦ L 1) hA.hasFDerivAt.fderiv

/-! ### 1. Order-$\mu^2$ Dual Lax Matrix $U_2$ (Eq. (3.22)) -/

section HigherLaxU2

/-- Spatial Lax matrix $U_2(\lambda) = \frac{1}{2\lambda^3} S - \frac{1}{2c^2 \lambda^2} \Sigma S
- \frac{1}{2c^2 \lambda} \dot{S} S + \frac{1}{4c^4 \lambda} \Sigma^2 S$ (Eq. (3.22)). -/
def higherLaxU2 (c : ℂ) (S S_t sig : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (2 * lam ^ 3)) • spinMat S - (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat sig * spinMat S) -
    (1 / (2 * c ^ 2 * lam)) • (spinMat S_t * spinMat S) +
    (1 / (4 * c ^ 4 * lam)) • ((spinMat sig * spinMat sig) * spinMat S)

theorem higherLaxU2_def (c : ℂ) (S S_t sig : Fin 3 → ℂ) (lam : ℂ) :
    higherLaxU2 c S S_t sig lam =
      (1 / (2 * lam ^ 3)) • spinMat S - (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat sig * spinMat S) -
        (1 / (2 * c ^ 2 * lam)) • (spinMat S_t * spinMat S) +
        (1 / (4 * c ^ 4 * lam)) • ((spinMat sig * spinMat sig) * spinMat S) := rfl

@[simp, grind =] theorem higherLaxU2_apply (c : ℂ) (S S_t sig : Fin 3 → ℂ) (lam : ℂ)
    (i j : Fin 2) :
    higherLaxU2 c S S_t sig lam i j =
      (1 / (2 * lam ^ 3)) * spinMat S i j -
        (1 / (2 * c ^ 2 * lam ^ 2)) * (spinMat sig * spinMat S) i j -
        (1 / (2 * c ^ 2 * lam)) * (spinMat S_t * spinMat S) i j +
        (1 / (4 * c ^ 4 * lam)) * ((spinMat sig * spinMat sig) * spinMat S) i j := rfl

private lemma stsDualU2_eq_def (c : ℂ) (S S_t sig : Fin 3 → ℂ) (lam : ℂ) :
    stsDualU2 c S S_t sig lam =
      -(1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 / (4 * c * lam ^ 3)) • spinMat S +
        (1 / (4 * c ^ 3 * lam ^ 2)) • (spinMat sig * spinMat S) +
        (1 / (4 * c ^ 3 * lam)) • (spinMat S_t * spinMat S) -
        (1 / (8 * c ^ 5 * lam)) • ((spinMat sig * spinMat sig) * spinMat S) := rfl

/-- Recovering $U_2 = -2c(\mathbb{U}^{(2)} + \frac{1}{4\lambda^3} I)$ from the order-$\mu^2$
dual STS coefficient (Eq. (3.22)). -/
theorem stsDualU2_to_higherLaxU2 {c : ℂ} (hc : c ≠ 0) (S S_t sig : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (stsDualU2 c S S_t sig lam +
      (1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      higherLaxU2 c S S_t sig lam := by
  have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc
  rw [stsDualU2_eq_def]
  apply fin2_mat_ext <;>
    (simp only [higherLaxU2_apply, Matrix.add_apply, Matrix.sub_apply,
       Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two];
     field_simp [hc5]; ring)

/-- Time derivative of $s \mapsto U_2(c, S(s), \dot{S}(s), \Sigma(s), \lambda)$. -/
theorem hasDerivAt_higherLaxU2 (c lam : ℂ) {S S_t sig : ℝ → Fin 3 → ℂ}
    {S' S_tt sig' : Fin 3 → ℂ} {t : ℝ}
    (hS : HasDerivAt S S' t) (hSt : HasDerivAt S_t S_tt t) (hsig : HasDerivAt sig sig' t) :
    HasDerivAt (fun s ↦ higherLaxU2 c (S s) (S_t s) (sig s) lam)
      ((1 / (2 * lam ^ 3)) • spinMat S' -
        (1 / (2 * c ^ 2 * lam ^ 2)) •
          (spinMat sig' * spinMat (S t) + spinMat (sig t) * spinMat S') -
        (1 / (2 * c ^ 2 * lam)) • (spinMat S_tt * spinMat (S t) + spinMat (S_t t) * spinMat S') +
        (1 / (4 * c ^ 4 * lam)) •
          ((spinMat sig' * spinMat (sig t) + spinMat (sig t) * spinMat sig') * spinMat (S t) +
            (spinMat (sig t) * spinMat (sig t)) * spinMat S')) t := by
  have h1 := hasDerivAt_matrix_const_smul (1 / (2 * lam ^ 3)) (hasDerivAt_spinMat hS)
  have h2 := hasDerivAt_matrix_const_smul (1 / (2 * c ^ 2 * lam ^ 2))
    (hasDerivAt_matrix_mul (hasDerivAt_spinMat hsig) (hasDerivAt_spinMat hS))
  have h3 := hasDerivAt_matrix_const_smul (1 / (2 * c ^ 2 * lam))
    (hasDerivAt_matrix_mul (hasDerivAt_spinMat hSt) (hasDerivAt_spinMat hS))
  have h4 := hasDerivAt_matrix_const_smul (1 / (4 * c ^ 4 * lam))
    (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul (hasDerivAt_spinMat hsig) (hasDerivAt_spinMat hsig))
      (hasDerivAt_spinMat hS))
  exact hasDerivAt_matrix_add (hasDerivAt_matrix_sub (hasDerivAt_matrix_sub h1 h2) h3) h4

end HigherLaxU2

/-! ### 2. Component and Vector Equations (Eq. (3.23)–Eq. (3.25)) -/

section HigherEoMs

/-- Component space-evolution equations for $(S_\pm, S_z)$ and $(\Sigma_\pm, \Sigma_z)$
in the order-$\mu^2$ dual system (Eq. (3.23), Eq. (3.24)). -/
def SatisfiesHigherU2Components (c : ℂ) (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) : Prop :=
  spinPlus S_x = (1 / c ^ 2) * (spinPlus S * spinZ sig_t - spinZ S * spinPlus sig_t) +
      (1 / (2 * c ^ 4)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) * spinPlus sig ∧
    spinMinus S_x = (1 / c ^ 2) * (spinZ S * spinMinus sig_t - spinMinus S * spinZ sig_t) +
      (1 / (2 * c ^ 4)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) * spinMinus sig ∧
    spinZ S_x = (1 / (2 * c ^ 2)) * (spinMinus S * spinPlus sig_t - spinPlus S * spinMinus sig_t) +
      (1 / (2 * c ^ 4)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) * spinZ sig ∧
    spinPlus sig_x = (1 / c ^ 2) * (spinPlus sig * spinZ sig_t - spinPlus sig_t * spinZ sig) +
      spinPlus S_tt + spinPlus S *
        ((1 / c ^ 2) * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) -
          (1 / (2 * c ^ 6)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) ^ 2) +
      (1 / (2 * c ^ 4)) *
        (spinZ sig ^ 2 * (spinPlus S_t * spinZ S - spinPlus S * spinZ S_t) +
          spinPlus sig ^ 2 * (spinMinus S_t * spinZ S - spinMinus S * spinZ S_t) +
          spinPlus sig * spinZ sig * (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t)) ∧
    spinMinus sig_x = (1 / c ^ 2) * (spinMinus sig_t * spinZ sig - spinMinus sig * spinZ sig_t) +
      spinMinus S_tt + spinMinus S *
        ((1 / c ^ 2) * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) -
          (1 / (2 * c ^ 6)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) ^ 2) +
      (1 / (2 * c ^ 4)) *
        (spinZ sig ^ 2 * (spinMinus S * spinZ S_t - spinMinus S_t * spinZ S) +
          spinMinus sig ^ 2 * (spinPlus S * spinZ S_t - spinPlus S_t * spinZ S) +
          spinMinus sig * spinZ sig * (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t)) ∧
    spinZ sig_x =
      (1 / (2 * c ^ 2)) * (spinPlus sig_t * spinMinus sig - spinPlus sig * spinMinus sig_t) +
      spinZ S_tt + spinZ S *
        ((1 / c ^ 2) * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) -
          (1 / (2 * c ^ 6)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) ^ 2) +
      (1 / (2 * c ^ 4)) *
        (spinMinus sig * spinZ sig * (spinPlus S * spinZ S_t - spinPlus S_t * spinZ S) +
          spinPlus sig * spinZ sig * (spinMinus S_t * spinZ S - spinMinus S * spinZ S_t) +
          (1 / 2) * (spinZ sig ^ 2 - spinPlus sig * spinMinus sig) *
            (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t))

theorem satisfiesHigherU2Components_def (c : ℂ) (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) :
    SatisfiesHigherU2Components c S S_x S_t S_tt sig sig_x sig_t ↔
      spinPlus S_x = (1 / c ^ 2) * (spinPlus S * spinZ sig_t - spinZ S * spinPlus sig_t) +
          (1 / (2 * c ^ 4)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) * spinPlus sig ∧
        spinMinus S_x = (1 / c ^ 2) * (spinZ S * spinMinus sig_t - spinMinus S * spinZ sig_t) +
          (1 / (2 * c ^ 4)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) * spinMinus sig ∧
        spinZ S_x =
          (1 / (2 * c ^ 2)) * (spinMinus S * spinPlus sig_t - spinPlus S * spinMinus sig_t) +
          (1 / (2 * c ^ 4)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) * spinZ sig ∧
        spinPlus sig_x = (1 / c ^ 2) * (spinPlus sig * spinZ sig_t - spinPlus sig_t * spinZ sig) +
          spinPlus S_tt + spinPlus S *
            ((1 / c ^ 2) * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) -
              (1 / (2 * c ^ 6)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) ^ 2) +
          (1 / (2 * c ^ 4)) *
            (spinZ sig ^ 2 * (spinPlus S_t * spinZ S - spinPlus S * spinZ S_t) +
              spinPlus sig ^ 2 * (spinMinus S_t * spinZ S - spinMinus S * spinZ S_t) +
              spinPlus sig * spinZ sig *
                (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t)) ∧
        spinMinus sig_x =
          (1 / c ^ 2) * (spinMinus sig_t * spinZ sig - spinMinus sig * spinZ sig_t) +
          spinMinus S_tt + spinMinus S *
            ((1 / c ^ 2) * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) -
              (1 / (2 * c ^ 6)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) ^ 2) +
          (1 / (2 * c ^ 4)) *
            (spinZ sig ^ 2 * (spinMinus S * spinZ S_t - spinMinus S_t * spinZ S) +
              spinMinus sig ^ 2 * (spinPlus S * spinZ S_t - spinPlus S_t * spinZ S) +
              spinMinus sig * spinZ sig *
                (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t)) ∧
        spinZ sig_x =
          (1 / (2 * c ^ 2)) * (spinPlus sig_t * spinMinus sig - spinPlus sig * spinMinus sig_t) +
          spinZ S_tt + spinZ S *
            ((1 / c ^ 2) * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) -
              (1 / (2 * c ^ 6)) * (spinZ sig ^ 2 + spinPlus sig * spinMinus sig) ^ 2) +
          (1 / (2 * c ^ 4)) *
            (spinMinus sig * spinZ sig * (spinPlus S * spinZ S_t - spinPlus S_t * spinZ S) +
              spinPlus sig * spinZ sig * (spinMinus S_t * spinZ S - spinMinus S * spinZ S_t) +
              (1 / 2) * (spinZ sig ^ 2 - spinPlus sig * spinMinus sig) *
                (spinPlus S_t * spinMinus S - spinPlus S * spinMinus S_t)) := Iff.rfl

/-- Vector space-evolution equations for $(\vec{S}, \vec{\Sigma})$ in the order-$\mu^2$
dual system (Eq. (3.25)). -/
def SatisfiesHigherU2Vec (c : ℂ) (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) : Prop :=
  S_x = (Complex.I / c ^ 2) • crossProduct S sig_t +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig ∧
    sig_x = (Complex.I / c ^ 2) • crossProduct sig sig_t -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
      (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig

theorem satisfiesHigherU2Vec_def (c : ℂ) (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) :
    SatisfiesHigherU2Vec c S S_x S_t S_tt sig sig_x sig_t ↔
      S_x = (Complex.I / c ^ 2) • crossProduct S sig_t +
          ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig ∧
        sig_x = (Complex.I / c ^ 2) • crossProduct sig sig_t -
          ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
          (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
          ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig := Iff.rfl

private lemma spin_eq_iff_pmz (u v : Fin 3 → ℂ) :
    u = v ↔ spinPlus u = spinPlus v ∧ spinMinus u = spinMinus v ∧ spinZ u = spinZ v :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨hp, hm, hz⟩ ↦ spin_ext hp hm hz⟩

/-- **Vector and component EoM equivalence for the order-$\mu^2$ dual system**
(Eq. (3.25) $\leftrightarrow$ Eq. (3.23), Eq. (3.24)). -/
theorem higherU2_eom_vec_iff_components {c : ℂ} (hc : c ≠ 0)
    (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) :
    SatisfiesHigherU2Vec c S S_x S_t S_tt sig sig_x sig_t ↔
      SatisfiesHigherU2Components c S S_x S_t S_tt sig sig_x sig_t := by
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = Complex.I ^ 4 * Complex.I := by ring
      _ = Complex.I := by rw [Complex.I_pow_four, one_mul]
  rw [satisfiesHigherU2Vec_def, satisfiesHigherU2Components_def, spin_eq_iff_pmz S_x,
    spin_eq_iff_pmz sig_x, and_assoc, and_assoc]
  have h1 : ∀ (a b c : ℂ), b = c → (a = b ↔ a = c) := fun _ _ _ h ↦ h ▸ Iff.rfl
  refine and_congr (h1 _ _ _ ?_) (and_congr (h1 _ _ _ ?_) (and_congr (h1 _ _ _ ?_)
    (and_congr (h1 _ _ _ ?_) (and_congr (h1 _ _ _ ?_) ?_))))
  on_goal 6 =>
    simp only [spinPlus_def, spinMinus_def, spinZ_def, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, cross_apply, vec3_dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hc6]
    ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]
    constructor
    · intro h; have h' := congrArg (2 * ·) h; ring_nf at h' ⊢; exact h'
    · intro h; have h' := congrArg ((1 / 2 : ℂ) * ·) h; ring_nf at h' ⊢; exact h'
  all_goals
    simp only [spinPlus_def, spinMinus_def, spinZ_def, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, cross_apply, vec3_dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hc6]
    ring_nf; simp only [Complex.I_sq, Complex.I_pow_three, Complex.I_pow_four]; try rw [hI5]
    ring

end HigherEoMs

/-! ### 3. Zero-Curvature Theorem for $(U_2, V)$ (Eq. (3.22), Eq. (3.25)) -/

section HigherZeroCurvature

/-- Algebraic zero-curvature residual $\dot{U}_2 - V' + [U_2, V]$ for the order-$\mu^2$
dual Lax pair (Eq. (3.22)). -/
def higherU2ZCCExpr (c lam : ℂ) (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (2 * lam ^ 3)) • spinMat S_t -
      (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat sig_t * spinMat S + spinMat sig * spinMat S_t) -
      (1 / (2 * c ^ 2 * lam)) • (spinMat S_tt * spinMat S + spinMat S_t * spinMat S_t) +
      (1 / (4 * c ^ 4 * lam)) •
        ((spinMat sig_t * spinMat sig + spinMat sig * spinMat sig_t) * spinMat S +
          (spinMat sig * spinMat sig) * spinMat S_t)) -
    ((1 / (2 * lam ^ 2)) • spinMat S_x -
      (1 / (2 * c ^ 2 * lam)) • (spinMat sig_x * spinMat S + spinMat sig * spinMat S_x)) +
    matComm (higherLaxU2 c S S_t sig lam) (laxV c S sig lam)

theorem higherU2ZCCExpr_def (c lam : ℂ) (S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ) :
    higherU2ZCCExpr c lam S S_x S_t S_tt sig sig_x sig_t =
      ((1 / (2 * lam ^ 3)) • spinMat S_t -
          (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat sig_t * spinMat S + spinMat sig * spinMat S_t) -
          (1 / (2 * c ^ 2 * lam)) • (spinMat S_tt * spinMat S + spinMat S_t * spinMat S_t) +
          (1 / (4 * c ^ 4 * lam)) •
            ((spinMat sig_t * spinMat sig + spinMat sig * spinMat sig_t) * spinMat S +
              (spinMat sig * spinMat sig) * spinMat S_t)) -
        ((1 / (2 * lam ^ 2)) • spinMat S_x -
          (1 / (2 * c ^ 2 * lam)) • (spinMat sig_x * spinMat S + spinMat sig * spinMat S_x)) +
        matComm (higherLaxU2 c S S_t sig lam) (laxV c S sig lam) := rfl

private lemma higherU2_D1_scalar_eq {c : ℂ} (hc : c ≠ 0)
    {S S_t S_tt sig sig_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0)
    (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0) :
    let rS := (Complex.I / c ^ 2) • crossProduct S sig_t +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig;
    let rSig := (Complex.I / c ^ 2) • crossProduct sig sig_t -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
      (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig;
    dotProduct rSig S + dotProduct sig rS = 0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  dsimp only
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    cross_apply, vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at hS hsig hStt ⊢
  have hS_dot :
      (((S_t 0 * S_t 0 + S_t 1 * S_t 1 + S_t 2 * S_t 2) / c ^ 2 -
        (sig 0 * sig 0 + sig 1 * sig 1 + sig 2 * sig 2) ^ 2 / (2 * c ^ 6)) * S 0) * S 0 +
      (((S_t 0 * S_t 0 + S_t 1 * S_t 1 + S_t 2 * S_t 2) / c ^ 2 -
        (sig 0 * sig 0 + sig 1 * sig 1 + sig 2 * sig 2) ^ 2 / (2 * c ^ 6)) * S 1) * S 1 +
      (((S_t 0 * S_t 0 + S_t 1 * S_t 1 + S_t 2 * S_t 2) / c ^ 2 -
        (sig 0 * sig 0 + sig 1 * sig 1 + sig 2 * sig 2) ^ 2 / (2 * c ^ 6)) * S 2) * S 2 =
      (S_t 0 * S_t 0 + S_t 1 * S_t 1 + S_t 2 * S_t 2) -
        (sig 0 * sig 0 + sig 1 * sig 1 + sig 2 * sig 2) ^ 2 / (2 * c ^ 4) := by
    calc
      _ = ((S_t 0 * S_t 0 + S_t 1 * S_t 1 + S_t 2 * S_t 2) / c ^ 2 -
            (sig 0 * sig 0 + sig 1 * sig 1 + sig 2 * sig 2) ^ 2 / (2 * c ^ 6)) *
            (S 0 * S 0 + S 1 * S 1 + S 2 * S 2) := by ring
      _ = ((S_t 0 * S_t 0 + S_t 1 * S_t 1 + S_t 2 * S_t 2) / c ^ 2 -
            (sig 0 * sig 0 + sig 1 * sig 1 + sig 2 * sig 2) ^ 2 / (2 * c ^ 6)) * c ^ 2 := by
            rw [hS]
      _ = _ := by field_simp [hc2, hc4]
  field_simp [hc4] at hS_dot ⊢
  ring_nf at hS hsig hStt hS_dot ⊢
  linear_combination
    2 * c ^ 6 * hStt +
    (2 * c ^ 2 * Complex.I * (sig 0 * (S 1 * S_t 2 - S 2 * S_t 1) +
      sig 1 * (S 2 * S_t 0 - S 0 * S_t 2) + sig 2 * (S 0 * S_t 1 - S 1 * S_t 0))) * hsig +
    hS_dot

private lemma cross_triple_ortho_id {c : ℂ} {S sig S_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0) (hSt : dotProduct S S_t = 0) :
    (dotProduct sig (crossProduct S S_t)) • crossProduct sig S +
      (c ^ 2 * dotProduct S_t sig) • sig = (c ^ 2 * dotProduct sig sig) • S_t := by
  apply fin3_ext <;>
    (simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply, vec3_dotProduct,
       cons_val_zero, cons_val_one, cons_val_two, Matrix.vecHead, Matrix.vecTail,
       Function.comp_apply, Fin.succ_zero_eq_one] at hS hsig hSt ⊢;
     rw [← hS];
     clear c hS)
  · linear_combination
      ((S_t 1 * sig 0 - S_t 0 * sig 1) * S 1 + (S_t 2 * sig 0 - S_t 0 * sig 2) * S 2 +
        S_t 0 * sig 0 * S 0 + S 0 * (S_t 1 * sig 1 + S_t 2 * sig 2)) * hsig -
      (sig 0 ^ 2 + sig 1 ^ 2 + sig 2 ^ 2) * S 0 * hSt
  · linear_combination
      ((S_t 2 * sig 1 - S_t 1 * sig 2) * S 2 + (S_t 0 * sig 1 - S_t 1 * sig 0) * S 0 +
        S_t 1 * sig 1 * S 1 + S 1 * (S_t 2 * sig 2 + S_t 0 * sig 0)) * hsig -
      (sig 0 ^ 2 + sig 1 ^ 2 + sig 2 ^ 2) * S 1 * hSt
  · linear_combination
      ((S_t 0 * sig 2 - S_t 2 * sig 0) * S 0 + (S_t 1 * sig 2 - S_t 2 * sig 1) * S 1 +
        S_t 2 * sig 2 * S 2 + S 2 * (S_t 0 * sig 0 + S_t 1 * sig 1)) * hsig -
      (sig 0 ^ 2 + sig 1 ^ 2 + sig 2 ^ 2) * S 2 * hSt

private lemma cross_cross_left (u v w : Fin 3 → ℂ) :
    crossProduct (crossProduct u v) w = (dotProduct u w) • v - (dotProduct v w) • u := by
  apply fin3_ext <;>
    (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_apply, vec3_dotProduct,
       cons_val_zero, cons_val_one, cons_val_two, Matrix.vecHead, Matrix.vecTail,
       Function.comp_apply, Fin.succ_zero_eq_one];
     ring)

private lemma cross_cross_right (u v w : Fin 3 → ℂ) :
    crossProduct u (crossProduct v w) = (dotProduct u w) • v - (dotProduct u v) • w := by
  apply fin3_ext <;>
    (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cross_apply, vec3_dotProduct,
       cons_val_zero, cons_val_one, cons_val_two, Matrix.vecHead, Matrix.vecTail,
       Function.comp_apply, Fin.succ_zero_eq_one];
     ring)

private lemma higherU2_D1_vec_eq {c : ℂ} (hc : c ≠ 0)
    {S S_t S_tt sig sig_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0) (hSt : dotProduct S S_t = 0)
    (hsigt : dotProduct S sig_t + dotProduct S_t sig = 0) :
    let rS := (Complex.I / c ^ 2) • crossProduct S sig_t +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig;
    let rSig := (Complex.I / c ^ 2) • crossProduct sig sig_t -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
      (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig;
    (1 / (2 * c ^ 2)) • (Complex.I • crossProduct S S_tt) +
      (1 / (4 * c ^ 4)) • ((2 * dotProduct sig_t sig) • S + (dotProduct sig sig) • S_t) +
      (1 / (2 * c ^ 2)) • (Complex.I • crossProduct rSig S + Complex.I • crossProduct sig rS) =
      0 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have htriple := @cross_triple_ortho_id c S sig S_t hS hsig hSt
  have hsigS : dotProduct sig S = 0 := by rw [dotProduct_comm]; exact hsig
  have hStS : dotProduct S_t S = 0 := by rw [dotProduct_comm]; exact hSt
  have hsigt_S : dotProduct sig_t S = -dotProduct S_t sig := by
    rw [dotProduct_comm sig_t S]; linear_combination hsigt
  have h1 :
      Complex.I • crossProduct sig
          ((Complex.I / c ^ 2) • crossProduct S sig_t +
            ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig) =
        -((1 / c ^ 2) * dotProduct sig_t sig) • S := by
    simp only [map_add, map_smul, cross_self, smul_zero, add_zero, cross_cross_right, hsigS,
      zero_smul, sub_zero, smul_smul, dotProduct_comm sig sig_t]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      Complex.I * (Complex.I / c ^ 2 * dotProduct sig_t sig) * S i
          = Complex.I ^ 2 * (1 / c ^ 2 * dotProduct sig_t sig) * S i := by ring
      _ = -(1 / c ^ 2 * dotProduct sig_t sig) * S i := by rw [Complex.I_sq]; ring
  have h2 :
      Complex.I • crossProduct
          ((Complex.I / c ^ 2) • crossProduct sig sig_t -
            ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
            (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
            ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig) S =
        -((1 / c ^ 2) * dotProduct S_t sig) • sig +
          ((1 / (2 * c ^ 2)) * dotProduct sig sig) • S_t -
          Complex.I • crossProduct S S_tt -
          ((1 / c ^ 4) * dotProduct sig (crossProduct S S_t)) • crossProduct sig S := by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, cross_self, smul_zero, add_zero, cross_cross_left, hsigS, hStS, hS,
      hsigt_S, zero_smul, sub_zero, smul_add, smul_sub, smul_smul]
    rw [← cross_anticomm S S_tt]
    ext i
    simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [hc2, hc4]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have h3 :
      (dotProduct sig (crossProduct S S_t)) • crossProduct sig S =
        (c ^ 2 * dotProduct sig sig) • S_t - (c ^ 2 * dotProduct S_t sig) • sig :=
    eq_sub_of_add_eq htriple
  dsimp only
  rw [h1, h2]
  ext i
  have h3i := congrFun h3 i
  simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h3i ⊢
  field_simp [hc2, hc4]
  linear_combination -8 * h3i

/-- Explicit algebraic decomposition of $\dot{U}_2 - V' + [U_2, V]$ on the Casimir shell. -/
theorem higherU2_zeroCurvature_eq {c : ℂ} (hc : c ≠ 0) (lam : ℂ)
    {S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0) (hSt : dotProduct S S_t = 0)
    (hsigt : dotProduct S sig_t + dotProduct S_t sig = 0)
    (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0) :
    let eS := S_x - ((Complex.I / c ^ 2) • crossProduct S sig_t +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig);
    let eSig := sig_x - ((Complex.I / c ^ 2) • crossProduct sig sig_t -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
      (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig);
    higherU2ZCCExpr c lam S S_x S_t S_tt sig sig_x sig_t =
      -(1 / (2 * lam ^ 2)) • spinMat eS +
        (1 / (2 * c ^ 2 * lam)) • (spinMat eSig * spinMat S + spinMat sig * spinMat eS) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero 6 hc
  dsimp only
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp [higherU2ZCCExpr_def, higherLaxU2_def, laxV_def]
  · set eS := S_x - ((Complex.I / c ^ 2) • crossProduct S sig_t +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig)
    set eSig := sig_x - ((Complex.I / c ^ 2) • crossProduct sig sig_t -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
      (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig)
    set D3 := (1 / 2 : ℂ) • spinMat S_t +
      matComm (-(1 / (2 * c ^ 2)) • (spinMat S_t * spinMat S) +
        (1 / (4 * c ^ 4)) • ((spinMat sig * spinMat sig) * spinMat S)) ((1 / 2 : ℂ) • spinMat S)
    set D2 := -(1 / (2 * c ^ 2)) • (spinMat sig_t * spinMat S + spinMat sig * spinMat S_t) -
      (1 / 2 : ℂ) • spinMat S_x +
      matComm (-(1 / (2 * c ^ 2)) • (spinMat S_t * spinMat S) +
        (1 / (4 * c ^ 4)) • ((spinMat sig * spinMat sig) * spinMat S))
        (-(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S))
    set D1 := -(1 / (2 * c ^ 2)) • (spinMat S_tt * spinMat S + spinMat S_t * spinMat S_t) +
      (1 / (4 * c ^ 4)) •
        ((spinMat sig_t * spinMat sig + spinMat sig * spinMat sig_t) * spinMat S +
          (spinMat sig * spinMat sig) * spinMat S_t) +
      (1 / (2 * c ^ 2)) • (spinMat sig_x * spinMat S + spinMat sig * spinMat S_x)
    have hS_sq : spinMat S * spinMat S = (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [spinMat_sq, hS]
    have hanti_St : spinMat S_t * spinMat S = -(spinMat S * spinMat S_t) := by
      have ha := spinMat_anticomm S_t S
      rw [dotProduct_comm, hSt, mul_zero, zero_smul] at ha
      exact eq_neg_of_add_eq_zero_left ha
    have hanti_sig : spinMat sig * spinMat S = -(spinMat S * spinMat sig) := by
      have ha := spinMat_anticomm sig S
      rw [dotProduct_comm, hsig, mul_zero, zero_smul] at ha
      exact eq_neg_of_add_eq_zero_left ha
    have hdecomp : higherU2ZCCExpr c lam S S_x S_t S_tt sig sig_x sig_t =
        (1 / lam ^ 3) • D3 + (1 / lam ^ 2) • D2 + (1 / lam) • D1 := by
      apply fin2_mat_ext <;>
        (simp only [D3, D2, D1, higherU2ZCCExpr_def, higherLaxU2_def, laxV_def, matComm_def,
           Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
           Matrix.mul_apply, Fin.sum_univ_two];
         field_simp [hc6, hlam]; ring)
    have hD3 : D3 = 0 := by
      have hcomm1 : (spinMat S_t * spinMat S) * spinMat S - spinMat S * (spinMat S_t * spinMat S) =
          (2 * c ^ 2) • spinMat S_t := by
        have hL : (spinMat S_t * spinMat S) * spinMat S = (c ^ 2) • spinMat S_t := by
          rw [mul_assoc, hS_sq, mul_smul_comm, mul_one]
        have hR : spinMat S * (spinMat S_t * spinMat S) = -((c ^ 2) • spinMat S_t) := by
          rw [hanti_St, Matrix.mul_neg, ← mul_assoc, hS_sq, smul_mul_assoc, one_mul]
        rw [hL, hR]; module
      have hD3_red :
          D3 = ((1 / 2 : ℂ) + -(1 / (2 * c ^ 2)) * (1 / 2 : ℂ) * (2 * c ^ 2)) • spinMat S_t := by
        dsimp only [D3]
        rw [matComm_def, spinMat_sq sig, smul_mul_assoc, one_mul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        calc
          (1 / 2 : ℂ) • spinMat S_t +
              ((1 / 2 : ℂ) •
                  (-(1 / (2 * c ^ 2)) • ((spinMat S_t * spinMat S) * spinMat S) +
                    (1 / (4 * c ^ 4) * dotProduct sig sig) • (spinMat S * spinMat S)) -
                ((-(1 / (2 * c ^ 2)) * (1 / 2 : ℂ)) • (spinMat S * (spinMat S_t * spinMat S)) +
                  (1 / (4 * c ^ 4) * dotProduct sig sig * (1 / 2 : ℂ)) • (spinMat S * spinMat S)))
              = (1 / 2 : ℂ) • spinMat S_t +
                  (-(1 / (2 * c ^ 2)) * (1 / 2 : ℂ)) •
                    ((spinMat S_t * spinMat S) * spinMat S -
                      spinMat S * (spinMat S_t * spinMat S)) := by
                simp only [smul_add, smul_smul]
                rw [show (1 / 2 : ℂ) * -(1 / (2 * c ^ 2)) = -(1 / (2 * c ^ 2)) * (1 / 2 : ℂ) from
                      by ring,
                    show (1 / 2 : ℂ) * (1 / (4 * c ^ 4) * dotProduct sig sig) =
                      1 / (4 * c ^ 4) * dotProduct sig sig * (1 / 2 : ℂ) from by ring]
                module
          _ = _ := by rw [hcomm1, smul_smul]; module
      have hcoeff : (1 / 2 : ℂ) + -(1 / (2 * c ^ 2)) * (1 / 2 : ℂ) * (2 * c ^ 2) = 0 := by
        field_simp [hc2]; ring
      rw [hD3_red, hcoeff, zero_smul]
    have hD2 : D2 = -(1 / 2 : ℂ) • spinMat eS := by
      have hcomm_St :
          (spinMat S_t * spinMat S) * (spinMat sig * spinMat S) -
            (spinMat sig * spinMat S) * (spinMat S_t * spinMat S) =
          (c ^ 2) • (spinMat sig * spinMat S_t - spinMat S_t * spinMat sig) := by
        have hL : (spinMat S_t * spinMat S) * (spinMat sig * spinMat S) =
            -(c ^ 2) • (spinMat S_t * spinMat sig) := by
          rw [hanti_sig, Matrix.mul_neg, mul_assoc, ← mul_assoc (spinMat S), hS_sq,
            smul_mul_assoc, one_mul, mul_smul_comm, neg_smul]
        have hR : (spinMat sig * spinMat S) * (spinMat S_t * spinMat S) =
            -(c ^ 2) • (spinMat sig * spinMat S_t) := by
          rw [hanti_St, Matrix.mul_neg, mul_assoc, ← mul_assoc (spinMat S), hS_sq,
            smul_mul_assoc, one_mul, mul_smul_comm, neg_smul]
        rw [hL, hR]; module
      have hcomm_sig :
          spinMat S * (spinMat sig * spinMat S) - (spinMat sig * spinMat S) * spinMat S =
            -(2 * c ^ 2) • spinMat sig := by
        have hL : spinMat S * (spinMat sig * spinMat S) = -((c ^ 2) • spinMat sig) := by
          rw [hanti_sig, Matrix.mul_neg, ← mul_assoc, hS_sq, smul_mul_assoc, one_mul]
        have hR : (spinMat sig * spinMat S) * spinMat S = (c ^ 2) • spinMat sig := by
          rw [mul_assoc, hS_sq, mul_smul_comm, mul_one]
        rw [hL, hR]; module
      have hdot_sigt : dotProduct sig_t S + dotProduct sig S_t = 0 := by
        rw [dotProduct_comm sig_t S, dotProduct_comm sig S_t]
        exact hsigt
      have hD2_vec :
          -(1 / (2 * c ^ 2)) •
              (Complex.I • crossProduct sig_t S + Complex.I • crossProduct sig S_t) -
            (1 / 2 : ℂ) • S_x +
            (-(1 / (2 * c ^ 2)) * -(1 / (2 * c ^ 2)) * c ^ 2) •
              (Complex.I • crossProduct sig S_t - Complex.I • crossProduct S_t sig) +
            ((1 / (4 * c ^ 4)) * dotProduct sig sig * -(1 / (2 * c ^ 2)) * -(2 * c ^ 2)) • sig =
          -(1 / 2 : ℂ) • eS := by
        dsimp only [eS]
        apply fin3_ext <;>
          (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
             cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, cons_val_two,
             Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one];
           field_simp [hc4]; ring)
      have hscal_cancel :
          (sig_t ⬝ᵥ S) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (sig ⬝ᵥ S_t) • 1 = 0 := by
        rw [← add_smul, hdot_sigt, zero_smul]
      have hscal_cancel2 :
          (sig ⬝ᵥ S_t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (S_t ⬝ᵥ sig) • 1 = 0 := by
        rw [dotProduct_comm sig S_t, sub_self]
      have hD2_mat : D2 = spinMat (-(1 / 2 : ℂ) • eS) := by
        rw [← hD2_vec]
        dsimp only [D2]
        rw [matComm_def, spinMat_sq sig, smul_mul_assoc, one_mul]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_smul]
        calc
          -(1 / (2 * c ^ 2)) • (spinMat sig_t * spinMat S) +
              -(1 / (2 * c ^ 2)) • (spinMat sig * spinMat S_t) -
              (1 / 2 : ℂ) • spinMat S_x +
              ((-(1 / (2 * c ^ 2)) * -(1 / (2 * c ^ 2))) •
                  ((spinMat S_t * spinMat S) * (spinMat sig * spinMat S)) +
                (-(1 / (2 * c ^ 2)) * (1 / (4 * c ^ 4) * dotProduct sig sig)) •
                  (spinMat S * (spinMat sig * spinMat S)) -
                ((-(1 / (2 * c ^ 2)) * -(1 / (2 * c ^ 2))) •
                    ((spinMat sig * spinMat S) * (spinMat S_t * spinMat S)) +
                  (1 / (4 * c ^ 4) * dotProduct sig sig * -(1 / (2 * c ^ 2))) •
                    ((spinMat sig * spinMat S) * spinMat S)))
              = -(1 / (2 * c ^ 2)) • (spinMat sig_t * spinMat S + spinMat sig * spinMat S_t) -
                  (1 / 2 : ℂ) • spinMat S_x +
                  (-(1 / (2 * c ^ 2)) * -(1 / (2 * c ^ 2))) •
                    ((spinMat S_t * spinMat S) * (spinMat sig * spinMat S) -
                      (spinMat sig * spinMat S) * (spinMat S_t * spinMat S)) +
                  (1 / (4 * c ^ 4) * dotProduct sig sig * -(1 / (2 * c ^ 2))) •
                    (spinMat S * (spinMat sig * spinMat S) -
                      (spinMat sig * spinMat S) * spinMat S) := by
                rw [show -(1 / (2 * c ^ 2)) * (1 / (4 * c ^ 4) * dotProduct sig sig) =
                      1 / (4 * c ^ 4) * dotProduct sig sig * -(1 / (2 * c ^ 2)) from by ring]
                module
          _ = _ := by
                rw [hcomm_St, hcomm_sig, smul_smul, smul_smul]
                simp only [spinMat_mul_spinMat, spinMat_add, spinMat_sub, spinMat_smul]
                have htermA :
                    -(1 / (2 * c ^ 2)) •
                        ((sig_t ⬝ᵥ S) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
                          Complex.I • spinMat (crossProduct sig_t S) +
                          ((sig ⬝ᵥ S_t) • 1 + Complex.I • spinMat (crossProduct sig S_t))) =
                      -(1 / (2 * c ^ 2)) •
                        (Complex.I • spinMat (crossProduct sig_t S) +
                          Complex.I • spinMat (crossProduct sig S_t)) := by
                  have hinner :
                      (sig_t ⬝ᵥ S) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
                        Complex.I • spinMat (crossProduct sig_t S) +
                        ((sig ⬝ᵥ S_t) • 1 + Complex.I • spinMat (crossProduct sig S_t)) =
                      Complex.I • spinMat (crossProduct sig_t S) +
                        Complex.I • spinMat (crossProduct sig S_t) := by
                    calc
                      _ = ((sig_t ⬝ᵥ S) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (sig ⬝ᵥ S_t) • 1) +
                            (Complex.I • spinMat (crossProduct sig_t S) +
                              Complex.I • spinMat (crossProduct sig S_t)) := by abel
                      _ = _ := by rw [hscal_cancel, zero_add]
                  rw [hinner]
                have htermB :
                    (sig ⬝ᵥ S_t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
                      Complex.I • spinMat (crossProduct sig S_t) -
                      ((S_t ⬝ᵥ sig) • 1 + Complex.I • spinMat (crossProduct S_t sig)) =
                    Complex.I • spinMat (crossProduct sig S_t) -
                      Complex.I • spinMat (crossProduct S_t sig) := by
                  calc
                    _ = ((sig ⬝ᵥ S_t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (S_t ⬝ᵥ sig) • 1) +
                          (Complex.I • spinMat (crossProduct sig S_t) -
                            Complex.I • spinMat (crossProduct S_t sig)) := by abel
                    _ = _ := by rw [hscal_cancel2, zero_add]
                rw [htermA, htermB]
                module
      rw [hD2_mat, spinMat_smul]
    have hD1 : D1 = (1 / (2 * c ^ 2)) • (spinMat eSig * spinMat S + spinMat sig * spinMat eS) := by
      set rS := (Complex.I / c ^ 2) • crossProduct S sig_t +
        ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig
      set rSig := (Complex.I / c ^ 2) • crossProduct sig sig_t -
        ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
        (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
        ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig
      have hSx_eq : S_x = eS + rS := (sub_add_cancel _ _).symm
      have hsigx_eq : sig_x = eSig + rSig := (sub_add_cancel _ _).symm
      have h1 : spinMat S_tt * spinMat S + spinMat S_t * spinMat S_t =
          -(spinMat S * spinMat S_tt) -
            (dotProduct S_t S_t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have ha := spinMat_anticomm S_tt S
        have hdot : dotProduct S_tt S = -dotProduct S_t S_t := by
          rw [dotProduct_comm]; linear_combination hStt
        rw [hdot] at ha
        rw [spinMat_sq S_t]
        calc
          spinMat S_tt * spinMat S + (dotProduct S_t S_t) • 1
              = (spinMat S_tt * spinMat S + spinMat S * spinMat S_tt) -
                  spinMat S * spinMat S_tt + (dotProduct S_t S_t) • 1 := by abel
          _ = (2 * -dotProduct S_t S_t) • 1 - spinMat S * spinMat S_tt +
                  (dotProduct S_t S_t) • 1 := by rw [ha]
          _ = -(spinMat S * spinMat S_tt) - (dotProduct S_t S_t) • 1 := by module
      have h2 : (spinMat sig_t * spinMat sig + spinMat sig * spinMat sig_t) * spinMat S +
          (spinMat sig * spinMat sig) * spinMat S_t =
          (2 * dotProduct sig_t sig) • spinMat S + (dotProduct sig sig) • spinMat S_t := by
        rw [spinMat_anticomm sig_t sig, spinMat_sq sig, smul_mul_assoc, one_mul,
          smul_mul_assoc, one_mul]
      have hscal := @higherU2_D1_scalar_eq c hc S S_t S_tt sig sig_t hS hsig hStt
      have hvec := @higherU2_D1_vec_eq c hc S S_t S_tt sig sig_t hS hsig hSt hsigt
      change dotProduct rSig S + dotProduct sig rS = 0 at hscal
      change (1 / (2 * c ^ 2)) • (Complex.I • crossProduct S S_tt) +
        (1 / (4 * c ^ 4)) • ((2 * dotProduct sig_t sig) • S + (dotProduct sig sig) • S_t) +
        (1 / (2 * c ^ 2)) • (Complex.I • crossProduct rSig S +
          Complex.I • crossProduct sig rS) = 0 at hvec
      have hSS_tt : dotProduct S S_tt = -dotProduct S_t S_t := by linear_combination hStt
      have hmat_diff :
          D1 - (1 / (2 * c ^ 2)) • (spinMat eSig * spinMat S + spinMat sig * spinMat eS) =
            ((1 / (2 * c ^ 2)) * (dotProduct rSig S + dotProduct sig rS)) •
              (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            spinMat ((1 / (2 * c ^ 2)) • (Complex.I • crossProduct S S_tt) +
              (1 / (4 * c ^ 4)) • ((2 * dotProduct sig_t sig) • S + (dotProduct sig sig) • S_t) +
              (1 / (2 * c ^ 2)) • (Complex.I • crossProduct rSig S +
                Complex.I • crossProduct sig rS)) := by
        dsimp only [D1]
        rw [h1, h2, hSx_eq, hsigx_eq]
        simp only [spinMat_add, spinMat_smul, Matrix.add_mul,
          Matrix.mul_add, spinMat_mul_spinMat,
          hSS_tt, smul_add, sub_eq_add_neg, neg_smul, smul_neg]
        module
      rw [← sub_eq_zero, hmat_diff, hscal, hvec, mul_zero, zero_smul, spinMat_zero, add_zero]
    rw [hdecomp, hD3, hD2, hD1, smul_zero, zero_add, smul_smul, smul_smul]
    congr 2 <;> field_simp [hc2, hlam]

/-- Forward implication: the order-$\mu^2$ vector EoMs imply zero curvature for every
$\lambda \ne 0$. -/
theorem higherU2_zeroCurvature_of_eom {c lam : ℂ} (hc : c ≠ 0)
    {S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0) (hSt : dotProduct S S_t = 0)
    (hsigt : dotProduct S sig_t + dotProduct S_t sig = 0)
    (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0)
    (heom : SatisfiesHigherU2Vec c S S_x S_t S_tt sig sig_x sig_t) :
    higherU2ZCCExpr c lam S S_x S_t S_tt sig sig_x sig_t = 0 := by
  rw [higherU2_zeroCurvature_eq hc lam hS hsig hSt hsigt hStt]
  rcases heom with ⟨h1, h2⟩
  simp only [h1, h2, sub_self, spinMat_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, smul_zero]

/-- **Pointwise zero-curvature equivalence for $(U_2, V)$** (Eq. (3.22),
Eq. (3.25)): on the Casimir shell, $\dot{U}_2 - V' + [U_2, V] = 0$ holds for all
$\lambda \ne 0$ iff $(\vec{S}, \vec{\Sigma})$ satisfies the order-$\mu^2$ vector EoMs. -/
theorem higherU2_zeroCurvature_iff_eom {c : ℂ} (hc : c ≠ 0)
    {S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0) (hSt : dotProduct S S_t = 0)
    (hsigt : dotProduct S sig_t + dotProduct S_t sig = 0)
    (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0) :
    (∀ lam : ℂ, lam ≠ 0 → higherU2ZCCExpr c lam S S_x S_t S_tt sig sig_x sig_t = 0) ↔
      SatisfiesHigherU2Vec c S S_x S_t S_tt sig sig_x sig_t := by
  refine ⟨fun hzcc ↦ ?_, fun heom _ _ ↦
    higherU2_zeroCurvature_of_eom hc hS hsig hSt hsigt hStt heom⟩
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hz1 := hzcc 1 one_ne_zero
  have hzm1 := hzcc (-1) (by norm_num)
  rw [higherU2_zeroCurvature_eq hc 1 hS hsig hSt hsigt hStt] at hz1
  rw [higherU2_zeroCurvature_eq hc (-1) hS hsig hSt hsigt hStt] at hzm1
  set A := spinMat (S_x - ((Complex.I / c ^ 2) • crossProduct S sig_t +
    ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig))
  set B := spinMat (sig_x - ((Complex.I / c ^ 2) • crossProduct sig sig_t -
    ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
    (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
    ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig)) * spinMat S +
    spinMat sig * A
  have hA0 : A = 0 := by
    have hsum : (-(1 / (2 * (1 : ℂ) ^ 2)) • A + (1 / (2 * c ^ 2 * 1)) • B) +
        (-(1 / (2 * (-1 : ℂ) ^ 2)) • A + (1 / (2 * c ^ 2 * (-1))) • B) = 0 := by
      rw [hz1, hzm1, add_zero]
    have hA : (-1 : ℂ) • A = 0 := by
      convert hsum using 1
      module
    exact (smul_eq_zero.mp hA).resolve_left (by norm_num)
  have hB0 : B = 0 := by
    rw [hA0, smul_zero, zero_add] at hz1
    have hne : (1 / (2 * c ^ 2 * 1) : ℂ) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc2) one_ne_zero)
    exact (smul_eq_zero.mp hz1).resolve_left hne
  have heS : S_x = (Complex.I / c ^ 2) • crossProduct S sig_t +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig := by
    rw [← sub_eq_zero, ← spinMat_inj, spinMat_zero]
    exact hA0
  have heSig : sig_x = (Complex.I / c ^ 2) • crossProduct sig sig_t -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
      (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig := by
    have hmulS : spinMat (sig_x - ((Complex.I / c ^ 2) • crossProduct sig sig_t -
        ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_t + S_tt +
        (dotProduct S_t S_t / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
        ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_t)) • sig)) * spinMat S = 0 := by
      simpa only [B, hA0, Matrix.mul_zero, add_zero] using hB0
    have hmulS2 := congrArg (· * spinMat S) hmulS
    rw [Matrix.mul_assoc, spinMat_sq_of_casimir hS, Matrix.mul_smul, Matrix.mul_one,
      Matrix.zero_mul, smul_eq_zero, or_iff_right hc2, ← spinMat_zero, spinMat_inj,
      sub_eq_zero] at hmulS2
    exact hmulS2
  exact ⟨heS, heSig⟩

/-- **Pointwise zero-curvature equivalence in component form** (Eq. (3.22),
Eq. (3.23), Eq. (3.24)). -/
theorem higherU2_zeroCurvature_iff_components {c : ℂ} (hc : c ≠ 0)
    {S S_x S_t S_tt sig sig_x sig_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hsig : dotProduct S sig = 0) (hSt : dotProduct S S_t = 0)
    (hsigt : dotProduct S sig_t + dotProduct S_t sig = 0)
    (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0) :
    (∀ lam : ℂ, lam ≠ 0 → higherU2ZCCExpr c lam S S_x S_t S_tt sig sig_x sig_t = 0) ↔
      SatisfiesHigherU2Components c S S_x S_t S_tt sig sig_x sig_t :=
  (higherU2_zeroCurvature_iff_eom hc hS hsig hSt hsigt hStt).trans
    (higherU2_eom_vec_iff_components hc S S_x S_t S_tt sig sig_x sig_t)

/-- **PDE zero-curvature equivalence for $(U_2, V)$** (Eq. (3.22),
Eq. (3.25)). -/
theorem higherU2_zeroCurvature_iff_eom_pde (S sig : ℝ → ℝ → Fin 3 → ℂ) {c : ℂ} (hc : c ≠ 0)
    (x t : ℝ)
    (hSphere : ∀ y s, dotProduct (S y s) (S y s) = c ^ 2)
    (hOrth : ∀ y s, dotProduct (S y s) (sig y s) = 0)
    (hDiffX : Differentiable ℝ (fun y ↦ S y t))
    (hDiffT : Differentiable ℝ (fun s ↦ S x s))
    (hDiffTT : DifferentiableAt ℝ (fun s ↦ deriv (fun τ ↦ S x τ) s) t)
    (hDiffSigX : DifferentiableAt ℝ (fun y ↦ sig y t) x)
    (hDiffSigT : DifferentiableAt ℝ (fun s ↦ sig x s) t) :
    (∀ lam : ℂ, lam ≠ 0 →
      deriv (fun s ↦ higherLaxU2 c (S x s) (deriv (fun τ ↦ S x τ) s) (sig x s) lam) t -
        deriv (fun y ↦ laxV c (S y t) (sig y t) lam) x +
        matComm (higherLaxU2 c (S x t) (deriv (fun τ ↦ S x τ) t) (sig x t) lam)
          (laxV c (S x t) (sig x t) lam) = 0) ↔
      SatisfiesHigherU2Vec c (S x t) (deriv (fun y ↦ S y t) x) (deriv (fun τ ↦ S x τ) t)
        (deriv (fun s ↦ deriv (fun τ ↦ S x τ) s) t) (sig x t) (deriv (fun y ↦ sig y t) x)
        (deriv (fun s ↦ sig x s) t) := by
  have hU2t : ∀ lam : ℂ,
      deriv (fun s ↦ higherLaxU2 c (S x s) (deriv (fun τ ↦ S x τ) s) (sig x s) lam) t =
        (1 / (2 * lam ^ 3)) • spinMat (deriv (fun τ ↦ S x τ) t) -
          (1 / (2 * c ^ 2 * lam ^ 2)) •
            (spinMat (deriv (fun s ↦ sig x s) t) * spinMat (S x t) +
              spinMat (sig x t) * spinMat (deriv (fun τ ↦ S x τ) t)) -
          (1 / (2 * c ^ 2 * lam)) •
            (spinMat (deriv (fun s ↦ deriv (fun τ ↦ S x τ) s) t) * spinMat (S x t) +
              spinMat (deriv (fun τ ↦ S x τ) t) * spinMat (deriv (fun τ ↦ S x τ) t)) +
          (1 / (4 * c ^ 4 * lam)) •
            ((spinMat (deriv (fun s ↦ sig x s) t) * spinMat (sig x t) +
                spinMat (sig x t) * spinMat (deriv (fun s ↦ sig x s) t)) * spinMat (S x t) +
              (spinMat (sig x t) * spinMat (sig x t)) * spinMat (deriv (fun τ ↦ S x τ) t)) :=
    fun lam ↦ matrix_deriv_of_hasDerivAt
      (hasDerivAt_higherLaxU2 c lam (hDiffT t).hasDerivAt hDiffTT.hasDerivAt hDiffSigT.hasDerivAt)
  have hVx : ∀ lam : ℂ,
      deriv (fun y ↦ laxV c (S y t) (sig y t) lam) x =
        (1 / (2 * lam ^ 2)) • spinMat (deriv (fun y ↦ S y t) x) -
          (1 / (2 * c ^ 2 * lam)) •
            (spinMat (deriv (fun y ↦ sig y t) x) * spinMat (S x t) +
              spinMat (sig x t) * spinMat (deriv (fun y ↦ S y t) x)) :=
    fun lam ↦ matrix_deriv_of_hasDerivAt
      (hasDerivAt_laxV c lam (hDiffX x).hasDerivAt hDiffSigX.hasDerivAt)
  have hsigt : dotProduct (S x t) (deriv (fun s ↦ sig x s) t) +
      dotProduct (deriv (fun τ ↦ S x τ) t) (sig x t) = 0 := by
    have hd := hasDerivAt_dotProduct (hDiffT t).hasDerivAt hDiffSigT.hasDerivAt
    rw [show (fun s ↦ dotProduct (S x s) (sig x s)) = fun _ ↦ (0 : ℂ) from
      funext fun s ↦ hOrth x s] at hd
    rw [add_comm]
    exact hd.unique (hasDerivAt_const t (0 : ℂ))
  simp only [hU2t, hVx]
  exact higherU2_zeroCurvature_iff_eom hc (hSphere x t) (hOrth x t)
    (dotProduct_deriv_eq_zero_of_const (γ := fun s ↦ S x s) (fun s ↦ hSphere x s) (hDiffT t))
    hsigt
    (dotProduct_secondDeriv_add_sq_eq_zero_of_const (γ := fun s ↦ S x s)
      (fun s ↦ hSphere x s) hDiffT hDiffTT)

end HigherZeroCurvature

/-! ### 4. Base Lax Pair and Early ($n < 3$) Dual Hierarchy Commutativity -/

section EarlyHierarchyCommutativity

/-- Base spatial Lax matrix $U(\lambda) = \frac{1}{2\lambda} S$ (Eq. (3.26)). -/
def baseLaxU (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := laxU S lam
theorem baseLaxU_def (S : Fin 3 → ℂ) (lam : ℂ) : baseLaxU S lam = laxU S lam := rfl

/-- Base temporal Lax matrix $V(\lambda) = \frac{1}{2\lambda} S$ (Eq. (3.26)). -/
def baseLaxV (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := laxU S lam
theorem baseLaxV_def (S : Fin 3 → ℂ) (lam : ℂ) : baseLaxV S lam = laxU S lam := rfl

/-- Zero-curvature equivalence for the base Lax pair $U = V = \frac{1}{2\lambda} S$
(Eq. (3.26)): $\dot{U} - V' + [U, V] = 0 \iff \dot{S} = S'$. -/
theorem baseLax_zeroCurvature_iff {lam : ℂ} (hlam : lam ≠ 0) (S S_x S_t : Fin 3 → ℂ) :
    baseLaxU S_t lam - baseLaxV S_x lam + matComm (baseLaxU S lam) (baseLaxV S lam) = 0 ↔
      S_t = S_x := by
  have hne : (1 / (2 * lam) : ℂ) ≠ 0 := one_div_ne_zero (mul_ne_zero (by norm_num) hlam)
  rw [baseLaxU_def, baseLaxV_def, baseLaxU_def, baseLaxV_def, matComm_self, add_zero,
    laxU_def, laxU_def, ← smul_sub, ← spinMat_sub, smul_eq_zero, or_iff_right hne,
    ← spinMat_zero, spinMat_inj, sub_eq_zero]

/-- Order $\mu^0$ base dual STS generator $\mathbb{U}_{\mathrm{base}}^{(0)}(\lambda)$
constructed from the base $V$-matrix (Eq. (3.27)). -/
def baseDualU0 (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam)) • spinMat S

theorem baseDualU0_def (c : ℂ) (S : Fin 3 → ℂ) (lam : ℂ) :
    baseDualU0 c S lam =
      -(1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam)) • spinMat S := rfl

/-- Order $\mu^1$ base dual STS generator $\mathbb{U}_{\mathrm{base}}^{(1)}(\lambda)$
constructed from the base $V$-matrix (Eq. (3.27)). -/
def baseDualU1 (c : ℂ) (S S_t : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 2)) • spinMat S +
    (1 / (4 * c ^ 3 * lam)) • (spinMat S_t * spinMat S)

theorem baseDualU1_def (c : ℂ) (S S_t : Fin 3 → ℂ) (lam : ℂ) :
    baseDualU1 c S S_t lam =
      -(1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 2)) • spinMat S +
        (1 / (4 * c ^ 3 * lam)) • (spinMat S_t * spinMat S) := rfl

/-- Order $\mu^2$ base dual STS generator $\mathbb{U}_{\mathrm{base}}^{(2)}(\lambda)$
constructed from the base $V$-matrix (Eq. (3.27), with the consistent coefficient
$-\frac{3}{8c^5\lambda}(\dot{S})^2 S$ matching Eq. (2.17) and Eq. (3.28)). -/
def baseDualU2 (c : ℂ) (S S_t S_tt : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 3)) • spinMat S +
    (1 / (4 * c ^ 3 * lam ^ 2)) • (spinMat S_t * spinMat S) -
    (1 / (4 * c ^ 3 * lam)) • spinMat S_tt -
    (3 / (8 * c ^ 5 * lam)) • ((spinMat S_t * spinMat S_t) * spinMat S)

theorem baseDualU2_def (c : ℂ) (S S_t S_tt : Fin 3 → ℂ) (lam : ℂ) :
    baseDualU2 c S S_t S_tt lam =
      -(1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / (4 * c * lam ^ 3)) • spinMat S +
        (1 / (4 * c ^ 3 * lam ^ 2)) • (spinMat S_t * spinMat S) -
        (1 / (4 * c ^ 3 * lam)) • spinMat S_tt -
        (3 / (8 * c ^ 5 * lam)) • ((spinMat S_t * spinMat S_t) * spinMat S) := rfl

/-- Order $\mu^0$ STS derivation of `baseDualU0` from the base Lax matrix `baseLaxV`
(Eqs. (3.26)--(3.27)). -/
theorem baseDualU0_eq {c : ℂ} (hc : c ≠ 0) {S : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2) (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    -(1 / (2 * lam)) • ((1 + W0) * e11 * (1 + W0)⁻¹) = baseDualU0 c S lam :=
  stsStdV0_eq hc hS hcz lam

/-- Order $\mu^1$ STS derivation of `baseDualU1` from the base Lax matrix `baseLaxV`
(Eqs. (3.26)--(3.27)). -/
theorem baseDualU1_eq {c : ℂ} (hc : c ≠ 0) {S S_t : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_t;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let P1 := W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹;
    -(1 / (2 * lam ^ 2)) • P0 - (1 / (2 * lam)) • P1 = baseDualU1 c S S_t lam :=
  stsStdV1_eq hc hS hSt hcz lam

/-- Order $\mu^2$ STS derivation of `baseDualU2` from the base Lax matrix `baseLaxV`
(Eqs. (3.26)--(3.27)). -/
theorem baseDualU2_eq {c : ℂ} (hc : c ≠ 0) {S S_t S_tt : Fin 3 → ℂ}
    (hS : spinZ S ^ 2 + spinPlus S * spinMinus S = c ^ 2)
    (hSt : 2 * spinZ S * spinZ S_t + spinPlus S * spinMinus S_t + spinMinus S * spinPlus S_t = 0)
    (hStt : 2 * spinZ S * spinZ S_tt + spinPlus S * spinMinus S_tt +
      spinMinus S * spinPlus S_tt + 2 * (spinZ S_t ^ 2 + spinPlus S_t * spinMinus S_t) = 0)
    (hcz : c + spinZ S ≠ 0) (lam : ℂ) :
    let W0 := stdRiccatiW0 c S;
    let W1 := stdRiccatiW1 c S S_t;
    let W2 := stdRiccatiW2 c S S_t S_tt;
    let P0 := (1 + W0) * e11 * (1 + W0)⁻¹;
    let P1 := W1 * e11 * (1 + W0)⁻¹ - P0 * W1 * (1 + W0)⁻¹;
    let P2 := W2 * e11 * (1 + W0)⁻¹ - P0 * W2 * (1 + W0)⁻¹ - P1 * W1 * (1 + W0)⁻¹;
    -(1 / (2 * lam ^ 3)) • P0 - (1 / (2 * lam ^ 2)) • P1 - (1 / (2 * lam)) • P2 =
      baseDualU2 c S S_t S_tt lam :=
  stsStdV2_eq hc hS hSt hStt hcz lam

/-- Recovering `baseLaxU` from `baseDualU0` via `-2 * c` rescaling (Eqs. (3.26)--(3.27)). -/
theorem baseDualU0_to_baseLaxU {c : ℂ} (hc : c ≠ 0) (S : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (baseDualU0 c S lam + (1 / (4 * lam)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      baseLaxU S lam :=
  stsStdV0_to_laxU hc S lam

/-- Spatial Lax matrix $U = \frac{1}{2\lambda^3} S - \frac{1}{2c^2\lambda^2} PS +
\frac{1}{2c^2\lambda} \mathbb{P} + \frac{3}{4c^4\lambda} P^2 S$ (Eq. (3.28)). -/
def commLaxU2 (c : ℂ) (S P PP : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (2 * lam ^ 3)) • spinMat S - (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat P * spinMat S) +
    (1 / (2 * c ^ 2 * lam)) • spinMat PP +
    (3 / (4 * c ^ 4 * lam)) • ((spinMat P * spinMat P) * spinMat S)

theorem commLaxU2_def (c : ℂ) (S P PP : Fin 3 → ℂ) (lam : ℂ) :
    commLaxU2 c S P PP lam =
      (1 / (2 * lam ^ 3)) • spinMat S - (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat P * spinMat S) +
        (1 / (2 * c ^ 2 * lam)) • spinMat PP +
        (3 / (4 * c ^ 4 * lam)) • ((spinMat P * spinMat P) * spinMat S) := rfl

/-- Recovering `commLaxU2` from `baseDualU2` via `-2 * c` rescaling after removing the scalar
identity term $-\frac{1}{4\lambda^3}\mathbb{I}$ (Eqs. (3.27)--(3.28)). -/
theorem baseDualU2_to_commLaxU2 {c : ℂ} (hc : c ≠ 0) (S P PP : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (baseDualU2 c S P PP lam + (1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      commLaxU2 c S P PP lam := by
  have hc5 : c ^ 5 ≠ 0 := pow_ne_zero 5 hc
  rw [baseDualU2_def, commLaxU2_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
       Matrix.one_apply, smul_eq_mul];
     field_simp [hc5];
     ring)

/-- Witness that the coefficient $-\frac{1}{8c^5\lambda}(\dot{S})^2 S$ printed in Eq. (3.27)
disagrees with Eq. (3.28) (`commLaxU2`) upon removing $-\frac{1}{4\lambda^3}\mathbb{I}$ and
rescaling by $-2c$ (on-shell witness $c = 1$, $S = (0, 0, 1)$, $P = (1, 0, 0)$,
$\mathbb{P} = (0, 0, -1)$, $\lambda = 1$). -/
theorem baseDualU2_source_coeff_discrepancy :
    let c : ℂ := 1;
    let S : Fin 3 → ℂ := ![0, 0, 1];
    let P : Fin 3 → ℂ := ![1, 0, 0];
    let PP : Fin 3 → ℂ := ![0, 0, -1];
    let lam : ℂ := 1;
    let srcU2 : Matrix (Fin 2) (Fin 2) ℂ :=
      -(1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (1 / (4 * c * lam ^ 3)) • spinMat S +
        (1 / (4 * c ^ 3 * lam ^ 2)) • (spinMat P * spinMat S) -
        (1 / (4 * c ^ 3 * lam)) • spinMat PP -
        (1 / (8 * c ^ 5 * lam)) • ((spinMat P * spinMat P) * spinMat S);
    (-2 * c) • (srcU2 + (1 / (4 * lam ^ 3)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠
      commLaxU2 c S P PP lam := by
  dsimp only
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [commLaxU2_def, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
    spinMat_00, spinMat_01, spinMat_10, spinMat_11, spinPlus_def, spinMinus_def, spinZ_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte] at h00
  norm_num at h00

@[simp, grind =] theorem commLaxU2_apply (c : ℂ) (S P PP : Fin 3 → ℂ) (lam : ℂ) (i j : Fin 2) :
    commLaxU2 c S P PP lam i j =
      (1 / (2 * lam ^ 3)) * spinMat S i j -
        (1 / (2 * c ^ 2 * lam ^ 2)) * (spinMat P * spinMat S) i j +
        (1 / (2 * c ^ 2 * lam)) * spinMat PP i j +
        (3 / (4 * c ^ 4 * lam)) * ((spinMat P * spinMat P) * spinMat S) i j := rfl

/-- Temporal Lax matrix $V = \frac{1}{2\lambda^2} S - \frac{1}{2c^2\lambda} PS$
(Eq. (3.29)). -/
def commLaxV1 (c : ℂ) (S P : Fin 3 → ℂ) (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := laxV c S P lam
theorem commLaxV1_def (c : ℂ) (S P : Fin 3 → ℂ) (lam : ℂ) :
    commLaxV1 c S P lam = laxV c S P lam := rfl

/-- Recovering `commLaxV1` from `baseDualU1` via `-2 * c` rescaling
(Eqs. (3.27), (3.29)). -/
theorem baseDualU1_to_commLaxV1 {c : ℂ} (hc : c ≠ 0) (S P : Fin 3 → ℂ) (lam : ℂ) :
    (-2 * c) • (baseDualU1 c S P lam + (1 / (4 * lam ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      commLaxV1 c S P lam :=
  stsStdV1_to_laxV hc S P lam

/-- When $\mathbb{P} = S \dot{S} - \frac{1}{c^2} P^2 S$ and $\vec{S} \cdot \dot{\vec{S}} = 0$,
`commLaxU2` reduces identically to `higherLaxU2` with $\Sigma = P$. -/
theorem commLaxU2_eq_higherLaxU2_of_pp {c : ℂ} (hc : c ≠ 0) {S S_t P PP : Fin 3 → ℂ}
    (hSt : dotProduct S S_t = 0)
    (hPP_eq : spinMat PP = spinMat S * spinMat S_t -
      (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S)) (lam : ℂ) :
    commLaxU2 c S P PP lam = higherLaxU2 c S S_t P lam := by
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hanti : spinMat S * spinMat S_t = -(spinMat S_t * spinMat S) :=
    eq_neg_of_add_eq_zero_left (spinMat_anticomm_zero hSt)
  rw [commLaxU2_def, higherLaxU2_def, hPP_eq, hanti]
  apply fin2_mat_ext <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
       smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two];
     field_simp [hc4]; ring)

/-- Differentiating $\mathbb{P} = S \dot{S} - \frac{1}{c^2} P^2 S$ in time yields the
corresponding expression for $\dot{\mathbb{P}}$. -/
theorem hasDerivAt_commLax_pp (c : ℂ) {S S_t P PP : ℝ → Fin 3 → ℂ}
    {S' S_tt P' PP' : Fin 3 → ℂ} {t : ℝ}
    (hS : HasDerivAt S S' t) (hSt : HasDerivAt S_t S_tt t)
    (hP : HasDerivAt P P' t) (hPP : HasDerivAt PP PP' t)
    (hPP_eq : ∀ s, spinMat (PP s) = spinMat (S s) * spinMat (S_t s) -
      (1 / c ^ 2) • ((spinMat (P s) * spinMat (P s)) * spinMat (S s))) :
    spinMat PP' = spinMat S' * spinMat (S_t t) + spinMat (S t) * spinMat S_tt -
      (1 / c ^ 2) • ((spinMat P' * spinMat (P t) + spinMat (P t) * spinMat P') * spinMat (S t) +
        (spinMat (P t) * spinMat (P t)) * spinMat S') := by
  have hd1 := hasDerivAt_spinMat hPP
  have hd2 := hasDerivAt_matrix_sub
    (hasDerivAt_matrix_mul (hasDerivAt_spinMat hS) (hasDerivAt_spinMat hSt))
    (hasDerivAt_matrix_const_smul (1 / c ^ 2)
      (hasDerivAt_matrix_mul
        (hasDerivAt_matrix_mul (hasDerivAt_spinMat hP) (hasDerivAt_spinMat hP))
        (hasDerivAt_spinMat hS)))
  rw [show (fun s ↦ spinMat (PP s)) = fun s ↦ spinMat (S s) * spinMat (S_t s) -
    (1 / c ^ 2) • ((spinMat (P s) * spinMat (P s)) * spinMat (S s)) from funext hPP_eq] at hd1
  rw [hasDerivAt_matrix_iff_entrywise] at hd1 hd2
  exact fin2_mat_ext ((hd1 0 0).unique (hd2 0 0)) ((hd1 0 1).unique (hd2 0 1))
    ((hd1 1 0).unique (hd2 1 0)) ((hd1 1 1).unique (hd2 1 1))

/-- Algebraic zero-curvature residual $\dot{U} - V' + [U, V]$ for the 9-field Lax pair
`(commLaxU2, commLaxV1)` (Eq. (3.28), Eq. (3.29)). -/
def commLaxZCCExpr (c lam : ℂ) (S S_x S_t P P_x P_t PP PP_t : Fin 3 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / (2 * lam ^ 3)) • spinMat S_t -
      (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat P_t * spinMat S + spinMat P * spinMat S_t) +
      (1 / (2 * c ^ 2 * lam)) • spinMat PP_t +
      (3 / (4 * c ^ 4 * lam)) •
        ((spinMat P_t * spinMat P + spinMat P * spinMat P_t) * spinMat S +
          (spinMat P * spinMat P) * spinMat S_t)) -
    ((1 / (2 * lam ^ 2)) • spinMat S_x -
      (1 / (2 * c ^ 2 * lam)) • (spinMat P_x * spinMat S + spinMat P * spinMat S_x)) +
    matComm (commLaxU2 c S P PP lam) (commLaxV1 c S P lam)

theorem commLaxZCCExpr_def (c lam : ℂ) (S S_x S_t P P_x P_t PP PP_t : Fin 3 → ℂ) :
    commLaxZCCExpr c lam S S_x S_t P P_x P_t PP PP_t =
      ((1 / (2 * lam ^ 3)) • spinMat S_t -
          (1 / (2 * c ^ 2 * lam ^ 2)) • (spinMat P_t * spinMat S + spinMat P * spinMat S_t) +
          (1 / (2 * c ^ 2 * lam)) • spinMat PP_t +
          (3 / (4 * c ^ 4 * lam)) •
            ((spinMat P_t * spinMat P + spinMat P * spinMat P_t) * spinMat S +
              (spinMat P * spinMat P) * spinMat S_t)) -
        ((1 / (2 * lam ^ 2)) • spinMat S_x -
          (1 / (2 * c ^ 2 * lam)) • (spinMat P_x * spinMat S + spinMat P * spinMat S_x)) +
        matComm (commLaxU2 c S P PP lam) (commLaxV1 c S P lam) := rfl

private lemma commLaxZCCExpr_eq_higherU2ZCCExpr {c : ℂ} (hc : c ≠ 0) (lam : ℂ)
    {S S_x S_t S_tt P P_x P_t PP PP_t : Fin 3 → ℂ}
    (hSt : dotProduct S S_t = 0) (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0)
    (hPP_eq : spinMat PP = spinMat S * spinMat S_t -
      (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S))
    (hPPt_eq : spinMat PP_t = spinMat S_t * spinMat S_t + spinMat S * spinMat S_tt -
      (1 / c ^ 2) • ((spinMat P_t * spinMat P + spinMat P * spinMat P_t) * spinMat S +
        (spinMat P * spinMat P) * spinMat S_t)) :
    commLaxZCCExpr c lam S S_x S_t P P_x P_t PP PP_t =
      higherU2ZCCExpr c lam S S_x S_t S_tt P P_x P_t := by
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  have hanti : spinMat S * spinMat S_tt =
      -(spinMat S_tt * spinMat S + (2 * dotProduct S_t S_t) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have ha := spinMat_anticomm S S_tt
    rw [eq_neg_of_add_eq_zero_left hStt, mul_neg, neg_smul] at ha
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc, ha, neg_add_cancel])
  have hStsq : spinMat S_t * spinMat S_t =
      (dotProduct S_t S_t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := spinMat_sq S_t
  rw [commLaxZCCExpr_def, higherU2ZCCExpr_def, commLaxV1_def,
    commLaxU2_eq_higherLaxU2_of_pp hc hSt hPP_eq, hPPt_eq]
  congr 1; congr 1
  rw [hanti, hStsq]
  apply fin2_mat_ext <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
       smul_eq_mul, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two];
     field_simp [hc4]; ring)

/-- **Early ($n < 3$) dual hierarchy commutativity** (Eq. (3.28), Eq. (3.29)):
on the Casimir shell (with $\mathbb{P} = \partial_{t_0}^2 S$ satisfying
$\vec{S} \cdot \vec{\mathbb{P}} + \vec{P} \cdot \vec{P} = 0$ and its $t$-derivative), the
zero-curvature condition for the 9-field Lax pair $(U, V)$ holds for all $\lambda \ne 0$ iff
$\mathbb{P} = S\dot{S} - \frac{1}{c^2} P^2 S$ and $(\vec{S}, \vec{P})$ solves the order-$\mu^2$
dual system. -/
theorem commLax_zeroCurvature_iff {c : ℂ} (hc : c ≠ 0)
    {S S_x S_t S_tt P P_x P_t PP PP_t : Fin 3 → ℂ}
    (hS : dotProduct S S = c ^ 2) (hP : dotProduct S P = 0) (hSt : dotProduct S S_t = 0)
    (hPt : dotProduct S P_t + dotProduct S_t P = 0)
    (hStt : dotProduct S S_tt + dotProduct S_t S_t = 0)
    (hPP : dotProduct S PP + dotProduct P P = 0)
    (hPPt_imp : spinMat PP = spinMat S * spinMat S_t -
        (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S) →
      spinMat PP_t = spinMat S_t * spinMat S_t + spinMat S * spinMat S_tt -
        (1 / c ^ 2) • ((spinMat P_t * spinMat P + spinMat P * spinMat P_t) * spinMat S +
          (spinMat P * spinMat P) * spinMat S_t)) :
    (∀ lam : ℂ, lam ≠ 0 → commLaxZCCExpr c lam S S_x S_t P P_x P_t PP PP_t = 0) ↔
      spinMat PP = spinMat S * spinMat S_t -
        (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S) ∧
      SatisfiesHigherU2Vec c S S_x S_t S_tt P P_x P_t := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  refine ⟨fun hzcc ↦ ?_, fun ⟨hPP_eq, heom⟩ lam hlam ↦ ?_⟩
  · have hz1 := hzcc 1 one_ne_zero
    have hzm1 := hzcc (-1) (by norm_num)
    have hz2 := hzcc 2 (by norm_num)
    set C3 := (1 / 2 : ℂ) • spinMat S_t +
      (1 / (4 * c ^ 2)) • matComm (spinMat PP) (spinMat S)
    set C2 := -(1 / (2 * c ^ 2)) • (spinMat P_t * spinMat S + spinMat P * spinMat S_t) -
      (1 / 2 : ℂ) • spinMat S_x +
      matComm ((1 / (2 * c ^ 2)) • spinMat PP +
        (3 / (4 * c ^ 4)) • ((spinMat P * spinMat P) * spinMat S))
        (-(1 / (2 * c ^ 2)) • (spinMat P * spinMat S))
    set C1 := (1 / (2 * c ^ 2)) • spinMat PP_t +
      (3 / (4 * c ^ 4)) • ((spinMat P_t * spinMat P + spinMat P * spinMat P_t) * spinMat S +
        (spinMat P * spinMat P) * spinMat S_t) +
      (1 / (2 * c ^ 2)) • (spinMat P_x * spinMat S + spinMat P * spinMat S_x)
    have hdecomp : ∀ lam : ℂ, lam ≠ 0 →
        commLaxZCCExpr c lam S S_x S_t P P_x P_t PP PP_t =
          (1 / lam ^ 3) • C3 + (1 / lam ^ 2) • C2 + (1 / lam) • C1 := by
      intro lam hlam
      apply fin2_mat_ext <;>
        (simp only [C3, C2, C1, commLaxZCCExpr_def, commLaxU2_def, commLaxV1_def, laxV_def,
           matComm_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
           Matrix.mul_apply, Fin.sum_univ_two, spinMat_00, spinMat_01, spinMat_10, spinMat_11,
           spinPlus_def, spinMinus_def, spinZ_def, vec3_dotProduct] at hS hP ⊢;
         field_simp [hc4, hlam];
         clear hc hc2 hc4 hlam;
         grind)
    have heq1 := (hdecomp 1 one_ne_zero).symm.trans hz1
    have heqm1 := (hdecomp (-1) (by norm_num)).symm.trans hzm1
    have heq2 := (hdecomp 2 (by norm_num)).symm.trans hz2
    have hC3 : C3 = 0 := by
      have hcomb : (8 : ℂ) • ((1 / (2 : ℂ) ^ 3) • C3 + (1 / (2 : ℂ) ^ 2) • C2 +
          (1 / (2 : ℂ)) • C1) -
          (3 : ℂ) • ((1 / (1 : ℂ) ^ 3) • C3 + (1 / (1 : ℂ) ^ 2) • C2 +
          (1 / (1 : ℂ)) • C1) +
          (1 : ℂ) • ((1 / (-1 : ℂ) ^ 3) • C3 + (1 / (-1 : ℂ) ^ 2) • C2 +
          (1 / (-1 : ℂ)) • C1) = 0 := by
        rw [heq2, heq1, heqm1]; simp
      have hC3' : (-3 : ℂ) • C3 = 0 := by
        convert hcomb using 1
        module
      exact (smul_eq_zero.mp hC3').resolve_left (by norm_num)
    have hPP_eq : spinMat PP = spinMat S * spinMat S_t -
        (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S) := by
      have hcross : Complex.I • spinMat (crossProduct S PP) = c ^ 2 • spinMat S_t := by
        have hC3' : (2 * c ^ 2) • spinMat S_t +
            (2 * Complex.I) • spinMat (crossProduct PP S) = 0 := by
          have h4 := congrArg ((4 * c ^ 2) • ·) hC3
          simp only [C3, matComm_spinMat, smul_add, smul_smul, smul_zero] at h4
          convert h4 using 1
          congr 2
          · field_simp [hc2]; norm_num
          · field_simp [hc2]
        rw [← cross_anticomm, spinMat_neg, smul_neg, ← neg_smul] at hC3'
        have hC3'' : (2 : ℂ) • (c ^ 2 • spinMat S_t -
            Complex.I • spinMat (crossProduct S PP)) = 0 := by
          convert hC3' using 1; module
        have hsub := (smul_eq_zero.mp hC3'').resolve_left (by norm_num)
        exact (sub_eq_zero.mp hsub).symm
      have hmul : spinMat S * spinMat PP =
          (-dotProduct P P) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c ^ 2 • spinMat S_t := by
        rw [spinMat_mul_spinMat, eq_neg_of_add_eq_zero_left hPP, hcross]
      have hleft := congrArg (spinMat S * ·) hmul
      rw [← Matrix.mul_assoc, spinMat_sq_of_casimir hS, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul] at hleft
      have hc2_eq : c ^ 2 • spinMat PP =
          c ^ 2 • (spinMat S * spinMat S_t -
            (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S)) := by
        rw [smul_sub, smul_smul, mul_one_div_cancel hc2, one_smul, spinMat_sq P,
          smul_mul_assoc, Matrix.one_mul, hleft, sub_eq_add_neg, add_comm, neg_smul]
      have hsub0 : c ^ 2 • (spinMat PP - (spinMat S * spinMat S_t -
          (1 / c ^ 2) • ((spinMat P * spinMat P) * spinMat S))) = 0 := by
        rw [smul_sub, sub_eq_zero]; exact hc2_eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_left hc2)
    have hzcc' : ∀ lam : ℂ, lam ≠ 0 →
        higherU2ZCCExpr c lam S S_x S_t S_tt P P_x P_t = 0 := by
      intro lam hlam
      rw [← commLaxZCCExpr_eq_higherU2ZCCExpr hc lam hSt hStt hPP_eq (hPPt_imp hPP_eq)]
      exact hzcc lam hlam
    exact ⟨hPP_eq, (higherU2_zeroCurvature_iff_eom hc hS hP hSt hPt hStt).mp hzcc'⟩
  · rw [commLaxZCCExpr_eq_higherU2ZCCExpr hc lam hSt hStt hPP_eq (hPPt_imp hPP_eq)]
    exact higherU2_zeroCurvature_of_eom hc hS hP hSt hPt hStt heom

end EarlyHierarchyCommutativity

/-! ### 5. Space-Time Coordinate Swap (Section 4, Eq. (4.1),
Eq. (4.2)) -/

section SpaceTimeSwap

/-- Time-evolution vector equations obtained by swapping space and time derivatives in
Eq. (3.25) (Eq. (4.1)). -/
def SatisfiesTimeEvoHigherVec (c : ℂ) (S S_x S_xx S_t sig sig_x sig_t : Fin 3 → ℂ) : Prop :=
  S_t = (Complex.I / c ^ 2) • crossProduct S sig_x +
      ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig ∧
    sig_t = (Complex.I / c ^ 2) • crossProduct sig sig_x -
      ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_x + S_xx +
      (dotProduct S_x S_x / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
      ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_x)) • sig

theorem satisfiesTimeEvoHigherVec_def (c : ℂ) (S S_x S_xx S_t sig sig_x sig_t : Fin 3 → ℂ) :
    SatisfiesTimeEvoHigherVec c S S_x S_xx S_t sig sig_x sig_t ↔
      S_t = (Complex.I / c ^ 2) • crossProduct S sig_x +
          ((1 / (2 * c ^ 4)) * dotProduct sig sig) • sig ∧
        sig_t = (Complex.I / c ^ 2) • crossProduct sig sig_x -
          ((Complex.I / (2 * c ^ 4)) * dotProduct sig sig) • crossProduct S S_x + S_xx +
          (dotProduct S_x S_x / c ^ 2 - dotProduct sig sig ^ 2 / (2 * c ^ 6)) • S +
          ((Complex.I / c ^ 4) * dotProduct sig (crossProduct S S_x)) • sig := Iff.rfl

/-- Dual space-evolution vector equation $\vec{S}'' = \mathrm{i}(\vec{S} \times \dot{\vec{S}}) -
\frac{1}{c^2} |\vec{S}'|^2 \vec{S}$ (Eq. (3.18)). -/
def SatisfiesDualEoMVec (c : ℂ) (S S_x S_xx S_t : Fin 3 → ℂ) : Prop :=
  S_xx = Complex.I • crossProduct S S_t - (1 / c ^ 2) • (dotProduct S_x S_x • S)

theorem satisfiesDualEoMVec_def (c : ℂ) (S S_x S_xx S_t : Fin 3 → ℂ) :
    SatisfiesDualEoMVec c S S_x S_xx S_t ↔
      S_xx = Complex.I • crossProduct S S_t - (1 / c ^ 2) • (dotProduct S_x S_x • S) := Iff.rfl

/-- Time-evolution vector equation $\ddot{\vec{S}} = \mathrm{i}(\vec{S} \times \vec{S}') -
\frac{1}{c^2} \vec{S} |\dot{\vec{S}}|^2$ obtained by swapping $x \leftrightarrow t$ in
Eq. (3.18) (Eq. (4.2)). -/
def SatisfiesTimeEvoDualVec (c : ℂ) (S S_x S_t S_tt : Fin 3 → ℂ) : Prop :=
  S_tt = Complex.I • crossProduct S S_x - (1 / c ^ 2) • (dotProduct S_t S_t • S)

theorem satisfiesTimeEvoDualVec_def (c : ℂ) (S S_x S_t S_tt : Fin 3 → ℂ) :
    SatisfiesTimeEvoDualVec c S S_x S_t S_tt ↔
      S_tt = Complex.I • crossProduct S S_x - (1 / c ^ 2) • (dotProduct S_t S_t • S) := Iff.rfl

/-- Space-time derivative swap equivalence for the order-$\mu^2$ integrable system
(Eq. (4.1) $\leftrightarrow$ Eq. (3.25)). -/
theorem timeEvoHigher_iff_dualSwap (c : ℂ) (S S_x S_xx S_t sig sig_x sig_t : Fin 3 → ℂ) :
    SatisfiesTimeEvoHigherVec c S S_x S_xx S_t sig sig_x sig_t ↔
      SatisfiesHigherU2Vec c S S_t S_x S_xx sig sig_t sig_x := by
  rw [satisfiesTimeEvoHigherVec_def, satisfiesHigherU2Vec_def]

/-- PDE space-time coordinate swap $(x, t) \mapsto (t, x)$ for Eq. (4.1). -/
theorem timeEvoHigher_pde_iff_dualSwap (c : ℂ) (S sig : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) :
    let S_swap : ℝ → ℝ → Fin 3 → ℂ := fun u v ↦ S v u;
    let sig_swap : ℝ → ℝ → Fin 3 → ℂ := fun u v ↦ sig v u;
    SatisfiesTimeEvoHigherVec c (S x t) (deriv (fun y ↦ S y t) x)
        (deriv (fun y ↦ deriv (fun u ↦ S u t) y) x) (deriv (fun s ↦ S x s) t)
        (sig x t) (deriv (fun y ↦ sig y t) x) (deriv (fun s ↦ sig x s) t) ↔
      SatisfiesHigherU2Vec c (S_swap t x) (deriv (fun y ↦ S_swap y x) t)
        (deriv (fun s ↦ S_swap t s) x) (deriv (fun s ↦ deriv (fun τ ↦ S_swap t τ) s) x)
        (sig_swap t x) (deriv (fun y ↦ sig_swap y x) t) (deriv (fun s ↦ sig_swap t s) x) := by
  dsimp only
  exact timeEvoHigher_iff_dualSwap c (S x t) (deriv (fun y ↦ S y t) x)
    (deriv (fun y ↦ deriv (fun u ↦ S u t) y) x) (deriv (fun s ↦ S x s) t)
    (sig x t) (deriv (fun y ↦ sig y t) x) (deriv (fun s ↦ sig x s) t)

/-- Space-time derivative swap equivalence for the dual Landau--Lifshitz equation
(Eq. (4.2) $\leftrightarrow$ Eq. (3.18)). -/
theorem timeEvoDual_iff_dualSwap (c : ℂ) (S S_x S_t S_tt : Fin 3 → ℂ) :
    SatisfiesTimeEvoDualVec c S S_x S_t S_tt ↔
      SatisfiesDualEoMVec c S S_t S_tt S_x := by
  rw [satisfiesTimeEvoDualVec_def, satisfiesDualEoMVec_def]

/-- PDE space-time coordinate swap $(x, t) \mapsto (t, x)$ for Eq. (4.2). -/
theorem timeEvoDual_pde_iff_dualSwap (c : ℂ) (S : ℝ → ℝ → Fin 3 → ℂ) (x t : ℝ) :
    let S_swap : ℝ → ℝ → Fin 3 → ℂ := fun u v ↦ S v u;
    SatisfiesTimeEvoDualVec c (S x t) (deriv (fun y ↦ S y t) x) (deriv (fun s ↦ S x s) t)
        (deriv (fun s ↦ deriv (fun τ ↦ S x τ) s) t) ↔
      SatisfiesDualEoMVec c (S_swap t x) (deriv (fun y ↦ S_swap y x) t)
        (deriv (fun u ↦ deriv (fun τ ↦ S_swap τ x) u) t) (deriv (fun s ↦ S_swap t s) x) := by
  dsimp only
  rw [satisfiesTimeEvoDualVec_def, satisfiesDualEoMVec_def]

end SpaceTimeSwap

end

end Papers.arxiv_1811_08770

end
