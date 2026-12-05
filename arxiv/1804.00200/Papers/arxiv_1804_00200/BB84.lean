module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Mavroeidis, Kamer Vishi, Mateusz
   D. Zych, Audun Jøsang, "The Impact of Quantum Computing on Present Cryptography",
   arXiv:1804.00200, https://arxiv.org/abs/1804.00200, DOI:
   https://doi.org/10.14569/IJACSA.2018.090354. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Key Distribution and the BB84 Protocol (Section 5.1 of `arXiv:1804.00200`)

Formalizes the quantum-mechanical state space, Born-rule measurement statistics, sifted-key
correctness, and intercept-resend eavesdropping disturbance of the Bennett–Brassard 1984 (BB84)
protocol described in Section 5.1 (`main.tex:663-726`) of Mavroeidis, Vishi, Zych, and Jøsang
(`arXiv:1804.00200`):

- **Polarization Bases & Four Non-Orthogonal States** (`main.tex:676, 712`): rectilinear basis
  (`0° ↔ false`, `90° ↔ true`) and diagonal basis (`135° ↔ false`, `45° ↔ true`) in the canonical
  single-qubit Hilbert space `EuclideanSpace ℂ Bool`.
- **Exact Born-Rule Probabilities & Sifted Key Agreement** (`main.tex:712`): matching bases agree
  deterministically (probability `1`), mismatched bases yield completely uniform outcomes
  (probability `1/2`), and noiseless basis sifting guarantees identical shared key bits.
- **Intercept-Resend Eavesdropping Detection** (`main.tex:666, 710`): measuring in a uniformly
  random basis and resending the collapsed state induces an exact `1 / 4` (`25%`) bit-error rate
  on sifted bits, yielding detection probability `1 - (3 / 4) ^ m → 1` across `m` test bits.

## Main definitions & results

- `BB84Basis`, `bb84State`, `bb84MeasureProb`, `bb84InterceptResendProb`
- `bb84Basis_orthonormal`, `norm_bb84State`, `bb84_cross_basis_inner_norm`
- `bb84MeasureProb_same_basis`, `bb84MeasureProb_diff_basis`, `bb84MeasureProb_sum_one`,
  `bb84_sifted_key_agreement`
- `bb84_interceptResend_error_prob`, `bb84_interceptResend_agree_prob`,
  `bb84_eavesdropper_detection_tendsto`
-/

public section

namespace Papers.arxiv_1804_00200

open Cslib.Quantum

/-- The two BB84 polarization measurement bases (`main.tex:712`):
`rectilinear` (Base 1: `0°` / `90°`) and `diagonal` (Base 2: `135°` / `45°`). -/
inductive BB84Basis : Type
  /-- Rectilinear (computational) basis: `0°` represents bit `0` and `90°` represents bit `1`. -/
  | rectilinear
  /-- Diagonal (Hadamard) basis: `135°` represents bit `0` and `45°` represents bit `1`. -/
  | diagonal
  deriving DecidableEq

/-- Canonical single-qubit polarization state `|ψ_{B,b}⟩ ∈ EuclideanSpace ℂ Bool` for BB84 basis
`B` and bit `b` (`main.tex:712`):
- `rectilinear, false` (`0°`): `|0⟩`
- `rectilinear, true` (`90°`): `|1⟩`
- `diagonal, false` (`135°`): `(|0⟩ - |1⟩) / √2`
- `diagonal, true` (`45°`): `(|0⟩ + |1⟩) / √2`. -/
noncomputable def bb84State : BB84Basis → Bool → EuclideanSpace ℂ Bool
  | .rectilinear, false => ket false
  | .rectilinear, true => ket true
  | .diagonal, false => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false - ket true)
  | .diagonal, true => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false + ket true)

/-- Evaluating `bb84State .rectilinear false` gives `|0⟩`. -/
@[simp]
theorem bb84State_rectilinear_false : bb84State .rectilinear false = ket false := by
  unfold bb84State
  rfl

/-- Evaluating `bb84State .rectilinear true` gives `|1⟩`. -/
@[simp]
theorem bb84State_rectilinear_true : bb84State .rectilinear true = ket true := by
  unfold bb84State
  rfl

/-- Evaluating `bb84State .diagonal false` gives `|−⟩ = (|0⟩ - |1⟩) / √2`. -/
@[simp]
theorem bb84State_diagonal_false :
    bb84State .diagonal false = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false - ket true) := by
  unfold bb84State
  rfl

/-- Evaluating `bb84State .diagonal true` gives `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
@[simp]
theorem bb84State_diagonal_true :
    bb84State .diagonal true = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false + ket true) := by
  unfold bb84State
  rfl

private theorem inner_ket_bool (a b : Bool) :
    @inner ℂ _ _ (ket a) (ket b) = if a = b then 1 else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_bool]
  cases a <;> cases b <;> simp [ket_apply]

private theorem inv_sqrt_two_mul_self :
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [← Complex.ofReal_mul, h]
  norm_num

/-- Each BB84 basis (`rectilinear` or `diagonal`) forms an orthonormal basis of the single-qubit
Hilbert space `EuclideanSpace ℂ Bool` (Section 5.1.1, `main.tex:712`). -/
theorem bb84Basis_orthonormal (B : BB84Basis) : Orthonormal ℂ (bb84State B) := by
  rw [orthonormal_iff_ite]
  intro a b
  cases B with
  | rectilinear =>
    cases a <;> cases b <;> simp [inner_ket_bool]
  | diagonal =>
    cases a <;> cases b <;>
      simp only [bb84State_diagonal_false, bb84State_diagonal_true, inner_smul_left,
        inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        inner_ket_bool, Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, ite_true,
        ite_false]
    · calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 - 0) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (0 - 1)) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 := by ring
        _ = 1 := by rw [inv_sqrt_two_mul_self]; norm_num
    · ring
    · ring
    · calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + 0) + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (0 + 1)) =
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * 2 := by ring
        _ = 1 := by rw [inv_sqrt_two_mul_self]; norm_num

/-- Every BB84 polarization state is a normalized unit vector (`‖ψ‖ = 1`). -/
theorem norm_bb84State (B : BB84Basis) (b : Bool) : ‖bb84State B b‖ = 1 :=
  (bb84Basis_orthonormal B).1 b

/-- Pairwise non-orthogonality of the four BB84 states across bases (`main.tex:676`): the inner
product between any rectilinear state and any diagonal state has modulus `1 / √2 ≠ 0`. -/
theorem bb84_cross_basis_inner_norm (b₁ b₂ : Bool) :
    ‖@inner ℂ _ _ (bb84State .rectilinear b₁) (bb84State .diagonal b₂)‖ = (Real.sqrt 2)⁻¹ := by
  have hpos : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  cases b₁ <;> cases b₂ <;>
    simp only [bb84State_rectilinear_false, bb84State_rectilinear_true,
      bb84State_diagonal_false, bb84State_diagonal_true, inner_smul_right, inner_add_right,
      inner_sub_right, inner_ket_bool, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      sub_zero, add_zero, zero_add, zero_sub, mul_one, mul_neg, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hpos]

/-- Exact Born-rule measurement probability that Bob observes bit `bitBob` when measuring in basis
`bBob` a photon prepared by Alice in basis `bAlice` and bit `bitAlice` (`main.tex:712`). -/
noncomputable def bb84MeasureProb (bAlice : BB84Basis) (bitAlice : Bool)
    (bBob : BB84Basis) (bitBob : Bool) : ℝ :=
  ‖@inner ℂ _ _ (bb84State bBob bitBob) (bb84State bAlice bitAlice)‖ ^ 2

/-- Same-basis determinism (`main.tex:712`): when Bob chooses the same basis as Alice, Bob measures
Alice's bit with probability `1` and the opposite bit with probability `0`. -/
theorem bb84MeasureProb_same_basis (B : BB84Basis) (a b : Bool) :
    bb84MeasureProb B a B b = if a = b then 1 else 0 := by
  unfold bb84MeasureProb
  have horth := (orthonormal_iff_ite.mp (bb84Basis_orthonormal B)) b a
  rw [horth]
  by_cases h : a = b
  · subst h; simp
  · have h' : b ≠ a := Ne.symm h
    simp [h, h']

/-- Mismatched-basis uniformity (`main.tex:712`): when Bob chooses the opposite basis from Alice,
Bob obtains `false` and `true` each with exact probability `1 / 2`, independent of Alice's bit. -/
theorem bb84MeasureProb_diff_basis {B₁ B₂ : BB84Basis} (h : B₁ ≠ B₂) (a b : Bool) :
    bb84MeasureProb B₁ a B₂ b = 1 / 2 := by
  unfold bb84MeasureProb
  cases B₁ <;> cases B₂
  · exact absurd rfl h
  · rw [← norm_inner_symm, bb84_cross_basis_inner_norm, inv_pow, Real.sq_sqrt (by norm_num),
      one_div]
  · rw [bb84_cross_basis_inner_norm, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  · exact absurd rfl h

/-- For every choice of Alice's and Bob's bases and Alice's bit, the Born-rule probabilities sum to
`1` over Bob's two outcomes. -/
theorem bb84MeasureProb_sum_one (B₁ B₂ : BB84Basis) (a : Bool) :
    bb84MeasureProb B₁ a B₂ false + bb84MeasureProb B₁ a B₂ true = 1 := by
  by_cases h : B₁ = B₂
  · subst h
    cases a <;> simp [bb84MeasureProb_same_basis]
  · rw [bb84MeasureProb_diff_basis h, bb84MeasureProb_diff_basis h]
    norm_num

/-- Noiseless BB84 sifted-key agreement (`main.tex:712`): across an `n`-photon exchange where every
measured outcome has strictly positive Born probability, whenever Alice and Bob select the same
basis on round `i`, their bits agree identically. -/
theorem bb84_sifted_key_agreement {n : ℕ}
    (aBasis bBasis : Fin n → BB84Basis) (aBit bBit : Fin n → Bool)
    (hborn : ∀ i, 0 < bb84MeasureProb (aBasis i) (aBit i) (bBasis i) (bBit i))
    {i : Fin n} (hsift : aBasis i = bBasis i) :
    bBit i = aBit i := by
  have hpos := hborn i
  rw [hsift, bb84MeasureProb_same_basis] at hpos
  by_contra hne
  have hne' : aBit i ≠ bBit i := Ne.symm hne
  simp [hne'] at hpos

/-- Marginal probability that Bob obtains bit `b` in basis `B` when Alice sends `(B, a)` and an
intercept-resend eavesdropper Eve measures in a uniformly chosen basis (`rectilinear` or
`diagonal` with probability `1/2` each) and resends her collapsed post-measurement state
(Section 5.1, `main.tex:666, 710-712`). -/
noncomputable def bb84InterceptResendProb (B : BB84Basis) (a b : Bool) : ℝ :=
  (1 / 2 : ℝ) *
    ((bb84MeasureProb B a .rectilinear false * bb84MeasureProb .rectilinear false B b +
      bb84MeasureProb B a .rectilinear true * bb84MeasureProb .rectilinear true B b) +
     (bb84MeasureProb B a .diagonal false * bb84MeasureProb .diagonal false B b +
      bb84MeasureProb B a .diagonal true * bb84MeasureProb .diagonal true B b))

/-- Exact `25%` QBER under intercept-resend eavesdropping (`main.tex:666, 710`): on every sifted
photon (`B_Bob = B_Alice`), an intercept-resend attacker induces a bit flip with probability
exactly `1 / 4`. -/
theorem bb84_interceptResend_error_prob (B : BB84Basis) (a : Bool) :
    bb84InterceptResendProb B a (!a) = 1 / 4 := by
  unfold bb84InterceptResendProb
  cases B <;> cases a <;>
    simp only [Bool.not_false, Bool.not_true, bb84MeasureProb_same_basis,
      bb84MeasureProb_diff_basis (show BB84Basis.rectilinear ≠ BB84Basis.diagonal by decide),
      bb84MeasureProb_diff_basis (show BB84Basis.diagonal ≠ BB84Basis.rectilinear by decide),
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
    norm_num

/-- Under intercept-resend eavesdropping, Alice and Bob agree on a sifted bit with probability
exactly `3 / 4`. -/
theorem bb84_interceptResend_agree_prob (B : BB84Basis) (a : Bool) :
    bb84InterceptResendProb B a a = 3 / 4 := by
  unfold bb84InterceptResendProb
  cases B <;> cases a <;>
    simp only [bb84MeasureProb_same_basis,
      bb84MeasureProb_diff_basis (show BB84Basis.rectilinear ≠ BB84Basis.diagonal by decide),
      bb84MeasureProb_diff_basis (show BB84Basis.diagonal ≠ BB84Basis.rectilinear by decide),
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;>
    norm_num

/-- Asymptotic eavesdropper detection: comparing `m` independent sifted check bits detects an
intercept-resend eavesdropper with probability `1 - (3 / 4) ^ m`, which tends to `1` as `m → ∞`
(Section 5.1, `main.tex:666, 712`). -/
theorem bb84_eavesdropper_detection_tendsto :
    Filter.Tendsto (fun m : ℕ => 1 - (3 / 4 : ℝ) ^ m) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub h0

end Papers.arxiv_1804_00200
