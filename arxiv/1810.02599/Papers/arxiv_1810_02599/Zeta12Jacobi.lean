module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minglong Qi, Shenwu Xiong, "On a Theorem of
   Kyureghyan and Pott", arXiv:1810.02599, https://arxiv.org/abs/1810.02599. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_02599.QuadCharSums

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Ring `ℤ[ζ₁₂]` and Master Jacobi Sum Norm Theorem for arXiv:1810.02599

This module constructs the pure-integer 4-coordinate cyclotomic ring `Zeta12Int`
($\mathbb{Z}[\zeta_{12}] \cong \mathbb{Z}[t]/(t^4 - t^2 + 1)$) with complex conjugation and
proves the unified Jacobi sum norm identity $J(\psi, \eta) \overline{J(\psi, \eta)} = q$
for unitary multiplicative characters $\psi$ orthogonal to $1$ and $\eta$.
-/

public section

namespace Papers.arxiv_1810_02599

open Finset

/-! ### 3. Internal cyclotomic ring `ℤ[ζ₁₂]` and master Jacobi sum norm theorem -/

section Cyclotomic12Jacobi

/-- The ring $\mathbb{Z}[\zeta_{12}] \cong \mathbb{Z}[t]/(t^4 - t^2 + 1)$ in the power basis
$(1, \zeta, \zeta^2, \zeta^3)$, used internally to evaluate quartic, cubic, and duodecic Jacobi
sums in pure integer arithmetic. -/
@[ext]
structure Zeta12Int where
  /-- Constant coordinate (coefficient of `1`). -/
  c0 : ℤ
  /-- Coefficient of `ζ₁₂`. -/
  c1 : ℤ
  /-- Coefficient of `ζ₁₂²`. -/
  c2 : ℤ
  /-- Coefficient of `ζ₁₂³`. -/
  c3 : ℤ
deriving DecidableEq

/-- Component operation on `Zeta12Int`. -/
def Zeta12Int.zero : Zeta12Int := ⟨0, 0, 0, 0⟩
/-- Component operation on `Zeta12Int`. -/
def Zeta12Int.one : Zeta12Int := ⟨1, 0, 0, 0⟩
/-- Component operation on `Zeta12Int`. -/
def Zeta12Int.add (x y : Zeta12Int) : Zeta12Int :=
  ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
/-- Component operation on `Zeta12Int`. -/
def Zeta12Int.neg (x : Zeta12Int) : Zeta12Int :=
  ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩
/-- Component operation on `Zeta12Int`. -/
def Zeta12Int.mul (x y : Zeta12Int) : Zeta12Int :=
  ⟨x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1 - x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2⟩
/-- Component operation on `Zeta12Int`. -/
def Zeta12Int.ofInt (n : ℤ) : Zeta12Int := ⟨n, 0, 0, 0⟩

instance instZeroZeta12Int : Zero Zeta12Int := ⟨Zeta12Int.zero⟩
instance instOneZeta12Int : One Zeta12Int := ⟨Zeta12Int.one⟩
instance instAddZeta12Int : Add Zeta12Int := ⟨Zeta12Int.add⟩
instance instNegZeta12Int : Neg Zeta12Int := ⟨Zeta12Int.neg⟩
instance instMulZeta12Int : Mul Zeta12Int := ⟨Zeta12Int.mul⟩

/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_add_c0 (x y : Zeta12Int) : (x + y).c0 = x.c0 + y.c0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_add_c1 (x y : Zeta12Int) : (x + y).c1 = x.c1 + y.c1 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_add_c2 (x y : Zeta12Int) : (x + y).c2 = x.c2 + y.c2 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_add_c3 (x y : Zeta12Int) : (x + y).c3 = x.c3 + y.c3 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_neg_c0 (x : Zeta12Int) : (-x).c0 = -x.c0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_neg_c1 (x : Zeta12Int) : (-x).c1 = -x.c1 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_neg_c2 (x : Zeta12Int) : (-x).c2 = -x.c2 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_neg_c3 (x : Zeta12Int) : (-x).c3 = -x.c3 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_mul_c0 (x y : Zeta12Int) :
    (x * y).c0 = x.c0 * y.c0 - x.c1 * y.c3 - x.c2 * y.c2 - x.c3 * y.c1 - x.c3 * y.c3 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_mul_c1 (x y : Zeta12Int) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - x.c2 * y.c3 - x.c3 * y.c2 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_mul_c2 (x y : Zeta12Int) :
    (x * y).c2 =
      x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_zero_c0 : (0 : Zeta12Int).c0 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_zero_c1 : (0 : Zeta12Int).c1 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_zero_c2 : (0 : Zeta12Int).c2 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_zero_c3 : (0 : Zeta12Int).c3 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_one_c0 : (1 : Zeta12Int).c0 = 1 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_one_c1 : (1 : Zeta12Int).c1 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_one_c2 : (1 : Zeta12Int).c2 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_one_c3 : (1 : Zeta12Int).c3 = 0 := by rfl
/-- Coordinate projection lemma for `Zeta12Int`. -/
theorem z12_mul_c3 (x y : Zeta12Int) :
    (x * y).c3 =
      x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2 := by rfl

instance instCommRingZeta12Int : CommRing Zeta12Int where
  zero := Zeta12Int.zero
  one := Zeta12Int.one
  add := Zeta12Int.add
  neg := Zeta12Int.neg
  mul := Zeta12Int.mul
  sub x y := Zeta12Int.add x (Zeta12Int.neg y)
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast n := Zeta12Int.ofInt n
  intCast n := Zeta12Int.ofInt n
  add_assoc a b c := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3] <;> ring
  zero_add a := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_zero_c0, z12_zero_c1, z12_zero_c2, z12_zero_c3] <;> ring
  add_zero a := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_zero_c0, z12_zero_c1, z12_zero_c2, z12_zero_c3] <;> ring
  add_comm a b := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3] <;> ring
  neg_add_cancel a := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      Zeta12Int.neg, z12_zero_c0, z12_zero_c1, z12_zero_c2, z12_zero_c3] <;> ring
  sub_eq_add_neg _ _ := by rfl
  mul_assoc a b c := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;> ring
  one_mul a := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3,
      z12_one_c0, z12_one_c1, z12_one_c2, z12_one_c3] <;> ring
  mul_one a := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3,
      z12_one_c0, z12_one_c1, z12_one_c2, z12_one_c3] <;> ring
  left_distrib a b c := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;> ring
  right_distrib a b c := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;> ring
  zero_mul a := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3,
      z12_zero_c0, z12_zero_c1, z12_zero_c2, z12_zero_c3] <;> ring
  mul_zero a := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3,
      z12_zero_c0, z12_zero_c1, z12_zero_c2, z12_zero_c3] <;> ring
  mul_comm a b := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;> ring
  natCast_zero := by ext <;> rfl
  natCast_succ n := by
    ext <;> simp only [Zeta12Int.ofInt, z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_one_c0, z12_one_c1, z12_one_c2, z12_one_c3] <;> omega
  intCast_ofNat n := by ext <;> rfl
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -(n + 1 : ℤ); omega
    · rfl
    · rfl
    · rfl

/-- Complex conjugation ring homomorphism on `Zeta12Int`. -/
def Zeta12Int.conj : Zeta12Int →+* Zeta12Int where
  toFun x := ⟨x.c0 + x.c2, x.c1, -x.c2, -x.c1 - x.c3⟩
  map_one' := by ext <;> rfl
  map_mul' x y := by
    ext <;> simp only [z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;> ring
  map_zero' := by ext <;> rfl
  map_add' x y := by
    ext <;> simp only [z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3] <;> ring

/-- Coordinate projection of `Zeta12Int.conj`. -/
theorem z12_conj_apply (x : Zeta12Int) :
    Zeta12Int.conj x = ⟨x.c0 + x.c2, x.c1, -x.c2, -x.c1 - x.c3⟩ := by rfl

/-- Norm formula in `Zeta12Int` for Gaussian-type elements `⟨a, 0, 0, b⟩`. -/
theorem z12_mul_conj_gauss_c0 (a b : ℤ) :
    ((⟨a, 0, 0, b⟩ : Zeta12Int) * Zeta12Int.conj ⟨a, 0, 0, b⟩).c0 = a ^ 2 + b ^ 2 := by
  rw [z12_conj_apply, z12_mul_c0]; ring

/-- Norm formula in `Zeta12Int` for Eisenstein-type elements `⟨a, 0, b, 0⟩`. -/
theorem z12_mul_conj_eisenstein_c0 (a b : ℤ) :
    ((⟨a, 0, b, 0⟩ : Zeta12Int) * Zeta12Int.conj ⟨a, 0, b, 0⟩).c0 = a ^ 2 + a * b + b ^ 2 := by
  rw [z12_conj_apply, z12_mul_c0]; ring

/-- Primitive 12th root of unity $\zeta_{12}$ in `Zeta12Int`. -/
def zeta12 : Zeta12Int := ⟨0, 1, 0, 0⟩
/-- Imaginary unit $i = \zeta_{12}^3$ in `Zeta12Int`. -/
def imagUnit : Zeta12Int := ⟨0, 0, 0, 1⟩
/-- Primitive cube root of unity $\omega = \zeta_{12}^4$ in `Zeta12Int`. -/
def omega3 : Zeta12Int := ⟨-1, 0, 1, 0⟩

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_pow_three : zeta12 ^ 3 = imagUnit := by decide
/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_pow_four : zeta12 ^ 4 = omega3 := by decide
/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_pow_twelve : zeta12 ^ 12 = 1 := by decide
/-- Algebraic identity for `imagUnit` in `Zeta12Int`. -/
theorem imagUnit_pow_four : imagUnit ^ 4 = 1 := by decide
/-- Algebraic identity for `omega3` in `Zeta12Int`. -/
theorem omega3_pow_three : omega3 ^ 3 = 1 := by decide
/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_mul_conj : zeta12 * Zeta12Int.conj zeta12 = 1 := by decide
/-- Algebraic identity for `imagUnit` in `Zeta12Int`. -/
theorem imagUnit_mul_conj : imagUnit * Zeta12Int.conj imagUnit = 1 := by decide
/-- Algebraic identity for `omega3` in `Zeta12Int`. -/
theorem omega3_mul_conj : omega3 * Zeta12Int.conj omega3 = 1 := by decide

/-- Integer cast into `Zeta12Int`. -/
theorem intCast_zeta12 (n : ℤ) : (n : Zeta12Int) = ⟨n, 0, 0, 0⟩ := by rfl
/-- Constant coordinate of an integer cast into `Zeta12Int`. -/
theorem z12_intCast_c0 (n : ℤ) : (n : Zeta12Int).c0 = n := by rfl
/-- Constant coordinate of a natural-number cast into `Zeta12Int`. -/
theorem z12_natCast_c0 (n : ℕ) : (n : Zeta12Int).c0 = (n : ℤ) := by rfl
/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_conj_intCast (n : ℤ) : Zeta12Int.conj (n : Zeta12Int) = (n : Zeta12Int) := by
  ext <;> simp [intCast_zeta12, Zeta12Int.conj]

/-- Algebraic identity `(-1 : Zeta12Int) ^ 4 = 1`. -/
theorem z12_neg_one_pow_four : (-1 : Zeta12Int) ^ 4 = 1 := by decide
/-- Algebraic identity `(-1 : Zeta12Int) ^ 6 = 1`. -/
theorem z12_neg_one_pow_six : (-1 : Zeta12Int) ^ 6 = 1 := by decide
/-- Algebraic identity `omega3 ^ 6 = 1`. -/
theorem z12_omega3_pow_six : omega3 ^ 6 = 1 := by decide
/-- Algebraic identity `zeta12 ^ 6 = -1`. -/
theorem z12_zeta12_pow_six : zeta12 ^ 6 = -1 := by decide

/-- Constant coordinate of a 4-term integer sum in `Zeta12Int`. -/
theorem z12_sum4_one_c0 (a0 a1 a2 a3 : ℤ) :
    ((a0 : Zeta12Int) + a1 + a2 + a3).c0 = a0 + a1 + a2 + a3 := by
  simp only [z12_add_c0, z12_intCast_c0]

/-- Constant coordinate of a 4-term alternating integer sum in `Zeta12Int`. -/
theorem z12_sum4_neg_one_c0 (a0 a1 a2 a3 : ℤ) :
    ((-1 : Zeta12Int) ^ 0 * a0 + (-1 : Zeta12Int) ^ 1 * a1 +
      (-1 : Zeta12Int) ^ 2 * a2 + (-1 : Zeta12Int) ^ 3 * a3).c0 =
      a0 - a1 + a2 - a3 := by
  have h0 : (-1 : Zeta12Int) ^ 0 = ⟨1, 0, 0, 0⟩ := by decide
  have h1 : (-1 : Zeta12Int) ^ 1 = ⟨-1, 0, 0, 0⟩ := by decide
  have h2 : (-1 : Zeta12Int) ^ 2 = ⟨1, 0, 0, 0⟩ := by decide
  have h3 : (-1 : Zeta12Int) ^ 3 = ⟨-1, 0, 0, 0⟩ := by decide
  rw [h0, h1, h2, h3]
  simp only [intCast_zeta12, z12_add_c0, z12_mul_c0]
  ring

/-- Evaluation of a 4-term sum weighted by powers of `imagUnit`. -/
theorem z12_sum4_imagUnit (a0 a1 a2 a3 : ℤ) :
    imagUnit ^ 0 * (a0 : Zeta12Int) + imagUnit ^ 1 * (a1 : Zeta12Int) +
      imagUnit ^ 2 * (a2 : Zeta12Int) + imagUnit ^ 3 * (a3 : Zeta12Int) =
      ⟨a0 - a2, 0, 0, a1 - a3⟩ := by
  have h0 : imagUnit ^ 0 = ⟨1, 0, 0, 0⟩ := by decide
  have h1 : imagUnit ^ 1 = ⟨0, 0, 0, 1⟩ := by decide
  have h2 : imagUnit ^ 2 = ⟨-1, 0, 0, 0⟩ := by decide
  have h3 : imagUnit ^ 3 = ⟨0, 0, 0, -1⟩ := by decide
  rw [h0, h1, h2, h3]
  ext <;>
    simp only [intCast_zeta12, z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;>
    ring

/-- Constant coordinate of a 3-term integer sum in `Zeta12Int`. -/
theorem z12_sum3_one_c0 (a0 a1 a2 : ℤ) :
    ((a0 : Zeta12Int) + a1 + a2).c0 = a0 + a1 + a2 := by
  simp only [z12_add_c0, z12_intCast_c0]

/-- Evaluation of a 3-term sum weighted by powers of `omega3`. -/
theorem z12_sum3_omega3 (a0 a1 a2 : ℤ) :
    omega3 ^ 0 * (a0 : Zeta12Int) + omega3 ^ 1 * (a1 : Zeta12Int) +
      omega3 ^ 2 * (a2 : Zeta12Int) = ⟨a0 - a1, 0, a1 - a2, 0⟩ := by
  have h0 : omega3 ^ 0 = ⟨1, 0, 0, 0⟩ := by decide
  have h1 : omega3 ^ 1 = ⟨-1, 0, 1, 0⟩ := by decide
  have h2 : omega3 ^ 2 = ⟨0, 0, -1, 0⟩ := by decide
  rw [h0, h1, h2]
  ext <;>
    simp only [intCast_zeta12, z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;>
    ring

/-- Constant coordinate of a 6-term alternating integer sum in `Zeta12Int`. -/
theorem z12_sum6_neg_one_c0 (a0 a1 a2 a3 a4 a5 : ℤ) :
    ((-1 : Zeta12Int) ^ 0 * a0 + (-1 : Zeta12Int) ^ 1 * a1 +
      (-1 : Zeta12Int) ^ 2 * a2 + (-1 : Zeta12Int) ^ 3 * a3 +
      (-1 : Zeta12Int) ^ 4 * a4 + (-1 : Zeta12Int) ^ 5 * a5).c0 =
      a0 - a1 + a2 - a3 + a4 - a5 := by
  have h0 : (-1 : Zeta12Int) ^ 0 = ⟨1, 0, 0, 0⟩ := by decide
  have h1 : (-1 : Zeta12Int) ^ 1 = ⟨-1, 0, 0, 0⟩ := by decide
  have h2 : (-1 : Zeta12Int) ^ 2 = ⟨1, 0, 0, 0⟩ := by decide
  have h3 : (-1 : Zeta12Int) ^ 3 = ⟨-1, 0, 0, 0⟩ := by decide
  have h4 : (-1 : Zeta12Int) ^ 4 = ⟨1, 0, 0, 0⟩ := by decide
  have h5 : (-1 : Zeta12Int) ^ 5 = ⟨-1, 0, 0, 0⟩ := by decide
  rw [h0, h1, h2, h3, h4, h5]
  simp only [intCast_zeta12, z12_add_c0, z12_mul_c0]
  ring

/-- Evaluation of the symmetric 6-term sum weighted by powers of `zeta12`. -/
theorem z12_sum6_zeta12 (e0 e1 e2 e3 : ℤ) :
    zeta12 ^ 0 * (e0 : Zeta12Int) + zeta12 ^ 1 * (e1 : Zeta12Int) +
      zeta12 ^ 2 * (e2 : Zeta12Int) + zeta12 ^ 3 * (e3 : Zeta12Int) +
      zeta12 ^ 4 * ((-e2 : ℤ) : Zeta12Int) + zeta12 ^ 5 * (e1 : Zeta12Int) =
      ⟨e0 + e2, 0, 0, e1 + e3⟩ := by
  have h0 : zeta12 ^ 0 = ⟨1, 0, 0, 0⟩ := by decide
  have h1 : zeta12 ^ 1 = ⟨0, 1, 0, 0⟩ := by decide
  have h2 : zeta12 ^ 2 = ⟨0, 0, 1, 0⟩ := by decide
  have h3 : zeta12 ^ 3 = ⟨0, 0, 0, 1⟩ := by decide
  have h4 : zeta12 ^ 4 = ⟨-1, 0, 1, 0⟩ := by decide
  have h5 : zeta12 ^ 5 = ⟨0, -1, 0, 1⟩ := by decide
  rw [h0, h1, h2, h3, h4, h5]
  ext <;>
    simp only [intCast_zeta12, z12_add_c0, z12_add_c1, z12_add_c2, z12_add_c3,
      z12_mul_c0, z12_mul_c1, z12_mul_c2, z12_mul_c3] <;>
    ring

/-- Explicit coordinate formula for `zeta12`. -/
theorem zeta12_eq : zeta12 = ⟨0, 1, 0, 0⟩ := by rfl
/-- Explicit coordinate formula for `imagUnit`. -/
theorem imagUnit_eq : imagUnit = ⟨0, 0, 0, 1⟩ := by rfl
/-- Explicit coordinate formula for `omega3`. -/
theorem omega3_eq : omega3 = ⟨-1, 0, 1, 0⟩ := by rfl

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_sum_range_four_i :
    ∑ j ∈ Finset.range 4, imagUnit ^ j = 0 := by
  decide

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_sum_range_four_neg_i :
    ∑ j ∈ Finset.range 4, (imagUnit * (-1 : Zeta12Int)) ^ j = 0 := by
  decide

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_sum_range_three_omega :
    ∑ j ∈ Finset.range 3, omega3 ^ j = 0 := by
  decide

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_sum_range_six_neg_omega :
    ∑ j ∈ Finset.range 6, (omega3 * (-1 : Zeta12Int)) ^ j = 0 := by
  decide

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_sum_range_twelve_zeta :
    ∑ j ∈ Finset.range 12, zeta12 ^ j = 0 := by
  decide

/-- Algebraic identity in `Zeta12Int`. -/
theorem zeta12_sum_range_twelve_neg_zeta :
    ∑ j ∈ Finset.range 12, (zeta12 * (-1 : Zeta12Int)) ^ j = 0 := by
  decide

/-- Construct a multiplicative character `Fˣ →* Zeta12Int` sending `α` to `r` where `r ^ d = 1`
and `d ∣ q - 1`. -/
noncomputable def powChar {F : Type*} [Field F] [Fintype F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d : ℕ}
    (hd : d ∣ Fintype.card F - 1) {r : Zeta12Int} (hr : r ^ d = 1) :
    Fˣ →* Zeta12Int where
  toFun u := r ^ (primitiveRoot_exists_pow_eq hα u.ne_zero).choose
  map_one' := by
    have hspec := (primitiveRoot_exists_pow_eq hα (1 : Fˣ).ne_zero).choose_spec
    have h0 : (primitiveRoot_exists_pow_eq hα (1 : Fˣ).ne_zero).choose = 0 := by
      have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
      exact primitiveRoot_pow_inj hα hspec.1 hpos (by simpa using hspec.2)
    rw [h0, pow_zero]
  map_mul' u v := by
    set a := (primitiveRoot_exists_pow_eq hα u.ne_zero).choose
    set b := (primitiveRoot_exists_pow_eq hα v.ne_zero).choose
    set c := (primitiveRoot_exists_pow_eq hα (u * v).ne_zero).choose
    have ha := (primitiveRoot_exists_pow_eq hα u.ne_zero).choose_spec
    have hb := (primitiveRoot_exists_pow_eq hα v.ne_zero).choose_spec
    have hc := (primitiveRoot_exists_pow_eq hα (u * v).ne_zero).choose_spec
    have hpow : α ^ (a + b) = α ^ c := by
      rw [pow_add, ha.2, hb.2, hc.2, Units.val_mul]
    have hmod : a + b ≡ c [MOD Fintype.card F - 1] := by
      have h1 : α ^ ((a + b) % (Fintype.card F - 1)) = α ^ c := by
        rw [← hpow]
        have hqpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
        conv_rhs => rw [← Nat.div_add_mod (a + b) (Fintype.card F - 1)]
        rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
      have hqpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
      have heq := primitiveRoot_pow_inj hα (Nat.mod_lt _ hqpos) hc.1 h1
      change (a + b) % (Fintype.card F - 1) = c % (Fintype.card F - 1)
      rw [heq, Nat.mod_eq_of_lt hc.1]
    have hmod_d : a + b ≡ c [MOD d] := hmod.of_dvd hd
    have hpow_r : ∀ n : ℕ, r ^ n = r ^ (n % d) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n d]
      rw [pow_add, pow_mul, hr, one_pow, one_mul]
    rw [← pow_add, hpow_r c, hpow_r (a + b), hmod_d]

/-- Evaluation of `powChar` on powers of the primitive root. -/
theorem powChar_pow {F : Type*} [Field F] [Fintype F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d : ℕ}
    (hd : d ∣ Fintype.card F - 1) {r : Zeta12Int} (hr : r ^ d = 1) (k : ℕ) :
    powChar hα hd hr (Units.mk0 α (primitiveRoot_ne_zero hα) ^ k) = r ^ k := by
  rw [map_pow]
  congr 1
  change r ^ (primitiveRoot_exists_pow_eq hα (primitiveRoot_ne_zero hα)).choose = r
  have hspec := (primitiveRoot_exists_pow_eq hα (primitiveRoot_ne_zero hα)).choose_spec
  by_cases hq2 : Fintype.card F = 2
  · have hd1 : d ∣ 1 := by rw [hq2] at hd; exact hd
    have hd_eq : d = 1 := Nat.dvd_one.mp hd1
    subst hd_eq
    rw [pow_one] at hr
    rw [hr, one_pow]
  · have h1lt : 1 < Fintype.card F - 1 := by
      have := Fintype.one_lt_card (α := F); omega
    have heq : (primitiveRoot_exists_pow_eq hα (primitiveRoot_ne_zero hα)).choose = 1 :=
      primitiveRoot_pow_inj hα hspec.1 h1lt (by simpa using hspec.2)
    rw [heq, pow_one]

/-- The trivial `powChar` with `r = 1` evaluates to `1` everywhere. -/
theorem z12_powChar_one {F : Type*} [Field F] [Fintype F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d : ℕ}
    (hd : d ∣ Fintype.card F - 1) (u : Fˣ) :
    powChar hα hd (one_pow d) u = 1 := by
  obtain ⟨n, _, hn⟩ := primitiveRoot_exists_pow_eq hα u.ne_zero
  have hu : u = Units.mk0 α (primitiveRoot_ne_zero hα) ^ n := Units.ext (by simpa using hn.symm)
  rw [hu, powChar_pow, one_pow]

/-- Master Jacobi sum norm theorem in `Zeta12Int`:
if `ψ : Fˣ →* Zeta12Int` is unitary and orthogonal to `1` and `η`, then
`J(ψ, η) * conj (J(ψ, η)) = Fintype.card F`. -/
theorem jacobiSum_mul_conj_eq_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (ψ : Fˣ →* Zeta12Int)
    (hunit : ∀ u : Fˣ, ψ u * Zeta12Int.conj (ψ u) = 1)
    (hsum1 : ∑ u : Fˣ, ψ u = 0)
    (hsumη : ∑ u : Fˣ, ψ u * (quadraticChar F (u : F) : Zeta12Int) = 0) :
    (∑ u : Fˣ, ψ u * (quadraticChar F ((u : F) + 1) : Zeta12Int)) *
      Zeta12Int.conj (∑ u : Fˣ, ψ u * (quadraticChar F ((u : F) + 1) : Zeta12Int)) =
      (Fintype.card F : Zeta12Int) := by
  rw [map_sum, Finset.sum_mul_sum]
  have hrew : ∀ u v : Fˣ,
      (ψ u * (quadraticChar F ((u : F) + 1) : Zeta12Int)) *
        Zeta12Int.conj (ψ v * (quadraticChar F ((v : F) + 1) : Zeta12Int)) =
      ψ (u * v⁻¹) *
        ((quadraticChar F ((u : F) + 1) * quadraticChar F ((v : F) + 1) : ℤ) : Zeta12Int) := by
    intro u v
    rw [map_mul, zeta12_conj_intCast, map_mul, Int.cast_mul]
    have hinv : ψ v⁻¹ = Zeta12Int.conj (ψ v) := by
      have h1 : ψ v * ψ v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc ψ v⁻¹ = ψ v⁻¹ * 1 := (mul_one _).symm
        _ = ψ v⁻¹ * (ψ v * Zeta12Int.conj (ψ v)) := by rw [hunit v]
        _ = (ψ v * ψ v⁻¹) * Zeta12Int.conj (ψ v) := by ring
        _ = Zeta12Int.conj (ψ v) := by rw [h1, one_mul]
    rw [hinv]
    ring
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hchange : ∀ v : Fˣ,
      ∑ u : Fˣ, ψ (u * v⁻¹) *
        ((quadraticChar F ((u : F) + 1) * quadraticChar F ((v : F) + 1) : ℤ) : Zeta12Int) =
      ∑ w : Fˣ, ψ w *
        ((quadraticChar F ((w : F) * (v : F) + 1) * quadraticChar F ((v : F) + 1) : ℤ) :
          Zeta12Int) := by
    intro v
    refine Fintype.sum_equiv (Equiv.mulRight v⁻¹) _ _ fun u ↦ ?_
    simp [Units.val_mul]
  simp_rw [hchange]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hinner : ∀ w : Fˣ,
      ∑ v : Fˣ, ((quadraticChar F ((w : F) * (v : F) + 1) *
          quadraticChar F ((v : F) + 1) : ℤ) : Zeta12Int) =
      if w = 1 then ((Fintype.card F : ℤ) - 2 : Zeta12Int)
      else ((-quadraticChar F (w : F) - 1 : ℤ) : Zeta12Int) := by
    intro w
    rw [← Int.cast_sum]
    have hbij : ∑ v : Fˣ, quadraticChar F ((w : F) * (v : F) + 1) *
          quadraticChar F ((v : F) + 1) =
        ∑ v ∈ (Finset.univ : Finset F).erase 0,
          quadraticChar F ((w : F) * v + 1) * quadraticChar F (v + 1) := by
      refine Finset.sum_bij (fun v _ ↦ (v : F)) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_erase.mpr ⟨v.ne_zero, Finset.mem_univ _⟩
      · intro v₁ _ v₂ _ h; exact Units.ext h
      · intro x hx; exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    by_cases hw : w = 1
    · rw [ite_eq_left hw, hw, Units.val_one]
      have hsq_sum : ∑ v ∈ (Finset.univ : Finset F).erase 0,
          quadraticChar F (1 * v + 1) * quadraticChar F (v + 1) = (Fintype.card F : ℤ) - 2 := by
        have hm1_mem : (-1 : F) ∈ (Finset.univ : Finset F).erase 0 :=
          Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hm1_mem]
        have hterm : quadraticChar F (1 * (-1 : F) + 1) * quadraticChar F ((-1 : F) + 1) = 0 := by
          simp
        rw [hterm, zero_add]
        have hones : ∀ v ∈ ((Finset.univ : Finset F).erase 0).erase (-1),
            quadraticChar F (1 * v + 1) * quadraticChar F (v + 1) = 1 := by
          intro v hv
          have hv1 : v + 1 ≠ 0 := fun h0 ↦
            (Finset.mem_erase.mp hv).1 (eq_neg_of_add_eq_zero_left h0)
          rw [one_mul, ← sq, quadraticChar_sq_one hv1]
        rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hm1_mem, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
          Finset.card_univ]
        have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
        omega
      rw [hsq_sum]
      push_cast
      rfl
    · rw [ite_eq_right hw]
      have hw1 : (w : F) ≠ 1 := fun h ↦ hw (Units.ext h)
      rw [sum_quadraticChar_mul_linear hodd hw1]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fˣ))]
  rw [ite_eq_left rfl, map_one, one_mul]
  have herase : ∑ w ∈ (Finset.univ : Finset Fˣ).erase 1,
      ψ w * (if w = 1 then ((Fintype.card F : ℤ) - 2 : Zeta12Int)
        else ((-quadraticChar F (w : F) - 1 : ℤ) : Zeta12Int)) =
      ∑ w ∈ (Finset.univ : Finset Fˣ).erase 1,
        (-(ψ w * (quadraticChar F (w : F) : Zeta12Int)) - ψ w) := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hw).1]
    push_cast
    ring
  rw [herase, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hs1 : ∑ w ∈ (Finset.univ : Finset Fˣ).erase 1, ψ w = -1 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset Fˣ) ψ (Finset.mem_univ (1 : Fˣ))
    rw [map_one, hsum1] at h
    linear_combination h
  have hs2 : ∑ w ∈ (Finset.univ : Finset Fˣ).erase 1,
      ψ w * (quadraticChar F (w : F) : Zeta12Int) = -1 := by
    have h := Finset.add_sum_erase (Finset.univ : Finset Fˣ)
      (fun w ↦ ψ w * (quadraticChar F (w : F) : Zeta12Int)) (Finset.mem_univ (1 : Fˣ))
    rw [map_one, Units.val_one, map_one, Int.cast_one, one_mul, hsumη] at h
    linear_combination h
  rw [hs1, hs2]
  have hcast : ((Fintype.card F : ℤ) : Zeta12Int) = (Fintype.card F : Zeta12Int) := by
    exact Int.cast_natCast (Fintype.card F)
  rw [← hcast]
  ring

/-- Helper rewriting `∑ u : Fˣ, powChar ... u * g u` as a double sum over `j < d` and `k < f`. -/
theorem sum_units_powChar_split {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {d f : ℕ}
    (hq : Fintype.card F = d * f + 1) {r : Zeta12Int} (hr : r ^ d = 1)
    (g : F → Zeta12Int) :
    (∑ u : Fˣ, powChar hα ⟨f, by omega⟩ hr u * g (u : F)) =
      ∑ j ∈ Finset.range d, r ^ j * ∑ k ∈ Finset.range f, g (α ^ (j + k * d)) := by
  have hα0 : α ≠ 0 := primitiveRoot_ne_zero hα
  have hbij : ∑ u : Fˣ, powChar hα ⟨f, by omega⟩ hr u * g (u : F) =
      ∑ n ∈ Finset.range (d * f), r ^ n * g (α ^ n) := by
    refine Finset.sum_bij (fun u _ ↦ (primitiveRoot_exists_pow_eq hα u.ne_zero).choose) ?_ ?_ ?_ ?_
    · intro u _
      have h := (primitiveRoot_exists_pow_eq hα u.ne_zero).choose_spec.1
      exact Finset.mem_range.mpr (by omega)
    · intro u₁ _ u₂ _ heq
      have h1 := (primitiveRoot_exists_pow_eq hα u₁.ne_zero).choose_spec.2
      have h2 := (primitiveRoot_exists_pow_eq hα u₂.ne_zero).choose_spec.2
      exact Units.ext (by rw [← h1, ← h2, heq])
    · intro n hn
      rw [Finset.mem_range] at hn
      refine ⟨Units.mk0 α hα0 ^ n, Finset.mem_univ _, ?_⟩
      have hspec := (primitiveRoot_exists_pow_eq hα (Units.mk0 α hα0 ^ n).ne_zero).choose_spec
      exact primitiveRoot_pow_inj hα hspec.1 (by omega) (by simpa using hspec.2)
    · intro u _
      set n := (primitiveRoot_exists_pow_eq hα u.ne_zero).choose
      have hn := (primitiveRoot_exists_pow_eq hα u.ne_zero).choose_spec.2
      have hu : u = Units.mk0 α hα0 ^ n := Units.ext (by simpa using hn.symm)
      rw [hu, powChar_pow hα ⟨f, by omega⟩ hr n]
      simp
  rw [hbij]
  have hcard : Finset.range (d * f) =
      (Finset.range d ×ˢ Finset.range f).image (fun p ↦ p.1 + p.2 * d) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · intro hn
      have hdpos : 0 < d := by
        by_contra h
        have hd0 : d = 0 := by omega
        rw [hd0, zero_mul] at hn
        omega
      refine ⟨n % d, n / d, ⟨Nat.mod_lt n hdpos, Nat.div_lt_of_lt_mul hn⟩, ?_⟩
      have := Nat.div_add_mod n d
      rw [mul_comm (n / d) d]; omega
    · rintro ⟨j, k, ⟨hj, hk⟩, rfl⟩
      have hk1 : k + 1 ≤ f := hk
      calc j + k * d < d + k * d := Nat.add_lt_add_right hj _
        _ = (k + 1) * d := by ring
        _ ≤ f * d := Nat.mul_le_mul_right d hk1
        _ = d * f := mul_comm f d
  rw [hcard, Finset.sum_image, Finset.sum_product]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, mul_comm k d, pow_mul, hr, one_pow, mul_one]
  · intro ⟨j₁, k₁⟩ h₁ ⟨j₂, k₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h₁ h₂
    have hj : j₁ = j₂ := by
      have h1 : (j₁ + k₁ * d) % d = j₁ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1]
      have h2 : (j₂ + k₂ * d) % d = j₂ := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1]
      rw [← h1, ← h2, heq]
    subst hj
    have hdpos : 0 < d := by omega
    have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hdpos (by omega)
    rw [hk]

end Cyclotomic12Jacobi


end Papers.arxiv_1810_02599
