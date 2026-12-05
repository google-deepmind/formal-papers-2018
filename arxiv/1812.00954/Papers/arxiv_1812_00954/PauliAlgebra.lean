module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Hao Low, Vadym Kliuchnikov, Luke
   Schaeffer, "Trading T gates for dirty qubits in state preparation and unitary synthesis",
   arXiv:1812.00954, https://arxiv.org/abs/1812.00954, DOI:
   https://doi.org/10.22331/q-2024-06-17-1375. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_00954.CliffordT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermitian `q`-Qubit Pauli Algebra, Clifford Group, and Symplectic Centralizers

This module builds the algebraic core of the lower-bound counting arguments in Low, Kliuchnikov,
and Schaeffer (`arXiv:1812.00954`, `main.tex:352-398`):

* Hermitian `q`-qubit Pauli matrices `hermPauli a b` (`{I, X, Y, Z}^{⊗ q}`): Hermiticity,
  involution, product and commutation laws, trace orthogonality, exact Pauli basis expansion
  `M = 2^{-q} ∑_{a,b} Tr(M P_{a,b}) P_{a,b}`, and Schur's lemma (`commute_all_pauli_eq_scalar`).
* Signed Pauli group `IsSignedPauli` / `signedPauli`, the `q`-qubit Clifford group
  `IsCliffordMatrix`, generator characterization `isCliffordMatrix_of_gens`, and `π/4`, `π/8`
  Pauli rotations (`pauliRotPi4_isCliffordMatrix`, `pauliRotPi8_mul_clifford`).
* Symplectic centralizer cardinality `pauli_centralizer_card` (`= 4^q / 2` for every non-identity
  Pauli).

## Main definitions

* `hermPauli`, `pauliX`, `pauliZ`, `pauliAnticomm`, `IsSignedPauli`, `signedPauli`,
  `IsCliffordMatrix`, `pauliRotPi4`, `pauliRotPi8`.

## Main results

* `matrix_eq_pauli_expansion`, `commute_all_pauli_eq_scalar`, `signedPauli_inj`,
  `isCliffordMatrix_of_gens`, `pauliRotPi4_isCliffordMatrix`, `pauliRotPi8_mul_clifford`,
  `pauli_centralizer_card`, `signedPauli_centralizer_card_le`.
-/

public section

namespace Papers.arxiv_1812_00954

open Cslib.Quantum Matrix Finset Real Complex
open scoped BigOperators

/-! ### Bit-string primitives and Hermitian `q`-qubit Pauli operators -/

/-- Number of coordinates where both `a` and `b` are `true`. -/
@[expose] def boolDot {q : ℕ} (a b : Fin q → Bool) : ℕ :=
  ∑ j : Fin q, if a j && b j then 1 else 0

/-- Bitwise XOR of two `q`-bit strings. -/
@[expose] def boolXor {q : ℕ} (a b : Fin q → Bool) : Fin q → Bool :=
  fun j ↦ a j ^^ b j

/-- Indicator bit-string with `true` solely at wire `k`. -/
@[expose] def boolSingle {q : ℕ} (k : Fin q) : Fin q → Bool :=
  fun j ↦ decide (j = k)

theorem boolDot_eq_sum {q : ℕ} (a b : Fin q → Bool) :
    boolDot a b = ∑ j : Fin q, if a j && b j then 1 else 0 := rfl

theorem boolDot_false_left {q : ℕ} (b : Fin q → Bool) :
    boolDot (fun _ ↦ false) b = 0 := by simp [boolDot]

theorem boolDot_false_right {q : ℕ} (a : Fin q → Bool) :
    boolDot a (fun _ ↦ false) = 0 := by simp [boolDot]

theorem boolXor_apply {q : ℕ} (a b : Fin q → Bool) (j : Fin q) :
    boolXor a b j = (a j ^^ b j) := rfl

theorem boolSingle_apply {q : ℕ} (k j : Fin q) :
    boolSingle k j = decide (j = k) := rfl

theorem boolDot_boolSingle_left {q : ℕ} (k : Fin q) (b : Fin q → Bool) :
    boolDot (boolSingle k) b = if b k then 1 else 0 := by
  simp only [boolDot, boolSingle]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem boolDot_boolSingle_right {q : ℕ} (a : Fin q → Bool) (k : Fin q) :
    boolDot a (boolSingle k) = if a k then 1 else 0 := by
  simp only [boolDot, boolSingle]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem neg_I_pow_four : (-Complex.I) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; norm_num

private theorem I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; norm_num

private theorem neg_one_pow_four : (-1 : ℂ) ^ 4 = 1 := by norm_num

theorem boolDot_comm {q : ℕ} (a b : Fin q → Bool) : boolDot a b = boolDot b a := by
  simp only [boolDot, Bool.and_comm]

theorem neg_one_pow_boolDot_xor_right {q : ℕ} (b u a : Fin q → Bool) :
    (-1 : ℂ) ^ boolDot b (boolXor u a) =
      (-1 : ℂ) ^ boolDot b u * (-1 : ℂ) ^ boolDot b a := by
  simp only [boolDot, boolXor]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hbool : ∀ x y z : Bool,
      ((-1 : ℂ) ^ if x && (y ^^ z) then 1 else 0) =
      ((-1 : ℂ) ^ if x && y then 1 else 0) * ((-1 : ℂ) ^ if x && z then 1 else 0) := by
    intro x y z; cases x <;> cases y <;> cases z <;> norm_num
  exact hbool (b j) (u j) (a j)

theorem neg_one_pow_boolDot_xor_left {q : ℕ} (a b u : Fin q → Bool) :
    (-1 : ℂ) ^ boolDot (boolXor a b) u =
      (-1 : ℂ) ^ boolDot a u * (-1 : ℂ) ^ boolDot b u := by
  rw [boolDot_comm, neg_one_pow_boolDot_xor_right, boolDot_comm u a, boolDot_comm u b]

theorem boolXor_self {q : ℕ} (a : Fin q → Bool) : boolXor a a = fun _ ↦ false := by
  funext j; simp [boolXor]

theorem boolXor_assoc {q : ℕ} (a b c : Fin q → Bool) :
    boolXor (boolXor a b) c = boolXor a (boolXor b c) := by
  funext j; simp [boolXor]

theorem boolXor_comm {q : ℕ} (a b : Fin q → Bool) : boolXor a b = boolXor b a := by
  funext j; simp [boolXor, Bool.xor_comm]

theorem boolXor_false_right {q : ℕ} (a : Fin q → Bool) :
    boolXor a (fun _ ↦ false) = a := by
  funext j; simp [boolXor]

theorem boolXor_eq_iff {q : ℕ} (u v a : Fin q → Bool) :
    v = boolXor u a ↔ u = boolXor v a := by
  constructor <;> rintro rfl <;> funext j <;> simp [boolXor]

/-- Canonical Hermitian `q`-qubit Pauli matrix `P(a, b) ∈ {I, X, Y, Z}^{⊗ q}`:
`P(a, b)_{u, v} = (-i)^{a · b} (-1)^{b · u}` when `v = u ⊕ a`, and `0` otherwise. -/
noncomputable def hermPauli {q : ℕ} (a b : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  Matrix.of fun u v ↦
    if v = boolXor u a then (-Complex.I) ^ boolDot a b * (-1 : ℂ) ^ boolDot b u else 0

theorem hermPauli_apply {q : ℕ} (a b u v : Fin q → Bool) :
    hermPauli a b u v =
      if v = boolXor u a then (-Complex.I) ^ boolDot a b * (-1 : ℂ) ^ boolDot b u else 0 := by
  rfl

/-- Single-qubit Pauli `X` on wire `k`. -/
@[expose] noncomputable def pauliX {q : ℕ} (k : Fin q) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  hermPauli (boolSingle k) (fun _ ↦ false)

theorem pauliX_eq_hermPauli {q : ℕ} (k : Fin q) :
    pauliX k = hermPauli (boolSingle k) (fun _ ↦ false) := rfl

/-- Single-qubit Pauli `Z` on wire `k`. -/
@[expose] noncomputable def pauliZ {q : ℕ} (k : Fin q) : Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  hermPauli (fun _ ↦ false) (boolSingle k)

theorem pauliZ_eq_hermPauli {q : ℕ} (k : Fin q) :
    pauliZ k = hermPauli (fun _ ↦ false) (boolSingle k) := rfl

theorem hermPauli_zero {q : ℕ} :
    hermPauli (q := q) (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext u v
  simp only [hermPauli_apply, Matrix.one_apply, boolXor_false_right, boolDot, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, pow_zero, mul_one, eq_comm]

theorem hermPauli_conjTranspose {q : ℕ} (a b : Fin q → Bool) :
    (hermPauli a b)ᴴ = hermPauli a b := by
  ext u v
  rw [Matrix.conjTranspose_apply, hermPauli_apply, hermPauli_apply]
  by_cases h : v = boolXor u a
  · have h' : u = boolXor v a := (boolXor_eq_iff u v a).mp h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h),
      RCLike.star_def, map_mul, map_pow, map_pow, map_neg, Complex.conj_I, neg_neg,
      map_neg, map_one, h, neg_one_pow_boolDot_xor_right, boolDot_comm b a]
    have hI : Complex.I ^ boolDot a b * (-1 : ℂ) ^ boolDot a b = (-Complex.I) ^ boolDot a b := by
      rw [← mul_pow]; congr 1; ring
    calc Complex.I ^ boolDot a b * ((-1 : ℂ) ^ boolDot b u * (-1 : ℂ) ^ boolDot a b)
        = (Complex.I ^ boolDot a b * (-1 : ℂ) ^ boolDot a b) * (-1 : ℂ) ^ boolDot b u := by ring
      _ = (-Complex.I) ^ boolDot a b * (-1 : ℂ) ^ boolDot b u := by rw [hI]
  · have h' : u ≠ boolXor v a := fun h' ↦ h ((boolXor_eq_iff u v a).mpr h')
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h),
      star_zero]

/-- Exact product law for Hermitian Pauli matrices: `P(a₁, b₁) P(a₂, b₂) = c • P(a₁ ⊕ a₂, b₁ ⊕ b₂)`
with scalar phase `c ∈ {1, -1, i, -i}`. -/
theorem hermPauli_mul {q : ℕ} (a₁ b₁ a₂ b₂ : Fin q → Bool) :
    hermPauli a₁ b₁ * hermPauli a₂ b₂ =
      ((-Complex.I) ^ (boolDot a₁ b₁ + boolDot a₂ b₂) *
        Complex.I ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂) *
        (-1 : ℂ) ^ boolDot b₂ a₁) •
        hermPauli (boolXor a₁ a₂) (boolXor b₁ b₂) := by
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hermPauli_apply]
  rw [Finset.sum_eq_single (boolXor u a₁)]
  · simp only [hermPauli_apply, ↓reduceIte]
    have hiff : (w = boolXor (boolXor u a₁) a₂) ↔ (w = boolXor u (boolXor a₁ a₂)) := by
      rw [boolXor_assoc]
    rw [if_congr hiff rfl rfl]
    split_ifs with hw
    · rw [neg_one_pow_boolDot_xor_right b₂ u a₁, neg_one_pow_boolDot_xor_left b₁ b₂ u, pow_add]
      have hII : Complex.I ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂) *
          (-Complex.I) ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂) = 1 := by
        rw [← mul_pow]; norm_num
      calc (-Complex.I) ^ boolDot a₁ b₁ * (-1 : ℂ) ^ boolDot b₁ u *
            ((-Complex.I) ^ boolDot a₂ b₂ *
              ((-1 : ℂ) ^ boolDot b₂ u * (-1 : ℂ) ^ boolDot b₂ a₁))
          = (-Complex.I) ^ boolDot a₁ b₁ * (-Complex.I) ^ boolDot a₂ b₂ *
              (-1 : ℂ) ^ boolDot b₂ a₁ *
              ((-1 : ℂ) ^ boolDot b₁ u * (-1 : ℂ) ^ boolDot b₂ u) * 1 := by ring
        _ = (-Complex.I) ^ boolDot a₁ b₁ * (-Complex.I) ^ boolDot a₂ b₂ *
              (-1 : ℂ) ^ boolDot b₂ a₁ *
              ((-1 : ℂ) ^ boolDot b₁ u * (-1 : ℂ) ^ boolDot b₂ u) *
              (Complex.I ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂) *
                (-Complex.I) ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂)) := by rw [hII]
        _ = _ := by ring
    · simp
  · intro v _ hv
    simp [hermPauli_apply, hv]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem hermPauli_mul_self {q : ℕ} (a b : Fin q → Bool) :
    hermPauli a b * hermPauli a b = 1 := by
  rw [hermPauli_mul, boolXor_self, boolXor_self, hermPauli_zero]
  have hd0 : boolDot (q := q) (fun _ ↦ false) (fun _ ↦ false) = 0 := by
    simp [boolDot]
  rw [hd0, pow_zero, mul_one, ← two_mul, pow_mul, boolDot_comm b a]
  have h1 : (-Complex.I) ^ 2 = -1 := by norm_num
  rw [h1, ← mul_pow]; norm_num

theorem hermPauli_mem_unitaryGroup {q : ℕ} (a b : Fin q → Bool) :
    hermPauli a b ∈ Matrix.unitaryGroup (Fin q → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hermPauli_conjTranspose,
    hermPauli_mul_self]

theorem hermPauli_comm {q : ℕ} (a₁ b₁ a₂ b₂ : Fin q → Bool) :
    hermPauli a₁ b₁ * hermPauli a₂ b₂ =
      (-1 : ℂ) ^ (boolDot a₁ b₂ + boolDot b₁ a₂) • (hermPauli a₂ b₂ * hermPauli a₁ b₁) := by
  rw [hermPauli_mul a₁ b₁ a₂ b₂, hermPauli_mul a₂ b₂ a₁ b₁, smul_smul,
    boolXor_comm a₂ a₁, boolXor_comm b₂ b₁]
  congr 1
  rw [add_comm (boolDot a₂ b₂), pow_add (-1 : ℂ), boolDot_comm b₂ a₁, boolDot_comm b₁ a₂]
  have hsq : (-1 : ℂ) ^ boolDot a₂ b₁ * (-1 : ℂ) ^ boolDot a₂ b₁ = 1 := by
    rw [← mul_pow]; norm_num
  calc (-Complex.I) ^ (boolDot a₁ b₁ + boolDot a₂ b₂) *
        Complex.I ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂) * (-1 : ℂ) ^ boolDot a₁ b₂
      = (-Complex.I) ^ (boolDot a₁ b₁ + boolDot a₂ b₂) *
        Complex.I ^ boolDot (boolXor a₁ a₂) (boolXor b₁ b₂) * (-1 : ℂ) ^ boolDot a₁ b₂ *
        ((-1 : ℂ) ^ boolDot a₂ b₁ * (-1 : ℂ) ^ boolDot a₂ b₁) := by rw [hsq, mul_one]
    _ = _ := by ring

/-- Symplectic inner product parity (`false` iff `P(a₁, b₁)` and `P(a₂, b₂)` commute). -/
@[expose] def pauliAnticomm {q : ℕ} (a₁ b₁ a₂ b₂ : Fin q → Bool) : Bool :=
  decide ((boolDot a₁ b₂ + boolDot b₁ a₂) % 2 = 1)

theorem pauliAnticomm_eq_decide {q : ℕ} (a₁ b₁ a₂ b₂ : Fin q → Bool) :
    pauliAnticomm a₁ b₁ a₂ b₂ = decide ((boolDot a₁ b₂ + boolDot b₁ a₂) % 2 = 1) := rfl

theorem hermPauli_comm_of_false {q : ℕ} {a₁ b₁ a₂ b₂ : Fin q → Bool}
    (h : pauliAnticomm a₁ b₁ a₂ b₂ = false) :
    hermPauli a₁ b₁ * hermPauli a₂ b₂ = hermPauli a₂ b₂ * hermPauli a₁ b₁ := by
  rw [hermPauli_comm a₁ b₁ a₂ b₂]
  have hev : Even (boolDot a₁ b₂ + boolDot b₁ a₂) := by
    simp only [pauliAnticomm, decide_eq_false_iff_not] at h
    rw [Nat.even_iff]; omega
  rw [hev.neg_one_pow, one_smul]

theorem hermPauli_anticomm_of_true {q : ℕ} {a₁ b₁ a₂ b₂ : Fin q → Bool}
    (h : pauliAnticomm a₁ b₁ a₂ b₂ = true) :
    hermPauli a₁ b₁ * hermPauli a₂ b₂ = -(hermPauli a₂ b₂ * hermPauli a₁ b₁) := by
  rw [hermPauli_comm a₁ b₁ a₂ b₂]
  have hodd : Odd (boolDot a₁ b₂ + boolDot b₁ a₂) := by
    simp only [pauliAnticomm, decide_eq_true_eq] at h
    rw [Nat.odd_iff]; exact h
  rw [hodd.neg_one_pow, neg_one_smul]

theorem hermPauli_ne_zero {q : ℕ} (a b : Fin q → Bool) : hermPauli a b ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h (fun _ ↦ false)) a
  simp only [hermPauli_apply, Matrix.zero_apply] at h1
  have hxa : a = boolXor (fun _ ↦ false) a := by funext j; simp [boolXor]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)] at h1
  have hne : (-Complex.I) ^ boolDot a b * (-1 : ℂ) ^ boolDot b (fun _ ↦ false) ≠ 0 := by
    apply mul_ne_zero <;> exact pow_ne_zero _ (by simp)
  exact hne h1

theorem sum_neg_one_pow_boolDot {q : ℕ} (v : Fin q → Bool) :
    (∑ b : Fin q → Bool, (-1 : ℂ) ^ boolDot b v) =
      if v = (fun _ ↦ false) then ((2 ^ q : ℕ) : ℂ) else 0 := by
  by_cases hv : v = fun _ ↦ false
  · subst hv
    simp only [↓reduceIte, boolDot, Bool.and_false, Bool.false_eq_true, Finset.sum_const_zero,
      pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    have hex : ∃ j₀ : Fin q, v j₀ = true := by
      by_contra hall
      push Not at hall
      exact hv (funext fun j ↦ Bool.eq_false_iff.mpr (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    let flip : (Fin q → Bool) ≃ (Fin q → Bool) :=
      { toFun := fun b ↦ Function.update b j₀ (!b j₀)
        invFun := fun b ↦ Function.update b j₀ (!b j₀)
        left_inv := fun b ↦ by funext j; by_cases hj : j = j₀ <;> simp [hj]
        right_inv := fun b ↦ by funext j; by_cases hj : j = j₀ <;> simp [hj] }
    have hS : (∑ b : Fin q → Bool, (-1 : ℂ) ^ boolDot b v) =
        -(∑ b : Fin q → Bool, (-1 : ℂ) ^ boolDot b v) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv flip _ _ fun b ↦ ?_
      have hxor : flip b = boolXor b (boolSingle j₀) := by
        funext j; by_cases hj : j = j₀ <;> simp [flip, boolXor, boolSingle, hj]
      rw [hxor, neg_one_pow_boolDot_xor_left]
      have hd1 : boolDot (boolSingle j₀) v = 1 := by
        simp only [boolDot, boolSingle]
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hj; simp [hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hd1, pow_one]; ring
    have h2 : (2 : ℂ) * (∑ b : Fin q → Bool, (-1 : ℂ) ^ boolDot b v) = 0 := by
      linear_combination hS
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

theorem trace_hermPauli {q : ℕ} (a b : Fin q → Bool) :
    (hermPauli a b).trace =
      if a = (fun _ ↦ false) ∧ b = (fun _ ↦ false) then ((2 ^ q : ℕ) : ℂ) else 0 := by
  by_cases ha : a = fun _ ↦ false
  · subst ha
    simp only [Matrix.trace, Matrix.diag, hermPauli_apply, boolXor_false_right, ↓reduceIte,
      true_and]
    have hd0 : boolDot (q := q) (fun _ ↦ false) b = 0 := by simp [boolDot]
    simp only [hd0, pow_zero, one_mul]
    have hsw : (∑ u : Fin q → Bool, (-1 : ℂ) ^ boolDot b u) =
        ∑ u : Fin q → Bool, (-1 : ℂ) ^ boolDot u b :=
      Finset.sum_congr rfl fun u _ ↦ by rw [boolDot_comm]
    rw [hsw, sum_neg_one_pow_boolDot]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h : a = (fun _ ↦ false) ∧ b = (fun _ ↦ false) ↦
      ha h.1))]
    simp only [Matrix.trace, Matrix.diag, hermPauli_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hne : u ≠ boolXor u a := fun heq ↦ ha (funext fun j ↦ by
      have hj := congrFun heq j; simp only [boolXor] at hj
      cases hu : u j <;> cases ha' : a j <;> simp [hu, ha'] at hj ⊢)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]

/-- Exact Pauli basis expansion of any `2^q × 2^q` complex matrix (`main.tex:389`). -/
theorem matrix_eq_pauli_expansion {q : ℕ} (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :
    M = (((2 ^ q : ℕ) : ℂ)⁻¹) •
      ∑ a : Fin q → Bool, ∑ b : Fin q → Bool, (M * hermPauli a b).trace • hermPauli a b := by
  ext u w
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have ha_only : (∑ a : Fin q → Bool, ∑ b : Fin q → Bool,
        (M * hermPauli a b).trace * hermPauli a b u w) =
      ∑ b : Fin q → Bool,
        (M * hermPauli (boolXor u w) b).trace * hermPauli (boolXor u w) b u w := by
    rw [Finset.sum_eq_single (boolXor u w)]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : w ≠ boolXor u a := fun heq ↦ ha (by
        funext j; have hj := congrFun heq j
        simp only [boolXor] at hj ⊢; rw [hj]; cases u j <;> cases a j <;> rfl)
      rw [hermPauli_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [ha_only]
  set a₀ := boolXor u w
  have hw_eq : w = boolXor u a₀ := by funext j; simp [a₀, boolXor]
  have htr : ∀ b : Fin q → Bool,
      (M * hermPauli a₀ b).trace * hermPauli a₀ b u w =
        ∑ r : Fin q → Bool, M r (boolXor r a₀) * (-1 : ℂ) ^ boolDot b (boolXor r u) := by
    intro b
    rw [Matrix.trace, hermPauli_apply, ite_eq_left_of_eq_true _ _ (eq_true hw_eq)]
    simp only [Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (boolXor r a₀)]
    · have hr_eq : r = boolXor (boolXor r a₀) a₀ :=
        (boolXor_eq_iff (boolXor r a₀) r a₀).mpr (by funext j; simp [boolXor])
      rw [hermPauli_apply, ite_eq_left_of_eq_true _ _ (eq_true hr_eq)]
      rw [neg_one_pow_boolDot_xor_right b r a₀, neg_one_pow_boolDot_xor_right b r u,
        boolDot_comm b a₀]
      have hI : (-Complex.I) ^ boolDot a₀ b * (-Complex.I) ^ boolDot a₀ b *
          (-1 : ℂ) ^ boolDot a₀ b = 1 := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc M r (boolXor r a₀) *
            ((-Complex.I) ^ boolDot a₀ b * ((-1 : ℂ) ^ boolDot b r * (-1 : ℂ) ^ boolDot a₀ b)) *
            ((-Complex.I) ^ boolDot a₀ b * (-1 : ℂ) ^ boolDot b u)
          = M r (boolXor r a₀) * ((-1 : ℂ) ^ boolDot b r * (-1 : ℂ) ^ boolDot b u) *
            ((-Complex.I) ^ boolDot a₀ b * (-Complex.I) ^ boolDot a₀ b *
              (-1 : ℂ) ^ boolDot a₀ b) := by ring
        _ = M r (boolXor r a₀) * ((-1 : ℂ) ^ boolDot b r * (-1 : ℂ) ^ boolDot b u) := by
            rw [hI, mul_one]
    · intro s _ hs
      have hne : r ≠ boolXor s a₀ := fun h ↦ hs ((boolXor_eq_iff s r a₀).mp h)
      rw [hermPauli_apply, ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [htr]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin q → Bool,
      (∑ b : Fin q → Bool, M r (boolXor r a₀) * (-1 : ℂ) ^ boolDot b (boolXor r u)) =
        if r = u then M u w * ((2 ^ q : ℕ) : ℂ) else 0 := fun r ↦ by
    rw [← Finset.mul_sum, sum_neg_one_pow_boolDot]
    have hiff : (boolXor r u = fun _ ↦ false) ↔ r = u := by
      constructor
      · intro h; funext j; have hj := congrFun h j; simp only [boolXor] at hj
        cases hr : r j <;> cases hu : u j <;> simp [hr, hu] at hj ⊢
      · rintro rfl; exact boolXor_self r
    rw [if_congr hiff rfl rfl]
    split_ifs with hru
    · subst hru; rw [← hw_eq]
    · ring
  simp_rw [hinner]
  rw [Finset.sum_ite_eq', ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ u))]
  have h2q : ((2 ^ q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [mul_comm (M u w), ← mul_assoc, inv_mul_cancel₀ h2q, one_mul]

/-- **Schur's lemma for the `q`-qubit Pauli group**: any matrix commuting with all `pauliX k` and
`pauliZ k` is a scalar multiple of the identity. -/
theorem commute_all_pauli_eq_scalar {q : ℕ} (W : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
    (hX : ∀ k : Fin q, W * pauliX k = pauliX k * W)
    (hZ : ∀ k : Fin q, W * pauliZ k = pauliZ k * W) :
    ∃ c : ℂ, W = c • (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) := by
  have hpauliZ_app : ∀ (k : Fin q) (u v : Fin q → Bool),
      pauliZ k u v = if v = u then (if u k then -1 else 1) else 0 := fun k u v ↦ by
    simp only [pauliZ, hermPauli_apply, boolXor_false_right]
    have hd0 : boolDot (q := q) (fun _ ↦ false) (boolSingle k) = 0 := by simp [boolDot]
    have hdb : boolDot (boolSingle k) u = if u k then 1 else 0 := by
      simp only [boolDot, boolSingle]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hd0, pow_zero, one_mul, hdb]
    cases u k <;> simp
  have hpauliX_app : ∀ (k : Fin q) (u v : Fin q → Bool),
      pauliX k u v = if v = Function.update u k (!u k) then 1 else 0 := fun k u v ↦ by
    simp only [pauliX, hermPauli_apply]
    have hd0 : boolDot (boolSingle k) (fun _ ↦ false) = 0 := by simp [boolDot]
    have hd1 : boolDot (q := q) (fun _ ↦ false) u = 0 := by simp [boolDot]
    rw [hd0, hd1, pow_zero, pow_zero, mul_one]
    have hupd : boolXor u (boolSingle k) = Function.update u k (!u k) := by
      funext j; by_cases hj : j = k <;> simp [boolXor, boolSingle, hj]
    rw [hupd]
  have hdiag : ∀ u v : Fin q → Bool, u ≠ v → W u v = 0 := by
    intro u v huv
    have hex : ∃ k : Fin q, u k ≠ v k := by
      by_contra h; push Not at h; exact huv (funext h)
    obtain ⟨k, hk⟩ := hex
    have hentry := congrFun (congrFun (hZ k) u) v
    simp only [Matrix.mul_apply, hpauliZ_app] at hentry
    rw [Finset.sum_eq_single v (fun w _ hw ↦ by
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hw)), mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single u (fun w _ hw ↦ by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at hentry
    simp only [↓reduceIte] at hentry
    cases hu : u k <;> cases hv : v k
    · exact absurd (hu.trans hv.symm) hk
    · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, one_mul] at hentry
      have h2 : (2 : ℂ) * W u v = 0 := by linear_combination -hentry
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · simp only [hu, hv, Bool.false_eq_true, ↓reduceIte, mul_one, neg_mul, one_mul] at hentry
      have h2 : (2 : ℂ) * W u v = 0 := by linear_combination hentry
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    · exact absurd (hu.trans hv.symm) hk
  have hflip : ∀ (u : Fin q → Bool) (k : Fin q),
      W u u = W (Function.update u k (!u k)) (Function.update u k (!u k)) := by
    intro u k
    have hentry := congrFun (congrFun (hX k) u) (Function.update u k (!u k))
    simp only [Matrix.mul_apply, hpauliX_app] at hentry
    rw [Finset.sum_eq_single u (fun w _ hw ↦ by
          have hne : Function.update u k (!u k) ≠ Function.update w k (!w k) := fun heq ↦ hw (by
            funext j; have hj := congrFun heq j
            by_cases hjk : j = k
            · subst hjk; simp at hj; exact hj.symm
            · simp [hjk] at hj; exact hj.symm)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero])
          (fun h ↦ (h (Finset.mem_univ _)).elim),
        Finset.sum_eq_single (Function.update u k (!u k)) (fun w _ hw ↦ by
          rw [ite_eq_right_of_eq_false _ _ (eq_false hw), zero_mul])
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at hentry
    simpa using hentry
  have hconst : ∀ u : Fin q → Bool, W u u = W (fun _ ↦ false) (fun _ ↦ false) := by
    intro u
    have hind : ∀ (r : ℕ) (u : Fin q → Bool),
        (Finset.univ.filter fun j : Fin q ↦ u j = true).card = r →
        W u u = W (fun _ ↦ false) (fun _ ↦ false) := by
      intro r
      induction r with
      | zero =>
        intro u hu
        have hu0 : u = fun _ ↦ false := funext fun j ↦ by
          by_contra h
          have ht : u j = true := by cases h' : u j <;> simp_all
          have hpos : 0 < (Finset.univ.filter fun j : Fin q ↦ u j = true).card :=
            Finset.card_pos.mpr ⟨j, by simp [ht]⟩
          omega
        rw [hu0]
      | succ r ih =>
        intro u hu
        have hpos : 0 < (Finset.univ.filter fun j : Fin q ↦ u j = true).card := by omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
        have huk : u k = true := (Finset.mem_filter.mp hk).2
        rw [hflip u k]
        refine ih (Function.update u k (!u k)) ?_
        have hset : (Finset.univ.filter fun j : Fin q ↦ Function.update u k (!u k) j = true) =
            (Finset.univ.filter fun j : Fin q ↦ u j = true).erase k := by
          ext j; by_cases hjk : j = k <;> simp [hjk, huk]
        rw [hset, Finset.card_erase_of_mem hk, hu]; omega
    exact hind _ u rfl
  refine ⟨W (fun _ ↦ false) (fun _ ↦ false), ?_⟩
  ext u v
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp [hconst u]
  · simp [huv, hdiag u v huv]

/-! ### Signed Paulis, Clifford group, and `π/4`, `π/8` Pauli rotations -/

/-- A signed Hermitian `q`-qubit Pauli operator `± P(a, b)`. -/
@[expose] def IsSignedPauli {q : ℕ} (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Prop :=
  ∃ (s : Bool) (a b : Fin q → Bool), M = (if s then (-1 : ℂ) else 1) • hermPauli a b

/-- Signed Pauli operator from its `(sign, a, b)` coordinates. -/
@[expose] noncomputable def signedPauli {q : ℕ} (s : Bool) (a b : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  (if s then (-1 : ℂ) else 1) • hermPauli a b

theorem signedPauli_eq_smul {q : ℕ} (s : Bool) (a b : Fin q → Bool) :
    signedPauli s a b = (if s then (-1 : ℂ) else 1) • hermPauli a b := rfl

theorem signedPauli_inj {q : ℕ} {s₁ s₂ : Bool} {a₁ b₁ a₂ b₂ : Fin q → Bool}
    (h : signedPauli s₁ a₁ b₁ = signedPauli s₂ a₂ b₂) :
    s₁ = s₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  have hmul : (hermPauli a₁ b₁ * hermPauli a₂ b₂).trace =
      (if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1) * ((2 ^ q : ℕ) : ℂ) := by
    have h1 : signedPauli s₁ a₁ b₁ * signedPauli s₂ a₂ b₂ = 1 := by
      rw [← h]; simp only [signedPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hermPauli_mul_self]; cases s₁ <;> simp
    have h2 : ((if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1)) •
        (hermPauli a₁ b₁ * hermPauli a₂ b₂) = 1 := by
      simpa only [signedPauli, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_comm (if s₂ then (-1 : ℂ) else 1)] using h1
    have h3 := congrArg Matrix.trace h2
    simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at h3
    have hsq : ((if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1)) *
        ((if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1)) = 1 := by
      cases s₁ <;> cases s₂ <;> norm_num
    calc (hermPauli a₁ b₁ * hermPauli a₂ b₂).trace
        = ((if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1)) *
            (((if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1)) *
              (hermPauli a₁ b₁ * hermPauli a₂ b₂).trace) := by
            rw [← mul_assoc, hsq, one_mul]
      _ = _ := by rw [h3]
  rw [hermPauli_mul, Matrix.trace_smul, trace_hermPauli] at hmul
  by_cases hab : boolXor a₁ a₂ = (fun _ ↦ false) ∧ boolXor b₁ b₂ = (fun _ ↦ false)
  · have ha : a₁ = a₂ := funext fun j ↦ by
      have hj := congrFun hab.1 j; simp only [boolXor] at hj
      cases h1 : a₁ j <;> cases h2 : a₂ j <;> simp [h1, h2] at hj ⊢
    have hb : b₁ = b₂ := funext fun j ↦ by
      have hj := congrFun hab.2 j; simp only [boolXor] at hj
      cases h1 : b₁ j <;> cases h2 : b₂ j <;> simp [h1, h2] at hj ⊢
    subst ha; subst hb
    have h0 := congrFun (congrFun h (fun _ ↦ false)) a₁
    have hxa : a₁ = boolXor (fun _ ↦ false) a₁ := by funext j; simp [boolXor]
    simp only [signedPauli, Matrix.smul_apply, smul_eq_mul, hermPauli_apply] at h0
    rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)] at h0
    have hne : (-Complex.I) ^ boolDot a₁ b₁ * (-1 : ℂ) ^ boolDot b₁ (fun _ ↦ false) ≠ 0 := by
      apply mul_ne_zero <;> exact pow_ne_zero _ (by simp)
    have hs : (if s₁ then (-1 : ℂ) else 1) = (if s₂ then (-1 : ℂ) else 1) :=
      mul_right_cancel₀ hne h0
    refine ⟨?_, rfl, rfl⟩
    cases s₁ <;> cases s₂ <;> simp at hs ⊢ <;> norm_num at hs
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hab), smul_zero] at hmul
    have hne : (if s₁ then (-1 : ℂ) else 1) * (if s₂ then (-1 : ℂ) else 1) *
        ((2 ^ q : ℕ) : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · cases s₁ <;> cases s₂ <;> norm_num
      · exact Nat.cast_ne_zero.mpr (by positivity)
    exact absurd hmul.symm hne

/-- A `q`-qubit unitary matrix is **Clifford** if conjugation preserves the signed Pauli group. -/
@[expose] def IsCliffordMatrix {q : ℕ} (C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) : Prop :=
  C ∈ Matrix.unitaryGroup (Fin q → Bool) ℂ ∧
  ∀ a b : Fin q → Bool, IsSignedPauli (C * hermPauli a b * Cᴴ)

theorem isCliffordMatrix_one {q : ℕ} :
    IsCliffordMatrix (1 : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) :=
  ⟨one_mem _, fun a b ↦ ⟨false, a, b, by simp⟩⟩

theorem isCliffordMatrix_mul {q : ℕ} {C₁ C₂ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (h₁ : IsCliffordMatrix C₁) (h₂ : IsCliffordMatrix C₂) :
    IsCliffordMatrix (C₁ * C₂) := by
  refine ⟨mul_mem h₁.1 h₂.1, fun a b ↦ ?_⟩
  obtain ⟨s₂, a₂, b₂, h2⟩ := h₂.2 a b
  obtain ⟨s₁, a₁, b₁, h1⟩ := h₁.2 a₂ b₂
  refine ⟨xor s₁ s₂, a₁, b₁, ?_⟩
  calc C₁ * C₂ * hermPauli a b * (C₁ * C₂)ᴴ
      = C₁ * (C₂ * hermPauli a b * C₂ᴴ) * C₁ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = C₁ * ((if s₂ then (-1 : ℂ) else 1) • hermPauli a₂ b₂) * C₁ᴴ := by rw [h2]
    _ = (if s₂ then (-1 : ℂ) else 1) • (C₁ * hermPauli a₂ b₂ * C₁ᴴ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (if s₂ then (-1 : ℂ) else 1) • ((if s₁ then (-1 : ℂ) else 1) • hermPauli a₁ b₁) := by
          rw [h1]
    _ = (if xor s₁ s₂ then (-1 : ℂ) else 1) • hermPauli a₁ b₁ := by
          rw [smul_smul]; cases s₁ <;> cases s₂ <;> simp

theorem isCliffordMatrix_conjTranspose {q : ℕ} {C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hC : IsCliffordMatrix C) : IsCliffordMatrix Cᴴ := by
  have hCU : C * Cᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC.1
  have hUC : Cᴴ * C = 1 := Matrix.mem_unitaryGroup_iff'.mp hC.1
  refine ⟨by rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]; exact hCU, ?_⟩
  let f : Bool × (Fin q → Bool) × (Fin q → Bool) → Bool × (Fin q → Bool) × (Fin q → Bool) :=
    fun t ↦
      let h := hC.2 t.2.1 t.2.2
      (xor t.1 h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)
  have hf_eq : ∀ t, C * signedPauli t.1 t.2.1 t.2.2 * Cᴴ =
      signedPauli (f t).1 (f t).2.1 (f t).2.2 := fun ⟨s, a, b⟩ ↦ by
    have hspec := (hC.2 a b).choose_spec.choose_spec.choose_spec
    calc C * signedPauli s a b * Cᴴ
        = (if s then (-1 : ℂ) else 1) • (C * hermPauli a b * Cᴴ) := by
            rw [signedPauli, Matrix.mul_smul, Matrix.smul_mul]
      _ = (if s then (-1 : ℂ) else 1) •
            ((if (hC.2 a b).choose then (-1 : ℂ) else 1) •
              hermPauli (hC.2 a b).choose_spec.choose
                (hC.2 a b).choose_spec.choose_spec.choose) := congrArg _ hspec
      _ = signedPauli (f (s, a, b)).1 (f (s, a, b)).2.1 (f (s, a, b)).2.2 := by
            rw [smul_smul]; dsimp only [f, signedPauli]
            congr 1; cases s <;> cases (hC.2 a b).choose <;> simp
  have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦ by
    have h1 : C * signedPauli t₁.1 t₁.2.1 t₁.2.2 * Cᴴ =
        C * signedPauli t₂.1 t₂.2.1 t₂.2.2 * Cᴴ := by rw [hf_eq, hf_eq, heq]
    have hcancel : ∀ M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ,
        Cᴴ * (C * M * Cᴴ) * C = M := fun M ↦ by
      calc Cᴴ * (C * M * Cᴴ) * C
          = (Cᴴ * C) * M * (Cᴴ * C) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hUC, Matrix.one_mul, Matrix.mul_one]
    have h2 : signedPauli t₁.1 t₁.2.1 t₁.2.2 = signedPauli t₂.1 t₂.2.1 t₂.2.2 := by
      rw [← hcancel (signedPauli t₁.1 t₁.2.1 t₁.2.2), h1, hcancel]
    obtain ⟨hs, ha, hb⟩ := signedPauli_inj h2
    exact Prod.ext hs (Prod.ext ha hb)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  intro a b
  obtain ⟨⟨s, a', b'⟩, hpre⟩ := hf_surj (false, a, b)
  refine ⟨s, a', b', ?_⟩
  have h1 := hf_eq (s, a', b')
  rw [hpre] at h1
  simp only [signedPauli, Bool.false_eq_true, ↓reduceIte, one_smul] at h1
  calc Cᴴ * hermPauli a b * Cᴴᴴ
      = Cᴴ * (C * ((if s then (-1 : ℂ) else 1) • hermPauli a' b') * Cᴴ) * C := by
          rw [Matrix.conjTranspose_conjTranspose, ← h1]
    _ = (Cᴴ * C) * ((if s then (-1 : ℂ) else 1) • hermPauli a' b') * (Cᴴ * C) := by
          simp only [Matrix.mul_assoc]
    _ = (if s then (-1 : ℂ) else 1) • hermPauli a' b' := by
          rw [hUC, Matrix.one_mul, Matrix.mul_one]

/-- A unitary conjugating every `pauliX k` and `pauliZ k` into a signed Pauli is Clifford. -/
theorem isCliffordMatrix_of_gens {q : ℕ} {C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ}
    (hU : C ∈ Matrix.unitaryGroup (Fin q → Bool) ℂ)
    (hX : ∀ k : Fin q, IsSignedPauli (C * pauliX k * Cᴴ))
    (hZ : ∀ k : Fin q, IsSignedPauli (C * pauliZ k * Cᴴ)) :
    IsCliffordMatrix C := by
  have hCU : C * Cᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUC : Cᴴ * C = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h_herm_signed : ∀ (M : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (α : ℂ)
      (a b : Fin q → Bool), Mᴴ = M → α ^ 4 = 1 → M = α • hermPauli a b → IsSignedPauli M := by
    intro M α a b hM hα4 hMeq
    have hconj : star α = α := by
      have h1 : (α • hermPauli a b)ᴴ = α • hermPauli a b := by rw [← hMeq, hM]
      rw [Matrix.conjTranspose_smul, hermPauli_conjTranspose] at h1
      have h0 := congrFun (congrFun h1 (fun _ ↦ false)) a
      have hxa : a = boolXor (fun _ ↦ false) a := by funext j; simp [boolXor]
      simp only [Matrix.smul_apply, smul_eq_mul, hermPauli_apply] at h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)] at h0
      have hne : (-Complex.I) ^ boolDot a b * (-1 : ℂ) ^ boolDot b (fun _ ↦ false) ≠ 0 := by
        apply mul_ne_zero <;> exact pow_ne_zero _ (by simp)
      exact mul_right_cancel₀ hne h0
    have hre : α.im = 0 := by
      have := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    have hα_real : α = (α.re : ℂ) := Complex.ext rfl (by simp [hre])
    have hre4 : α.re ^ 4 = 1 := by
      have h1 : ((α.re ^ 4 : ℝ) : ℂ) = 1 := by push_cast; rw [← hα_real]; exact hα4
      exact_mod_cast h1
    have hsq : α.re ^ 2 = 1 := by nlinarith [sq_nonneg (α.re ^ 2 - 1), sq_nonneg α.re]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact ⟨false, a, b, by rw [hMeq, hα_real, h1]; simp⟩
    · exact ⟨true, a, b, by rw [hMeq, hα_real, hm1]; simp⟩
  have hpow4_prod : ∀ k₁ k₂ k₃ : ℕ,
      ((-Complex.I) ^ k₁ * Complex.I ^ k₂ * (-1 : ℂ) ^ k₃) ^ 4 = 1 := fun k₁ k₂ k₃ ↦ by
    calc ((-Complex.I) ^ k₁ * Complex.I ^ k₂ * (-1 : ℂ) ^ k₃) ^ 4
        = ((-Complex.I) ^ 4) ^ k₁ * (Complex.I ^ 4) ^ k₂ * ((-1 : ℂ) ^ 4) ^ k₃ := by
            simp only [mul_pow, ← pow_mul, mul_comm _ 4]
      _ = 1 := by rw [neg_I_pow_four, I_pow_four, neg_one_pow_four]; simp
  have hmul_pow4 : ∀ (M₁ M₂ : Matrix (Fin q → Bool) (Fin q → Bool) ℂ)
      (α₁ α₂ : ℂ) (a₁ b₁ a₂ b₂ : Fin q → Bool),
      α₁ ^ 4 = 1 → α₂ ^ 4 = 1 →
      M₁ = α₁ • hermPauli a₁ b₁ → M₂ = α₂ • hermPauli a₂ b₂ →
      ∃ (α : ℂ) (a b : Fin q → Bool), α ^ 4 = 1 ∧ M₁ * M₂ = α • hermPauli a b := by
    intro M₁ M₂ α₁ α₂ a₁ b₁ a₂ b₂ h1 h2 hM1 hM2
    rw [hM1, hM2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauli_mul, smul_smul]
    refine ⟨_, boolXor a₁ a₂, boolXor b₁ b₂, ?_, rfl⟩
    rw [mul_pow, mul_pow, h1, h2, hpow4_prod]; ring
  have hconj_list : ∀ (l : List (Matrix (Fin q → Bool) (Fin q → Bool) ℂ)),
      (∀ P ∈ l, ∃ (α : ℂ) (a b : Fin q → Bool), α ^ 4 = 1 ∧ C * P * Cᴴ = α • hermPauli a b) →
      ∃ (α : ℂ) (a b : Fin q → Bool), α ^ 4 = 1 ∧
        C * l.prod * Cᴴ = α • hermPauli a b := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨1, fun _ ↦ false, fun _ ↦ false, by norm_num, ?_⟩
      simp [hermPauli_zero, hCU]
    | cons P Ps ih =>
      intro hl
      obtain ⟨α₁, a₁, b₁, hα1, hP1⟩ := hl P (List.mem_cons_self ..)
      obtain ⟨α₂, a₂, b₂, hα2, hP2⟩ := ih (fun Q hQ ↦ hl Q (List.mem_cons_of_mem _ hQ))
      have hsplit : C * (P :: Ps).prod * Cᴴ = (C * P * Cᴴ) * (C * Ps.prod * Cᴴ) := by
        calc C * (P :: Ps).prod * Cᴴ
            = C * P * (Cᴴ * C) * Ps.prod * Cᴴ := by
                rw [List.prod_cons, hUC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (C * P * Cᴴ) * (C * Ps.prod * Cᴴ) := by simp only [Matrix.mul_assoc]
      rw [hsplit]
      exact hmul_pow4 _ _ α₁ α₂ a₁ b₁ a₂ b₂ hα1 hα2 hP1 hP2
  have hgen : ∀ (a b : Fin q → Bool), ∃ (α : ℂ) (l : List (Matrix (Fin q → Bool) (Fin q → Bool) ℂ)),
      α ^ 4 = 1 ∧ (∀ P ∈ l, (∃ k, P = pauliX k) ∨ (∃ k, P = pauliZ k)) ∧
      hermPauli a b = α • l.prod := by
    have hrec : ∀ (r : ℕ) (a b : Fin q → Bool),
        (Finset.univ.filter fun j : Fin q ↦ a j = true).card +
          (Finset.univ.filter fun j : Fin q ↦ b j = true).card = r →
        ∃ (α : ℂ) (l : List (Matrix (Fin q → Bool) (Fin q → Bool) ℂ)),
          α ^ 4 = 1 ∧ (∀ P ∈ l, (∃ k, P = pauliX k) ∨ (∃ k, P = pauliZ k)) ∧
          hermPauli a b = α • l.prod := by
      intro r
      induction r with
      | zero =>
        intro a b hab
        have ha0 : a = fun _ ↦ false := funext fun j ↦ by
          by_contra h
          have ht : a j = true := by cases h' : a j <;> simp_all
          have hpos : 0 < (Finset.univ.filter fun j : Fin q ↦ a j = true).card :=
            Finset.card_pos.mpr ⟨j, by simp [ht]⟩
          omega
        have hb0 : b = fun _ ↦ false := funext fun j ↦ by
          by_contra h
          have ht : b j = true := by cases h' : b j <;> simp_all
          have hpos : 0 < (Finset.univ.filter fun j : Fin q ↦ b j = true).card :=
            Finset.card_pos.mpr ⟨j, by simp [ht]⟩
          omega
        exact ⟨1, [], by norm_num, by simp, by rw [ha0, hb0, hermPauli_zero]; simp⟩
      | succ r ih =>
        intro a b hab
        by_cases ha_pos : 0 < (Finset.univ.filter fun j : Fin q ↦ a j = true).card
        · obtain ⟨k, hk⟩ := Finset.card_pos.mp ha_pos
          have hak : a k = true := (Finset.mem_filter.mp hk).2
          let a' : Fin q → Bool := boolXor a (boolSingle k)
          have ha'_card : (Finset.univ.filter fun j : Fin q ↦ a' j = true).card +
              (Finset.univ.filter fun j : Fin q ↦ b j = true).card = r := by
            have hset : (Finset.univ.filter fun j : Fin q ↦ a' j = true) =
                (Finset.univ.filter fun j : Fin q ↦ a j = true).erase k := by
              ext j; by_cases hjk : j = k <;> simp [a', boolXor, boolSingle, hjk, hak]
            rw [hset, Finset.card_erase_of_mem hk]; omega
          obtain ⟨α', l', hα', hl', hEq'⟩ := ih a' b ha'_card
          have hmul : pauliX k * hermPauli a' b =
              ((-Complex.I) ^ (boolDot (boolSingle k) (fun _ ↦ false) + boolDot a' b) *
                Complex.I ^ boolDot a b * (-1 : ℂ) ^ boolDot b (boolSingle k)) •
                hermPauli a b := by
            have hx1 : boolXor (boolSingle k) a' = a := by
              funext j; by_cases hjk : j = k <;> simp [a', boolXor, boolSingle, hjk]
            have hx2 : boolXor (fun _ : Fin q ↦ false) b = b := by funext j; simp [boolXor]
            rw [pauliX, hermPauli_mul, hx1, hx2]
          set c : ℂ := (-Complex.I) ^ (boolDot (boolSingle k) (fun _ ↦ false) + boolDot a' b) *
            Complex.I ^ boolDot a b * (-1 : ℂ) ^ boolDot b (boolSingle k)
          have hc4 : c ^ 4 = 1 := hpow4_prod _ _ _
          have hcne : c ≠ 0 := fun h0 ↦ by rw [h0] at hc4; norm_num at hc4
          refine ⟨c⁻¹ * α', pauliX k :: l', ?_, ?_, ?_⟩
          · rw [mul_pow, inv_pow, hc4, hα', inv_one, mul_one]
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact Or.inl ⟨k, rfl⟩
            · exact hl' P hP'
          · rw [List.prod_cons, ← smul_smul, ← Matrix.mul_smul, ← hEq', hmul, smul_smul,
              inv_mul_cancel₀ hcne, one_smul]
        · have hb_pos : 0 < (Finset.univ.filter fun j : Fin q ↦ b j = true).card := by omega
          obtain ⟨k, hk⟩ := Finset.card_pos.mp hb_pos
          have hbk : b k = true := (Finset.mem_filter.mp hk).2
          let b' : Fin q → Bool := boolXor b (boolSingle k)
          have hb'_card : (Finset.univ.filter fun j : Fin q ↦ a j = true).card +
              (Finset.univ.filter fun j : Fin q ↦ b' j = true).card = r := by
            have hset : (Finset.univ.filter fun j : Fin q ↦ b' j = true) =
                (Finset.univ.filter fun j : Fin q ↦ b j = true).erase k := by
              ext j; by_cases hjk : j = k <;> simp [b', boolXor, boolSingle, hjk, hbk]
            rw [hset, Finset.card_erase_of_mem hk]; omega
          obtain ⟨α', l', hα', hl', hEq'⟩ := ih a b' hb'_card
          have hmul : pauliZ k * hermPauli a b' =
              ((-Complex.I) ^ (boolDot (fun _ : Fin q ↦ false) (boolSingle k) + boolDot a b') *
                Complex.I ^ boolDot a b * (-1 : ℂ) ^ boolDot b' (fun _ ↦ false)) •
                hermPauli a b := by
            have hx1 : boolXor (fun _ : Fin q ↦ false) a = a := by funext j; simp [boolXor]
            have hx2 : boolXor (boolSingle k) b' = b := by
              funext j; by_cases hjk : j = k <;> simp [b', boolXor, boolSingle, hjk]
            rw [pauliZ, hermPauli_mul, hx1, hx2]
          set c : ℂ := (-Complex.I) ^ (boolDot (fun _ : Fin q ↦ false) (boolSingle k) +
            boolDot a b') * Complex.I ^ boolDot a b * (-1 : ℂ) ^ boolDot b' (fun _ ↦ false)
          have hc4 : c ^ 4 = 1 := hpow4_prod _ _ _
          have hcne : c ≠ 0 := fun h0 ↦ by rw [h0] at hc4; norm_num at hc4
          refine ⟨c⁻¹ * α', pauliZ k :: l', ?_, ?_, ?_⟩
          · rw [mul_pow, inv_pow, hc4, hα', inv_one, mul_one]
          · intro P hP
            rcases List.mem_cons.mp hP with rfl | hP'
            · exact Or.inr ⟨k, rfl⟩
            · exact hl' P hP'
          · rw [List.prod_cons, ← smul_smul, ← Matrix.mul_smul, ← hEq', hmul, smul_smul,
              inv_mul_cancel₀ hcne, one_smul]
    exact fun a b ↦ hrec _ a b rfl
  refine ⟨hU, fun a b ↦ ?_⟩
  obtain ⟨α, l, hα4, hl, hEq⟩ := hgen a b
  obtain ⟨β, a', b', hβ4, hCprod⟩ := hconj_list l (fun P hP ↦ by
    rcases hl P hP with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨s, a₁, b₁, hs⟩ := hX k
      exact ⟨if s then -1 else 1, a₁, b₁, by cases s <;> norm_num, hs⟩
    · obtain ⟨s, a₁, b₁, hs⟩ := hZ k
      exact ⟨if s then -1 else 1, a₁, b₁, by cases s <;> norm_num, hs⟩)
  have hMeq : C * hermPauli a b * Cᴴ = (α * β) • hermPauli a' b' := by
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, hCprod, smul_smul]
  have hM_herm : (C * hermPauli a b * Cᴴ)ᴴ = C * hermPauli a b * Cᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hermPauli_conjTranspose, Matrix.mul_assoc]
  exact h_herm_signed _ (α * β) a' b' hM_herm (by rw [mul_pow, hα4, hβ4, mul_one]) hMeq

/-- The `π/4` Pauli rotation `e^{iπ P / 4} = (1 + i P) / √2` (Clifford). -/
@[expose] noncomputable def pauliRotPi4 {q : ℕ} (a b : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 + Complex.I • hermPauli a b)

/-- The `π/8` Pauli rotation `e^{-iπ P / 8} = cos(π/8) I - i sin(π/8) P`. -/
@[expose] noncomputable def pauliRotPi8 {q : ℕ} (a b : Fin q → Bool) :
    Matrix (Fin q → Bool) (Fin q → Bool) ℂ :=
  (Real.cos (π / 8) : ℂ) • 1 - (Complex.I * Real.sin (π / 8)) • hermPauli a b

theorem pauliRotPi8_eq_sub {q : ℕ} (a b : Fin q → Bool) :
    pauliRotPi8 a b =
      (Real.cos (π / 8) : ℂ) • 1 - (Complex.I * Real.sin (π / 8)) • hermPauli a b := rfl

theorem pauliRotPi4_isCliffordMatrix {q : ℕ} (a b : Fin q → Bool) :
    IsCliffordMatrix (pauliRotPi4 a b) := by
  set P := hermPauli a b
  have hP2 : P * P = 1 := hermPauli_mul_self a b
  have hPH : Pᴴ = P := hermPauli_conjTranspose a b
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hR_conj : (pauliRotPi4 a b)ᴴ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (1 - Complex.I • P) := by
    simp only [pauliRotPi4, P, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hPH, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have hprod2 : (1 + Complex.I • P) * (1 - Complex.I • P) = (2 : ℂ) • (1 : Matrix _ _ ℂ) := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hP2]
    ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases huv : u = v
    · simp [huv]; ring_nf; simp; norm_num
    · simp [huv]
  have hU : pauliRotPi4 a b ∈ Matrix.unitaryGroup (Fin q → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hR_conj, pauliRotPi4,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, hprod2, smul_smul]; norm_num
  refine ⟨hU, fun a' b' ↦ ?_⟩
  set Q := hermPauli a' b'
  rw [hR_conj, pauliRotPi4, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq]
  cases hc : pauliAnticomm a b a' b'
  · have hPQ : P * Q = Q * P := hermPauli_comm_of_false hc
    have hcalc : (1 + Complex.I • P) * Q * (1 - Complex.I • P) = (2 : ℂ) • Q := by
      calc (1 + Complex.I • P) * Q * (1 - Complex.I • P)
          = (Q + Complex.I • (P * Q)) * (1 - Complex.I • P) := by
              rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
        _ = Q * (1 + Complex.I • P) * (1 - Complex.I • P) := by
              rw [hPQ, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
        _ = Q * ((1 + Complex.I • P) * (1 - Complex.I • P)) := by rw [Matrix.mul_assoc]
        _ = Q * ((2 : ℂ) • 1) := by rw [hprod2]
        _ = (2 : ℂ) • Q := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hcalc, smul_smul]
    exact ⟨false, a', b', by simp [Q]⟩
  · have hPQ : P * Q = -(Q * P) := hermPauli_anticomm_of_true hc
    have hcalc : (1 + Complex.I • P) * Q * (1 - Complex.I • P) = (2 * Complex.I) • (P * Q) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_assoc]
      have hQP : Q * P = -(P * Q) := by rw [hPQ, neg_neg]
      have hPQP : P * (Q * P) = -Q := by
        rw [hQP, Matrix.mul_neg, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
      rw [hPQP, hQP]
      ext u v; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring_nf; simp
    rw [hcalc, smul_smul]
    have h2I : (2 : ℂ)⁻¹ * (2 * Complex.I) = Complex.I := by ring
    rw [h2I, hermPauli_mul a b a' b', smul_smul]
    set α : ℂ := Complex.I * ((-Complex.I) ^ (boolDot a b + boolDot a' b') *
      Complex.I ^ boolDot (boolXor a a') (boolXor b b') * (-1 : ℂ) ^ boolDot b' a)
    have hH : (α • hermPauli (boolXor a a') (boolXor b b'))ᴴ =
        α • hermPauli (boolXor a a') (boolXor b b') := by
      have h1 : Complex.I • (P * Q) = α • hermPauli (boolXor a a') (boolXor b b') := by
        simp only [P, Q, α, hermPauli_mul, smul_smul]
      rw [← h1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hPH,
        hermPauli_conjTranspose, RCLike.star_def, Complex.conj_I, neg_smul,
        show Q * P = -(P * Q) by rw [hPQ, neg_neg], smul_neg, neg_neg]
    have hα4 : α ^ 4 = 1 := by
      calc α ^ 4
          = Complex.I ^ 4 * (((-Complex.I) ^ 4) ^ (boolDot a b + boolDot a' b') *
              (Complex.I ^ 4) ^ boolDot (boolXor a a') (boolXor b b') *
              ((-1 : ℂ) ^ 4) ^ boolDot b' a) := by
            simp only [α, mul_pow, ← pow_mul, mul_comm _ 4]
        _ = 1 := by rw [neg_I_pow_four, I_pow_four, neg_one_pow_four]; simp
    have hconj : star α = α := by
      rw [Matrix.conjTranspose_smul, hermPauli_conjTranspose] at hH
      have h0 := congrFun (congrFun hH (fun _ ↦ false)) (boolXor a a')
      have hxa : boolXor a a' = boolXor (fun _ ↦ false) (boolXor a a') := by
        funext j; simp [boolXor]
      simp only [Matrix.smul_apply, smul_eq_mul, hermPauli_apply] at h0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hxa)] at h0
      have hne : (-Complex.I) ^ boolDot (boolXor a a') (boolXor b b') *
          (-1 : ℂ) ^ boolDot (boolXor b b') (fun _ ↦ false) ≠ 0 := by
        apply mul_ne_zero <;> exact pow_ne_zero _ (by simp)
      exact mul_right_cancel₀ hne h0
    have hre : α.im = 0 := by
      have := congrArg Complex.im hconj; simp only [RCLike.star_def, Complex.conj_im] at this
      linarith
    have hα_real : α = (α.re : ℂ) := Complex.ext rfl (by simp [hre])
    have hre4 : α.re ^ 4 = 1 := by
      have h1 : ((α.re ^ 4 : ℝ) : ℂ) = 1 := by push_cast; rw [← hα_real]; exact hα4
      exact_mod_cast h1
    have hsq : α.re ^ 2 = 1 := by nlinarith [sq_nonneg (α.re ^ 2 - 1), sq_nonneg α.re]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact ⟨false, boolXor a a', boolXor b b', by rw [hα_real, h1]; simp⟩
    · exact ⟨true, boolXor a a', boolXor b b', by rw [hα_real, hm1]; simp⟩

/-- Pulling a Clifford unitary `C` across a `π/8` Pauli rotation `pauliRotPi8 a b` preserves the
canonical form `Clifford · pauliRotPi8`: `pauliRotPi8 a b * C = C' * pauliRotPi8 a' b'`. -/
theorem pauliRotPi8_mul_clifford {q : ℕ} (a b : Fin q → Bool)
    {C : Matrix (Fin q → Bool) (Fin q → Bool) ℂ} (hC : IsCliffordMatrix C) :
    ∃ (C' : Matrix (Fin q → Bool) (Fin q → Bool) ℂ) (a' b' : Fin q → Bool),
      IsCliffordMatrix C' ∧ pauliRotPi8 a b * C = C' * pauliRotPi8 a' b' := by
  have hCinv := isCliffordMatrix_conjTranspose hC
  obtain ⟨s, a', b', hs⟩ := hCinv.2 a b
  have hCU : C * Cᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC.1
  have hUC : Cᴴ * C = 1 := Matrix.mem_unitaryGroup_iff'.mp hC.1
  have hconj : Cᴴ * hermPauli a b * C = (if s then (-1 : ℂ) else 1) • hermPauli a' b' := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hs
  have hcomm : pauliRotPi8 a b * C =
      C * ((Real.cos (π / 8) : ℂ) • 1 -
        (Complex.I * Real.sin (π / 8)) • ((if s then (-1 : ℂ) else 1) • hermPauli a' b')) := by
    calc pauliRotPi8 a b * C
        = (C * Cᴴ) * pauliRotPi8 a b * C := by rw [hCU, Matrix.one_mul]
      _ = C * (Cᴴ * pauliRotPi8 a b * C) := by simp only [Matrix.mul_assoc]
      _ = _ := by
            congr 1
            simp only [pauliRotPi8, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_one, hUC, hconj]
  cases s
  · refine ⟨C, a', b', hC, ?_⟩
    simpa [pauliRotPi8] using hcomm
  · refine ⟨C * pauliRotPi4 a' b', a', b',
      isCliffordMatrix_mul hC (pauliRotPi4_isCliffordMatrix a' b'), ?_⟩
    rw [hcomm, Matrix.mul_assoc]
    congr 1
    set P' := hermPauli a' b'
    have hP2 : P' * P' = 1 := hermPauli_mul_self a' b'
    have hcos_pi4 : Real.cos (π / 4) = (Real.sqrt 2)⁻¹ := by
      rw [Real.cos_pi_div_four, Real.sqrt_div_self]
    have hsin_pi4 : Real.sin (π / 4) = (Real.sqrt 2)⁻¹ := by
      rw [Real.sin_pi_div_four, Real.sqrt_div_self]
    have htrig_c : (Real.sqrt 2)⁻¹ * Real.cos (π / 8) + (Real.sqrt 2)⁻¹ * Real.sin (π / 8) =
        Real.cos (π / 8) := by
      calc (Real.sqrt 2)⁻¹ * Real.cos (π / 8) + (Real.sqrt 2)⁻¹ * Real.sin (π / 8)
          = Real.cos (π / 4) * Real.cos (π / 8) + Real.sin (π / 4) * Real.sin (π / 8) := by
              rw [hcos_pi4, hsin_pi4]
        _ = Real.cos (π / 4 - π / 8) := (Real.cos_sub _ _).symm
        _ = Real.cos (π / 8) := by ring_nf
    have htrig_s : (Real.sqrt 2)⁻¹ * Real.cos (π / 8) - (Real.sqrt 2)⁻¹ * Real.sin (π / 8) =
        Real.sin (π / 8) := by
      calc (Real.sqrt 2)⁻¹ * Real.cos (π / 8) - (Real.sqrt 2)⁻¹ * Real.sin (π / 8)
          = Real.sin (π / 4) * Real.cos (π / 8) - Real.cos (π / 4) * Real.sin (π / 8) := by
              rw [hcos_pi4, hsin_pi4]
        _ = Real.sin (π / 4 - π / 8) := (Real.sin_sub _ _).symm
        _ = Real.sin (π / 8) := by ring_nf
    have hprod : pauliRotPi4 a' b' * pauliRotPi8 a' b' =
        (Real.cos (π / 8) : ℂ) • 1 + (Complex.I * Real.sin (π / 8)) • P' := by
      simp only [pauliRotPi4, pauliRotPi8, P', Matrix.smul_mul, Matrix.mul_sub, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, smul_smul, hP2]
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hc' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.cos (π / 8) : ℂ) +
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sin (π / 8) : ℂ) = (Real.cos (π / 8) : ℂ) := by
        exact_mod_cast htrig_c
      have hs' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.cos (π / 8) : ℂ) -
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (Real.sin (π / 8) : ℂ) = (Real.sin (π / 8) : ℂ) := by
        exact_mod_cast htrig_s
      by_cases huv : u = v
      · simp only [huv, ↓reduceIte, mul_one]
        linear_combination (P' v v * Complex.I) * hs' + hc' -
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Real.sin (π / 8)) * hI2
      · simp only [huv, ↓reduceIte, mul_zero, zero_add, add_zero]
        linear_combination (P' u v * Complex.I) * hs'
    rw [hprod]
    simp only [↓reduceIte, neg_one_smul, smul_neg, sub_neg_eq_add]

/-! ### Symplectic centralizer cardinality (`main.tex:383-395`) -/

/-- Exact cardinality of the symplectic centralizer (and anticommuting coset) of any non-identity
`q`-qubit Pauli `(a₀, b₀) ≠ (0, 0)`: `|{ (a, b) | pauliAnticomm a₀ b₀ a b = tgt }| = 4^q / 2`. -/
theorem pauli_centralizer_card {q : ℕ} {a₀ b₀ : Fin q → Bool}
    (hne : a₀ ≠ (fun _ ↦ false) ∨ b₀ ≠ (fun _ ↦ false)) (tgt : Bool) :
    (Finset.univ.filter fun p : (Fin q → Bool) × (Fin q → Bool) ↦
      pauliAnticomm a₀ b₀ p.1 p.2 = tgt).card = 4 ^ q / 2 := by
  have hex : ∃ (e : ((Fin q → Bool) × (Fin q → Bool)) ≃ ((Fin q → Bool) × (Fin q → Bool))),
      ∀ p, pauliAnticomm a₀ b₀ (e p).1 (e p).2 = !(pauliAnticomm a₀ b₀ p.1 p.2) := by
    rcases hne with ha | hb
    · have hexk : ∃ k : Fin q, a₀ k = true := by
        by_contra h; push Not at h
        exact ha (funext fun j ↦ Bool.eq_false_iff.mpr (h j))
      obtain ⟨k, hk⟩ := hexk
      refine ⟨{
        toFun := fun p ↦ (p.1, Function.update p.2 k (!p.2 k))
        invFun := fun p ↦ (p.1, Function.update p.2 k (!p.2 k))
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (funext fun j ↦ by by_cases h : j = k <;> simp [h])
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (funext fun j ↦ by by_cases h : j = k <;> simp [h])
      }, fun ⟨a, b⟩ ↦ ?_⟩
      dsimp only
      have hdiff : (boolDot a₀ (Function.update b k (!b k)) + boolDot b₀ a) % 2 ≠
          (boolDot a₀ b + boolDot b₀ a) % 2 := by
        have hdot : boolDot a₀ (Function.update b k (!b k)) + (if b k then 1 else 0) =
            boolDot a₀ b + (if !b k then 1 else 0) := by
          simp only [boolDot]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ j ∈ Finset.univ.erase k,
              (if a₀ j && Function.update b k (!b k) j then 1 else 0) =
              ∑ j ∈ Finset.univ.erase k, (if a₀ j && b j then 1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest, Function.update_self, hk, Bool.true_and, Bool.true_and]
          cases b k <;> omega
        cases hb' : b k <;>
          (simp only [hb', Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            add_zero] at hdot ⊢; omega)
      simp only [pauliAnticomm]
      by_cases h1 : (boolDot a₀ b + boolDot b₀ a) % 2 = 1
      · have h2 : (boolDot a₀ (Function.update b k (!b k)) + boolDot b₀ a) % 2 ≠ 1 := by omega
        simp [h1, h2]
      · have h2 : (boolDot a₀ (Function.update b k (!b k)) + boolDot b₀ a) % 2 = 1 := by omega
        simp [h1, h2]
    · have hexk : ∃ k : Fin q, b₀ k = true := by
        by_contra h; push Not at h
        exact hb (funext fun j ↦ Bool.eq_false_iff.mpr (h j))
      obtain ⟨k, hk⟩ := hexk
      refine ⟨{
        toFun := fun p ↦ (Function.update p.1 k (!p.1 k), p.2)
        invFun := fun p ↦ (Function.update p.1 k (!p.1 k), p.2)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (funext fun j ↦ by by_cases h : j = k <;> simp [h]) rfl
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext (funext fun j ↦ by by_cases h : j = k <;> simp [h]) rfl
      }, fun ⟨a, b⟩ ↦ ?_⟩
      dsimp only
      have hdiff : (boolDot a₀ b + boolDot b₀ (Function.update a k (!a k))) % 2 ≠
          (boolDot a₀ b + boolDot b₀ a) % 2 := by
        have hdot : boolDot b₀ (Function.update a k (!a k)) + (if a k then 1 else 0) =
            boolDot b₀ a + (if !a k then 1 else 0) := by
          simp only [boolDot]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ j ∈ Finset.univ.erase k,
              (if b₀ j && Function.update a k (!a k) j then 1 else 0) =
              ∑ j ∈ Finset.univ.erase k, (if b₀ j && a j then 1 else 0) :=
            Finset.sum_congr rfl fun j hj ↦ by
              simp [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [hrest, Function.update_self, hk, Bool.true_and, Bool.true_and]
          cases a k <;> omega
        cases ha' : a k <;>
          (simp only [ha', Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            add_zero] at hdot ⊢; omega)
      simp only [pauliAnticomm]
      by_cases h1 : (boolDot a₀ b + boolDot b₀ a) % 2 = 1
      · have h2 : (boolDot a₀ b + boolDot b₀ (Function.update a k (!a k))) % 2 ≠ 1 := by omega
        simp [h1, h2]
      · have h2 : (boolDot a₀ b + boolDot b₀ (Function.update a k (!a k))) % 2 = 1 := by omega
        simp [h1, h2]
  obtain ⟨e, he⟩ := hex
  set S₁ := Finset.univ.filter fun p : (Fin q → Bool) × (Fin q → Bool) ↦
    pauliAnticomm a₀ b₀ p.1 p.2 = tgt
  set S₂ := Finset.univ.filter fun p : (Fin q → Bool) × (Fin q → Bool) ↦
    pauliAnticomm a₀ b₀ p.1 p.2 = !tgt
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ ↦ e p)
      (fun p hp ↦ by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rw [he, hp])
      (fun p₁ _ p₂ _ h ↦ e.injective h)
      (fun p hp ↦ ⟨e.symm p, by
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have h1 := he (e.symm p)
        rw [e.apply_symm_apply, hp] at h1
        cases h' : pauliAnticomm a₀ b₀ (e.symm p).1 (e.symm p).2 <;> cases tgt <;> simp_all,
        e.apply_symm_apply p⟩)
  have htot : S₁.card + S₂.card = 4 ^ q := by
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      cases pauliAnticomm a₀ b₀ p.1 p.2 <;> cases tgt <;> simp
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; rw [h1] at h2; cases tgt <;> cases h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← mul_pow]
    norm_num
  omega

/-- Number of signed Paulis `(s, a, b)` commuting (or anticommuting) with a non-identity Pauli
`(a₀, b₀)` is at most `4^q`. -/
theorem signedPauli_centralizer_card_le {q : ℕ} {a₀ b₀ : Fin q → Bool}
    (hne : a₀ ≠ (fun _ ↦ false) ∨ b₀ ≠ (fun _ ↦ false)) (tgt : Bool) :
    (Finset.univ.filter fun p : Bool × (Fin q → Bool) × (Fin q → Bool) ↦
      pauliAnticomm a₀ b₀ p.2.1 p.2.2 = tgt).card ≤ 4 ^ q := by
  have hprod : (Finset.univ.filter fun p : Bool × (Fin q → Bool) × (Fin q → Bool) ↦
        pauliAnticomm a₀ b₀ p.2.1 p.2.2 = tgt) =
      (Finset.univ : Finset Bool) ×ˢ
        (Finset.univ.filter fun p : (Fin q → Bool) × (Fin q → Bool) ↦
          pauliAnticomm a₀ b₀ p.1 p.2 = tgt) := by
    ext ⟨s, a, b⟩; simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    pauli_centralizer_card hne tgt]
  omega

end Papers.arxiv_1812_00954
