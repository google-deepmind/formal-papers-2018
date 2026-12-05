module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Zhang, "Stable Cluster Variables",
   arXiv:1810.03699 (v1), https://arxiv.org/abs/1810.03699. Original paper copyright (c) 2018
   Grace Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.RowGeneratingFunction
public import Papers.arxiv_1810_03699.InfinitePyramids

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Kronecker Quiver: $F$-Polynomials, $C$-Matrices, and Stabilization (Section 3)

Section 3 of Grace Zhang, *"Stable Cluster Variables"* (`arXiv:1810.03699v1`): mutated Kronecker
quivers, $C$-matrices and inverses, exchange recurrence and row-pyramid identity for Kronecker
$F$-polynomials, transformed rational expansion, stabilization to `1 + ∑_{i ≥ 1} i y₀^i y₁^{i-1}`,
and identification with `1 + kroneckerLimitS` (Proposition 3.14).

## Main declarations

- `Papers.arxiv_1810_03699.alternatingMutSeq`, `oddCMatrix`, `kroneckerCMatrix`,
  `kroneckerCMatrixInv`, `kroneckerMutatedMatrix`, `framedQuiverMatrixAt_kronecker`,
  `framedCMatrixAt_kronecker`, `kroneckerFVar`, `kroneckerFPoly`,
  `polyToCoeffField_kroneckerFPoly`, `kroneckerFVar_mul_sub_two_eq`,
  `exampleRowPyramid34`, `exampleRowPyramid38`, `table1_k3_erratum_witness`,
  `table1_k4_erratum_witness`, `nonnegTransformedSupport_oddCMatrix_kroneckerFPoly`,
  `algebraMap_polyMatrixTransform_oddCMatrix_kroneckerFPoly`, `kroneckerExplicitSeries`,
  `tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly`,
  `tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_odd`,
  `tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_even`,
  `not_tendstoCoeffwise_kroneckerCMatrixInv`, `kroneckerExplicitSeries_eq_one_add_kroneckerLimitS`,
  `tendstoCoeffwise_oddCMatrix_kroneckerFPoly_limitS`

## Source correspondence

- `stable_cluster_variables_arxiv.tex`:
  - Sec. 3 (`lines 147–281`, Figure 2, Figure 3, Lemma 3.1): `alternatingMutSeq`,
    `framedQuiverMatrixAt_kronecker`, `framedCMatrixAt_kronecker`, `kroneckerCMatrixInv`,
    `oddCMatrix`, `kroneckerFVar_*`, `kroneckerFPoly_{two,three,four}`,
    `polyMatrixTransform_kronecker_{one,two,three}`.
  - Sec. 3.1 (`lines 283–336`, Example 3.4, Proposition 3.5): `exampleRowPyramid34`,
    `polyToCoeffField_kroneckerFPoly`.
  - Sec. 3.2 (`lines 339–393`, Proposition 3.6, Example 3.8, Theorem 3.9):
    `algebraMap_polyMatrixTransform_oddCMatrix_kroneckerFPoly`, `exampleRowPyramid38`,
    `kroneckerExplicitSeries`, `tendstoCoeffwise_*`, `not_tendstoCoeffwise_*`.
  - Sec. 3.3 (`lines 455–458`, Proposition 3.14):
    `kroneckerExplicitSeries_eq_one_add_kroneckerLimitS`,
    `tendstoCoeffwise_oddCMatrix_kroneckerFPoly_limitS`.

## Formalization notes

Figure 3 (`stable_cluster_variables_arxiv.tex`, lines 238–239) has two exponent typos in $F_k$:
for `k = 3`, `y_0^2 y_1^2` should be `y_0^3 y_1^2`; for `k = 4`, `6 y_0^2 y_1` should be
`6 y_0^3 y_1` (`y_0^2 y_1` has coefficient `3`). Verified by `table1_k{3,4}_erratum_witness`.
-/

public section

namespace Papers.arxiv_1810_03699

open Combinatorics Matrix TauCeti

/-! ### 1. Alternating Mutation Sequence, Mutated Matrices, and $C$-Matrix Inverses -/

/-- Alternating mutation sequence `(0, 1, 0, 1, ...)` on `Fin 2`. -/
def alternatingMutSeq (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt n two_pos⟩
theorem alternatingMutSeq_def (n : ℕ) : alternatingMutSeq n = ⟨n % 2, Nat.mod_lt n two_pos⟩ := by
  rfl
@[simp, grind =] theorem alternatingMutSeq_zero : alternatingMutSeq 0 = 0 := by rfl
@[simp, grind =] theorem alternatingMutSeq_one : alternatingMutSeq 1 = 1 := by rfl
@[simp, grind =] theorem alternatingMutSeq_two_mul (m : ℕ) : alternatingMutSeq (2 * m) = 0 := by
  ext; simp [alternatingMutSeq_def]
@[simp, grind =] theorem alternatingMutSeq_two_mul_add_one (m : ℕ) :
    alternatingMutSeq (2 * m + 1) = 1 := by ext; simp [alternatingMutSeq_def]
theorem alternatingMutSeq_of_even {k : ℕ} (hk : Even k) : alternatingMutSeq k = 0 := by
  obtain ⟨m, rfl⟩ := hk; rw [← two_mul]; exact alternatingMutSeq_two_mul m
theorem alternatingMutSeq_of_odd {k : ℕ} (hk : Odd k) : alternatingMutSeq k = 1 := by
  obtain ⟨m, rfl⟩ := hk; exact alternatingMutSeq_two_mul_add_one m

/-- Uniform odd-$k$ involutive transformation matrix `[[k, -(k+1)], [k-1, -k]]`. -/
def oddCMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
  if i = 0 then if j = 0 then (k : ℤ) else -((k : ℤ) + 1) else if j = 0 then k - 1 else -k
@[simp, grind =] theorem oddCMatrix_apply (k : ℕ) (i j : Fin 2) : oddCMatrix k i j =
    if i = 0 then if j = 0 then (k : ℤ) else -((k : ℤ) + 1) else if j = 0 then k - 1 else -k := by
  rfl
@[simp] theorem oddCMatrix_mul_self (k : ℕ) : oddCMatrix k * oddCMatrix k = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit piecewise $C$-matrix `C_k` for the alternating Kronecker mutation sequence. -/
def kroneckerCMatrix (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if Even k then
  (if i = 0 then if j = 0 then -((k : ℤ) + 1) else k else if j = 0 then -k else k - 1)
  else oddCMatrix k i j
@[simp, grind =] theorem kroneckerCMatrix_apply (k : ℕ) (i j : Fin 2) : kroneckerCMatrix k i j =
    if Even k then (if i = 0 then if j = 0 then -((k : ℤ) + 1) else k else if j = 0 then -k
      else k - 1) else oddCMatrix k i j := by rfl

/-- Explicit inverse $C$-matrix `C_k⁻¹` for the alternating Kronecker mutation sequence. -/
def kroneckerCMatrixInv (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if Even k then
  (if i = 0 then if j = 0 then (k : ℤ) - 1 else -k else if j = 0 then k else -((k : ℤ) + 1))
  else oddCMatrix k i j
@[simp, grind =] theorem kroneckerCMatrixInv_apply (k : ℕ) (i j : Fin 2) :
    kroneckerCMatrixInv k i j = if Even k then (if i = 0 then if j = 0 then (k : ℤ) - 1 else -k
      else if j = 0 then k else -((k : ℤ) + 1)) else oddCMatrix k i j := by rfl
theorem kroneckerCMatrixInv_of_odd {k : ℕ} (hk : Odd k) : kroneckerCMatrixInv k = oddCMatrix k := by
  ext i j; simp [Nat.not_even_iff_odd.mpr hk]
@[simp, grind =] theorem kroneckerCMatrixInv_two_mul_add_one (m : ℕ) :
    kroneckerCMatrixInv (2 * m + 1) = oddCMatrix (2 * m + 1) := kroneckerCMatrixInv_of_odd ⟨m, rfl⟩
theorem kroneckerCMatrixInv_of_even {k : ℕ} (hk : Even k) :
    kroneckerCMatrixInv k = (oddCMatrix k).submatrix (Equiv.swap 0 1) id := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hk]

@[simp] theorem kroneckerCMatrix_mul_inv (k : ℕ) :
    kroneckerCMatrix k * kroneckerCMatrixInv k = 1 := by
  ext i j; by_cases hk : Even k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hk] <;> ring
@[simp] theorem kroneckerCMatrixInv_mul (k : ℕ) :
    kroneckerCMatrixInv k * kroneckerCMatrix k = 1 := by
  ext i j; by_cases hk : Even k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hk] <;> ring

/-- Explicit block formula for the `k`-step mutated framed Kronecker quiver matrix. -/
def kroneckerMutatedMatrix (k : ℕ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks (if Even k then kroneckerQuiverMatrix else -kroneckerQuiverMatrix)
    (-(kroneckerCMatrix k)ᵀ) (kroneckerCMatrix k) 0
@[simp, grind =] theorem kroneckerMutatedMatrix_inr_inl (k : ℕ) (i j : Fin 2) :
    kroneckerMutatedMatrix k (Sum.inr i) (Sum.inl j) = kroneckerCMatrix k i j := by rfl
@[simp, grind =] theorem kroneckerMutatedMatrix_inl_inr (k : ℕ) (i j : Fin 2) :
    kroneckerMutatedMatrix k (Sum.inl i) (Sum.inr j) = -kroneckerCMatrix k j i := by rfl
@[simp, grind =] theorem kroneckerMutatedMatrix_inr_inr (k : ℕ) (i j : Fin 2) :
    kroneckerMutatedMatrix k (Sum.inr i) (Sum.inr j) = 0 := by rfl
@[simp, grind =] theorem kroneckerMutatedMatrix_inl_inl (k : ℕ) (i j : Fin 2) :
    kroneckerMutatedMatrix k (Sum.inl i) (Sum.inl j) =
      if Even k then kroneckerQuiverMatrix i j else -kroneckerQuiverMatrix i j := by
  by_cases hk : Even k <;> simp [kroneckerMutatedMatrix, hk]

/-- Exact formula for `framedQuiverMatrixAt alternatingMutSeq kroneckerQuiverMatrix k`. -/
theorem framedQuiverMatrixAt_kronecker (k : ℕ) :
    framedQuiverMatrixAt alternatingMutSeq kroneckerQuiverMatrix k = kroneckerMutatedMatrix k := by
  induction k with
  | zero => ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [framedQuiverMatrixAt_zero]
  | succ k ih =>
    have hp : ((k : ℤ) + 1)⁺ = (k : ℤ) + 1 := posPart_eq_self.mpr (by omega)
    have hn : ((k : ℤ) + 1)⁻ = 0 := negPart_eq_zero.mpr (by omega)
    rw [framedQuiverMatrixAt_succ, ih]; rcases Nat.even_or_odd k with hk | hk
    · rw [alternatingMutSeq_of_even hk]; ext (u | u) (v | v) <;> fin_cases u <;> fin_cases v <;>
        simp [matrixMutation_apply, hk, Nat.not_even_iff_odd.mpr hk.add_one, hp, hn] <;> ring
    · rw [alternatingMutSeq_of_odd hk]; ext (u | u) (v | v) <;> fin_cases u <;> fin_cases v <;>
        simp [matrixMutation_apply, Nat.not_even_iff_odd.mpr hk, hk.add_one, hp, hn] <;> ring

/-- Exact formula for `framedCMatrixAt alternatingMutSeq kroneckerQuiverMatrix k`. -/
theorem framedCMatrixAt_kronecker (k : ℕ) :
    framedCMatrixAt alternatingMutSeq kroneckerQuiverMatrix k = kroneckerCMatrix k := by
  ext i j
  rw [framedCMatrixAt_apply, framedQuiverMatrixAt_kronecker, kroneckerMutatedMatrix_inr_inl]
@[simp] theorem framedCMatrixAt_mul_inv (k : ℕ) :
    framedCMatrixAt alternatingMutSeq kroneckerQuiverMatrix k * kroneckerCMatrixInv k = 1 := by
  rw [framedCMatrixAt_kronecker, kroneckerCMatrix_mul_inv]
@[simp] theorem inv_mul_framedCMatrixAt (k : ℕ) :
    kroneckerCMatrixInv k * framedCMatrixAt alternatingMutSeq kroneckerQuiverMatrix k = 1 := by
  rw [framedCMatrixAt_kronecker, kroneckerCMatrixInv_mul]

/-! ### 2. $F$-Polynomials, Row-Pyramid Identity, and Examples -/

/-- Sequence of Kronecker $F$-variables `F_k ∈ CoeffField (Fin 2) R`. -/
noncomputable def kroneckerFVar (R : Type*) [CommRing R] [IsDomain R] :
    ℕ → CoeffField (Fin 2) R := framedFVar (R := R) alternatingMutSeq kroneckerQuiverMatrix
theorem kroneckerFVar_def (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    kroneckerFVar R k = framedFVar (R := R) alternatingMutSeq kroneckerQuiverMatrix k := by rfl

/-- Row-pyramid generating polynomial `F_k ∈ MvPolynomial (Fin 2) R`. -/
noncomputable def kroneckerFPoly (R : Type*) [CommSemiring R] (k : ℕ) : MvPolynomial (Fin 2) R :=
  rowPyramidGenFun k (MvPolynomial.X 0) (MvPolynomial.X 1)
theorem kroneckerFPoly_def (R : Type*) [CommSemiring R] (k : ℕ) :
    kroneckerFPoly R k = rowPyramidGenFun k (MvPolynomial.X 0) (MvPolynomial.X 1) := by rfl
@[simp, grind =] theorem kroneckerFPoly_zero (R : Type*) [CommSemiring R] :
    kroneckerFPoly R 0 = 1 := rowPyramidGenFun_zero _ _
@[simp, grind =] theorem kroneckerFPoly_one (R : Type*) [CommSemiring R] :
    kroneckerFPoly R 1 = 1 + MvPolynomial.X 0 := rowPyramidGenFun_one _ _

/-- Universal bilinear exchange recurrence for `kroneckerFPoly R` (`2 ≤ k`). -/
theorem kroneckerFPoly_mul_sub_two_eq (R : Type*) [CommSemiring R] {k : ℕ} (hk : 2 ≤ k) :
    kroneckerFPoly R k * kroneckerFPoly R (k - 2) =
      MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (k - 1) + (kroneckerFPoly R (k - 1)) ^ 2 :=
  rowPyramidGenFun_mul_sub_two_eq hk (MvPolynomial.X 0) (MvPolynomial.X 1)

private lemma pairExp_eq_iff (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = d ↔ a = d 0 ∧ b = d 1 := by
  rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp
private lemma kroneckerFPoly_eq_sum_monomial (R : Type*) [CommSemiring R] (k : ℕ) :
    kroneckerFPoly R k = ∑ P : RowPyramidPartition k, MvPolynomial.monomial
      (Finsupp.single 0 P.whiteRemoved.card + Finsupp.single 1 P.blackRemoved.card) (1 : R) := by
  rw [kroneckerFPoly_def, rowPyramidGenFun_def]; refine Fintype.sum_congr _ _ fun P ↦ ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- Exact coefficient of `kroneckerFPoly R k` at exponent `d : Fin 2 →₀ ℕ`. -/
theorem kroneckerFPoly_coeff_eq_card (R : Type*) [CommSemiring R] (k : ℕ) (d : Fin 2 →₀ ℕ) :
    (kroneckerFPoly R k).coeff d = ((Finset.univ.filter fun P : RowPyramidPartition k ↦
      P.whiteRemoved.card = d 0 ∧ P.blackRemoved.card = d 1).card : R) := by
  classical rw [kroneckerFPoly_eq_sum_monomial, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, pairExp_eq_iff, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

@[simp, grind =] theorem kroneckerFPoly_coeff_zero (R : Type*) [CommSemiring R] (k : ℕ) :
    (kroneckerFPoly R k).coeff 0 = 1 := by
  rw [kroneckerFPoly_coeff_eq_card]
  have hflt : (Finset.univ.filter fun P : RowPyramidPartition k ↦ P.whiteRemoved.card =
      (0 : Fin 2 →₀ ℕ) 0 ∧ P.blackRemoved.card = (0 : Fin 2 →₀ ℕ) 1) =
      {RowPyramidPartition.empty k} := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.coe_zero,
      Pi.zero_apply, Finset.mem_singleton, RowPyramidPartition.eq_empty_iff_whiteRemoved_eq_empty,
      Finset.card_eq_zero]
    exact ⟨And.left, fun h ↦
      ⟨h, RowPyramidPartition.blackRemoved_eq_empty_of_whiteRemoved_eq_empty h⟩⟩
  rw [hflt, Finset.card_singleton, Nat.cast_one]

/-- Over any nontrivial commutative semiring `R`, `kroneckerFPoly R k` is nonzero. -/
theorem kroneckerFPoly_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (k : ℕ) :
    kroneckerFPoly R k ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff 0) h; simp at hc

private lemma framedSeedAt_kronecker_step_inl (R : Type*) [CommRing R] [IsDomain R] (m : ℕ)
    (v : Fin 2) (hv : alternatingMutSeq (m + 1) = v)
    (h_same : (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix (m + 1)).x
      (Sum.inl v) = polyToCoeffField (kroneckerFPoly R m))
    (h_other : (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix (m + 1)).x
      (Sum.inl (1 - v)) = polyToCoeffField (kroneckerFPoly R (m + 1))) :
    (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix (m + 2)).x (Sum.inl v) =
        polyToCoeffField (kroneckerFPoly R (m + 2)) ∧
      (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix (m + 2)).x (Sum.inl (1 - v)) =
        polyToCoeffField (kroneckerFPoly R (m + 1)) := by
  set n := m + 1
  have hne0 : polyToCoeffField (kroneckerFPoly R m) ≠ (0 : CoeffField (Fin 2) R) := by
    rw [ne_eq, polyToCoeffField_eq_zero_iff]; exact kroneckerFPoly_ne_zero R m
  have hrec := congrArg (polyToCoeffField (K := Fin 2) (R := R))
    (kroneckerFPoly_mul_sub_two_eq R (k := n + 1) (by omega))
  simp only [map_mul, map_add, map_pow, polyToCoeffField_X, Nat.add_sub_cancel,
    show n + 1 - 2 = m by omega] at hrec
  have hnz : (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix n).x (Sum.inl v) ≠ 0 :=
    h_same ▸ hne0
  have hpos : ∀ {z : ℤ}, 0 ≤ z → ((-z)⁺).toNat = 0 := fun hz ↦ by
    rw [posPart_eq_zero.mpr (by omega)]; rfl
  have hneg : ∀ {z : ℤ}, 0 ≤ z → ((-z)⁻).toNat = z.toNat := fun hz ↦ by
    rw [negPart_neg, posPart_eq_self.mpr hz]
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n; have hn1 : (0 : ℤ) ≤ n + 1 := by omega
  have hmul : (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix (n + 1)).x
        (Sum.inl v) * polyToCoeffField (kroneckerFPoly R m) =
      polyToCoeffField (kroneckerFPoly R (n + 1)) * polyToCoeffField (kroneckerFPoly R m) := by
    rw [← h_same, framedSeedAt_succ, hv, ClusterSeed.mutate_x_same_mul hnz,
      clusterExchangeBinomial_def, clusterPosMonomial_def, clusterNegMonomial_def,
      Fintype.prod_sum_type, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_two,
      Fin.prod_univ_two, Fin.prod_univ_two]
    fin_cases v
    · have hn : Even n := Nat.even_iff.mpr (by simpa [alternatingMutSeq] using congrArg Fin.val hv)
      have hv0 : ((fun i ↦ i) ⟨0, by decide⟩ : Fin 2) = 0 := rfl
      have ho : (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix n).x (Sum.inl 1) =
          polyToCoeffField (kroneckerFPoly R n) := h_other
      rw [hv0] at h_same ⊢
      simp only [framedSeedAt_B, framedQuiverMatrixAt_kronecker, framedSeedAt_x_inr, ho, hn,
        ↓reduceIte, kroneckerMutatedMatrix_inl_inl, kroneckerMutatedMatrix_inr_inl,
        kroneckerQuiverMatrix_apply, kroneckerCMatrix_apply, Fin.isValue, zero_ne_one, one_ne_zero,
        and_true, and_false, ↓reduceIte, hpos hn0, hneg hn0, hpos hn1, hneg hn1, Int.toNat_natCast,
        show ((2 : ℤ)⁺).toNat = 2 by decide, show ((2 : ℤ)⁻).toNat = 0 by decide,
        show ((0 : ℤ)⁺).toNat = 0 by decide, show ((0 : ℤ)⁻).toNat = 0 by decide,
        show ((n : ℤ) + 1).toNat = n + 1 by omega, h_same]
      calc _ = frozenY 0 ^ (n + 1) * frozenY 1 ^ n + polyToCoeffField (kroneckerFPoly R n) ^ 2 := by
              ring
        _ = _ := hrec.symm
    · have hn : ¬ Even n := Nat.not_even_iff_odd.mpr
        (Nat.odd_iff.mpr (by simpa [alternatingMutSeq] using congrArg Fin.val hv))
      have hv1 : ((fun i ↦ i) ⟨1, by decide⟩ : Fin 2) = 1 := rfl
      have ho : (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix n).x (Sum.inl 0) =
          polyToCoeffField (kroneckerFPoly R n) := h_other
      rw [hv1] at h_same ⊢
      simp only [framedSeedAt_B, framedQuiverMatrixAt_kronecker, framedSeedAt_x_inr, ho, hn,
        ↓reduceIte, kroneckerMutatedMatrix_inl_inl, kroneckerMutatedMatrix_inr_inl,
        kroneckerQuiverMatrix_apply, kroneckerCMatrix_apply, oddCMatrix_apply, Fin.isValue,
        zero_ne_one, one_ne_zero, and_true, and_false, ↓reduceIte, neg_neg, neg_zero, hpos hn0,
        hneg hn0, hpos hn1, hneg hn1, Int.toNat_natCast, show ((2 : ℤ)⁺).toNat = 2 by decide,
        show ((2 : ℤ)⁻).toNat = 0 by decide, show ((0 : ℤ)⁺).toNat = 0 by decide,
        show ((0 : ℤ)⁻).toNat = 0 by decide, show ((n : ℤ) + 1).toNat = n + 1 by omega, h_same]
      calc _ = frozenY 0 ^ (n + 1) * frozenY 1 ^ n + polyToCoeffField (kroneckerFPoly R n) ^ 2 := by
              ring
        _ = _ := hrec.symm
  refine ⟨mul_right_cancel₀ hne0 hmul, ?_⟩
  rw [framedSeedAt_succ, ClusterSeed.mutate_x_of_ne _ (by rw [hv]; fin_cases v <;> decide), h_other]

/-- Simultaneous formula for both mutable cluster variables of `framedSeedAt` along the
alternating Kronecker mutation sequence. -/
theorem framedSeedAt_kronecker_x_inl (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix k).x (Sum.inl 0) =
        (if Even k then polyToCoeffField (kroneckerFPoly R (k - 1))
          else polyToCoeffField (kroneckerFPoly R k)) ∧
      (framedSeedAt (R := R) alternatingMutSeq kroneckerQuiverMatrix k).x (Sum.inl 1) =
        (if Even k then polyToCoeffField (kroneckerFPoly R k)
          else polyToCoeffField (kroneckerFPoly R (k - 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | m
    · exact ⟨by rw [framedSeedAt_succ, framedSeedAt_zero, alternatingMutSeq_zero,
        mutate_initialFramedSeed_kronecker_zero]; simp [show ¬ Even 1 by decide, add_comm],
        by rw [framedSeedAt_succ, framedSeedAt_zero, ClusterSeed.mutate_x_of_ne _
          (by simp [alternatingMutSeq_zero])]; simp [show ¬ Even 1 by decide]⟩
    · rcases Nat.even_or_odd (m + 1) with hn | hn
      · simpa [Nat.not_even_iff_odd.mpr hn.add_one] using framedSeedAt_kronecker_step_inl R m 0
          (alternatingMutSeq_of_even hn) (by simpa [hn] using ih.1) (by simpa [hn] using ih.2)
      · have hn' : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hn
        simpa [hn.add_one] using (framedSeedAt_kronecker_step_inl R m 1
          (alternatingMutSeq_of_odd hn) (by simpa [hn'] using ih.2)
          (by simpa [hn'] using ih.1)).symm

/-- Row-pyramid generating function identity `polyToCoeffField (kroneckerFPoly R k) =
kroneckerFVar R k`. -/
theorem polyToCoeffField_kroneckerFPoly (R : Type*) [CommRing R] [IsDomain R] (k : ℕ) :
    polyToCoeffField (kroneckerFPoly R k) = kroneckerFVar R k := by
  cases k with
  | zero => simp [kroneckerFVar_def]
  | succ k =>
    rw [kroneckerFVar_def, framedFVar_succ]; rcases Nat.even_or_odd k with hk | hk
    · rw [alternatingMutSeq_of_even hk, (framedSeedAt_kronecker_x_inl R (k + 1)).1]
      simp [Nat.not_even_iff_odd.mpr hk.add_one]
    · rw [alternatingMutSeq_of_odd hk, (framedSeedAt_kronecker_x_inl R (k + 1)).2]
      simp [hk.add_one]

@[simp, grind =] theorem kroneckerFVar_zero (R : Type*) [CommRing R] [IsDomain R] :
    kroneckerFVar R 0 = 1 := by rw [kroneckerFVar_def, framedFVar_zero]
@[simp, grind =] theorem kroneckerFVar_one (R : Type*) [CommRing R] [IsDomain R] :
    kroneckerFVar R 1 = frozenY 0 + 1 := by
  rw [← polyToCoeffField_kroneckerFPoly, kroneckerFPoly_one, map_add, map_one, polyToCoeffField_X,
    add_comm]

/-- Exchange recurrence for the Kronecker $F$-variables `kroneckerFVar R` (`2 ≤ k`). -/
theorem kroneckerFVar_mul_sub_two_eq (R : Type*) [CommRing R] [IsDomain R] {k : ℕ} (hk : 2 ≤ k) :
    kroneckerFVar R k * kroneckerFVar R (k - 2) =
      frozenY 0 ^ k * frozenY 1 ^ (k - 1) + kroneckerFVar R (k - 1) ^ 2 := by
  simp_rw [← polyToCoeffField_kroneckerFPoly]
  simpa only [map_mul, map_add, map_pow, polyToCoeffField_X] using
    congrArg (polyToCoeffField (K := Fin 2) (R := R)) (kroneckerFPoly_mul_sub_two_eq R hk)

/-- Explicit `RowPyramidPartition 9` removing white `{1, 2, 4, 5, 8}` and black `{4}`. -/
def exampleRowPyramid34 : RowPyramidPartition 9 where
  whiteRemoved := {1, 2, 4, 5, 8}; blackRemoved := {4}
  is_stable i hi := by fin_cases i <;> simp_all

/-- `exampleRowPyramid34` removes `5` white and `1` black stone (`y₀^5 y₁`), and is not simple. -/
theorem exampleRowPyramid34_properties :
    exampleRowPyramid34.whiteRemoved.card = 5 ∧
      exampleRowPyramid34.blackRemoved.card = 1 ∧ ¬ exampleRowPyramid34.IsSimple := by
  refine ⟨by decide, by decide, fun hs ↦ ?_⟩
  rcases (RowPyramidPartition.isConsecutiveWhite_iff _).mp
    ((RowPyramidPartition.isSimple_iff _).mp hs).1 with ⟨l, r, _, _, hW⟩
  have h1 : l ≤ (1 : Fin 9).1 ∧ (1 : Fin 9).1 < r := (hW 1).mp (by decide)
  have h4 : l ≤ (4 : Fin 9).1 ∧ (4 : Fin 9).1 < r := (hW 4).mp (by decide)
  exact absurd ((hW 3).mpr ⟨by omega, by omega⟩) (by decide)

/-- Simple `RowPyramidPartition 9` given by removing the interval `[2, 5)`. -/
def exampleRowPyramid38 : RowPyramidPartition 9 :=
  RowPyramidPartition.ofInterval 9 2 5 (by omega) (by omega)

/-- `exampleRowPyramid38` is simple and altered, removing `{2, 3, 4}` white and `{2, 3}` black. -/
theorem exampleRowPyramid38_properties :
    exampleRowPyramid38.IsSimple ∧ exampleRowPyramid38.IsAltered ∧
      exampleRowPyramid38.whiteRemoved.card = 3 ∧ exampleRowPyramid38.blackRemoved.card = 2 ∧
      exampleRowPyramid38.whiteRemoved = {2, 3, 4} ∧ exampleRowPyramid38.blackRemoved = {2, 3} :=
  ⟨RowPyramidPartition.isSimple_ofInterval _ _ _ _ _,
    RowPyramidPartition.isAltered_ofInterval _ _ _ _ _,
    RowPyramidPartition.ofInterval_whiteRemoved_card _ _ _ _ _,
    RowPyramidPartition.ofInterval_blackRemoved_card _ _ _ _ _,
    by ext x; fin_cases x <;> simp [exampleRowPyramid38],
    by ext i; rw [exampleRowPyramid38, RowPyramidPartition.mem_ofInterval_blackRemoved]
       fin_cases i <;> simp⟩

private noncomputable def pairPoly (R : Type*) [CommSemiring R] (L : List (ℕ × ℕ × ℕ)) :
    MvPolynomial (Fin 2) R :=
  (L.map fun t ↦ (t.1 : MvPolynomial (Fin 2) R) * MvPolynomial.X 0 ^ t.2.1 *
    MvPolynomial.X 1 ^ t.2.2).sum
private lemma map_pairPoly (R : Type*) [CommSemiring R] (L : List (ℕ × ℕ × ℕ)) :
    MvPolynomial.map (Nat.castRingHom R) (pairPoly ℕ L) = pairPoly R L := by
  induction L with
  | nil => simp [pairPoly]
  | cons t ts ih => simp only [pairPoly, List.map_cons, List.sum_cons, map_add, map_mul, map_pow,
      map_natCast, MvPolynomial.map_X] at ih ⊢; rw [ih]
private lemma map_natCast_kroneckerFPoly (R : Type*) [CommSemiring R] (k : ℕ) :
    MvPolynomial.map (Nat.castRingHom R) (kroneckerFPoly ℕ k) = kroneckerFPoly R k := by
  simp [kroneckerFPoly_def, map_rowPyramidGenFun]
private lemma kroneckerFPoly_eq_pairPoly_of_step (n : ℕ) (L : List (ℕ × ℕ × ℕ))
    (h : (1 + MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1) *
      kroneckerFPoly ℕ (n + 1) = pairPoly ℕ L + MvPolynomial.X 0 * MvPolynomial.X 1 *
        kroneckerFPoly ℕ n) : ∀ (R : Type*) [CommSemiring R], kroneckerFPoly R (n + 2) =
    pairPoly R L := fun R _ ↦ by
  rw [← map_natCast_kroneckerFPoly, ← map_pairPoly]
  exact congrArg (MvPolynomial.map (Nat.castRingHom R)) (add_right_cancel
    ((rowPyramidGenFun_add_two_eq n (MvPolynomial.X 0) (MvPolynomial.X 1)).trans h))
private lemma kroneckerFPoly_two_pair (R : Type*) [CommSemiring R] : kroneckerFPoly R 2 =
    pairPoly R [(1, 2, 1), (1, 2, 0), (2, 1, 0), (1, 0, 0)] :=
  kroneckerFPoly_eq_pairPoly_of_step 0 _
    (by rw [kroneckerFPoly_zero, kroneckerFPoly_one]; simp [pairPoly]; ring) R
private lemma kroneckerFPoly_three_pair (R : Type*) [CommSemiring R] : kroneckerFPoly R 3 =
    pairPoly R [(1, 3, 2), (2, 3, 1), (1, 3, 0), (2, 2, 1), (3, 2, 0), (3, 1, 0), (1, 0, 0)] :=
  kroneckerFPoly_eq_pairPoly_of_step 1 _
    (by rw [kroneckerFPoly_one, kroneckerFPoly_two_pair]; simp [pairPoly]; ring) R
private lemma kroneckerFPoly_four_pair (R : Type*) [CommSemiring R] : kroneckerFPoly R 4 =
    pairPoly R [(1, 4, 3), (3, 4, 2), (3, 4, 1), (1, 4, 0), (2, 3, 2), (6, 3, 1), (4, 3, 0),
      (3, 2, 1), (6, 2, 0), (4, 1, 0), (1, 0, 0)] :=
  kroneckerFPoly_eq_pairPoly_of_step 2 _
    (by rw [kroneckerFPoly_two_pair, kroneckerFPoly_three_pair]; simp [pairPoly]; ring) R

/-- Explicit polynomial expansion for `kroneckerFPoly R 2`. -/
theorem kroneckerFPoly_two (R : Type*) [CommSemiring R] :
    kroneckerFPoly R 2 = MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 +
      2 * MvPolynomial.X 0 + 1 := by rw [kroneckerFPoly_two_pair]; simp [pairPoly]; ring

/-- Explicit polynomial expansion for `kroneckerFPoly R 3`. -/
theorem kroneckerFPoly_three (R : Type*) [CommSemiring R] :
    kroneckerFPoly R 3 = MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
      2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 3 +
      2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 3 * MvPolynomial.X 0 ^ 2 +
      3 * MvPolynomial.X 0 + 1 := by rw [kroneckerFPoly_three_pair]; simp [pairPoly]; ring

/-- Explicit polynomial expansion for `kroneckerFPoly R 4`. -/
theorem kroneckerFPoly_four (R : Type*) [CommSemiring R] :
    kroneckerFPoly R 4 = MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 3 +
      3 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
      3 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 + MvPolynomial.X 0 ^ 4 +
      2 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
      6 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 + 4 * MvPolynomial.X 0 ^ 3 +
      3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 6 * MvPolynomial.X 0 ^ 2 +
      4 * MvPolynomial.X 0 + 1 := by rw [kroneckerFPoly_four_pair]; simp [pairPoly]; ring

private lemma monomial_pair (R : Type*) [CommSemiring R] (c : R) (a b : ℕ) :
    MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
      MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]; simp [mul_assoc]
private lemma coeff_pairPoly (L : List (ℕ × ℕ × ℕ)) (u v : ℕ) :
    (pairPoly ℕ L).coeff (Finsupp.single 0 u + Finsupp.single 1 v) =
      (L.map fun t ↦ if t.2.1 = u ∧ t.2.2 = v then t.1 else 0).sum := by
  induction L with
  | nil => simp [pairPoly]
  | cons t ts ih =>
    classical simp only [pairPoly, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply] at ih ⊢
    rw [ih, ← MvPolynomial.C_eq_natCast, ← monomial_pair, MvPolynomial.coeff_monomial]
    simp [pairExp_eq_iff]
private lemma coeff_kroneckerFPoly_eq {R : Type*} [CommSemiring R] {k : ℕ} (u v c : ℕ)
    {L : List (ℕ × ℕ × ℕ)} (hk : kroneckerFPoly ℕ k = pairPoly ℕ L)
    (hc : (L.map fun t ↦ if t.2.1 = u ∧ t.2.2 = v then t.1 else 0).sum = c) :
    (kroneckerFPoly R k).coeff (Finsupp.single 0 u + Finsupp.single 1 v) = (c : R) := by
  rw [← map_natCast_kroneckerFPoly, MvPolynomial.coeff_map, hk, coeff_pairPoly, hc]; rfl

/-- Witness for `k = 3`: `y₀^2 y₁^2` has coefficient `0` in `kroneckerFPoly R 3`, whereas
`y₀^3 y₁^2` has coefficient `1`. -/
theorem table1_k3_erratum_witness (R : Type*) [CommSemiring R] :
    (kroneckerFPoly R 3).coeff (Finsupp.single 0 2 + Finsupp.single 1 2) = 0 ∧
      (kroneckerFPoly R 3).coeff (Finsupp.single 0 3 + Finsupp.single 1 2) = 1 :=
  ⟨by simpa using coeff_kroneckerFPoly_eq (R := R) 2 2 0 (kroneckerFPoly_three_pair ℕ) (by decide),
   by simpa using coeff_kroneckerFPoly_eq (R := R) 3 2 1 (kroneckerFPoly_three_pair ℕ) (by decide)⟩

/-- Witness for `k = 4`: `y₀^2 y₁` has coefficient `3` in `kroneckerFPoly R 4`, while `y₀^3 y₁`
has coefficient `6`. -/
theorem table1_k4_erratum_witness (R : Type*) [CommSemiring R] :
    (kroneckerFPoly R 4).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 3 ∧
      (kroneckerFPoly R 4).coeff (Finsupp.single 0 3 + Finsupp.single 1 1) = 6 :=
  ⟨by simpa using coeff_kroneckerFPoly_eq (R := R) 2 1 3 (kroneckerFPoly_four_pair ℕ) (by decide),
   by simpa using coeff_kroneckerFPoly_eq (R := R) 3 1 6 (kroneckerFPoly_four_pair ℕ) (by decide)⟩

/-! ### 3. Nonnegative Support, Partition Expansion, Stabilization, and `1 + S` -/

/-- Support invariant for `kroneckerFPoly R k`: every exponent `(a, b)` satisfies `a ≤ k`,
`b ≤ k - 1`, and `(a, b) = (0, 0) ∨ b + 1 ≤ a`. -/
theorem mem_support_kroneckerFPoly {R : Type*} [CommSemiring R] {k : ℕ} {a : Fin 2 →₀ ℕ}
    (ha : a ∈ (kroneckerFPoly R k).support) :
    a 0 ≤ k ∧ a 1 ≤ k - 1 ∧ (a = 0 ∨ a 1 + 1 ≤ a 0) := by
  have hc : (kroneckerFPoly R k).coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  rw [kroneckerFPoly_coeff_eq_card] at hc
  have hne : (Finset.univ.filter fun P : RowPyramidPartition k ↦
      P.whiteRemoved.card = a 0 ∧ P.blackRemoved.card = a 1).Nonempty :=
    Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc)
  obtain ⟨P, hP⟩ := hne; obtain ⟨hw, hb⟩ := (Finset.mem_filter.mp hP).2
  refine ⟨hw ▸ P.whiteRemoved_card_le, hb ▸ P.blackRemoved_card_le, ?_⟩
  rcases P.eq_empty_or_blackRemoved_card_lt with rfl | hlt
  · left; ext i; fin_cases i <;> simp at hw hb <;> simp [← hw, ← hb]
  · right; omega

/-- Every nonconstant monomial `y₀^a y₁^b` in `kroneckerFPoly R k` satisfies `b < a`. -/
theorem kroneckerFPoly_support_lt {R : Type*} [CommSemiring R] {k : ℕ} {a : Fin 2 →₀ ℕ}
    (ha : a ∈ (kroneckerFPoly R k).support) (ha0 : a ≠ 0) : a 1 < a 0 :=
  (mem_support_kroneckerFPoly ha).2.2.resolve_left ha0

private lemma transformExp_oddCMatrix_zero (k : ℕ) (a : Fin 2 →₀ ℕ) :
    transformExp (oddCMatrix k) a 0 = (k : ℤ) * (a 0 : ℤ) - ((k : ℤ) + 1) * (a 1 : ℤ) := by
  rw [transformExp_apply, Fin.sum_univ_two]; simp [oddCMatrix_apply]; ring
private lemma transformExp_oddCMatrix_one (k : ℕ) (a : Fin 2 →₀ ℕ) :
    transformExp (oddCMatrix k) a 1 = ((k : ℤ) - 1) * (a 0 : ℤ) - (k : ℤ) * (a 1 : ℤ) := by
  rw [transformExp_apply, Fin.sum_univ_two]; simp [oddCMatrix_apply]; ring
private lemma mulVec_oddCMatrix_zero (k : ℕ) (v : Fin 2 → ℤ) :
    (oddCMatrix k *ᵥ v) 0 = (k : ℤ) * v 0 - ((k : ℤ) + 1) * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
private lemma mulVec_oddCMatrix_one (k : ℕ) (v : Fin 2 → ℤ) :
    (oddCMatrix k *ᵥ v) 1 = ((k : ℤ) - 1) * v 0 - (k : ℤ) * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma oddCMatrix_nonneg_of {k : ℕ} {a : Fin 2 →₀ ℕ} (ha0 : a 0 ≤ k)
    (hdiff : a = 0 ∨ a 1 + 1 ≤ a 0) (i : Fin 2) : 0 ≤ transformExp (oddCMatrix k) a i := by
  rcases hdiff with rfl | hlt
  · simp
  · revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [transformExp_oddCMatrix_zero]; nlinarith
    · rw [transformExp_oddCMatrix_one]; nlinarith

/-- Every exponent in `kroneckerFPoly R k` transforms under `oddCMatrix k` to a nonnegative
exponent vector. -/
theorem nonnegTransformedSupport_oddCMatrix_kroneckerFPoly (R : Type*) [CommSemiring R] (k : ℕ) :
    NonnegTransformedSupport (oddCMatrix k) (kroneckerFPoly R k) := by
  rw [nonnegTransformedSupport_iff]; intro a ha i
  have hmem := mem_support_kroneckerFPoly ha; exact oddCMatrix_nonneg_of hmem.1 hmem.2.2 i

/-- Every exponent in `kroneckerFPoly R k` transforms under `kroneckerCMatrixInv k` to a
nonnegative exponent vector. -/
theorem nonnegTransformedSupport_kroneckerCMatrixInv_kroneckerFPoly (R : Type*) [CommSemiring R]
    (k : ℕ) : NonnegTransformedSupport (kroneckerCMatrixInv k) (kroneckerFPoly R k) := by
  rw [nonnegTransformedSupport_iff]; intro a ha i
  have hodd := (nonnegTransformedSupport_iff.mp
    (nonnegTransformedSupport_oddCMatrix_kroneckerFPoly R k)) a ha
  rcases Nat.even_or_odd k with hk | hk
  · rw [kroneckerCMatrixInv_of_even hk, show transformExp ((oddCMatrix k).submatrix
      (Equiv.swap 0 1) id) a i = transformExp (oddCMatrix k) a (Equiv.swap 0 1 i) by
      simp [transformExp_apply]]; exact hodd (Equiv.swap 0 1 i)
  · rw [kroneckerCMatrixInv_of_odd hk]; exact hodd i

/-- Every nonconstant monomial `y₀^{a'} y₁^{b'}` appearing in
`polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)` satisfies `b' < a'`. -/
theorem transformExp_oddCMatrix_lt {R : Type*} [CommSemiring R] {k : ℕ} {a : Fin 2 →₀ ℕ}
    (ha : a ∈ (kroneckerFPoly R k).support) (ha0 : a ≠ 0) :
    transformExp (oddCMatrix k) a 1 < transformExp (oddCMatrix k) a 0 := by
  have hlt := kroneckerFPoly_support_lt ha ha0
  rw [transformExp_oddCMatrix_zero, transformExp_oddCMatrix_one]; linarith

private lemma polyMatrixTransform_pairList {R : Type*} [CommSemiring R]
    (U : Matrix (Fin 2) (Fin 2) ℤ) (L : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hL : ∀ t ∈ L, U 0 0 * t.2.1 + U 0 1 * t.2.2.1 = t.2.2.2.1 ∧
      U 1 0 * t.2.1 + U 1 1 * t.2.2.1 = t.2.2.2.2) :
    NonnegTransformedSupport U (pairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1))) ∧
      polyMatrixTransform U (pairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1))) =
        pairPoly R (L.map fun t ↦ (t.1, t.2.2.2.1, t.2.2.2.2)) := by
  induction L with
  | nil => simp [pairPoly]
  | cons t ts ih =>
    have ht := hL t List.mem_cons_self; have hts := ih fun s hs ↦ hL s (List.mem_cons_of_mem t hs)
    have hmon : (t.1 : MvPolynomial (Fin 2) R) * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2.1 = MvPolynomial.monomial
        (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2.1) (t.1 : R) := by
      rw [monomial_pair, map_natCast]
    have htexp : ∀ i : Fin 2, transformExp U (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2.1) i =
        if i = 0 then (t.2.2.2.1 : ℤ) else t.2.2.2.2 := by
      intro i; fin_cases i <;> simp [transformExp_apply, Fin.sum_univ_two, ht.1, ht.2]
    have hnn_hd : NonnegTransformedSupport U ((t.1 : MvPolynomial (Fin 2) R) *
        MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2.1) := by
      rw [hmon, nonnegTransformedSupport_iff]; intro d hd i
      obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
      rw [htexp]; split_ifs <;> exact Int.natCast_nonneg _
    have he : (transformExp U (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2.1)).mapRange
        Int.toNat rfl = Finsupp.single 0 t.2.2.2.1 + Finsupp.single 1 t.2.2.2.2 := by
      ext i; fin_cases i <;> simp [Finsupp.mapRange_apply, ht.1, ht.2]
    simp only [pairPoly, List.map_cons, List.sum_cons] at hts ⊢
    exact ⟨hnn_hd.add hts.1, by
      rw [polyMatrixTransform_add hnn_hd hts.1, hts.2, hmon, polyMatrixTransform_monomial, he,
        monomial_pair, map_natCast]⟩

/-- Transformed polynomial for `k = 1`: `polyMatrixTransform C₁⁻¹ F₁ = y₀ + 1`. -/
theorem polyMatrixTransform_kronecker_one (R : Type*) [CommSemiring R] :
    polyMatrixTransform (kroneckerCMatrixInv 1) (kroneckerFPoly R 1) = MvPolynomial.X 0 + 1 := by
  let L : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 1, 0, 1, 0), (1, 0, 0, 0, 0)]
  rw [show kroneckerFPoly R 1 = pairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1)) by
      rw [kroneckerFPoly_one]; simp [pairPoly, L]; ring,
    (polyMatrixTransform_pairList _ L (by decide)).2]; simp [pairPoly, L]

/-- Transformed polynomial for `k = 2`: `y₀^2 y₁^4 + 2 y₀ y₁^2 + y₁ + 1`. -/
theorem polyMatrixTransform_kronecker_two (R : Type*) [CommSemiring R] :
    polyMatrixTransform (kroneckerCMatrixInv 2) (kroneckerFPoly R 2) =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 + 2 * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) +
        MvPolynomial.X 1 + 1 := by
  let L : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(1, 2, 1, 0, 1), (1, 2, 0, 2, 4), (2, 1, 0, 1, 2), (1, 0, 0, 0, 0)]
  rw [show kroneckerFPoly R 2 = pairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1)) from
    kroneckerFPoly_two_pair R, (polyMatrixTransform_pairList _ L (by decide)).2]
  simp [pairPoly, L]; ring

/-- Transformed polynomial for `k = 3`:
`y₀^9 y₁^6 + 3 y₀^6 y₁^4 + 2 y₀^5 y₁^3 + 3 y₀^3 y₁^2 + 2 y₀^2 y₁ + y₀ + 1`. -/
theorem polyMatrixTransform_kronecker_three (R : Type*) [CommSemiring R] :
    polyMatrixTransform (kroneckerCMatrixInv 3) (kroneckerFPoly R 3) =
      MvPolynomial.X 0 ^ 9 * MvPolynomial.X 1 ^ 6 +
        3 * MvPolynomial.X 0 ^ 6 * MvPolynomial.X 1 ^ 4 +
        2 * MvPolynomial.X 0 ^ 5 * MvPolynomial.X 1 ^ 3 +
        3 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 0 + 1 := by
  let L : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(1, 3, 2, 1, 0), (2, 3, 1, 5, 3), (1, 3, 0, 9, 6),
    (2, 2, 1, 2, 1), (3, 2, 0, 6, 4), (3, 1, 0, 3, 2), (1, 0, 0, 0, 0)]
  rw [show kroneckerFPoly R 3 = pairPoly R (L.map fun t ↦ (t.1, t.2.1, t.2.2.1)) from
    kroneckerFPoly_three_pair R, (polyMatrixTransform_pairList _ L (by decide)).2]
  simp [pairPoly, L]; ring

private lemma oddCMatrix_nonneg_partition (k : ℕ) (P : RowPyramidPartition k) (i : Fin 2) :
    0 ≤ transformExp (oddCMatrix k)
      (Finsupp.single 0 P.whiteRemoved.card + Finsupp.single 1 P.blackRemoved.card) i := by
  refine oddCMatrix_nonneg_of (by simpa using P.whiteRemoved_card_le) ?_ i
  rcases P.eq_empty_or_blackRemoved_card_lt with h0 | hlt
  · left; rw [h0]; simp
  · right; simp [hlt]

/-- Partition expansion of `polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)`. -/
theorem polyMatrixTransform_oddCMatrix_kroneckerFPoly (R : Type*) [CommSemiring R] (k : ℕ) :
    polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k) =
      ∑ P : RowPyramidPartition k, MvPolynomial.monomial
        ((transformExp (oddCMatrix k) (Finsupp.single 0 P.whiteRemoved.card +
          Finsupp.single 1 P.blackRemoved.card)).mapRange Int.toNat rfl) (1 : R) := by
  rw [kroneckerFPoly_eq_sum_monomial, polyMatrixTransform_sum]
  · exact Fintype.sum_congr _ _ fun P ↦ polyMatrixTransform_monomial _ _ _
  · intro P _; rw [nonnegTransformedSupport_iff]; intro a ha i
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
    exact oddCMatrix_nonneg_partition k P i

/-- `zpow` rational-function partition expansion of the transformed Kronecker $F$-polynomial in
`CoeffField (Fin 2) R` for all `k : ℕ`. -/
theorem algebraMap_polyMatrixTransform_oddCMatrix_kroneckerFPoly_zpow (R : Type*) [CommRing R]
    [IsDomain R] (k : ℕ) :
    algebraMap (MvPolynomial (Fin 2) R) (CoeffField (Fin 2) R)
        (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)) =
      ∑ P : RowPyramidPartition k,
        (frozenY 0 ^ (k : ℤ) * frozenY 1 ^ ((k : ℤ) - 1)) ^ (P.whiteRemoved.card : ℤ) /
          (frozenY 0 ^ ((k : ℤ) + 1) * frozenY 1 ^ (k : ℤ)) ^ (P.blackRemoved.card : ℤ) := by
  rw [polyMatrixTransform_oddCMatrix_kroneckerFPoly, map_sum]
  refine Fintype.sum_congr _ _ fun P ↦ ?_
  let a := Finsupp.single (0 : Fin 2) P.whiteRemoved.card + Finsupp.single 1 P.blackRemoved.card
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two, map_mul, map_pow, map_pow, ← polyToCoeffField_def, polyToCoeffField_X,
    polyToCoeffField_X, Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← zpow_natCast,
    ← zpow_natCast, Int.toNat_of_nonneg (oddCMatrix_nonneg_partition k P 0),
    Int.toNat_of_nonneg (oddCMatrix_nonneg_partition k P 1), transformExp_oddCMatrix_zero,
    transformExp_oddCMatrix_one, show (a 0 : ℤ) = P.whiteRemoved.card by simp [a],
    show (a 1 : ℤ) = P.blackRemoved.card by simp [a], div_eq_mul_inv, mul_zpow, mul_zpow, mul_inv,
    ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_neg, ← zpow_neg, mul_mul_mul_comm,
    ← zpow_add₀ (frozenY_ne_zero 0), ← zpow_add₀ (frozenY_ne_zero 1)]
  refine congr_arg₂ (· * ·) (congr_arg _ ?_) (congr_arg _ ?_) <;> ring

/-- Rational-function partition expansion of the $C$-matrix transformed Kronecker $F$-polynomial
(`1 ≤ k`) in `CoeffField (Fin 2) R`. -/
theorem algebraMap_polyMatrixTransform_oddCMatrix_kroneckerFPoly (R : Type*) [CommRing R]
    [IsDomain R] {k : ℕ} (hk : 1 ≤ k) :
    algebraMap (MvPolynomial (Fin 2) R) (CoeffField (Fin 2) R)
        (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)) =
      ∑ P : RowPyramidPartition k,
        (frozenY 0 ^ k * frozenY 1 ^ (k - 1)) ^ P.whiteRemoved.card /
          (frozenY 0 ^ (k + 1) * frozenY 1 ^ k) ^ P.blackRemoved.card := by
  rw [algebraMap_polyMatrixTransform_oddCMatrix_kroneckerFPoly_zpow]
  exact Fintype.sum_congr _ _ fun P ↦ by
    simp only [← zpow_natCast, Int.natCast_sub hk, Nat.cast_add, Nat.cast_one]

/-- Explicit formal power series limit `1 + ∑_{i ≥ 1} i y₀^i y₁^{i - 1}`. -/
noncomputable def kroneckerExplicitSeries (R : Type*) [Semiring R] : MvPowerSeries (Fin 2) R :=
  fun d ↦ if d = 0 then 1 else if d 0 = d 1 + 1 then (d 0 : R) else 0
theorem kroneckerExplicitSeries_def (R : Type*) [Semiring R] : kroneckerExplicitSeries R =
    fun d ↦ if d = 0 then 1 else if d 0 = d 1 + 1 then (d 0 : R) else 0 := by rfl
@[simp, grind =] theorem coeff_kroneckerExplicitSeries (R : Type*) [Semiring R] (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (kroneckerExplicitSeries R) =
      if d = 0 then 1 else if d 0 = d 1 + 1 then (d 0 : R) else 0 := by rfl

/-- Topological infinite-sum representation `kroneckerExplicitSeries R =
1 + ∑' i : ℕ, (i + 1) y₀^{i+1} y₁^i`. -/
theorem kroneckerExplicitSeries_eq_one_add_tsum (R : Type*) [Semiring R] :
    kroneckerExplicitSeries R =
      1 + @tsum (MvPowerSeries (Fin 2) R) ℕ _
        (@MvPowerSeries.WithPiTopology.instTopologicalSpace (Fin 2) R ⊥)
        (fun i ↦ MvPowerSeries.monomial (Finsupp.single 0 (i + 1) + Finsupp.single 1 i)
          ((i + 1 : ℕ) : R)) (SummationFilter.unconditional ℕ) := by
  let _ : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace (MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.WithPiTopology.instTopologicalSpace R
  have : T2Space (MvPowerSeries (Fin 2) R) := MvPowerSeries.WithPiTopology.instT2Space
  let tail : MvPowerSeries (Fin 2) R := fun d ↦ if d 0 = d 1 + 1 then (d 0 : R) else 0
  have hsum : HasSum (fun i : ℕ ↦ MvPowerSeries.monomial
      (Finsupp.single 0 (i + 1) + Finsupp.single 1 i) ((i + 1 : ℕ) : R)) tail := by
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d; classical
    by_cases hd : d 0 = d 1 + 1
    · convert hasSum_ite_eq (d 1) ((d 1 + 1 : ℕ) : R) using 1
      · ext i; rw [MvPowerSeries.coeff_monomial]; split_ifs with h1 h2 h2
        · rw [h2]
        · exact absurd (by simpa using congr_arg (· 1) h1.symm) h2
        · exact absurd (by ext j; fin_cases j <;> simp [h2, hd]) h1
        · rfl
      · change (if d 0 = d 1 + 1 then (d 0 : R) else 0) = _; simp [hd]
    · convert hasSum_zero using 1
      · ext i; rw [MvPowerSeries.coeff_monomial, ite_eq_right]; intro h1
        have h0 := congr_arg (· 0) h1; have h2 := congr_arg (· 1) h1; simp at h0 h2; omega
      · change (if d 0 = d 1 + 1 then (d 0 : R) else 0) = 0; simp [hd]
  rw [hsum.tsum_eq]; ext d; rw [coeff_kroneckerExplicitSeries, map_add, MvPowerSeries.coeff_one]
  change (if d = 0 then 1 else if d 0 = d 1 + 1 then (d 0 : R) else 0) =
    (if d = 0 then 1 else 0) + (if d 0 = d 1 + 1 then (d 0 : R) else 0)
  by_cases hd0 : d = 0 <;> simp [hd0]

private lemma coeff_oddCMatrix_eq_zero_of_le (R : Type*) [CommSemiring R] {k : ℕ} {d : Fin 2 →₀ ℕ}
    (hd0 : d ≠ 0) (hd : d 0 ≤ d 1) :
    (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)).coeff d = 0 := by
  classical rw [coeff_polyMatrixTransform (oddCMatrix_mul_self k)
    (nonnegTransformedSupport_oddCMatrix_kroneckerFPoly R k), ite_eq_right]
  intro hnonneg; have h0 := hnonneg 0; rw [mulVec_oddCMatrix_zero] at h0
  have hd1 : 1 ≤ d 1 := Nat.pos_of_ne_zero fun h1 ↦
    hd0 (by ext i; fin_cases i <;> simp [h1, show d 0 = 0 by omega])
  nlinarith

private lemma coeff_oddCMatrix_eq_succ (R : Type*) [CommSemiring R] {k : ℕ} {d : Fin 2 →₀ ℕ}
    (hd : d 0 = d 1 + 1) (hkd : d 0 ≤ k) :
    (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)).coeff d = (d 0 : R) := by
  classical rw [coeff_polyMatrixTransform (oddCMatrix_mul_self k)
    (nonnegTransformedSupport_oddCMatrix_kroneckerFPoly R k)]
  have hm0 : (oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) 0 = (k : ℤ) - (d 1 : ℤ) := by
    rw [mulVec_oddCMatrix_zero, hd]; push_cast; ring
  have hm1 : (oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) 1 = (k : ℤ) - (d 0 : ℤ) := by
    rw [mulVec_oddCMatrix_one, hd]; push_cast; ring
  rw [ite_eq_left (Fin.forall_fin_two.mpr ⟨by omega, by omega⟩), kroneckerFPoly_coeff_eq_card]
  have hflt : (Finset.univ.filter fun P : RowPyramidPartition k ↦ P.whiteRemoved.card =
      (Finsupp.equivFunOnFinite.symm fun i ↦ ((oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) i).toNat) 0 ∧
      P.blackRemoved.card = (Finsupp.equivFunOnFinite.symm fun i ↦
        ((oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) i).toNat) 1) =
      Finset.univ.filter fun P : RowPyramidPartition k ↦
        P.whiteRemoved.card = k - d 0 + 1 ∧ P.blackRemoved.card = (k - d 0 + 1) - 1 := by
    ext P; simp [hm0, hm1, show k - d 1 = k - d 0 + 1 by omega,
      show k - d 0 + 1 - 1 = k - d 0 by omega]
  rw [hflt, RowPyramidPartition.card_filter_whiteRemoved_blackRemoved k (k - d 0 + 1)
    (by omega) (by omega), show k + 1 - (k - d 0 + 1) = d 0 by omega]

private lemma coeff_oddCMatrix_eq_zero_of_ge (R : Type*) [CommSemiring R] {k : ℕ} {d : Fin 2 →₀ ℕ}
    (hd : d 1 + 2 ≤ d 0) (hkd : d 0 ≤ k) :
    (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)).coeff d = 0 := by
  classical rw [coeff_polyMatrixTransform (oddCMatrix_mul_self k)
    (nonnegTransformedSupport_oddCMatrix_kroneckerFPoly R k)]
  split_ifs with hnonneg
  · rw [kroneckerFPoly_coeff_eq_card]
    have hm1 : (k : ℤ) ≤ (oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) 1 := by
      rw [mulVec_oddCMatrix_one]; nlinarith
    have hflt : (Finset.univ.filter fun P : RowPyramidPartition k ↦ P.whiteRemoved.card =
        (Finsupp.equivFunOnFinite.symm fun i ↦ ((oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) i).toNat) 0
        ∧ P.blackRemoved.card = (Finsupp.equivFunOnFinite.symm fun i ↦
          ((oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) i).toNat) 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
      have hle := P.blackRemoved_card_le; have hb := (Finset.mem_filter.mp hP).2.2
      have h1 : (Finsupp.equivFunOnFinite.symm fun i ↦
          ((oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) i).toNat) 1 =
          ((oddCMatrix k *ᵥ fun j ↦ (d j : ℤ)) 1).toNat := rfl
      rw [h1] at hb; omega
    rw [hflt, Finset.card_empty, Nat.cast_zero]
  · rfl

/-- Stabilization under the uniform odd-$k$ convention: `polyMatrixTransform (oddCMatrix k)
(kroneckerFPoly R k)` converges coefficientwise to `kroneckerExplicitSeries R`. -/
theorem tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly (R : Type*)
    [CommSemiring R] : TendstoCoeffwise
      (fun k ↦ (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)).toMvPowerSeries)
      (kroneckerExplicitSeries R) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨0, fun k _ ↦ ?_⟩; classical
    rw [MvPolynomial.coeff_coe, coeff_polyMatrixTransform (oddCMatrix_mul_self k)
      (nonnegTransformedSupport_oddCMatrix_kroneckerFPoly R k),
      ite_eq_left (fun i ↦ by simp [Matrix.mulVec]), show (Finsupp.equivFunOnFinite.symm fun i ↦
      ((oddCMatrix k *ᵥ fun j ↦ ((0 : Fin 2 →₀ ℕ) j : ℤ)) i).toNat) = 0 by
      ext i; simp [Matrix.mulVec]]; simp
  · by_cases hle : d 0 ≤ d 1
    · refine ⟨1, fun k _ ↦ ?_⟩
      rw [MvPolynomial.coeff_coe, coeff_oddCMatrix_eq_zero_of_le R hd0 hle,
        coeff_kroneckerExplicitSeries]; simp [hd0, show ¬ d 0 = d 1 + 1 by omega]
    · by_cases hsucc : d 0 = d 1 + 1
      · refine ⟨d 0, fun k hk ↦ ?_⟩
        rw [MvPolynomial.coeff_coe, coeff_oddCMatrix_eq_succ R hsucc hk,
          coeff_kroneckerExplicitSeries]; simp [hd0, hsucc]
      · refine ⟨d 0, fun k hk ↦ ?_⟩
        rw [MvPolynomial.coeff_coe, coeff_oddCMatrix_eq_zero_of_ge R (by omega) hk,
          coeff_kroneckerExplicitSeries]; simp [hd0, hsucc]

/-- Odd subsequence of the literal `C_k⁻¹`-transformed Kronecker $F$-polynomials converges
coefficientwise to `kroneckerExplicitSeries R`. -/
theorem tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_odd (R : Type*) [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * m + 1))
      (kroneckerFPoly R (2 * m + 1))).toMvPowerSeries) (kroneckerExplicitSeries R) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
    (tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly R) d
  exact ⟨N, fun m hm ↦ by rw [kroneckerCMatrixInv_two_mul_add_one]; exact hN (2 * m + 1) (by omega)⟩

/-- For even `k`, `polyMatrixTransform (kroneckerCMatrixInv k) p` swaps variables `0` and `1`
in `polyMatrixTransform (oddCMatrix k) p`. -/
theorem polyMatrixTransform_kroneckerCMatrixInv_of_even {R : Type*} [CommSemiring R] {k : ℕ}
    (hk : Even k) (p : MvPolynomial (Fin 2) R) :
    polyMatrixTransform (kroneckerCMatrixInv k) p =
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (polyMatrixTransform (oddCMatrix k) p) := by
  rw [polyMatrixTransform_def, polyMatrixTransform_def, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [MvPolynomial.rename_monomial]
  refine congrArg (fun e ↦ MvPolynomial.monomial e (p.coeff a)) ?_; ext i
  rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, kroneckerCMatrixInv_of_even hk]; simp [transformExp_apply]

/-- Even subsequence `2 * m` of the literal `C_k⁻¹`-transformed Kronecker $F$-polynomials
converges coefficientwise to `MvPowerSeries.rename (Equiv.swap 0 1) (kroneckerExplicitSeries R)`. -/
theorem tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_even (R : Type*) [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * m))
      (kroneckerFPoly R (2 * m))).toMvPowerSeries)
      (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (kroneckerExplicitSeries R)) := by
  have heven : TendstoCoeffwise (fun m ↦ (polyMatrixTransform (oddCMatrix (2 * m))
      (kroneckerFPoly R (2 * m))).toMvPowerSeries) (kroneckerExplicitSeries R) := by
    rw [tendstoCoeffwise_iff_eventually_eq]; intro d
    obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
      (tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly R) d
    exact ⟨N, fun m hm ↦ hN (2 * m) (by omega)⟩
  have hren := heven.rename (Equiv.swap (0 : Fin 2) 1)
  have hfun : (fun m ↦ MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1)
      (polyMatrixTransform (oddCMatrix (2 * m)) (kroneckerFPoly R (2 * m))).toMvPowerSeries) =
      (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * m))
        (kroneckerFPoly R (2 * m))).toMvPowerSeries) := by
    ext1 m; rw [MvPowerSeries.rename_coe,
      ← polyMatrixTransform_kroneckerCMatrixInv_of_even (even_two_mul m)]
  rwa [hfun] at hren

/-- Positive even subsequence `2 * (m + 1)` of the literal `C_k⁻¹`-transformed Kronecker
$F$-polynomials converges coefficientwise to the swapped series. -/
theorem tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_even_succ (R : Type*)
    [CommSemiring R] :
    TendstoCoeffwise (fun m ↦ (polyMatrixTransform (kroneckerCMatrixInv (2 * (m + 1)))
      (kroneckerFPoly R (2 * (m + 1)))).toMvPowerSeries)
      (MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1) (kroneckerExplicitSeries R)) := by
  rw [tendstoCoeffwise_iff_eventually_eq]; intro d
  obtain ⟨N, hN⟩ := tendstoCoeffwise_iff_eventually_eq.mp
    (tendstoCoeffwise_polyMatrixTransform_kroneckerCMatrixInv_even R) d
  exact ⟨N, fun m hm ↦ hN (m + 1) (Nat.le_succ_of_le hm)⟩

/-- Over any nontrivial commutative semiring `R`, the un-subsequenced literal `C_k⁻¹`-transformed
Kronecker sequence does not converge coefficientwise to any formal power series. -/
theorem not_tendstoCoeffwise_kroneckerCMatrixInv (R : Type*) [CommSemiring R] [Nontrivial R]
    (g : MvPowerSeries (Fin 2) R) :
    ¬ TendstoCoeffwise
      (fun k ↦ (polyMatrixTransform (kroneckerCMatrixInv k) (kroneckerFPoly R k)).toMvPowerSeries)
      g := by
  let d₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  have heven : ∀ m ≥ 1, MvPowerSeries.coeff d₀ ((polyMatrixTransform (kroneckerCMatrixInv (2 * m))
      (kroneckerFPoly R (2 * m))).toMvPowerSeries) = 0 := by
    intro m _; classical
    rw [MvPolynomial.coeff_coe, coeff_polyMatrixTransform (kroneckerCMatrix_mul_inv (2 * m))
      (nonnegTransformedSupport_kroneckerCMatrixInv_kroneckerFPoly R (2 * m)), ite_eq_right]
    intro hnonneg; have h1 := hnonneg 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d₀] at h1; omega
  have hodd : ∀ m ≥ 1, MvPowerSeries.coeff d₀ ((polyMatrixTransform (kroneckerCMatrixInv
      (2 * m + 1)) (kroneckerFPoly R (2 * m + 1))).toMvPowerSeries) = 1 := by
    intro m _; rw [MvPolynomial.coeff_coe, kroneckerCMatrixInv_two_mul_add_one,
      coeff_oddCMatrix_eq_succ R (by simp [d₀]) (by simp [d₀])]; simp [d₀]
  exact not_tendstoCoeffwise_of_even_odd_ne heven hodd zero_ne_one g

/-- Positive-index version (`k + 1`) of `not_tendstoCoeffwise_kroneckerCMatrixInv`. -/
theorem not_tendstoCoeffwise_kroneckerCMatrixInv_succ (R : Type*) [CommSemiring R] [Nontrivial R]
    (g : MvPowerSeries (Fin 2) R) :
    ¬ TendstoCoeffwise (fun k ↦ (polyMatrixTransform (kroneckerCMatrixInv (k + 1))
      (kroneckerFPoly R (k + 1))).toMvPowerSeries) g := by
  intro hg; refine not_tendstoCoeffwise_kroneckerCMatrixInv R g ?_
  rw [tendstoCoeffwise_iff_eventually_eq] at hg ⊢; intro d; obtain ⟨N, hN⟩ := hg d
  exact ⟨N + 1, fun k hk ↦ by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hN (k - 1) (by omega)⟩

/-- Equality `kroneckerExplicitSeries R = 1 + kroneckerLimitS R` linking the explicit limit
series and the infinite row-pyramid generating series `kroneckerLimitS R`. -/
theorem kroneckerExplicitSeries_eq_one_add_kroneckerLimitS (R : Type*) [Semiring R] :
    kroneckerExplicitSeries R = 1 + kroneckerLimitS R := by
  ext d; rw [coeff_kroneckerExplicitSeries, map_add, MvPowerSeries.coeff_one,
    coeff_kroneckerLimitS]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · simp [hd0]

/-- Stabilization of the odd-`k` transformed Kronecker $F$-polynomials to
`1 + kroneckerLimitS R`. -/
theorem tendstoCoeffwise_oddCMatrix_kroneckerFPoly_limitS (R : Type*) [CommSemiring R] :
    TendstoCoeffwise
      (fun k ↦ (polyMatrixTransform (oddCMatrix k) (kroneckerFPoly R k)).toMvPowerSeries)
      (1 + kroneckerLimitS R) := by
  rw [← kroneckerExplicitSeries_eq_one_add_kroneckerLimitS]
  exact tendstoCoeffwise_polyMatrixTransform_oddCMatrix_kroneckerFPoly R

end Papers.arxiv_1810_03699

end
