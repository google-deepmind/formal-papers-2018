module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import Papers.arxiv_1801_01062.Defs

import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# Companion Matrix Spectral Norms, Quotient Cardinalities, and the β-Norm

Companion-matrix coordinate representations, principal-ideal quotient cardinalities in
$\mathbb{Z}[\beta]$, diagonalizable matrix vector and operator norms, Vandermonde diagonalization
over Galois conjugates, and the $\beta$-norm contraction inequality from Jan Legerský and Milena
Svobodová, *Construction of Algorithms for Parallel Addition* (`arXiv:1801.01062v2`, Sections 2.4
and 5.1).

## Main declarations

- **Power-basis coordinates, companion matrix, and quotient cardinalities**: `adjoinCoordEquiv`,
  `adjoinCoordEquiv_symm_apply`, `companionInt`, `charpoly_companionInt`,
  `adjoinCoordEquiv_mul_beta`, `natCard_quotient_span_beta_eq`, `finite_quotient_span_beta`,
  `natCard_quotient_span_beta_sub_one_eq`, `eval_one_minpoly_int_natAbs_pos`,
  `finite_quotient_span_beta_sub_one`.
- **Diagonalizable matrix norms and Vandermonde diagonalization**: `vecNormOfMatrix`,
  `opNormOfMatrix`, `vecNormOfMatrix_mulVec_le`, `opNormOfMatrix_eq_sup_of_diag`,
  `opNormOfMatrix_eq_sup_of_conj`, `conjugateEnum`, `vandermondeConjugates`,
  `isUnit_det_vandermondeConjugates`, `vandermondeConjugates_mul_companion`,
  `opNormOfMatrix_companion_eq`, `isUnit_det_companion_complex`,
  `mul_inv_eq_diag_mul_of_mul_eq_diag_mul`, `opNormOfMatrix_companion_inv_eq`,
  `opNormOfMatrix_vandermonde_companion_eq`, `opNormOfMatrix_vandermonde_companion_inv_eq`.
- **The $\beta$-norm and expanding contraction**: `betaNorm`, `finite_setOf_betaNorm_le`,
  `one_lt_sInf_norm_rootSet_of_expanding`, `IsExpanding.one_lt_sInf_norm_rootSet`,
  `sSup_inv_norm_rootSet_eq_inv_sInf`, `IsExpanding.sSup_inv_norm_rootSet_eq_inv_sInf`,
  `betaNorm_le_inv_mul_betaNorm_mul`, `IsExpanding.betaNorm_le_inv_mul_betaNorm_mul`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 2.4 (Theorems 2.5–2.6)**:
  `natCard_quotient_span_beta_eq`, `finite_quotient_span_beta`,
  `natCard_quotient_span_beta_sub_one_eq`, `eval_one_minpoly_int_natAbs_pos`,
  `finite_quotient_span_beta_sub_one`.
- **Section 5.1 (Lemma 5.2, Definition 5.3, Lemma 5.4, Definition 5.5)**: `adjoinCoordEquiv`,
  `companionInt`, `adjoinCoordEquiv_mul_beta`, `vecNormOfMatrix`, `opNormOfMatrix`,
  `opNormOfMatrix_eq_sup_of_diag`, `vandermondeConjugates_mul_companion`,
  `opNormOfMatrix_companion_eq`, `opNormOfMatrix_companion_inv_eq`, `betaNorm`,
  `finite_setOf_betaNorm_le`, `betaNorm_le_inv_mul_betaNorm_mul`,
  `IsExpanding.betaNorm_le_inv_mul_betaNorm_mul`.

## Formalization Notes

All results in this module are formalized as stated in `arXiv:1801.01062v2`; see `README.md`
(`## Formalization Notes`) for package-level formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open Polynomial
open scoped Matrix

section PowerBasisCoords

/-- The additive coordinate isomorphism `Algebra.adjoin ℤ ({β} : Set ℂ) ≃+ (Fin d → ℤ)` induced
by the integral power basis `1, β, ..., β ^ (d - 1)`, where `d = (minpoly ℤ β).natDegree`. -/
noncomputable def adjoinCoordEquiv {β : ℂ} (hβ : IsIntegral ℤ β) :
    Algebra.adjoin ℤ ({β} : Set ℂ) ≃+ (Fin (minpoly ℤ β).natDegree → ℤ) :=
  (Algebra.adjoin.powerBasis' hβ).basis.equivFun.toAddEquiv
lemma adjoinCoordEquiv_def {β : ℂ} (hβ : IsIntegral ℤ β) :
    adjoinCoordEquiv hβ = (Algebra.adjoin.powerBasis' hβ).basis.equivFun.toAddEquiv := rfl
/-- Reconstructing an element of `Algebra.adjoin ℤ ({β} : Set ℂ)` from its power-basis
coordinates yields the integer linear combination `∑ i, u i * β ^ i.1` in `ℂ`. -/
@[simp] theorem adjoinCoordEquiv_symm_apply {β : ℂ} (hβ : IsIntegral ℤ β)
    (u : Fin (minpoly ℤ β).natDegree → ℤ) :
    ((adjoinCoordEquiv hβ).symm u : ℂ) =
      ∑ i : Fin (minpoly ℤ β).natDegree, (u i : ℂ) * β ^ i.1 := by
  have hsymm : (adjoinCoordEquiv hβ).symm u =
      ∑ i : Fin (Algebra.adjoin.powerBasis' hβ).dim,
        u i • (Algebra.adjoin.powerBasis' hβ).basis i :=
    Module.Basis.equivFun_symm_apply (Algebra.adjoin.powerBasis' hβ).basis u
  rw [hsymm]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Algebra.adjoin.powerBasis' hβ).basis_eq_pow, Algebra.adjoin.powerBasis'_gen]
  simp only [zsmul_eq_mul, SubmonoidClass.coe_pow]

/-- The `d × d` integer Frobenius companion matrix `Matrix.companion d (minpoly ℤ β)` associated
to `minpoly ℤ β`, where `d = (minpoly ℤ β).natDegree`. -/
noncomputable def companionInt (β : ℂ) :
    Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℤ :=
  PaperLib.Matrix.companion (minpoly ℤ β).natDegree (minpoly ℤ β)
lemma companionInt_def (β : ℂ) :
    companionInt β = PaperLib.Matrix.companion (minpoly ℤ β).natDegree (minpoly ℤ β) := rfl
@[simp, grind =] lemma companionInt_apply (β : ℂ) (i j : Fin (minpoly ℤ β).natDegree) :
    companionInt β i j =
      if j.1 + 1 < (minpoly ℤ β).natDegree then (if i.1 = j.1 + 1 then 1 else 0)
      else -(minpoly ℤ β).coeff i.1 := PaperLib.Matrix.companion_apply _ _ _ _
/-- The characteristic polynomial of `companionInt β` over `ℤ` equals `minpoly ℤ β`. -/
@[simp] theorem charpoly_companionInt {β : ℂ} (hβ : IsIntegral ℤ β) :
    (companionInt β).charpoly = minpoly ℤ β :=
  PaperLib.Matrix.charpoly_companion (minpoly.monic hβ)
    (Polynomial.degree_eq_natDegree (minpoly.ne_zero hβ))

private lemma leftMulMatrix_powerBasis_gen_eq_companionInt {β : ℂ} (hβ : IsIntegral ℤ β) :
    Algebra.leftMulMatrix (Algebra.adjoin.powerBasis' hβ).basis
      ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ = companionInt β := by
  have hgen : (Algebra.adjoin.powerBasis' hβ).gen =
      ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ := Algebra.adjoin.powerBasis'_gen hβ
  have hmin : minpoly ℤ (Algebra.adjoin.powerBasis' hβ).gen = minpoly ℤ β := by
    have hinj : Function.Injective (algebraMap (Algebra.adjoin ℤ ({β} : Set ℂ)) ℂ) :=
      Subtype.coe_injective
    have h1 := minpoly.algebraMap_eq (A := ℤ) hinj (Algebra.adjoin.powerBasis' hβ).gen
    rw [hgen] at h1; simpa using h1.symm
  rw [← hgen]; ext i j
  rw [PowerBasis.leftMulMatrix, Matrix.of_apply, PowerBasis.minpolyGen_eq, hmin]
  change (if j.1 + 1 = (Algebra.adjoin.powerBasis' hβ).dim then -(minpoly ℤ β).coeff i.1
    else if i.1 = j.1 + 1 then 1 else 0) =
      PaperLib.Matrix.companion (Algebra.adjoin.powerBasis' hβ).dim (minpoly ℤ β) i j
  rw [PaperLib.Matrix.companion_apply]
  by_cases hlast : j.1 + 1 = (Algebra.adjoin.powerBasis' hβ).dim
  · rw [ite_eq_left hlast, ite_eq_right (Nat.not_lt.mpr hlast.ge)]
  · rw [ite_eq_right hlast, ite_eq_left (lt_of_le_of_ne j.2 hlast)]

/-- Multiplication by `β` in power-basis coordinates: for an algebraic integer `β : ℂ` and any
`u ∈ Algebra.adjoin ℤ ({β} : Set ℂ)`, `adjoinCoordEquiv hβ (β * u)` equals
`companionInt β *ᵥ adjoinCoordEquiv hβ u`. -/
theorem adjoinCoordEquiv_mul_beta {β : ℂ} (hβ : IsIntegral ℤ β)
    (u : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    adjoinCoordEquiv hβ (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ * u) =
      companionInt β *ᵥ adjoinCoordEquiv hβ u := by
  have hmul := Algebra.leftMulMatrix_mulVec_repr (Algebra.adjoin.powerBasis' hβ).basis
    ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ u
  rw [leftMulMatrix_powerBasis_gen_eq_companionInt hβ] at hmul
  ext i; exact (congrFun hmul i).symm

private lemma eval_minpoly_int_ne_zero {β : ℂ} (hβ : IsIntegral ℤ β) {c : ℤ} (hβc : β ≠ c) :
    (minpoly ℤ β).eval c ≠ 0 := by
  intro heval
  have hrat_int : IsIntegral ℚ β := hβ.tower_top
  have hroot : (minpoly ℚ β).IsRoot (c : ℚ) := by
    rw [Polynomial.IsRoot.def, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ,
      Polynomial.eval_map_algebraMap, show (c : ℚ) = algebraMap ℤ ℚ c from rfl,
      Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, heval, map_zero]
  have hassoc : Associated (X - C (c : ℚ)) (minpoly ℚ β) :=
    (Polynomial.irreducible_X_sub_C (c : ℚ)).associated_of_dvd (minpoly.irreducible hrat_int)
      (Polynomial.dvd_iff_isRoot.mpr hroot)
  have heq : X - C (c : ℚ) = minpoly ℚ β :=
    eq_of_monic_of_associated (Polynomial.monic_X_sub_C _) (minpoly.monic hrat_int) hassoc
  have haeval : Polynomial.aeval β (X - C (c : ℚ)) = 0 := heq ▸ minpoly.aeval ℚ β
  simp only [map_sub, aeval_X, aeval_C, eq_ratCast, Rat.cast_intCast, sub_eq_zero] at haeval
  exact hβc haeval

private lemma natCard_quotient_span_beta_sub_intCast_eq {β : ℂ} (hβ : IsIntegral ℤ β) {c : ℤ}
    (hβc : β ≠ c) :
    Nat.card (Algebra.adjoin ℤ ({β} : Set ℂ) ⧸ Ideal.span
      {(⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ : Algebra.adjoin ℤ ({β} : Set ℂ)) - c}) =
      ((minpoly ℤ β).eval c).natAbs := by
  let R := Algebra.adjoin ℤ ({β} : Set ℂ)
  have : Module.Free ℤ R := Module.Free.of_basis (Algebra.adjoin.powerBasis' hβ).basis
  have : Module.Finite ℤ R := Module.Finite.of_basis (Algebra.adjoin.powerBasis' hβ).basis
  let βs : R := ⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩
  let N : Submodule ℤ R := (Ideal.span {βs - (c : R)}).restrictScalars ℤ
  let α : R := (c : R) - βs
  have hα : α ≠ 0 := fun h0 ↦
    hβc (sub_eq_zero.mp (by simpa [α, βs] using congrArg Subtype.val h0)).symm
  let L : R →ₗ[ℤ] R := Algebra.lmul ℤ R α
  have hL_inj : Function.Injective L := fun _ _ hxy ↦ mul_left_cancel₀ hα hxy
  have hrange : LinearMap.range L = N := by
    ext x; change (∃ y : R, α * y = x) ↔ x ∈ Ideal.span {βs - (c : R)}
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨-y, by rw [← hy]; dsimp [α]; ring⟩,
      fun ⟨y, hy⟩ ↦ ⟨-y, by rw [hy]; dsimp [α]; ring⟩⟩
  let e : R ≃+ N :=
    ((LinearEquiv.ofInjective L hL_inj).trans (LinearEquiv.ofEq _ _ hrange)).toAddEquiv
  have hcomp : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : R →+ N) = L := by ext x; rfl
  have hcard : (LinearMap.det L).natAbs = Nat.card (R ⧸ N) := by
    simpa [hcomp] using Submodule.natAbs_det_equiv N e
  have hmat : (Algebra.leftMulMatrix (Algebra.adjoin.powerBasis' hβ).basis α :
      Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℤ) =
        Matrix.scalar (Fin (minpoly ℤ β).natDegree) c - companionInt β := by
    rw [show α = algebraMap ℤ R c - βs by simp [α], map_sub, AlgHom.commutes]
    ext i j; dsimp only [βs]
    have hgen := congrFun (congrFun (leftMulMatrix_powerBasis_gen_eq_companionInt hβ) i) j
    simp only [Matrix.sub_apply, hgen, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rfl
  have hdet : LinearMap.det L = (minpoly ℤ β).eval c := by
    rw [← LinearMap.det_toMatrix (Algebra.adjoin.powerBasis' hβ).basis,
      ← Algebra.leftMulMatrix_apply]
    exact (congrArg Matrix.det hmat).trans ((Matrix.eval_charpoly (companionInt β) c).symm.trans
      (congrArg (Polynomial.eval c) (charpoly_companionInt hβ)))
  exact hcard.symm.trans (congrArg Int.natAbs hdet)

/-- For a nonzero algebraic integer `β : ℂ`, the quotient of `ℤ[β]` by `(β)` has cardinality
`|(minpoly ℤ β).eval 0|`. -/
theorem natCard_quotient_span_beta_eq {β : ℂ} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    Nat.card (Algebra.adjoin ℤ ({β} : Set ℂ) ⧸ Ideal.span
      {(⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ : Algebra.adjoin ℤ ({β} : Set ℂ))}) =
      ((minpoly ℤ β).eval 0).natAbs := by
  simpa using natCard_quotient_span_beta_sub_intCast_eq hβ (c := 0) (by simpa using hβ0)
/-- For a nonzero algebraic integer `β : ℂ`, `0 < ((minpoly ℤ β).eval 0).natAbs` and the quotient
`ℤ[β] ⧸ (β)` is finite. -/
theorem finite_quotient_span_beta {β : ℂ} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    0 < ((minpoly ℤ β).eval 0).natAbs ∧ Finite (Algebra.adjoin ℤ ({β} : Set ℂ) ⧸ Ideal.span
      {(⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ : Algebra.adjoin ℤ ({β} : Set ℂ))}) := by
  have hpos : 0 < ((minpoly ℤ β).eval 0).natAbs :=
    Int.natAbs_pos.mpr (eval_minpoly_int_ne_zero hβ (c := 0) (by simpa using hβ0))
  refine ⟨hpos, Nat.finite_of_card_ne_zero ?_⟩
  rw [natCard_quotient_span_beta_eq hβ hβ0]; exact hpos.ne'

/-- For an algebraic integer `β : ℂ` with `β ≠ 1`, the quotient of `ℤ[β]` by `(β - 1)` has
cardinality `|(minpoly ℤ β).eval 1|`. -/
theorem natCard_quotient_span_beta_sub_one_eq {β : ℂ} (hβ : IsIntegral ℤ β) (hβ1 : β ≠ 1) :
    Nat.card (Algebra.adjoin ℤ ({β} : Set ℂ) ⧸ Ideal.span
      {(⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ : Algebra.adjoin ℤ ({β} : Set ℂ)) - 1}) =
      ((minpoly ℤ β).eval 1).natAbs := by
  simpa using natCard_quotient_span_beta_sub_intCast_eq hβ (c := 1) (by simpa using hβ1)
/-- For an algebraic integer `β : ℂ` with `β ≠ 1`, `((minpoly ℤ β).eval 1).natAbs` is strictly
positive. -/
theorem eval_one_minpoly_int_natAbs_pos {β : ℂ} (hβ : IsIntegral ℤ β) (hβ1 : β ≠ 1) :
    0 < ((minpoly ℤ β).eval 1).natAbs :=
  Int.natAbs_pos.mpr (eval_minpoly_int_ne_zero hβ (c := 1) (by simpa using hβ1))
/-- For an algebraic integer `β : ℂ` with `β ≠ 1`, the quotient `ℤ[β] ⧸ (β - 1)` is finite. -/
theorem finite_quotient_span_beta_sub_one {β : ℂ} (hβ : IsIntegral ℤ β) (hβ1 : β ≠ 1) :
    Finite (Algebra.adjoin ℤ ({β} : Set ℂ) ⧸ Ideal.span
      {(⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ : Algebra.adjoin ℤ ({β} : Set ℂ)) - 1}) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_quotient_span_beta_sub_one_eq hβ hβ1]
  exact (eval_one_minpoly_int_natAbs_pos hβ hβ1).ne'

end PowerBasisCoords

section MatrixNorms

/-- Vector norm `‖P *ᵥ x‖₂` on `Fin n → ℂ` induced by `P : Matrix (Fin n) (Fin n) ℂ` via the
Euclidean `L²` norm on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def vecNormOfMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (P *ᵥ x)‖
lemma vecNormOfMatrix_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    vecNormOfMatrix P x = ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (P *ᵥ x)‖ := rfl
/-- Squared Euclidean expression for `vecNormOfMatrix P x`. -/
theorem vecNormOfMatrix_sq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    vecNormOfMatrix P x ^ 2 = ∑ i : Fin n, ‖(P *ᵥ x) i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq ((WithLp.equiv 2 (Fin n → ℂ)).symm (P *ᵥ x))
/-- `vecNormOfMatrix P x` is always nonnegative. -/
theorem vecNormOfMatrix_nonneg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    0 ≤ vecNormOfMatrix P x := norm_nonneg _
@[simp] theorem vecNormOfMatrix_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) :
    vecNormOfMatrix P 0 = 0 := by simp [vecNormOfMatrix_def, Matrix.mulVec_zero]
/-- Triangle inequality for `vecNormOfMatrix`. -/
theorem vecNormOfMatrix_add_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    vecNormOfMatrix P (x + y) ≤ vecNormOfMatrix P x + vecNormOfMatrix P y := by
  rw [vecNormOfMatrix_def, vecNormOfMatrix_def, vecNormOfMatrix_def, Matrix.mulVec_add]
  change ‖(WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm (P *ᵥ x + P *ᵥ y)‖ ≤ _
  rw [map_add]; exact norm_add_le _ _
@[simp] theorem vecNormOfMatrix_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (x : Fin n → ℂ) : vecNormOfMatrix P (c • x) = ‖c‖ * vecNormOfMatrix P x := by
  rw [vecNormOfMatrix_def, vecNormOfMatrix_def, Matrix.mulVec_smul]
  exact norm_smul c ((WithLp.equiv 2 (Fin n → ℂ)).symm (P *ᵥ x))
@[simp] theorem vecNormOfMatrix_neg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    vecNormOfMatrix P (-x) = vecNormOfMatrix P x := by
  rw [vecNormOfMatrix_def, vecNormOfMatrix_def, Matrix.mulVec_neg]
  exact norm_neg ((WithLp.equiv 2 (Fin n → ℂ)).symm (P *ᵥ x))
/-- Subtractive triangle inequality for `vecNormOfMatrix`. -/
theorem vecNormOfMatrix_sub_le {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    vecNormOfMatrix P (x - y) ≤ vecNormOfMatrix P x + vecNormOfMatrix P y := by
  simpa [sub_eq_add_neg, vecNormOfMatrix_neg] using vecNormOfMatrix_add_le P x (-y)
/-- Definiteness of `vecNormOfMatrix P` when `P` is nonsingular (`IsUnit P.det`). -/
theorem vecNormOfMatrix_eq_zero_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det)
    (x : Fin n → ℂ) : vecNormOfMatrix P x = 0 ↔ x = 0 := by
  rw [vecNormOfMatrix_def, norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, Matrix.mulVec_zero]⟩
  have hmul : P *ᵥ x = 0 := congrArg (WithLp.equiv 2 (Fin n → ℂ)) h
  calc x = (P⁻¹ * P) *ᵥ x := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
    _ = P⁻¹ *ᵥ (P *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

/-- Induced operator norm `sup_{‖x‖_P = 1} ‖A *ᵥ x‖_P` for `P, A : Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def opNormOfMatrix {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {vecNormOfMatrix P (A *ᵥ x) | (x : Fin n → ℂ) (_ : vecNormOfMatrix P x = 1)}
lemma opNormOfMatrix_def {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℂ) :
    opNormOfMatrix P A =
      sSup {vecNormOfMatrix P (A *ᵥ x) | (x : Fin n → ℂ) (_ : vecNormOfMatrix P x = 1)} := rfl
/-- `opNormOfMatrix P A` is nonnegative. -/
theorem opNormOfMatrix_nonneg {n : ℕ} (P A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ opNormOfMatrix P A := by
  rw [opNormOfMatrix_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, _, rfl⟩
  exact vecNormOfMatrix_nonneg P _

private lemma bddAbove_vecNormOfMatrix_unit_image {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) (A : Matrix (Fin n) (Fin n) ℂ) :
    BddAbove {vecNormOfMatrix P (A *ᵥ x) | (x : Fin n → ℂ) (_ : vecNormOfMatrix P x = 1)} := by
  let M : Matrix (Fin n) (Fin n) ℂ := P * A * P⁻¹
  refine ⟨√(∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ ^ 2), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  let y : Fin n → ℂ := P *ᵥ x
  have hy_sq : ∑ j : Fin n, ‖y j‖ ^ 2 = 1 := by
    have := vecNormOfMatrix_sq P x; rw [hx, one_pow] at this; exact this.symm
  have hPAx : P *ᵥ (A *ᵥ x) = M *ᵥ y := by
    calc P *ᵥ (A *ᵥ x) = (P * A) *ᵥ x := Matrix.mulVec_mulVec _ _ _
      _ = (P * A * (P⁻¹ * P)) *ᵥ x := by rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
      _ = (M * P) *ᵥ x := by simp only [M, Matrix.mul_assoc]
      _ = M *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
  refine Real.le_sqrt_of_sq_le ?_
  rw [vecNormOfMatrix_sq, hPAx]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc ‖(M *ᵥ y) i‖ ^ 2 = ‖∑ j : Fin n, M i j * y j‖ ^ 2 := rfl
    _ ≤ (∑ j : Fin n, ‖M i j‖ * ‖y j‖) ^ 2 := by
        gcongr; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ ≤ (∑ j : Fin n, ‖M i j‖ ^ 2) * (∑ j : Fin n, ‖y j‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq ..
    _ = ∑ j : Fin n, ‖M i j‖ ^ 2 := by rw [hy_sq, mul_one]

/-- Operator-norm compatibility: for nonsingular `P`,
`vecNormOfMatrix P (A *ᵥ x) ≤ opNormOfMatrix P A * vecNormOfMatrix P x`. -/
theorem vecNormOfMatrix_mulVec_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P.det)
    (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) :
    vecNormOfMatrix P (A *ᵥ x) ≤ opNormOfMatrix P A * vecNormOfMatrix P x := by
  by_cases hx0 : vecNormOfMatrix P x = 0
  · rw [(vecNormOfMatrix_eq_zero_iff hP x).mp hx0, Matrix.mulVec_zero, vecNormOfMatrix_zero,
      mul_zero]
  · have hxpos : 0 < vecNormOfMatrix P x :=
      lt_of_le_of_ne (vecNormOfMatrix_nonneg P x) (Ne.symm hx0)
    let c : ℂ := ((vecNormOfMatrix P x)⁻¹ : ℝ)
    have hc_norm : ‖c‖ = (vecNormOfMatrix P x)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
    have hunit : vecNormOfMatrix P (c • x) = 1 := by
      rw [vecNormOfMatrix_smul, hc_norm, inv_mul_cancel₀ hx0]
    have hle := le_csSup (bddAbove_vecNormOfMatrix_unit_image hP A) ⟨c • x, hunit, rfl⟩
    rw [Matrix.mulVec_smul, vecNormOfMatrix_smul, hc_norm, ← opNormOfMatrix_def] at hle
    exact (inv_mul_le_iff₀ hxpos).mp hle |>.trans_eq (mul_comm _ _)

/-- Diagonalization spectral-radius identity: if `0 < n`, `P` is nonsingular, and
`P * A = Matrix.diagonal lam * P`, then `opNormOfMatrix P A` equals the maximum modulus
`Finset.univ.sup' _ (fun i : Fin n ↦ ‖lam i‖)`. -/
theorem opNormOfMatrix_eq_sup_of_diag {n : ℕ} (hn : 0 < n) {P A : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) {lam : Fin n → ℂ} (hdiag : P * A = Matrix.diagonal lam * P) :
    opNormOfMatrix P A =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖lam i‖) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne (fun i : Fin n ↦ ‖lam i‖)
  have hM_nonneg : 0 ≤ M :=
    (norm_nonneg (lam ⟨0, hn⟩)).trans (Finset.le_sup' (fun i : Fin n ↦ ‖lam i‖) (Finset.mem_univ _))
  let S : Set ℝ := {vecNormOfMatrix P (A *ᵥ x) | (x : Fin n → ℂ) (_ : vecNormOfMatrix P x = 1)}
  have hunit_single : ∀ i : Fin n, vecNormOfMatrix P (P⁻¹ *ᵥ Pi.single i 1) = 1 := fun i ↦ by
    have hPxi : P *ᵥ (P⁻¹ *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
    rw [← sq_eq_sq₀ (vecNormOfMatrix_nonneg P _) zero_le_one, one_pow, vecNormOfMatrix_sq, hPxi]
    simp only [Pi.single_apply]; rw [Fintype.sum_eq_single i fun k hk ↦ by simp [hk]]; simp
  have hS_ne : S.Nonempty := ⟨_, P⁻¹ *ᵥ Pi.single ⟨0, hn⟩ 1, hunit_single ⟨0, hn⟩, rfl⟩
  have hS_le : ∀ r ∈ S, r ≤ M := by
    rintro r ⟨x, hx, rfl⟩
    let y : Fin n → ℂ := P *ᵥ x
    have hy_sq : ∑ i : Fin n, ‖y i‖ ^ 2 = 1 := by
      have := vecNormOfMatrix_sq P x; rw [hx, one_pow] at this; exact this.symm
    have hPAx : P *ᵥ (A *ᵥ x) = Matrix.diagonal lam *ᵥ y := by
      rw [Matrix.mulVec_mulVec, hdiag, ← Matrix.mulVec_mulVec]
    have hsq_le : vecNormOfMatrix P (A *ᵥ x) ^ 2 ≤ M ^ 2 := by
      rw [vecNormOfMatrix_sq, hPAx]
      calc ∑ i : Fin n, ‖(Matrix.diagonal lam *ᵥ y) i‖ ^ 2
          = ∑ i : Fin n, ‖lam i‖ ^ 2 * ‖y i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
        _ ≤ ∑ i : Fin n, M ^ 2 * ‖y i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            gcongr; exact Finset.le_sup' (fun j : Fin n ↦ ‖lam j‖) (Finset.mem_univ i)
        _ = M ^ 2 := by rw [← Finset.mul_sum, hy_sq, mul_one]
    exact (sq_le_sq₀ (vecNormOfMatrix_nonneg P _) hM_nonneg).mp hsq_le
  refine le_antisymm (by rw [opNormOfMatrix_def]; exact csSup_le hS_ne hS_le) ?_
  refine Finset.sup'_le hne _ fun i _ ↦ ?_
  let xi : Fin n → ℂ := P⁻¹ *ᵥ Pi.single i 1
  have hPxi : P *ᵥ xi = Pi.single i 1 := by
    dsimp [xi]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec]
  have hPAxi : P *ᵥ (A *ᵥ xi) = Matrix.diagonal lam *ᵥ Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, hdiag, ← Matrix.mulVec_mulVec, hPxi]
  have hnorm_Axi : vecNormOfMatrix P (A *ᵥ xi) = ‖lam i‖ := by
    rw [← sq_eq_sq₀ (vecNormOfMatrix_nonneg P _) (norm_nonneg _), vecNormOfMatrix_sq, hPAxi]
    simp only [Matrix.mulVec_diagonal, Pi.single_apply]
    rw [Fintype.sum_eq_single i fun k hk ↦ by simp [hk]]; simp
  rw [opNormOfMatrix_def]; exact le_csSup ⟨M, hS_le⟩ ⟨xi, hunit_single i, hnorm_Axi⟩

/-- Spectral-radius identity for the conjugate form `A = P⁻¹ * Matrix.diagonal lam * P`. -/
theorem opNormOfMatrix_eq_sup_of_conj {n : ℕ} (hn : 0 < n) {P A : Matrix (Fin n) (Fin n) ℂ}
    (hP : IsUnit P.det) {lam : Fin n → ℂ} (hconj : A = P⁻¹ * Matrix.diagonal lam * P) :
    opNormOfMatrix P A =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ ‖lam i‖) := by
  refine opNormOfMatrix_eq_sup_of_diag hn hP ?_
  rw [hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.one_mul]

end MatrixNorms

section CompanionDiag

/-- The number of distinct complex roots of `minpoly ℚ β` equals `(minpoly ℤ β).natDegree`
whenever `β : ℂ` is integral over `ℤ`. -/
theorem card_aroots_toFinset_minpoly_rat_eq {β : ℂ} (hβ : IsIntegral ℤ β) :
    ((minpoly ℚ β).aroots ℂ).toFinset.card = (minpoly ℤ β).natDegree := by
  have hsep : ((minpoly ℚ β).map (algebraMap ℚ ℂ)).Separable :=
    (PerfectField.separable_of_irreducible (minpoly.irreducible (hβ.tower_top (A := ℚ)))).map
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_aroots_eq_natDegree, hβ.natDegree_minpoly_rat_eq]

/-- An enumeration `Fin (minpoly ℤ β).natDegree ↪ ℂ` of the complex Galois conjugates of an
algebraic integer `β : ℂ`. -/
noncomputable def conjugateEnum {β : ℂ} (hβ : IsIntegral ℤ β) :
    Fin (minpoly ℤ β).natDegree ↪ ℂ :=
  ⟨fun i ↦ (((minpoly ℚ β).aroots ℂ).toFinset.equivFinOfCardEq
    (card_aroots_toFinset_minpoly_rat_eq hβ)).symm i,
    fun _ _ h ↦ (((minpoly ℚ β).aroots ℂ).toFinset.equivFinOfCardEq
      (card_aroots_toFinset_minpoly_rat_eq hβ)).symm.injective (Subtype.ext h)⟩
/-- Every value of `conjugateEnum hβ` belongs to `(minpoly ℚ β).rootSet ℂ`. -/
theorem conjugateEnum_mem_rootSet {β : ℂ} (hβ : IsIntegral ℤ β)
    (i : Fin (minpoly ℤ β).natDegree) : conjugateEnum hβ i ∈ (minpoly ℚ β).rootSet ℂ := by
  rw [Polynomial.rootSet_def, Finset.mem_coe]
  exact ((((minpoly ℚ β).aroots ℂ).toFinset.equivFinOfCardEq
    (card_aroots_toFinset_minpoly_rat_eq hβ)).symm i).2
/-- The range of `conjugateEnum hβ` equals `(minpoly ℚ β).rootSet ℂ`. -/
@[simp] theorem range_conjugateEnum {β : ℂ} (hβ : IsIntegral ℤ β) :
    Set.range (conjugateEnum hβ) = (minpoly ℚ β).rootSet ℂ := by
  ext γ
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ conjugateEnum_mem_rootSet hβ i, fun hγ ↦ ?_⟩
  rw [Polynomial.rootSet_def, Finset.mem_coe] at hγ
  let e := ((minpoly ℚ β).aroots ℂ).toFinset.equivFinOfCardEq
    (card_aroots_toFinset_minpoly_rat_eq hβ)
  exact ⟨e ⟨γ, hγ⟩, congrArg Subtype.val (e.symm_apply_apply ⟨γ, hγ⟩)⟩
/-- Every conjugate `conjugateEnum hβ i` is a root of `minpoly ℤ β` in `ℂ`. -/
theorem aeval_conjugateEnum {β : ℂ} (hβ : IsIntegral ℤ β) (i : Fin (minpoly ℤ β).natDegree) :
    Polynomial.aeval (conjugateEnum hβ i) (minpoly ℤ β) = 0 :=
  Polynomial.aeval_eq_zero_of_mem_rootSet
    (hβ.rootSet_minpoly_rat_eq ▸ conjugateEnum_mem_rootSet hβ i)

/-- The Vandermonde matrix `Matrix.vandermonde (conjugateEnum hβ)` on the complex Galois conjugates
of an algebraic integer `β : ℂ`. -/
noncomputable def vandermondeConjugates {β : ℂ} (hβ : IsIntegral ℤ β) :
    Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℂ :=
  Matrix.vandermonde (conjugateEnum hβ)
lemma vandermondeConjugates_def {β : ℂ} (hβ : IsIntegral ℤ β) :
    vandermondeConjugates hβ = Matrix.vandermonde (conjugateEnum hβ) := rfl
/-- The Vandermonde matrix `vandermondeConjugates hβ` is nonsingular (`IsUnit det`). -/
theorem isUnit_det_vandermondeConjugates {β : ℂ} (hβ : IsIntegral ℤ β) :
    IsUnit (vandermondeConjugates hβ).det := by
  rw [vandermondeConjugates_def, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact (conjugateEnum hβ).injective

/-- `vandermondeConjugates hβ` diagonalizes `(companionInt β).map (Int.castRingHom ℂ)` with
diagonal entries `conjugateEnum hβ`. -/
theorem vandermondeConjugates_mul_companion {β : ℂ} (hβ : IsIntegral ℤ β) :
    vandermondeConjugates hβ * (companionInt β).map (Int.castRingHom ℂ) =
      Matrix.diagonal (conjugateEnum hβ) * vandermondeConjugates hβ := by
  let mC : ℂ[X] := (minpoly ℤ β).map (Int.castRingHom ℂ)
  have hmC_monic : mC.Monic := (minpoly.monic hβ).map (Int.castRingHom ℂ)
  have hmC_deg : mC.natDegree = (minpoly ℤ β).natDegree :=
    (minpoly.monic hβ).natDegree_map (Int.castRingHom ℂ)
  ext i j
  rw [vandermondeConjugates_def, Matrix.mul_apply, Matrix.diagonal_mul,
    Matrix.vandermonde_apply, ← pow_succ']
  simp only [Matrix.vandermonde_apply, Matrix.map_apply, companionInt_apply, Int.coe_castRingHom]
  by_cases hj : j.1 + 1 < (minpoly ℤ β).natDegree
  · rw [Finset.sum_eq_single ⟨j.1 + 1, hj⟩]
    · simp [hj]
    · intro k _ hk
      have hne : k.1 ≠ j.1 + 1 := fun h ↦ hk (Fin.ext h)
      simp [hj, hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hj_eq : j.1 + 1 = (minpoly ℤ β).natDegree := by omega
    have heval : mC.eval (conjugateEnum hβ i) = 0 := by
      dsimp [mC]; rw [Polynomial.eval_map]; exact aeval_conjugateEnum hβ i
    have hlead : mC.coeff (minpoly ℤ β).natDegree = 1 := hmC_deg ▸ hmC_monic.coeff_natDegree
    have hexpand : mC.eval (conjugateEnum hβ i) =
        (∑ k : Fin (minpoly ℤ β).natDegree, mC.coeff k.1 * conjugateEnum hβ i ^ k.1) +
          conjugateEnum hβ i ^ (minpoly ℤ β).natDegree := by
      rw [Polynomial.eval_eq_sum_range, hmC_deg, Finset.sum_range_succ,
        ← Fin.sum_univ_eq_sum_range, hlead, one_mul]
    have hneg : -(∑ k : Fin (minpoly ℤ β).natDegree, mC.coeff k.1 * conjugateEnum hβ i ^ k.1) =
        conjugateEnum hβ i ^ (minpoly ℤ β).natDegree := by linear_combination -heval + hexpand
    calc ∑ k : Fin (minpoly ℤ β).natDegree, conjugateEnum hβ i ^ k.1 *
          ((if j.1 + 1 < (minpoly ℤ β).natDegree then (if k.1 = j.1 + 1 then (1 : ℤ) else 0)
            else -(minpoly ℤ β).coeff k.1 : ℤ) : ℂ)
        = -(∑ k : Fin (minpoly ℤ β).natDegree, mC.coeff k.1 * conjugateEnum hβ i ^ k.1) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [hj, mC, Polynomial.coeff_map, mul_comm]
      _ = conjugateEnum hβ i ^ (j.1 + 1) := by rw [hneg, hj_eq]

private lemma minpoly_rat_map_complex_eq_prod_of_diag {β : ℂ} (hβ : IsIntegral ℤ β)
    {P : Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℂ}
    (hP : IsUnit P.det) {D : Fin (minpoly ℤ β).natDegree → ℂ}
    (hdiag : P * (companionInt β).map (Int.castRingHom ℂ) = Matrix.diagonal D * P) :
    (minpoly ℚ β).map (algebraMap ℚ ℂ) =
      ∏ i : Fin (minpoly ℤ β).natDegree, (X - C (D i)) := by
  let S : Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℂ :=
    (companionInt β).map (Int.castRingHom ℂ)
  have hS_eq : S =
      PaperLib.Matrix.companion (minpoly ℤ β).natDegree
        ((minpoly ℤ β).map (Int.castRingHom ℂ)) := by
    change (companionInt β).map (Int.castRingHom ℂ) = _
    rw [companionInt_def, PaperLib.Matrix.companion_map]
  have hm_deg : ((minpoly ℤ β).map (Int.castRingHom ℂ)).degree = (minpoly ℤ β).natDegree := by
    rw [(minpoly.monic hβ).degree_map, Polynomial.degree_eq_natDegree (minpoly.ne_zero hβ)]
  have hchar_S : S.charpoly = (minpoly ℤ β).map (Int.castRingHom ℂ) := by
    rw [hS_eq, PaperLib.Matrix.charpoly_companion ((minpoly.monic hβ).map _) hm_deg]
  have hchar_eq : (Matrix.diagonal D).charpoly = S.charpoly := by
    calc (Matrix.diagonal D).charpoly
        = ((Matrix.diagonal D * P) * P⁻¹).charpoly := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP, Matrix.mul_one]
      _ = ((S * P⁻¹) * P).charpoly := by
          rw [← hdiag, Matrix.mul_assoc, Matrix.charpoly_mul_comm P (S * P⁻¹)]
      _ = S.charpoly := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  have hmap_rat : (minpoly ℤ β).map (Int.castRingHom ℂ) =
      (minpoly ℚ β).map (algebraMap ℚ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβ, Polynomial.map_map]; rfl
  rw [← hmap_rat, ← hchar_S, ← hchar_eq, Matrix.charpoly_diagonal]

private lemma range_diag_eq_rootSet_of_diag {β : ℂ} (hβ : IsIntegral ℤ β)
    {P : Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℂ}
    (hP : IsUnit P.det) {D : Fin (minpoly ℤ β).natDegree → ℂ}
    (hdiag : P * (companionInt β).map (Int.castRingHom ℂ) = Matrix.diagonal D * P) :
    Set.range D = (minpoly ℚ β).rootSet ℂ := by
  ext γ
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (hβ.tower_top (A := ℚ))), Polynomial.aeval_def,
    ← Polynomial.eval_map, minpoly_rat_map_complex_eq_prod_of_diag hβ hP hdiag,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, sub_eq_zero, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma finset_sup'_eq_sSup_image {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f = sSup (Set.range f) := by
  refine le_antisymm (Finset.sup'_le _ f fun i _ ↦ le_csSup (Set.finite_range f).bddAbove ⟨i, rfl⟩)
    (csSup_le ⟨f ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩ ?_)
  rintro _ ⟨i, rfl⟩; exact Finset.le_sup' f (Finset.mem_univ i)

/-- Operator norm of the companion matrix: for any nonsingular `P` diagonalizing
`S = (companionInt β).map (Int.castRingHom ℂ)` via `P * S = Matrix.diagonal D * P`,
`opNormOfMatrix P S` equals the maximum modulus of the complex Galois conjugates of `β`. -/
theorem opNormOfMatrix_companion_eq {β : ℂ} (hβ : IsIntegral ℤ β)
    {P : Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℂ}
    (hP : IsUnit P.det) {D : Fin (minpoly ℤ β).natDegree → ℂ}
    (hdiag : P * (companionInt β).map (Int.castRingHom ℂ) = Matrix.diagonal D * P) :
    opNormOfMatrix P ((companionInt β).map (Int.castRingHom ℂ)) =
      sSup ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) := by
  have hd : 0 < (minpoly ℤ β).natDegree := minpoly.natDegree_pos hβ
  rw [opNormOfMatrix_eq_sup_of_diag hd hP hdiag, finset_sup'_eq_sSup_image hd,
    ← range_diag_eq_rootSet_of_diag hβ hP hdiag, ← Set.range_comp]
  rfl

/-- If `β : ℂ` is a nonzero algebraic integer, then `(companionInt β).map (Int.castRingHom ℂ)` is
nonsingular. -/
theorem isUnit_det_companion_complex {β : ℂ} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    IsUnit ((companionInt β).map (Int.castRingHom ℂ)).det := by
  let V := vandermondeConjugates hβ
  let D := conjugateEnum hβ
  let S := (companionInt β).map (Int.castRingHom ℂ)
  have hV : IsUnit V.det := isUnit_det_vandermondeConjugates hβ
  have hdiag := vandermondeConjugates_mul_companion hβ
  have hdet_eq : V.det * S.det = (∏ i, D i) * V.det := by
    calc V.det * S.det = (V * S).det := (Matrix.det_mul V S).symm
      _ = (Matrix.diagonal D * V).det := congrArg Matrix.det hdiag
      _ = (∏ i, D i) * V.det := by rw [Matrix.det_mul, Matrix.det_diagonal]
  have hD_ne : ∀ i, D i ≠ 0 := fun i h0 ↦ by
    have hmem : (0 : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := h0 ▸ conjugateEnum_mem_rootSet hβ i
    have hcoeff := Polynomial.aeval_eq_zero_of_mem_rootSet hmem
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, map_eq_zero] at hcoeff
    exact minpoly.coeff_zero_ne_zero (hβ.tower_top (A := ℚ)) hβ0 hcoeff
  rw [isUnit_iff_ne_zero]; intro hS0; rw [hS0, mul_zero] at hdet_eq
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hD_ne i) hV.ne_zero) hdet_eq.symm

/-- If `M` is nonsingular with nonzero eigenvalues `D` and `P * M = Matrix.diagonal D * P`, then
`P * M⁻¹ = Matrix.diagonal (fun i ↦ (D i)⁻¹) * P`. -/
theorem mul_inv_eq_diag_mul_of_mul_eq_diag_mul {n : ℕ}
    {P M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M.det) {D : Fin n → ℂ}
    (hD : ∀ i, D i ≠ 0) (hdiag : P * M = Matrix.diagonal D * P) :
    P * M⁻¹ = Matrix.diagonal (fun i ↦ (D i)⁻¹) * P := by
  have h1 : Matrix.diagonal (fun i ↦ (D i)⁻¹) * Matrix.diagonal D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i ↦ (D i)⁻¹ * D i) = fun _ ↦ 1 := funext fun i ↦ inv_mul_cancel₀ (hD i)
    rw [hfun, Matrix.diagonal_one]
  calc P * M⁻¹ = (Matrix.diagonal (fun i ↦ (D i)⁻¹) * Matrix.diagonal D) * P * M⁻¹ := by
        rw [h1, Matrix.one_mul]
    _ = Matrix.diagonal (fun i ↦ (D i)⁻¹) * (Matrix.diagonal D * P) * M⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (D i)⁻¹) * (P * M) * M⁻¹ := by rw [hdiag]
    _ = Matrix.diagonal (fun i ↦ (D i)⁻¹) * P * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i ↦ (D i)⁻¹) * P := by rw [Matrix.mul_nonsing_inv M hM, Matrix.mul_one]

/-- Operator norm of the inverse companion matrix: for any nonzero algebraic integer `β : ℂ` and
any nonsingular `P` diagonalizing `S = (companionInt β).map (Int.castRingHom ℂ)` via
`P * S = Matrix.diagonal D * P`, `S` is nonsingular and `opNormOfMatrix P S⁻¹` equals the maximum
reciprocal modulus of the complex Galois conjugates of `β`. -/
theorem opNormOfMatrix_companion_inv_eq {β : ℂ} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0)
    {P : Matrix (Fin (minpoly ℤ β).natDegree) (Fin (minpoly ℤ β).natDegree) ℂ}
    (hP : IsUnit P.det) {D : Fin (minpoly ℤ β).natDegree → ℂ}
    (hdiag : P * (companionInt β).map (Int.castRingHom ℂ) = Matrix.diagonal D * P) :
    IsUnit ((companionInt β).map (Int.castRingHom ℂ)).det ∧
      opNormOfMatrix P ((companionInt β).map (Int.castRingHom ℂ))⁻¹ =
        sSup ((fun γ : ℂ ↦ ‖γ‖⁻¹) '' (minpoly ℚ β).rootSet ℂ) := by
  let S := (companionInt β).map (Int.castRingHom ℂ)
  have hS : IsUnit S.det := isUnit_det_companion_complex hβ hβ0
  have hrange := range_diag_eq_rootSet_of_diag hβ hP hdiag
  have hD_ne : ∀ i, D i ≠ 0 := fun i h0 ↦ by
    have hmem : (0 : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := h0 ▸ hrange ▸ Set.mem_range_self i
    have hcoeff := Polynomial.aeval_eq_zero_of_mem_rootSet hmem
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, map_eq_zero] at hcoeff
    exact minpoly.coeff_zero_ne_zero (hβ.tower_top (A := ℚ)) hβ0 hcoeff
  have hdiag_inv := mul_inv_eq_diag_mul_of_mul_eq_diag_mul hS hD_ne hdiag
  refine ⟨hS, ?_⟩
  have hd : 0 < (minpoly ℤ β).natDegree := minpoly.natDegree_pos hβ
  rw [opNormOfMatrix_eq_sup_of_diag hd hP hdiag_inv]
  simp_rw [norm_inv]; rw [finset_sup'_eq_sSup_image hd, ← hrange, ← Set.range_comp]; rfl

/-- Specialization of `opNormOfMatrix_companion_eq` to `P = vandermondeConjugates hβ`. -/
theorem opNormOfMatrix_vandermonde_companion_eq {β : ℂ} (hβ : IsIntegral ℤ β) :
    opNormOfMatrix (vandermondeConjugates hβ) ((companionInt β).map (Int.castRingHom ℂ)) =
      sSup ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) :=
  opNormOfMatrix_companion_eq hβ (isUnit_det_vandermondeConjugates hβ)
    (vandermondeConjugates_mul_companion hβ)
/-- Specialization of `opNormOfMatrix_companion_inv_eq` to `P = vandermondeConjugates hβ`. -/
theorem opNormOfMatrix_vandermonde_companion_inv_eq {β : ℂ} (hβ : IsIntegral ℤ β) (hβ0 : β ≠ 0) :
    opNormOfMatrix (vandermondeConjugates hβ) ((companionInt β).map (Int.castRingHom ℂ))⁻¹ =
      sSup ((fun γ : ℂ ↦ ‖γ‖⁻¹) '' (minpoly ℚ β).rootSet ℂ) :=
  (opNormOfMatrix_companion_inv_eq hβ hβ0 (isUnit_det_vandermondeConjugates hβ)
    (vandermondeConjugates_mul_companion hβ)).2

end CompanionDiag

section BetaNorm

/-- The `β`-norm on `Algebra.adjoin ℤ ({β} : Set ℂ)`, defined as the `vandermondeConjugates hβ`
vector norm of the integer power-basis coordinate vector. -/
noncomputable def betaNorm {β : ℂ} (hβ : IsIntegral ℤ β)
    (x : Algebra.adjoin ℤ ({β} : Set ℂ)) : ℝ :=
  vecNormOfMatrix (vandermondeConjugates hβ) (fun i ↦ (adjoinCoordEquiv hβ x i : ℂ))
lemma betaNorm_def {β : ℂ} (hβ : IsIntegral ℤ β) (x : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    betaNorm hβ x =
      vecNormOfMatrix (vandermondeConjugates hβ) (fun i ↦ (adjoinCoordEquiv hβ x i : ℂ)) := rfl
/-- `betaNorm hβ x` is nonnegative. -/
theorem betaNorm_nonneg {β : ℂ} (hβ : IsIntegral ℤ β) (x : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    0 ≤ betaNorm hβ x := vecNormOfMatrix_nonneg _ _
@[simp] theorem betaNorm_zero {β : ℂ} (hβ : IsIntegral ℤ β) : betaNorm hβ 0 = 0 := by
  rw [betaNorm_def, map_zero]; simp only [Pi.zero_apply, Int.cast_zero]
  exact vecNormOfMatrix_zero _
/-- Triangle inequality for `betaNorm`. -/
theorem betaNorm_add_le {β : ℂ} (hβ : IsIntegral ℤ β)
    (x y : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    betaNorm hβ (x + y) ≤ betaNorm hβ x + betaNorm hβ y := by
  rw [betaNorm_def, betaNorm_def, betaNorm_def]
  have hfun : (fun i ↦ (adjoinCoordEquiv hβ (x + y) i : ℂ)) =
      (fun i ↦ (adjoinCoordEquiv hβ x i : ℂ)) + (fun i ↦ (adjoinCoordEquiv hβ y i : ℂ)) := by
    ext i; simp [map_add]
  rw [hfun]; exact vecNormOfMatrix_add_le _ _ _
@[simp] theorem betaNorm_neg {β : ℂ} (hβ : IsIntegral ℤ β) (x : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    betaNorm hβ (-x) = betaNorm hβ x := by
  rw [betaNorm_def, betaNorm_def]
  have hfun : (fun i ↦ (adjoinCoordEquiv hβ (-x) i : ℂ)) =
      -(fun i ↦ (adjoinCoordEquiv hβ x i : ℂ)) := by ext i; simp [map_neg]
  rw [hfun]; exact vecNormOfMatrix_neg _ _
/-- Subtractive triangle inequality for `betaNorm`. -/
theorem betaNorm_sub_le {β : ℂ} (hβ : IsIntegral ℤ β)
    (x y : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    betaNorm hβ (x - y) ≤ betaNorm hβ x + betaNorm hβ y := by
  simpa [sub_eq_add_neg, betaNorm_neg] using betaNorm_add_le hβ x (-y)
@[simp] theorem betaNorm_eq_zero_iff {β : ℂ} (hβ : IsIntegral ℤ β)
    (x : Algebra.adjoin ℤ ({β} : Set ℂ)) : betaNorm hβ x = 0 ↔ x = 0 := by
  rw [betaNorm_def, vecNormOfMatrix_eq_zero_iff (isUnit_det_vandermondeConjugates hβ)]
  refine ⟨fun h ↦ (adjoinCoordEquiv hβ).injective ?_, ?_⟩
  · ext i; simpa using congrFun h i
  · rintro rfl; simp [Pi.zero_def]

/-- Every closed `betaNorm`-ball `{q | betaNorm hβ q ≤ R}` in `Algebra.adjoin ℤ ({β} : Set ℂ)`
is finite. -/
theorem finite_setOf_betaNorm_le {β : ℂ} (hβ : IsIntegral ℤ β) (R : ℝ) :
    {q : Algebra.adjoin ℤ ({β} : Set ℂ) | betaNorm hβ q ≤ R}.Finite := by
  let V := vandermondeConjugates hβ
  have hV : IsUnit V.det := isUnit_det_vandermondeConjugates hβ
  let M : ℝ := (∑ i, ∑ j, ‖V⁻¹ i j‖) * max R 0
  let B : ℤ := ⌈M⌉
  have hbox_fin : {f : Fin (minpoly ℤ β).natDegree → ℤ | ∀ i, f i ∈ Set.Icc (-B) B}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.finite_Icc (-B) B
  refine (hbox_fin.image (adjoinCoordEquiv hβ).symm).subset fun q hq ↦
    ⟨adjoinCoordEquiv hβ q, fun i ↦ ?_, (adjoinCoordEquiv hβ).symm_apply_apply q⟩
  let z : Fin (minpoly ℤ β).natDegree → ℂ := fun k ↦ (adjoinCoordEquiv hβ q k : ℂ)
  let y : Fin (minpoly ℤ β).natDegree → ℂ := V *ᵥ z
  have hy_norm : ∀ j, ‖y j‖ ≤ max R 0 := fun j ↦ by
    have hsq : ‖y j‖ ^ 2 ≤ (betaNorm hβ q) ^ 2 := by
      rw [betaNorm_def, vecNormOfMatrix_sq]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖y k‖) (Finset.mem_univ j)
    exact ((sq_le_sq₀ (norm_nonneg _) (betaNorm_nonneg hβ q)).mp hsq).trans
      (hq.trans (le_max_left R 0))
  have hz_eq : z = V⁻¹ *ᵥ y := by simp [y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hV]
  have hcoord : |(adjoinCoordEquiv hβ q i : ℝ)| ≤ M := by
    calc |(adjoinCoordEquiv hβ q i : ℝ)| = ‖(V⁻¹ *ᵥ y) i‖ := by
          rw [← hz_eq]; simp [z, Complex.norm_intCast]
      _ = ‖∑ j, V⁻¹ i j * y j‖ := rfl
      _ ≤ ∑ j, ‖V⁻¹ i j‖ * ‖y j‖ :=
          (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ norm_mul _ _)
      _ ≤ (∑ j, ‖V⁻¹ i j‖) * max R 0 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_norm j) (norm_nonneg _)
      _ ≤ M := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)) (le_max_right R 0)
  rw [Set.mem_Icc, ← abs_le]; exact_mod_cast hcoord.trans (Int.le_ceil M)

/-- For an algebraic integer `β : ℂ` whose complex Galois conjugates all have modulus `> 1`, the
minimum conjugate modulus is strictly greater than `1`. -/
theorem one_lt_sInf_norm_rootSet_of_expanding {β : ℂ} (hβ : IsIntegral ℤ β)
    (hexp : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, 1 < ‖γ‖) :
    1 < sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) := by
  have hfin : ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ).Finite :=
    ((minpoly ℚ β).rootSet_finite ℂ).image _
  have hne : ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ).Nonempty :=
    ⟨‖β‖, β, self_mem_rootSet_minpoly (hβ.tower_top (A := ℚ)).isAlgebraic, rfl⟩
  obtain ⟨γ₀, ⟨γ, hγ, rfl⟩, hγ₀_le⟩ := Set.exists_min_image _ id hfin hne
  have hγ₀_eq : sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) = ‖γ‖ :=
    le_antisymm (csInf_le hfin.bddBelow ⟨γ, hγ, rfl⟩) (le_csInf hne hγ₀_le)
  exact hγ₀_eq ▸ hexp γ hγ
/-- Dot-notation form of `one_lt_sInf_norm_rootSet_of_expanding` for `IsExpanding β`. -/
theorem IsExpanding.one_lt_sInf_norm_rootSet {β : ℂ} (hβ : IsExpanding β) :
    1 < sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) :=
  one_lt_sInf_norm_rootSet_of_expanding hβ.isIntegral hβ.2

/-- For an expanding algebraic integer `β : ℂ`, the maximum reciprocal conjugate modulus equals the
reciprocal of the minimum conjugate modulus. -/
theorem sSup_inv_norm_rootSet_eq_inv_sInf {β : ℂ} (hβ : IsIntegral ℤ β)
    (hexp : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, 1 < ‖γ‖) :
    sSup ((fun γ : ℂ ↦ ‖γ‖⁻¹) '' (minpoly ℚ β).rootSet ℂ) =
      (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ))⁻¹ := by
  let γ_min := sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ)
  have hγ_min_pos : 0 < γ_min := zero_lt_one.trans (one_lt_sInf_norm_rootSet_of_expanding hβ hexp)
  have hfin_norm : ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ).Finite :=
    ((minpoly ℚ β).rootSet_finite ℂ).image _
  have hne_norm : ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ).Nonempty :=
    ⟨‖β‖, β, self_mem_rootSet_minpoly (hβ.tower_top (A := ℚ)).isAlgebraic, rfl⟩
  have hne_inv : ((fun γ : ℂ ↦ ‖γ‖⁻¹) '' (minpoly ℚ β).rootSet ℂ).Nonempty :=
    ⟨‖β‖⁻¹, β, self_mem_rootSet_minpoly (hβ.tower_top (A := ℚ)).isAlgebraic, rfl⟩
  refine le_antisymm (csSup_le hne_inv ?_) ?_
  · rintro r ⟨γ, hγ, rfl⟩; exact inv_anti₀ hγ_min_pos (csInf_le hfin_norm.bddBelow ⟨γ, hγ, rfl⟩)
  · obtain ⟨r₀, ⟨γ, hγ, rfl⟩, hr₀_le⟩ := Set.exists_min_image _ id hfin_norm hne_norm
    have hr₀_eq : γ_min = ‖γ‖ :=
      le_antisymm (csInf_le hfin_norm.bddBelow ⟨γ, hγ, rfl⟩) (le_csInf hne_norm hr₀_le)
    have hfin_inv : ((fun γ : ℂ ↦ ‖γ‖⁻¹) '' (minpoly ℚ β).rootSet ℂ).Finite :=
      ((minpoly ℚ β).rootSet_finite ℂ).image _
    change γ_min⁻¹ ≤ _; rw [hr₀_eq]; exact le_csSup hfin_inv.bddAbove ⟨γ, hγ, rfl⟩
/-- Dot-notation form of `sSup_inv_norm_rootSet_eq_inv_sInf` for `IsExpanding β`. -/
theorem IsExpanding.sSup_inv_norm_rootSet_eq_inv_sInf {β : ℂ} (hβ : IsExpanding β) :
    sSup ((fun γ : ℂ ↦ ‖γ‖⁻¹) '' (minpoly ℚ β).rootSet ℂ) =
      (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ))⁻¹ :=
  Papers.arxiv_1801_01062.sSup_inv_norm_rootSet_eq_inv_sInf hβ.isIntegral hβ.2

/-- Contraction inequality for `betaNorm` of an expanding algebraic integer: if every complex
Galois conjugate `γ` of `β` satisfies `1 < ‖γ‖`, then `1 < γ_min` and
`betaNorm hβ u ≤ γ_min⁻¹ * betaNorm hβ (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ * u)` for all
`u : Algebra.adjoin ℤ ({β} : Set ℂ)`, where
`γ_min = sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ)`. -/
theorem betaNorm_le_inv_mul_betaNorm_mul {β : ℂ} (hβ : IsIntegral ℤ β)
    (hexp : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, 1 < ‖γ‖) (u : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    1 < sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ) ∧
      betaNorm hβ u ≤
        (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ))⁻¹ *
          betaNorm hβ (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ * u) := by
  have hβ_exp : IsExpanding β := ⟨hβ, hexp⟩
  have hβ0 : β ≠ 0 := hβ_exp.ne_zero
  let S := (companionInt β).map (Int.castRingHom ℂ)
  have hS : IsUnit S.det := isUnit_det_companion_complex hβ hβ0
  let zu : Fin (minpoly ℤ β).natDegree → ℂ := fun i ↦ (adjoinCoordEquiv hβ u i : ℂ)
  let zv : Fin (minpoly ℤ β).natDegree → ℂ :=
    fun i ↦ (adjoinCoordEquiv hβ (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ * u) i : ℂ)
  have hzv : zv = S *ᵥ zu := by
    ext i
    simp only [zv, adjoinCoordEquiv_mul_beta, Matrix.mulVec, dotProduct, zu, S, Matrix.map_apply,
      Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
  have hzu : zu = S⁻¹ *ᵥ zv := by
    rw [hzv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hS, Matrix.one_mulVec]
  refine ⟨hβ_exp.one_lt_sInf_norm_rootSet, ?_⟩
  calc betaNorm hβ u
      = vecNormOfMatrix (vandermondeConjugates hβ) (S⁻¹ *ᵥ zv) := by rw [betaNorm_def, ← hzu]
    _ ≤ opNormOfMatrix (vandermondeConjugates hβ) S⁻¹ *
          vecNormOfMatrix (vandermondeConjugates hβ) zv :=
        vecNormOfMatrix_mulVec_le (isUnit_det_vandermondeConjugates hβ) S⁻¹ zv
    _ = (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ))⁻¹ *
          betaNorm hβ (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ * u) := by
        rw [opNormOfMatrix_vandermonde_companion_inv_eq hβ hβ0,
          sSup_inv_norm_rootSet_eq_inv_sInf hβ hexp, betaNorm_def]
/-- `IsExpanding` form of `betaNorm_le_inv_mul_betaNorm_mul`. -/
theorem IsExpanding.betaNorm_le_inv_mul_betaNorm_mul {β : ℂ} (hβ : IsExpanding β)
    (u : Algebra.adjoin ℤ ({β} : Set ℂ)) :
    betaNorm hβ.isIntegral u ≤
      (sInf ((fun γ : ℂ ↦ ‖γ‖) '' (minpoly ℚ β).rootSet ℂ))⁻¹ *
        betaNorm hβ.isIntegral (⟨β, Algebra.self_mem_adjoin_singleton ℤ β⟩ * u) :=
  (Papers.arxiv_1801_01062.betaNorm_le_inv_mul_betaNorm_mul hβ.isIntegral hβ.2 u).2

end BetaNorm

end Papers.arxiv_1801_01062
