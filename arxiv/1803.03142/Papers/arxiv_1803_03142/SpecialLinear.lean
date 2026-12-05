module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.KostantRallis
public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.Lie.SpecialLinear.SquareZeroPreserver
public import Papers.arxiv_1803_03142.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Algebra.Central.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Local Automorphisms on Matrix and Special Linear Algebras

Formalization of Section 2 of Ayupov and Kudaybergenov, *"Local automorphisms on
finite-dimensional Lie and Leibniz algebras"* (`arXiv:1803.03142v2`), proved strictly under
standard Lean axioms (using the proved Šemrl square-zero preserver theorem
`LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl` from `PaperLib`):

* `localAssocAut_matrix_iff`, `localAssocAut_matrix_iff_exists_gl`: Larson–Sourour
  characterization of local associative automorphisms of `Matrix (Fin n) (Fin n) K`.
* `squareZeroPreserver_sl_iff`: characterization of bijective linear square-zero preservers on
  `sl ι K`.
* `sl_lieEquiv_preserves_squareZero`, `sl_lieEquiv_classification`: uniform Jordan-normal-form
  proof that Lie automorphisms of `sl (Fin n) K` preserve square-zero matrices, and the resulting
  classification of Lie automorphisms of `sl (Fin n) K`.
* `isLocalAutomorphism_sl_iff_lieEquiv_or_isLieAntiAut`, `isLocalAutomorphism_sl_iff`:
  classification of local Lie automorphisms of `sl (Fin n) K`.
-/

public section

namespace Papers.arxiv_1803_03142

open LieAlgebra.SpecialLinear
open scoped Matrix

/-! ### 1. Conjugation and transpose helpers on `Matrix` and `sl` -/

section Helpers

private def conjMatrixAlgEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) : Matrix ι ι R ≃ₐ[R] Matrix ι ι R where
  toFun x := a.val * x * (a⁻¹).val
  invFun x := (a⁻¹).val * x * a.val
  left_inv x := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv x := by
    simp only [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  map_mul' x y := by
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (a⁻¹).val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]

private theorem conjMatrixAlgEquiv_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) (x : Matrix ι ι R) :
    conjMatrixAlgEquiv a x = a.val * x * (a⁻¹).val :=
  rfl

private theorem gl_conj_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) (X Y : Matrix ι ι R) :
    (a.val * X * (a⁻¹).val) * (a.val * Y * (a⁻¹).val) = a.val * (X * Y) * (a⁻¹).val := by
  simp only [Matrix.mul_assoc]
  congr 1
  rw [← Matrix.mul_assoc (a⁻¹).val, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

private theorem gl_inv_conj_conj {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) (X : Matrix ι ι R) :
    (a⁻¹).val * (a.val * X * (a⁻¹).val) * a.val = X := by
  simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

private theorem trace_conj_sq_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (u : Matrix.GeneralLinearGroup ι R) (M : Matrix ι ι R) :
    ((u.val * M * (u⁻¹).val) ^ 2).trace = (M ^ 2).trace := by
  rw [sq, sq, gl_conj_mul, Matrix.trace_mul_comm (u.val * (M * M)), ← Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

private theorem trace_conj_cube_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (u : Matrix.GeneralLinearGroup ι R) (M : Matrix ι ι R) :
    ((u.val * M * (u⁻¹).val) ^ 3).trace = (M ^ 3).trace := by
  rw [pow_three, pow_three, gl_conj_mul, gl_conj_mul,
    Matrix.trace_mul_comm (u.val * (M * (M * M))), ← Matrix.mul_assoc, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.one_mul]

private def conjSlLieEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) : sl ι R ≃ₗ⁅R⁆ sl ι R where
  __ := conjSlEquiv (1 : Rˣ) a
  map_lie' {x y} := by
    apply Subtype.ext
    change (conjSlEquiv (1 : Rˣ) a ⁅x, y⁆).1 =
      ⁅conjSlEquiv (1 : Rˣ) a x, conjSlEquiv (1 : Rˣ) a y⁆.1
    rw [sl_bracket, val_conjSlEquiv, val_conjSlEquiv, val_conjSlEquiv, Units.val_one, one_smul,
      one_smul, one_smul, sl_bracket, Matrix.mul_sub, Matrix.sub_mul, gl_conj_mul, gl_conj_mul]

private theorem val_conjSlLieEquiv {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) (x : sl ι R) :
    (conjSlLieEquiv a x).1 = a.val * x.1 * (a⁻¹).val := by
  change (conjSlEquiv (1 : Rˣ) a x).1 = _
  rw [val_conjSlEquiv, Units.val_one, one_smul]

private theorem transpose_mem_sl {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (x : sl ι R) : x.1ᵀ ∈ sl ι R := by
  rw [mem_sl_iff, Matrix.trace_transpose]
  exact mem_sl_iff.mp x.2

private def transposeSlLinearMap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] :
    sl ι R →ₗ[R] sl ι R where
  toFun x := ⟨x.1ᵀ, transpose_mem_sl x⟩
  map_add' x y := Subtype.ext (Matrix.transpose_add x.1 y.1)
  map_smul' r x := Subtype.ext (Matrix.transpose_smul r x.1)

private theorem val_transposeSlLinearMap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (x : sl ι R) : (transposeSlLinearMap x).1 = x.1ᵀ :=
  rfl

private theorem fin_zero_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (0 : Fin n) ≠ (1 : Fin n) :=
  Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])

private theorem sl_lie_single_single_swap_self {n : ℕ} {K : Type*} [CommRing K] [NeZero n]
    (hn : 2 ≤ n) :
    ⁅single (0 : Fin n) (1 : Fin n) (fin_zero_ne_one hn) (1 : K),
      single (1 : Fin n) (0 : Fin n) (fin_zero_ne_one hn).symm (1 : K)⁆ =
      singleSubSingle (0 : Fin n) (1 : Fin n) (1 : K) := by
  apply Subtype.ext
  rw [sl_bracket, val_single, val_single, val_singleSubSingle, Matrix.single_mul_single_same,
    Matrix.single_mul_single_same, mul_one]

private theorem fin_sum_of_support_subset_two {n : ℕ} {K : Type*} [AddCommMonoid K] [NeZero n]
    (hn : 2 ≤ n) (f : Fin n → K) (hf : ∀ i, i ≠ 0 → i ≠ 1 → f i = 0) :
    ∑ i : Fin n, f i = f 0 + f 1 := by
  have h01 := fin_zero_ne_one hn
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin n))) (fun i _ hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact hf i hi.1 hi.2), Finset.sum_insert (by simp [h01]), Finset.sum_singleton]

private noncomputable def diagPairSl {n : ℕ} {K : Type*} [Field K] [NeZero n] (hn : 2 ≤ n) :
    sl (Fin n) K :=
  ⟨Matrix.diagonal fun i : Fin n ↦ if i = 0 then (1 : K) else if i = 1 then -1 else 0, by
    have h01 := fin_zero_ne_one hn
    rw [mem_sl_iff, Matrix.trace_diagonal, fin_sum_of_support_subset_two hn _ fun i h0 h1 ↦ by
      simp [h0, h1]]
    simp [h01.symm]⟩

private theorem diagPairSl_transpose {n : ℕ} {K : Type*} [Field K] [NeZero n] (hn : 2 ≤ n) :
    (diagPairSl (K := K) hn).1ᵀ = (diagPairSl (K := K) hn).1 :=
  Matrix.diagonal_transpose _

private theorem diagPairSl_sq_trace {n : ℕ} {K : Type*} [Field K] [NeZero n] (hn : 2 ≤ n) :
    ((diagPairSl (K := K) hn).1 ^ 2).trace = 2 := by
  have h01 := fin_zero_ne_one hn
  change (Matrix.diagonal
    (fun i : Fin n ↦ if i = 0 then (1 : K) else if i = 1 then -1 else 0) ^ 2).trace = 2
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal,
    fin_sum_of_support_subset_two hn _ fun i h0 h1 ↦ by simp [h0, h1]]
  simp [h01.symm]
  norm_num

private theorem diagPairSl_sq_coeff_sq_eq_one {n : ℕ} {K : Type*} [Field K] [CharZero K]
    [NeZero n] (hn : 2 ≤ n) {c : K} {a : Matrix.GeneralLinearGroup (Fin n) K}
    {M : Matrix (Fin n) (Fin n) K}
    (hM : M = c • (a.val * (diagPairSl (K := K) hn).1 * (a⁻¹).val))
    (htr : (M ^ 2).trace = 2) : c ^ 2 = 1 := by
  have htr_r : (M ^ 2).trace = c ^ 2 * 2 := by
    rw [hM, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.trace_smul,
      smul_eq_mul, ← sq, trace_conj_sq_eq a (diagPairSl (K := K) hn).1, diagPairSl_sq_trace hn]
  exact mul_right_cancel₀ (two_ne_zero (α := K)) (by simpa using htr_r.symm.trans htr)

end Helpers

/-! ### 2. Local associative automorphisms of `Matrix (Fin n) (Fin n) K` -/

section LocalAssocMatrix

private theorem gl_conj_or_conj_transpose_of_localAssocAut {n : ℕ} {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K]
    (Δ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
    (hΔ : IsLocalAssocAut Δ) :
    ∃ a : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ x, Δ x = a.val * x * (a⁻¹).val) ∨ (∀ x, Δ x = a.val * xᵀ * (a⁻¹).val) := by
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨1, Or.inl fun x ↦ Subsingleton.elim _ _⟩
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨φ₁, hφ₁⟩ := (isLocalAssocAut_iff.mp hΔ) 1
    have hΔ1 : Δ 1 = 1 := by rw [hφ₁, map_one]
    refine ⟨1, Or.inl fun x ↦ ?_⟩
    have hx : x = (x 0 0) • (1 : Matrix (Fin 1) (Fin 1) K) := by
      ext i j; fin_cases i; fin_cases j; simp
    conv_lhs => rw [hx]
    rw [map_smul, hΔ1, ← hx, Units.val_one, inv_one, Units.val_one, Matrix.one_mul,
      Matrix.mul_one]
  have hn2 : 2 ≤ n := by omega
  have : NeZero n := ⟨hn0⟩
  have hpoint : ∀ x : Matrix (Fin n) (Fin n) K,
      ∃ u : Matrix.GeneralLinearGroup (Fin n) K, Δ x = u.val * x * (u⁻¹).val := by
    intro x
    obtain ⟨φ, hφ⟩ := (isLocalAssocAut_iff.mp hΔ) x
    obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K φ
    exact ⟨u, hφ.trans (hu x)⟩
  have htrace : ∀ x, (Δ x).trace = x.trace := by
    intro x
    obtain ⟨u, hu⟩ := hpoint x
    rw [hu, Matrix.trace_mul_comm (u.val * x), ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hΔ1 : Δ 1 = 1 := by
    obtain ⟨u, hu⟩ := hpoint 1
    rw [hu, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsq : ∀ x : sl (Fin n) K, x.1 ^ 2 = 0 → (Δ x.1) ^ 2 = 0 := by
    intro x hx
    obtain ⟨u, hu⟩ := hpoint x.1
    rw [hu, sq, gl_conj_mul, ← sq, hx, Matrix.mul_zero, Matrix.zero_mul]
  let Φ₀ : sl (Fin n) K →ₗ[K] sl (Fin n) K :=
    { toFun := fun x ↦ ⟨Δ x.1, by rw [mem_sl_iff, htrace x.1]; exact x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Δ.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (Δ.map_smul r x.1) }
  have hΦ_inj : Function.Injective Φ₀ := fun x y hxy ↦
    Subtype.ext (hΔ.injective (congrArg Subtype.val hxy))
  let Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K :=
    LinearEquiv.ofBijective Φ₀ ⟨hΦ_inj, LinearMap.injective_iff_surjective.mp hΦ_inj⟩
  have hΦval : ∀ x, (Φ x).1 = Δ x.1 := fun _ ↦ rfl
  obtain ⟨c, a, _, hform⟩ := semrl_squareZero_preserver_sl Φ fun x hx ↦ hsq x hx
  let y : sl (Fin n) K := diagPairSl hn2
  have hΔy : Δ y.1 = c • (a.val * y.1 * (a⁻¹).val) := by
    rcases hform with h1 | h2
    · rw [← hΦval y, h1 y]
    · rw [← hΦval y, h2 y, diagPairSl_transpose hn2]
  have htr_y2_l : ((Δ y.1) ^ 2).trace = 2 := by
    obtain ⟨u, hu⟩ := hpoint y.1
    rw [hu, trace_conj_sq_eq u y.1, diagPairSl_sq_trace hn2]
  have hc_sq : c ^ 2 = 1 := diagPairSl_sq_coeff_sq_eq_one hn2 hΔy htr_y2_l
  have hbpm : ∃ b : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ x : sl (Fin n) K, Δ x.1 = b.val * x.1 * (b⁻¹).val) ∨
        (∀ x : sl (Fin n) K, Δ x.1 = b.val * x.1ᵀ * (b⁻¹).val) := by
    rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
    · refine ⟨a, ?_⟩
      rcases hform with h1 | h2
      · exact Or.inl fun x ↦ by rw [← hΦval x, h1 x, one_smul]
      · exact Or.inr fun x ↦ by rw [← hΦval x, h2 x, one_smul]
    · by_cases hn3 : 3 ≤ n
      · have h01 := fin_zero_ne_one hn2
        have h02 : (0 : Fin n) ≠ (2 : Fin n) :=
          Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 2 < n)])
        have h12 : (1 : Fin n) ≠ (2 : Fin n) :=
          Fin.ne_of_val_ne (by
            simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 2 < n)])
        have hsum3 : ∀ f : Fin n → K, (∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → f i = 0) →
            ∑ i : Fin n, f i = f 0 + f 1 + f 2 := fun f hf ↦ by
          rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 2} : Finset (Fin n)))
            (fun i _ hi ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              exact hf i hi.1 hi.2.1 hi.2.2),
            Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
            Finset.sum_singleton, add_assoc]
        let dw : Fin n → K :=
          fun i ↦ if i = 0 then 2 else if i = 1 then -1 else if i = 2 then -1 else 0
        have hdw_sum : ∑ i : Fin n, dw i = 0 := by
          rw [hsum3 dw fun i h0 h1 h2 ↦ by simp [dw, h0, h1, h2]]
          simp [dw, h01.symm, h02.symm, h12.symm]
          ring
        let w : sl (Fin n) K :=
          ⟨Matrix.diagonal dw, by rw [mem_sl_iff, Matrix.trace_diagonal]; exact hdw_sum⟩
        have hw_cube_tr : (w.1 ^ 3).trace = 6 := by
          rw [show w.1 ^ 3 = Matrix.diagonal (dw ^ 3) from Matrix.diagonal_pow dw 3,
            Matrix.trace_diagonal, hsum3 _ fun i h0 h1 h2 ↦ by simp [dw, h0, h1, h2]]
          simp [dw, h01.symm, h02.symm, h12.symm]
          norm_num
        have hΔw : Δ w.1 = -(a.val * w.1 * (a⁻¹).val) := by
          rcases hform with h1 | h2
          · rw [← hΦval w, h1 w, neg_one_smul]
          · rw [← hΦval w, h2 w, Matrix.diagonal_transpose dw, neg_one_smul]
        have htr_w3_l : ((Δ w.1) ^ 3).trace = 6 := by
          obtain ⟨u, hu⟩ := hpoint w.1
          rw [hu, trace_conj_cube_eq u w.1, hw_cube_tr]
        have htr_w3_r : ((Δ w.1) ^ 3).trace = (-6 : K) := by
          have hneg3 : ∀ M : Matrix (Fin n) (Fin n) K, (-M) ^ 3 = -(M ^ 3) := fun M ↦ by
            simp [pow_three]
          rw [hΔw, hneg3, Matrix.trace_neg, trace_conj_cube_eq a w.1, hw_cube_tr]
        have h12' : (12 : K) = 0 := by linear_combination htr_w3_l.symm.trans htr_w3_r
        norm_num at h12'
      · have hn_eq : n = 2 := by omega
        subst hn_eq
        let J : Matrix (Fin 2) (Fin 2) K :=
          Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
        have hJJ : J * (-J) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
        have hJ'J : (-J) * J = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
        let j : Matrix.GeneralLinearGroup (Fin 2) K := ⟨J, -J, hJJ, hJ'J⟩
        have hj_conj : ∀ x : sl (Fin 2) K, j.val * x.1 * (j⁻¹).val = -x.1ᵀ := by
          intro x
          have htr := mem_sl_iff.mp x.2
          simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at htr
          have h11 : x.1 1 1 = -x.1 0 0 := eq_neg_of_add_eq_zero_right htr
          have hjval : j.val = J := rfl
          have hjinv : (j⁻¹).val = -J := rfl
          rw [hjval, hjinv]
          ext r c
          fin_cases r <;> fin_cases c <;> simp [J, Matrix.mul_apply, h11]
        have hj_conj_t : ∀ x : sl (Fin 2) K, j.val * x.1ᵀ * (j⁻¹).val = -x.1 := by
          intro x
          have h := hj_conj ⟨x.1ᵀ, transpose_mem_sl x⟩
          rwa [Matrix.transpose_transpose] at h
        refine ⟨a * j, ?_⟩
        rcases hform with h1 | h2
        · refine Or.inr fun x ↦ ?_
          rw [← hΦval x, h1 x, neg_one_smul, Units.val_mul, mul_inv_rev, Units.val_mul,
            show -(a.val * x.1 * (a⁻¹).val) = a.val * (-x.1) * (a⁻¹).val by
              rw [Matrix.mul_neg, Matrix.neg_mul],
            ← hj_conj_t x]
          simp only [Matrix.mul_assoc]
        · refine Or.inl fun x ↦ ?_
          rw [← hΦval x, h2 x, neg_one_smul, Units.val_mul, mul_inv_rev, Units.val_mul,
            show -(a.val * x.1ᵀ * (a⁻¹).val) = a.val * (-x.1ᵀ) * (a⁻¹).val by
              rw [Matrix.mul_neg, Matrix.neg_mul],
            ← hj_conj x]
          simp only [Matrix.mul_assoc]
  have hn_cast : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  let splitSl : Matrix (Fin n) (Fin n) K → sl (Fin n) K := fun M ↦
    ⟨M - ((n : K)⁻¹ * M.trace) • 1, by
      rw [mem_sl_iff, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, mul_right_comm, inv_mul_cancel₀ hn_cast, one_mul, sub_self]⟩
  have hM_split : ∀ M, M = ((n : K)⁻¹ * M.trace) • 1 + (splitSl M).1 := fun M ↦ by
    simp [splitSl]
  obtain ⟨b, hconj | hconjt⟩ := hbpm
  · refine ⟨b, Or.inl fun M ↦ ?_⟩
    conv_lhs => rw [hM_split M, map_add, map_smul, hΔ1, hconj (splitSl M)]
    conv_rhs => rw [hM_split M]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  · refine ⟨b, Or.inr fun M ↦ ?_⟩
    conv_lhs => rw [hM_split M, map_add, map_smul, hΔ1, hconjt (splitSl M)]
    conv_rhs => rw [hM_split M]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- Every local associative automorphism of `Matrix (Fin n) (Fin n) K` over an algebraically
closed field of characteristic zero is either conjugation or transpose-conjugation by an
invertible matrix, and conversely. -/
theorem localAssocAut_matrix_iff_exists_gl (n : ℕ) {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (Δ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) :
    IsLocalAssocAut Δ ↔
      ∃ a : Matrix.GeneralLinearGroup (Fin n) K,
        (∀ x, Δ x = a.val * x * (a⁻¹).val) ∨ (∀ x, Δ x = a.val * xᵀ * (a⁻¹).val) := by
  refine ⟨gl_conj_or_conj_transpose_of_localAssocAut Δ, ?_⟩
  rintro ⟨a, h1 | h2⟩
  · exact isLocalAssocAut_iff.mpr fun x ↦ ⟨conjMatrixAlgEquiv a, h1 x⟩
  · rw [isLocalAssocAut_iff]
    intro x
    obtain ⟨g, hg⟩ := exists_gl_conj_eq_transpose x
    refine ⟨conjMatrixAlgEquiv (a * g), ?_⟩
    rw [h2 x, ← hg, conjMatrixAlgEquiv_apply, Units.val_mul, mul_inv_rev, Units.val_mul]
    simp only [Matrix.mul_assoc]

/-- Every local associative automorphism of `Matrix (Fin n) (Fin n) K` over an algebraically
closed field of characteristic zero is either an algebra automorphism or an algebra
anti-automorphism, and conversely. -/
theorem localAssocAut_matrix_iff (n : ℕ) {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (Δ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) :
    IsLocalAssocAut Δ ↔
      (∃ φ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K, φ.toLinearMap = Δ) ∨
        IsAssocAntiAut Δ := by
  rw [localAssocAut_matrix_iff_exists_gl]
  constructor
  · rintro ⟨a, h1 | h2⟩
    · exact Or.inl ⟨conjMatrixAlgEquiv a, LinearMap.ext fun x ↦ (h1 x).symm⟩
    · refine Or.inr (isAssocAntiAut_iff.mpr ⟨?_, ?_⟩)
      · have hcomp : Δ = (conjMatrixAlgEquiv a).toLinearMap.comp
            (transposeLinearMap (Fin n) K) := LinearMap.ext fun x ↦ by
          simp [h2 x, conjMatrixAlgEquiv_apply]
        rw [hcomp]
        exact (conjMatrixAlgEquiv a).bijective.comp
          (isAssocAntiAut_transposeLinearMap (Fin n) K).bijective
      · intro x y
        rw [h2 (x * y), h2 y, h2 x, Matrix.transpose_mul, ← gl_conj_mul]
  · rintro (⟨φ, hφ⟩ | hanti)
    · by_cases hn0 : n = 0
      · subst hn0
        exact ⟨1, Or.inl fun x ↦ Subsingleton.elim _ _⟩
      · have : NeZero n := ⟨hn0⟩
        obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K φ
        exact ⟨u, Or.inl fun x ↦ ((LinearMap.congr_fun hφ x).symm).trans (hu x)⟩
    · have htrans := isAssocAntiAut_transposeLinearMap (Fin n) K
      let ψ : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
        AlgEquiv.ofBijective
          { toFun := fun x ↦ Δ (transposeLinearMap (Fin n) K x)
            map_one' := by rw [transposeLinearMap_apply, Matrix.transpose_one, hanti.map_one]
            map_mul' := fun x y ↦ by
              simp only [transposeLinearMap_apply, Matrix.transpose_mul, hanti.map_mul]
            map_zero' := by rw [transposeLinearMap_apply, Matrix.transpose_zero, map_zero]
            map_add' := fun x y ↦ by simp only [map_add]
            commutes' := fun r ↦ by
              rw [transposeLinearMap_apply, Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul,
                Matrix.transpose_one, map_smul, hanti.map_one] }
          (hanti.bijective.comp htrans.bijective)
      by_cases hn0 : n = 0
      · subst hn0
        exact ⟨1, Or.inl fun x ↦ Subsingleton.elim _ _⟩
      · have : NeZero n := ⟨hn0⟩
        obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv K ψ
        refine ⟨u, Or.inr fun x ↦ ?_⟩
        have hx : Δ x = ψ xᵀ := by
          change Δ x = Δ (transposeLinearMap (Fin n) K xᵀ)
          rw [transposeLinearMap_apply, Matrix.transpose_transpose]
        exact hx.trans (hu xᵀ)

end LocalAssocMatrix

/-! ### 3. Square-zero preservers and Lie automorphisms of `sl` -/

section SquareZeroAndLieAuts

/-- Characterization of bijective linear square-zero preservers on `sl ι K`. -/
theorem squareZeroPreserver_sl_iff {ι K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [Fintype ι] [DecidableEq ι] (Φ : sl ι K ≃ₗ[K] sl ι K) :
    (∀ x : sl ι K, x.1 ^ 2 = 0 → (Φ x).1 ^ 2 = 0) ↔
      ∃ (c : K) (a : Matrix.GeneralLinearGroup ι K), c ≠ 0 ∧
        ((∀ x : sl ι K, (Φ x).1 = c • (a.val * x.1 * (a⁻¹).val)) ∨
          (∀ x : sl ι K, (Φ x).1 = c • (a.val * x.1ᵀ * (a⁻¹).val))) := by
  refine ⟨semrl_squareZero_preserver_sl Φ, ?_⟩
  rintro ⟨c, a, _, h1 | h2⟩ x hx
  · rw [h1 x]
    exact squareZeroPreserver_of_conj hx
  · rw [h2 x]
    exact squareZeroPreserver_of_conj_transpose hx

private theorem sl_lie_triple_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (x y : sl ι R) :
    ⁅x, ⁅x, ⁅x, y⁆⁆⁆.1 =
      x.1 ^ 3 * y.1 - (3 : R) • (x.1 ^ 2 * y.1 * x.1) +
        (3 : R) • (x.1 * y.1 * x.1 ^ 2) - y.1 * x.1 ^ 3 := by
  have h3 : ∀ M : Matrix ι ι R, (3 : R) • M = M + M + M := fun M ↦ by
    rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [sl_bracket, sl_bracket, sl_bracket, h3, h3, pow_three, pow_two]
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

private theorem mul_single_mul_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B : Matrix ι ι R) (a b i j : ι) :
    (A * Matrix.single a b (1 : R) * B) i j = A i a * B b j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ a))
  · intro w _ hw; simp [Ne.symm hw]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ b))

private theorem sl_sq_eq_zero_of_forall_lie_triple_eq_zero {n : ℕ} {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] (x : sl (Fin n) K)
    (h : ∀ y : sl (Fin n) K, ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = 0) :
    x.1 ^ 2 = 0 := by
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix x.1
  obtain ⟨P, hP⟩ := Matrix.isSimilar_iff.mp hsim
  let J_sl : sl (Fin n) K := conjSlLieEquiv P x
  let J : Matrix (Fin n) (Fin n) K := Matrix.jordanNormalMatrix r μ hsum
  have hJ_val : J_sl.1 = J := by
    rw [val_conjSlLieEquiv]
    exact hP
  have hJ_triple : ∀ Z : sl (Fin n) K, ⁅J_sl, ⁅J_sl, ⁅J_sl, Z⁆⁆⁆ = 0 := by
    intro Z
    have hy := congrArg (conjSlLieEquiv P) (h ((conjSlLieEquiv P).symm Z))
    simp only [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero] at hy
    exact hy
  let e : (Σ k : Fin p, Fin (r k)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  have hμ_eq : ∀ k₁ k₂ : Fin p, μ k₁ = μ k₂ := by
    intro k₁ k₂
    by_contra hne_μ
    have hk : k₁ ≠ k₂ := fun heq ↦ hne_μ (congrArg μ heq)
    let i₀ : Fin (r k₁) := ⟨0, hr k₁⟩
    let j₀ : Fin (r k₂) := ⟨r k₂ - 1, Nat.sub_lt (hr k₂) zero_lt_one⟩
    let a : Fin n := e ⟨k₁, i₀⟩
    let b : Fin n := e ⟨k₂, j₀⟩
    have hab : a ≠ b := by
      intro hab_eq
      exact hk (congrArg Sigma.fst (e.injective hab_eq))
    let Z : sl (Fin n) K := single a b hab (1 : K)
    have hJZ_left : J * Z.1 = (μ k₁) • Z.1 := by
      ext u v
      conv_lhs => rw [val_single, ← Matrix.mul_one (J * Matrix.single a b (1 : K))]
      rw [mul_single_mul_apply, Matrix.one_apply, Matrix.smul_apply, val_single,
        Matrix.single_apply, smul_eq_mul]
      obtain ⟨⟨k, i⟩, rfl⟩ := e.surjective u
      by_cases hkk₁ : k = k₁
      · subst hkk₁
        have hsame := Matrix.jordanNormalMatrix_apply_same r μ hsum k i i₀
        change J (e ⟨k, i⟩) a = _ at hsame
        rw [hsame, Matrix.upperJordanBlock_apply]
        by_cases hii₀ : i = i₀
        · subst hii₀
          rw [show (if i₀ = i₀ then μ k else _) = μ k from
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          by_cases hbv : b = v
          · subst hbv; simp [show a = e ⟨k, i₀⟩ from rfl]
          · simp [hbv]
        · have ha_ne : a ≠ e ⟨k, i⟩ := fun h_eq ↦
            hii₀ (eq_of_heq (Sigma.ext_iff.mp (e.injective h_eq)).2).symm
          have hsup : ¬ ((i₀ : ℕ) = (i : ℕ) + 1) := by simp [i₀]
          simp [hii₀, hsup, ha_ne]
      · have hdiff := Matrix.jordanNormalMatrix_apply_ne r μ hsum hkk₁ i i₀
        change J (e ⟨k, i⟩) a = 0 at hdiff
        have ha_ne : a ≠ e ⟨k, i⟩ := fun h_eq ↦
          hkk₁ (Sigma.ext_iff.mp (e.injective h_eq)).1.symm
        simp [hdiff, ha_ne]
    have hJZ_right : Z.1 * J = (μ k₂) • Z.1 := by
      ext u v
      conv_lhs => rw [val_single, ← Matrix.one_mul (Matrix.single a b (1 : K))]
      rw [mul_single_mul_apply, Matrix.one_apply, Matrix.smul_apply, val_single,
        Matrix.single_apply, smul_eq_mul]
      obtain ⟨⟨k, j⟩, rfl⟩ := e.surjective v
      by_cases hkk₂ : k = k₂
      · subst hkk₂
        have hsame := Matrix.jordanNormalMatrix_apply_same r μ hsum k j₀ j
        change J b (e ⟨k, j⟩) = _ at hsame
        rw [hsame, Matrix.upperJordanBlock_apply]
        by_cases hj₀j : j₀ = j
        · subst hj₀j
          rw [show (if j₀ = j₀ then μ k else _) = μ k from
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          by_cases hua : a = u
          · subst hua; simp [show b = e ⟨k, j₀⟩ from rfl]
          · simp [hua, Ne.symm hua]
        · have hb_ne : b ≠ e ⟨k, j⟩ := fun h_eq ↦
            hj₀j (eq_of_heq (Sigma.ext_iff.mp (e.injective h_eq)).2)
          have hsup : ¬ ((j : ℕ) = (j₀ : ℕ) + 1) := by
            have hjlt : (j : ℕ) < r k := j.isLt
            have hrpos : 0 < r k := hr k
            simp only [j₀]
            omega
          simp [hj₀j, hsup, hb_ne]
      · have hdiff := Matrix.jordanNormalMatrix_apply_ne r μ hsum (Ne.symm hkk₂) j₀ j
        change J b (e ⟨k, j⟩) = 0 at hdiff
        have hb_ne : b ≠ e ⟨k, j⟩ := fun h_eq ↦
          hkk₂ (Sigma.ext_iff.mp (e.injective h_eq)).1.symm
        simp [hdiff, hb_ne]
    have hbr : ⁅J_sl, Z⁆ = (μ k₁ - μ k₂) • Z := by
      apply Subtype.ext
      rw [sl_bracket, SetLike.val_smul, hJ_val, hJZ_left, hJZ_right, sub_smul]
    have hbr3 : ⁅J_sl, ⁅J_sl, ⁅J_sl, Z⁆⁆⁆ = (μ k₁ - μ k₂) ^ 3 • Z := by
      rw [hbr, lie_smul, hbr, smul_smul, lie_smul, hbr, smul_smul]
      congr 1
      ring
    rw [hJ_triple Z] at hbr3
    have hab_entry := congrArg (fun M : sl (Fin n) K ↦ M.1 a b) hbr3
    have h0 : (0 : K) = (μ k₁ - μ k₂) ^ 3 := by
      simpa [Z, SetLike.val_smul, val_single] using hab_entry
    exact pow_ne_zero 3 (sub_ne_zero.mpr hne_μ) h0.symm
  have hμ_zero : ∀ k : Fin p, μ k = 0 := by
    intro k
    have hp : 0 < p := Nat.pos_of_ne_zero (fun hp0 ↦ by subst hp0; exact k.elim0)
    let k₀ : Fin p := ⟨0, hp⟩
    have hconst : ∀ m : Fin p, μ m = μ k₀ := fun m ↦ hμ_eq m k₀
    have htr_J : J.trace = (n : K) * μ k₀ := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [← e.sum_comp, Fintype.sum_sigma]
      have hterm : ∀ (m : Fin p) (i : Fin (r m)), J (e ⟨m, i⟩) (e ⟨m, i⟩) = μ k₀ := by
        intro m i
        have hsame := Matrix.jordanNormalMatrix_apply_same r μ hsum m i i
        change J (e ⟨m, i⟩) (e ⟨m, i⟩) = _ at hsame
        rw [hsame, Matrix.upperJordanBlock_apply_diag, hconst m]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
        ← Nat.cast_sum, hsum]
    have htr0 : J.trace = 0 := by rw [← hJ_val]; exact mem_sl_iff.mp J_sl.2
    have hn_pos : 0 < n := by
      rw [← hsum]
      exact Finset.sum_pos (fun m _ ↦ hr m) ⟨k₀, Finset.mem_univ k₀⟩
    have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
    rw [hconst k, (mul_eq_zero.mp (htr_J.symm.trans htr0)).resolve_left hn_ne]
  have hJ_sigma : J =
      Matrix.sigmaBlockDiag r hsum (fun m ↦ Matrix.upperJordanBlock (r m) (0 : K)) := by
    rw [show J = Matrix.jordanNormalMatrix r μ hsum from rfl, Matrix.jordanNormalMatrix_def]
    congr 1
    ext m
    rw [hμ_zero m]
  have hr_le : ∀ k : Fin p, r k ≤ 2 := by
    intro k
    by_contra hk_gt
    have hk3 : 3 ≤ r k := by omega
    let i₀ : Fin (r k) := ⟨0, by omega⟩
    let i₁ : Fin (r k) := ⟨1, by omega⟩
    let i₂ : Fin (r k) := ⟨2, by omega⟩
    let a : Fin n := e ⟨k, i₂⟩
    let b : Fin n := e ⟨k, i₀⟩
    let i : Fin n := e ⟨k, i₀⟩
    let j : Fin n := e ⟨k, i₁⟩
    have hi₀₂ : i₀ ≠ i₂ := Fin.ne_of_val_ne (by simp [i₀, i₂])
    have hab : a ≠ b := fun h_eq ↦
      hi₀₂.symm (eq_of_heq (Sigma.ext_iff.mp (e.injective h_eq)).2)
    let Z : sl (Fin n) K := single a b hab (1 : K)
    have h0 := congrArg (fun M : sl (Fin n) K ↦ M.1 i j) (hJ_triple Z)
    rw [ZeroMemClass.coe_zero, Matrix.zero_apply, sl_lie_triple_apply, hJ_val] at h0
    have hJ_pow_entry : ∀ (m : ℕ) (u v : Fin (r k)),
        (J ^ m) (e ⟨k, u⟩) (e ⟨k, v⟩) =
          ((Matrix.upperJordanBlock (r k) (0 : K)) ^ m) u v := by
      intro m u v
      rw [hJ_sigma, ← Matrix.sigmaBlockDiag_pow]
      exact Matrix.sigmaBlockDiag_apply_same r hsum
        (fun l ↦ (Matrix.upperJordanBlock (r l) (0 : K)) ^ m) k u v
    have hJ3 : (J ^ 3) i a = 0 := by
      rw [show i = e ⟨k, i₀⟩ from rfl, show a = e ⟨k, i₂⟩ from rfl, hJ_pow_entry 3 i₀ i₂,
        Matrix.upperJordanBlock_pow_apply]
      simp [i₀, i₂]
    have hJ2 : (J ^ 2) i a = 1 := by
      rw [show i = e ⟨k, i₀⟩ from rfl, show a = e ⟨k, i₂⟩ from rfl, hJ_pow_entry 2 i₀ i₂,
        Matrix.upperJordanBlock_pow_apply]
      simp [i₀, i₂]
    have hJ1_bj : J b j = 1 := by
      rw [show b = e ⟨k, i₀⟩ from rfl, show j = e ⟨k, i₁⟩ from rfl, ← pow_one J,
        hJ_pow_entry 1 i₀ i₁, pow_one, Matrix.upperJordanBlock_apply]
      simp [i₀, i₁]
    have hJ1_ia : J i a = 0 := by
      rw [show i = e ⟨k, i₀⟩ from rfl, show a = e ⟨k, i₂⟩ from rfl, ← pow_one J,
        hJ_pow_entry 1 i₀ i₂, pow_one, Matrix.upperJordanBlock_apply]
      simp [i₀, i₂]
    have h1_ia : (1 : Matrix (Fin n) (Fin n) K) i a = 0 :=
      Matrix.one_apply_ne fun h_eq ↦
        hi₀₂ (eq_of_heq (Sigma.ext_iff.mp (e.injective h_eq)).2)
    have hval0 : (J ^ 3 * Z.1) i j = 0 := by
      rw [← Matrix.mul_one (J ^ 3 * Z.1), val_single,
        mul_single_mul_apply (J ^ 3) 1 a b i j, hJ3, zero_mul]
    have hval1 : (J ^ 2 * Z.1 * J) i j = 1 := by
      rw [val_single, mul_single_mul_apply (J ^ 2) J a b i j, hJ2, hJ1_bj, mul_one]
    have hval2 : (J * Z.1 * J ^ 2) i j = 0 := by
      rw [val_single, mul_single_mul_apply J (J ^ 2) a b i j, hJ1_ia, zero_mul]
    have hval3 : (Z.1 * J ^ 3) i j = 0 := by
      rw [← Matrix.one_mul Z.1, val_single,
        mul_single_mul_apply 1 (J ^ 3) a b i j, h1_ia, zero_mul]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hval0, hval1,
      hval2, hval3, mul_one, mul_zero, sub_zero, zero_sub, add_zero] at h0
    exact absurd (neg_eq_zero.mp h0) (by norm_num)
  have hJ_sq : J ^ 2 = 0 := by
    rw [hJ_sigma, ← Matrix.sigmaBlockDiag_pow]
    have hblock0 : (fun m : Fin p ↦ (Matrix.upperJordanBlock (r m) (0 : K)) ^ 2) = 0 := by
      ext m u v
      rw [Matrix.upperJordanBlock_pow_apply]
      split_ifs with huv
      · have hle2 : r m ≤ 2 := hr_le m
        have hu_lt : (u : ℕ) < r m := u.isLt
        have hv_lt : (v : ℕ) < r m := v.isLt
        have hpos : 2 - ((v : ℕ) - u) ≠ 0 := by omega
        simp [zero_pow hpos]
      · rfl
    rw [hblock0, Matrix.sigmaBlockDiag_zero]
  have hJx : (P⁻¹).val * J * ((P⁻¹)⁻¹).val = x.1 := by
    rw [inv_inv, show J = P.val * x.1 * (P⁻¹).val from hP.symm]
    exact gl_inv_conj_conj P x.1
  rw [← hJx, sq, gl_conj_mul P⁻¹ J J, ← sq, hJ_sq, Matrix.mul_zero, Matrix.zero_mul]

/-- Every Lie algebra automorphism of `sl (Fin n) K` over an algebraically closed field of
characteristic zero preserves square-zero matrices. -/
theorem sl_lieEquiv_preserves_squareZero {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) {x : sl (Fin n) K}
    (hx : x.1 ^ 2 = 0) : (φ x).1 ^ 2 = 0 := by
  refine sl_sq_eq_zero_of_forall_lie_triple_eq_zero (φ x) fun y ↦ ?_
  have h3x : ⁅x, ⁅x, ⁅x, φ.symm y⁆⁆⁆ = 0 := by
    apply Subtype.ext
    rw [sl_lie_triple_apply, ZeroMemClass.coe_zero]
    have hx3 : x.1 ^ 3 = 0 := by rw [pow_succ', hx, mul_zero]
    simp [hx, hx3]
  have h3y := congrArg φ h3x
  simpa [LieEquiv.map_lie, LieEquiv.apply_symm_apply] using h3y

/-- Every Lie algebra automorphism of `sl (Fin n) K` over an algebraically closed field of
characteristic zero is either conjugation or negative transpose-conjugation by an invertible
matrix. -/
theorem sl_lieEquiv_classification {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) :
    ∃ a : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ x : sl (Fin n) K, (φ x).1 = a.val * x.1 * (a⁻¹).val) ∨
        (∀ x : sl (Fin n) K, (φ x).1 = -(a.val * x.1ᵀ * (a⁻¹).val)) := by
  by_cases hn : n ≤ 1
  · have hsub : Subsingleton (sl (Fin n) K) :=
      subsingleton_sl_of_card_le_one (by simpa using hn)
    refine ⟨1, Or.inl fun x ↦ ?_⟩
    rw [Subsingleton.elim (φ x) 0, Subsingleton.elim x 0]
    simp
  · have hn2 : 2 ≤ n := by omega
    have : NeZero n := ⟨by omega⟩
    have hsq : ∀ x : sl (Fin n) K, x.1 ^ 2 = 0 → (φ.toLinearEquiv x).1 ^ 2 = 0 :=
      fun x hx ↦ sl_lieEquiv_preserves_squareZero φ hx
    obtain ⟨c, a, hc, hform⟩ := semrl_squareZero_preserver_sl φ.toLinearEquiv hsq
    have h01_ne := fin_zero_ne_one hn2
    let e01 : sl (Fin n) K := single (0 : Fin n) (1 : Fin n) h01_ne (1 : K)
    let e10 : sl (Fin n) K := single (1 : Fin n) (0 : Fin n) h01_ne.symm (1 : K)
    let h01 : sl (Fin n) K := singleSubSingle (0 : Fin n) (1 : Fin n) (1 : K)
    have hbr : ⁅e01, e10⁆ = h01 := sl_lie_single_single_swap_self hn2
    have hh01_ne : h01 ≠ 0 := by
      intro h0
      have h00 := congrArg (fun M : sl (Fin n) K ↦ M.1 0 0) h0
      simp [h01, h01_ne.symm] at h00
    refine ⟨a, ?_⟩
    rcases hform with h1 | h2
    · let ψ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K := φ.trans (conjSlLieEquiv a⁻¹)
      have hψ : ∀ x : sl (Fin n) K, ψ x = c • x := fun x ↦ Subtype.ext (by
        change (conjSlLieEquiv a⁻¹ (φ x)).1 = (c • x).1
        rw [val_conjSlLieEquiv, inv_inv]
        change (a⁻¹).val * (φ.toLinearEquiv x).1 * a.val = c • x.1
        rw [h1 x, Matrix.mul_smul, Matrix.smul_mul, gl_inv_conj_conj])
      have hlie := ψ.map_lie e01 e10
      rw [hψ ⁅e01, e10⁆, hψ e01, hψ e10, smul_lie, lie_smul, smul_smul, hbr] at hlie
      have hcoeff : c = c * c := by
        have hdiff : (c - c * c) • h01 = 0 := by rw [sub_smul, hlie, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hh01_ne)
      have hc1 : c = 1 := mul_right_cancel₀ hc (by simpa using hcoeff.symm)
      exact Or.inl fun x ↦ by have hx := h1 x; rwa [hc1, one_smul] at hx
    · let ψ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K :=
        φ.trans ((conjSlLieEquiv a⁻¹).trans (negTransposeSl (Fin n) K))
      have hψ : ∀ x : sl (Fin n) K, ψ x = (-c) • x := fun x ↦ Subtype.ext (by
        change (negTransposeSl (Fin n) K (conjSlLieEquiv a⁻¹ (φ x))).1 = ((-c) • x).1
        rw [coe_negTransposeSl, val_conjSlLieEquiv, inv_inv]
        change -((a⁻¹).val * (φ.toLinearEquiv x).1 * a.val)ᵀ = (-c) • x.1
        rw [h2 x, Matrix.mul_smul, Matrix.smul_mul, gl_inv_conj_conj, Matrix.transpose_smul,
          Matrix.transpose_transpose, neg_smul])
      have hlie := ψ.map_lie e01 e10
      rw [hψ ⁅e01, e10⁆, hψ e01, hψ e10, smul_lie, lie_smul, smul_smul, hbr, neg_mul_neg] at hlie
      have hcoeff : -c = c * c := by
        have hdiff : (-c - c * c) • h01 = 0 := by rw [sub_smul, hlie, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hh01_ne)
      have hc_neg1 : c = -1 := (mul_right_cancel₀ hc (by simpa using hcoeff)).symm
      exact Or.inr fun x ↦ by have hx := h2 x; rwa [hc_neg1, neg_one_smul] at hx

end SquareZeroAndLieAuts

/-! ### 4. Local Lie automorphisms of `sl (Fin n) K` -/

section LocalLieAuts

/-- A linear endomorphism of `sl (Fin n) K` over an algebraically closed field of characteristic
zero is a local Lie automorphism if and only if it is either conjugation, negative conjugation,
transpose-conjugation, or negative transpose-conjugation by an invertible matrix. -/
theorem isLocalAutomorphism_sl_iff {n : ℕ} {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (Δ : sl (Fin n) K →ₗ[K] sl (Fin n) K) :
    LieEquiv.IsLocalAutomorphism Δ ↔
      ∃ a : Matrix.GeneralLinearGroup (Fin n) K,
        (∀ x : sl (Fin n) K, (Δ x).1 = a.val * x.1 * (a⁻¹).val) ∨
          (∀ x : sl (Fin n) K, (Δ x).1 = -(a.val * x.1 * (a⁻¹).val)) ∨
          (∀ x : sl (Fin n) K, (Δ x).1 = a.val * x.1ᵀ * (a⁻¹).val) ∨
          (∀ x : sl (Fin n) K, (Δ x).1 = -(a.val * x.1ᵀ * (a⁻¹).val)) := by
  constructor
  · intro hΔ
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton (sl (Fin n) K) :=
        subsingleton_sl_of_card_le_one (by simpa using hn)
      refine ⟨1, Or.inl fun x ↦ ?_⟩
      rw [Subsingleton.elim (Δ x) 0, Subsingleton.elim x 0]
      simp
    · have hn2 : 2 ≤ n := by omega
      have : NeZero n := ⟨by omega⟩
      let Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K := LinearEquiv.ofBijective Δ hΔ.bijective
      have hΦval : ∀ x, (Φ x).1 = (Δ x).1 := fun _ ↦ rfl
      have hsq : ∀ x : sl (Fin n) K, x.1 ^ 2 = 0 → (Φ x).1 ^ 2 = 0 := by
        intro x hx
        obtain ⟨φ, hφ⟩ := (LieEquiv.isLocalAutomorphism_iff.mp hΔ) x
        rw [hΦval x, hφ]
        exact sl_lieEquiv_preserves_squareZero φ hx
      obtain ⟨c, a, _, hform⟩ := semrl_squareZero_preserver_sl Φ hsq
      let y : sl (Fin n) K := diagPairSl hn2
      have hΔy : (Δ y).1 = c • (a.val * y.1 * (a⁻¹).val) := by
        rcases hform with h1 | h2
        · rw [← hΦval y, h1 y]
        · rw [← hΦval y, h2 y, diagPairSl_transpose hn2]
      have htr_y2_l : ((Δ y).1 ^ 2).trace = 2 := by
        obtain ⟨φ_y, hφ_y⟩ := (LieEquiv.isLocalAutomorphism_iff.mp hΔ) y
        obtain ⟨a_y, hy1 | hy2⟩ := sl_lieEquiv_classification φ_y
        · rw [show (Δ y).1 = a_y.val * y.1 * (a_y⁻¹).val by rw [hφ_y, hy1 y],
            trace_conj_sq_eq a_y y.1, diagPairSl_sq_trace hn2]
        · rw [show (Δ y).1 = -(a_y.val * y.1 * (a_y⁻¹).val) by
              rw [hφ_y, hy2 y, diagPairSl_transpose hn2],
            neg_sq, trace_conj_sq_eq a_y y.1, diagPairSl_sq_trace hn2]
      have hc_sq : c ^ 2 = 1 := diagPairSl_sq_coeff_sq_eq_one hn2 hΔy htr_y2_l
      refine ⟨a, ?_⟩
      rcases sq_eq_one_iff.mp hc_sq with rfl | rfl
      · rcases hform with h1 | h2
        · exact Or.inl fun x ↦ by rw [← hΦval x, h1 x, one_smul]
        · exact Or.inr (Or.inr (Or.inl fun x ↦ by rw [← hΦval x, h2 x, one_smul]))
      · rcases hform with h1 | h2
        · exact Or.inr (Or.inl fun x ↦ by rw [← hΦval x, h1 x, neg_one_smul])
        · exact Or.inr (Or.inr (Or.inr fun x ↦ by rw [← hΦval x, h2 x, neg_one_smul]))
  · have htrans_loc :
        LieEquiv.IsLocalAutomorphism (transposeSlLinearMap (ι := Fin n) (R := K)) := by
      rw [LieEquiv.isLocalAutomorphism_iff]
      intro x
      obtain ⟨g, hg⟩ := exists_gl_conj_eq_transpose x.1
      refine ⟨conjSlLieEquiv g, Subtype.ext ?_⟩
      rw [val_transposeSlLinearMap, val_conjSlLieEquiv, hg]
    have hneg_loc :
        LieEquiv.IsLocalAutomorphism (-LinearMap.id : sl (Fin n) K →ₗ[K] sl (Fin n) K) := by
      rw [LieEquiv.isLocalAutomorphism_iff]
      intro x
      obtain ⟨g, hg⟩ := exists_gl_conj_eq_transpose x.1
      have h1 : (g⁻¹).valᵀ * g.valᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.transpose_one]
      have h2 : g.valᵀ * (g⁻¹).valᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one]
      let h : Matrix.GeneralLinearGroup (Fin n) K := ⟨(g⁻¹).valᵀ, g.valᵀ, h1, h2⟩
      refine ⟨(negTransposeSl (Fin n) K).trans (conjSlLieEquiv h), Subtype.ext ?_⟩
      change -x.1 = (conjSlLieEquiv h (negTransposeSl (Fin n) K x)).1
      rw [val_conjSlLieEquiv, coe_negTransposeSl, show h.val = (g⁻¹).valᵀ from rfl,
        show (h⁻¹).val = g.valᵀ from rfl, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.transpose_mul,
        ← Matrix.transpose_mul, ← Matrix.mul_assoc, hg, Matrix.transpose_transpose]
    have hΔeq : ∀ (f : sl (Fin n) K →ₗ[K] sl (Fin n) K),
        (∀ x, (Δ x).1 = (f x).1) → Δ = f := fun f hf ↦ LinearMap.ext fun x ↦ Subtype.ext (hf x)
    have hloc (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) (h : ∀ x, (Δ x).1 = (φ x).1) :
        LieEquiv.IsLocalAutomorphism Δ := by
      rw [hΔeq φ.toLinearEquiv.toLinearMap h]
      exact LieEquiv.isLocalAutomorphism_toLinearMap φ
    have hloc_comp (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K)
        {L : sl (Fin n) K →ₗ[K] sl (Fin n) K} (hL : LieEquiv.IsLocalAutomorphism L)
        (h : ∀ x, (Δ x).1 = (φ (L x)).1) : LieEquiv.IsLocalAutomorphism Δ := by
      rw [hΔeq (φ.toLinearEquiv.toLinearMap.comp L) h]
      exact hL.lieEquiv_comp φ
    rintro ⟨a, h1 | h2 | h3 | h4⟩
    · exact hloc (conjSlLieEquiv a) fun x ↦ by rw [h1 x, val_conjSlLieEquiv]
    · exact hloc_comp (conjSlLieEquiv a) hneg_loc fun x ↦ by
        rw [h2 x, LinearMap.neg_apply, LinearMap.id_apply, map_neg, NegMemClass.coe_neg,
          val_conjSlLieEquiv]
    · exact hloc_comp (conjSlLieEquiv a) htrans_loc fun x ↦ by
        rw [h3 x, val_conjSlLieEquiv, val_transposeSlLinearMap]
    · exact hloc ((negTransposeSl (Fin n) K).trans (conjSlLieEquiv a)) fun x ↦ by
        change (Δ x).1 = (conjSlLieEquiv a (negTransposeSl (Fin n) K x)).1
        rw [h4 x, val_conjSlLieEquiv, coe_negTransposeSl, Matrix.mul_neg, Matrix.neg_mul]

/-- A linear endomorphism of `sl (Fin n) K` over an algebraically closed field of characteristic
zero is a local Lie automorphism if and only if it is either a Lie algebra automorphism or a Lie
algebra anti-automorphism. -/
theorem isLocalAutomorphism_sl_iff_lieEquiv_or_isLieAntiAut {n : ℕ} {K : Type*} [Field K]
    [IsAlgClosed K] [CharZero K] (Δ : sl (Fin n) K →ₗ[K] sl (Fin n) K) :
    LieEquiv.IsLocalAutomorphism Δ ↔
      (∃ φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K, φ.toLinearEquiv.toLinearMap = Δ) ∨
        IsLieAntiAut Δ := by
  rw [isLocalAutomorphism_sl_iff]
  constructor
  · rintro ⟨a, h1 | h2 | h3 | h4⟩
    · exact Or.inl ⟨conjSlLieEquiv a, LinearMap.ext fun x ↦ Subtype.ext (by
        change (conjSlLieEquiv a x).1 = (Δ x).1; rw [val_conjSlLieEquiv, h1 x])⟩
    · exact Or.inr (isLieAntiAut_iff_neg_lieEquiv.mpr ⟨conjSlLieEquiv a,
        LinearMap.ext fun x ↦ Subtype.ext (by
          change (conjSlLieEquiv a x).1 = (-Δ x).1
          rw [val_conjSlLieEquiv, NegMemClass.coe_neg, h2 x, neg_neg])⟩)
    · exact Or.inr (isLieAntiAut_iff_neg_lieEquiv.mpr
        ⟨(negTransposeSl (Fin n) K).trans (conjSlLieEquiv a),
          LinearMap.ext fun x ↦ Subtype.ext (by
            change (conjSlLieEquiv a (negTransposeSl (Fin n) K x)).1 = (-Δ x).1
            rw [val_conjSlLieEquiv, coe_negTransposeSl, Matrix.mul_neg, Matrix.neg_mul,
              NegMemClass.coe_neg, h3 x])⟩)
    · exact Or.inl ⟨(negTransposeSl (Fin n) K).trans (conjSlLieEquiv a),
        LinearMap.ext fun x ↦ Subtype.ext (by
          change (conjSlLieEquiv a (negTransposeSl (Fin n) K x)).1 = (Δ x).1
          rw [val_conjSlLieEquiv, coe_negTransposeSl, Matrix.mul_neg, Matrix.neg_mul, h4 x])⟩
  · rintro (⟨φ, hφ⟩ | hanti)
    · have hφx : ∀ x, (Δ x).1 = (φ x).1 := fun x ↦ by
        have hx : φ x = Δ x := LinearMap.congr_fun hφ x; rw [hx]
      obtain ⟨a, h1 | h2⟩ := sl_lieEquiv_classification φ
      · exact ⟨a, Or.inl fun x ↦ (hφx x).trans (h1 x)⟩
      · exact ⟨a, Or.inr (Or.inr (Or.inr fun x ↦ (hφx x).trans (h2 x)))⟩
    · obtain ⟨ψ, hψ⟩ := isLieAntiAut_iff_neg_lieEquiv.mp hanti
      have hψx : ∀ x, (Δ x).1 = -(ψ x).1 := fun x ↦ by
        have hx : ψ x = -Δ x := LinearMap.congr_fun hψ x
        rw [hx, NegMemClass.coe_neg, neg_neg]
      obtain ⟨a, h1 | h2⟩ := sl_lieEquiv_classification ψ
      · exact ⟨a, Or.inr (Or.inl fun x ↦ by rw [hψx x, h1 x])⟩
      · exact ⟨a, Or.inr (Or.inr (Or.inl fun x ↦ by rw [hψx x, h2 x, neg_neg]))⟩

end LocalLieAuts

end Papers.arxiv_1803_03142
