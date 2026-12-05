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
public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_1803_03142.Defs
public import Papers.arxiv_1803_03142.LeibnizModules
public import Papers.arxiv_1803_03142.SpecialLinear

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semidirect Leibniz Automorphism Reductions for `sl (Fin n) K ⋉ V`

Formalization of the §3 automorphism/anti-automorphism and local-automorphism reduction lemmas
for simple right Leibniz algebras `RightLeibnizSemidirect (sl (Fin n) K) V` in Ayupov and
Kudaybergenov, *Local automorphisms on finite-dimensional Lie and Leibniz algebras*
(`arXiv:1803.03142v2`), proved strictly under standard Lean axioms (using the proved Šemrl
square-zero preserver theorem `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl` from
`PaperLib`, transitively via `sl_lieEquiv_classification`):

- `lm0_pos`, `lm0`, `lm0_diagonalCartan`, `lm0_single` (Lemma 3.2)
- `two_le_of_not_isTrivial_sl`, `not_isTrivial_of_leibnizKernel_eq_range_inr`
- `spi_blockV`, `spi` (Lemma 3.3)
- `localBlockV_highestWeight_add_zeroWeight`
- `lm1` (Lemma 3.4)
- `lm2` (Lemma 3.5)
-/

public section

namespace Papers.arxiv_1803_03142

open scoped Matrix

section DiagonalAutomorphisms

open LieAlgebra.SpecialLinear

private theorem gl_inv_diag_of_diag {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (a : Matrix.GeneralLinearGroup ι K) (ha : ∀ i j : ι, i ≠ j → a.val i j = 0) :
    (∀ i j : ι, i ≠ j → (a⁻¹).val i j = 0) ∧
      ∀ i : ι, a.val i i * (a⁻¹).val i i = 1 := by
  have hmul : a.val * (a⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hentry : ∀ i k : ι, a.val i i * (a⁻¹).val i k = (1 : Matrix ι ι K) i k := by
    intro i k
    have h := congrFun (congrFun hmul i) k
    rw [Matrix.mul_apply, Finset.sum_eq_single i
      (fun r _ hri ↦ by rw [ha i r hri.symm, zero_mul]) (by simp)] at h
    exact h
  have hmul_diag : ∀ i : ι, a.val i i * (a⁻¹).val i i = 1 := fun i ↦ by
    simpa using hentry i i
  refine ⟨fun i j hij ↦ ?_, hmul_diag⟩
  have h0 : a.val i i * (a⁻¹).val i j = 0 := by
    simpa [hij] using hentry i j
  have hai : a.val i i ≠ 0 := left_ne_zero_of_mul_eq_one (hmul_diag i)
  exact (mul_eq_zero.mp h0).resolve_left hai

private theorem diag_mul_mul_diag_apply {K ι : Type*} [CommRing K] [Fintype ι]
    {D₁ D₂ : Matrix ι ι K} (hD₁ : ∀ i j : ι, i ≠ j → D₁ i j = 0)
    (hD₂ : ∀ i j : ι, i ≠ j → D₂ i j = 0) (X : Matrix ι ι K) (r c : ι) :
    (D₁ * X * D₂) r c = D₁ r r * X r c * D₂ c c := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single c
    (fun k _ hkc ↦ by rw [hD₂ k c hkc, mul_zero]) (by simp)]
  rw [Matrix.mul_apply, Finset.sum_eq_single r
    (fun m _ hmr ↦ by rw [hD₁ r m hmr.symm, zero_mul]) (by simp)]

private theorem lm0_pos_of_conj {K : Type*} [Field K] {n : ℕ}
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) (hφ : φ h₀ = h₀)
    (a : Matrix.GeneralLinearGroup (Fin n) K)
    (hconj : ∀ x : sl (Fin n) K, (φ x).1 = a.val * x.1 * (a⁻¹).val) :
    (∀ i j : Fin n, i ≠ j → a.val i j = 0) ∧
      (∀ x : sl (Fin n) K, (φ x).1 = a.val * x.1 * (a⁻¹).val) ∧
      (∀ h ∈ diagonalCartan (Fin n) K, φ h = h) ∧
      ∀ (i j : Fin n) (hij : i ≠ j),
        ∃ c : K, c ≠ 0 ∧ φ (single i j hij (1 : K)) = c • single i j hij (1 : K) := by
  have hcomm : a.val * h₀.1 = h₀.1 * a.val := by
    have ha : a.val * h₀.1 * (a⁻¹).val = h₀.1 := by
      rw [← hconj h₀, hφ]
    calc
      a.val * h₀.1 = (a.val * h₀.1) * ((a⁻¹).val * a.val) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      _ = (a.val * h₀.1 * (a⁻¹).val) * a.val := by simp only [Matrix.mul_assoc]
      _ = h₀.1 * a.val := by rw [ha]
  have hh0_diag : h₀.1 = Matrix.diagonal fun k : Fin n ↦ h₀.1 k k := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, mem_diagonalCartan_iff_apply.mp hh₀.mem_diagonalCartan r c hrc]
  have ha_diag : ∀ i j : Fin n, i ≠ j → a.val i j = 0 := by
    intro i j hij
    have hmul := congrFun (congrFun hcomm i) j
    rw [hh0_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at hmul
    have hdiff : (h₀.1 i i - h₀.1 j j) * a.val i j = 0 := by
      linear_combination -hmul
    exact (mul_eq_zero.mp hdiff).resolve_left (hh₀.diag_sub_ne_zero hij)
  obtain ⟨hainv_diag, ha_inv_mul⟩ := gl_inv_diag_of_diag a ha_diag
  refine ⟨ha_diag, hconj, ?_, ?_⟩
  · intro h hh
    apply Subtype.ext
    ext r c
    rw [hconj h, diag_mul_mul_diag_apply ha_diag hainv_diag h.1 r c]
    by_cases hrc : r = c
    · subst hrc
      rw [mul_right_comm, ha_inv_mul r, one_mul]
    · rw [mem_diagonalCartan_iff_apply.mp hh r c hrc, mul_zero, zero_mul]
  · intro i j hij
    refine ⟨a.val i i * (a⁻¹).val j j, ?_, ?_⟩
    · exact mul_ne_zero (left_ne_zero_of_mul_eq_one (ha_inv_mul i))
        (right_ne_zero_of_mul_eq_one (ha_inv_mul j))
    · apply Subtype.ext
      ext r c
      rw [hconj (single i j hij 1), diag_mul_mul_diag_apply ha_diag hainv_diag _ r c,
        SetLike.val_smul, val_single, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      by_cases hrc : i = r ∧ j = c
      · rcases hrc with ⟨rfl, rfl⟩
        simp
      · simp [hrc]

private theorem false_of_conj_neg_transpose {K : Type*} [Field K] {n : ℕ}
    (hn : 3 ≤ n) {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (a : Matrix.GeneralLinearGroup (Fin n) K)
    (hconj : -(a.val * h₀.1ᵀ * (a⁻¹).val) = h₀.1) : False := by
  let d : Fin n → K := fun k ↦ h₀.1 k k
  have hh0_diag : h₀.1 = Matrix.diagonal d := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp [d]
    · simp [hrc, mem_diagonalCartan_iff_apply.mp hh₀.mem_diagonalCartan r c hrc]
  have h0t : h₀.1ᵀ = h₀.1 := by rw [hh0_diag, Matrix.diagonal_transpose]
  have hsim : a.val * h₀.1 * (a⁻¹).val = Matrix.diagonal (-d) := by
    have hneg : a.val * h₀.1 * (a⁻¹).val = -h₀.1 := by
      calc
        a.val * h₀.1 * (a⁻¹).val = -(-(a.val * h₀.1ᵀ * (a⁻¹).val)) := by rw [h0t, neg_neg]
        _ = -h₀.1 := by rw [hconj]
    rw [hneg, hh0_diag]
    ext r c
    by_cases hrc : r = c <;> simp [hrc]
  have hchar : (Matrix.diagonal (-d)).charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hsim, ← hh0_diag, Matrix.charpoly_mul_comm]
    have hinv : (a⁻¹).val * (a.val * h₀.1) = h₀.1 := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [hinv]
  rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hchar
  have hpi_ex : ∀ j : Fin n, ∃ i : Fin n, d i = -d j := by
    intro j
    have hev := congrArg (Polynomial.eval (-d j)) hchar
    rw [Polynomial.eval_prod, Polynomial.eval_prod] at hev
    have hlhs : (∏ i : Fin n, (Polynomial.X - Polynomial.C ((-d) i)).eval (-d j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hlhs, eq_comm, Finset.prod_eq_zero_iff] at hev
    rcases hev with ⟨i, _, hi⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
    exact ⟨i, hi.symm⟩
  choose π hpi using hpi_ex
  have hpi_eq : ∀ {x y : Fin n}, x ≠ y → π x = y := by
    intro x y hxy
    have hdiff : d x - d y = d (π y) - d (π x) := by rw [hpi y, hpi x]; ring
    have hne_pi : π y ≠ π x := by
      intro heq
      have h0 : d x - d y = 0 := by rw [hdiff, heq, sub_self]
      exact hh₀.diag_sub_ne_zero hxy h0
    by_contra hne
    have hpair : (x, y) ≠ (π y, π x) := fun hp ↦ hne (congrArg Prod.snd hp).symm
    exact hh₀.diag_sub_ne hxy hne_pi hpair hdiff
  have h01 : π ⟨0, by omega⟩ = ⟨1, by omega⟩ := hpi_eq (by simp [Fin.ext_iff])
  have h02 : π ⟨0, by omega⟩ = ⟨2, by omega⟩ := hpi_eq (by simp [Fin.ext_iff])
  have h12 : (1 : ℕ) = 2 := congrArg Fin.val (h01.symm.trans h02)
  omega

/-- **Positive case of Lemma 3.2**: any Lie automorphism of `sl (Fin n) K` (`2 ≤ n`) fixing a
strongly regular element `h₀` is conjugation by an invertible diagonal matrix, fixes
`diagonalCartan (Fin n) K` pointwise, and scales every root vector `single i j hij 1`. -/
theorem lm0_pos {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) (hφ : φ h₀ = h₀) :
    ∃ a : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ i j : Fin n, i ≠ j → a.val i j = 0) ∧
      (∀ x : sl (Fin n) K, (φ x).1 = a.val * x.1 * (a⁻¹).val) ∧
      (∀ h ∈ diagonalCartan (Fin n) K, φ h = h) ∧
      ∀ (i j : Fin n) (hij : i ≠ j),
        ∃ c : K, c ≠ 0 ∧ φ (single i j hij (1 : K)) = c • single i j hij (1 : K) := by
  obtain ⟨a, hconj | hconjt⟩ := sl_lieEquiv_classification φ
  · exact ⟨a, lm0_pos_of_conj hh₀ φ hφ a hconj⟩
  · by_cases hn3 : 3 ≤ n
    · exfalso
      have h0 : -(a.val * h₀.1ᵀ * (a⁻¹).val) = h₀.1 := by
        rw [← hconjt h₀, hφ]
      exact false_of_conj_neg_transpose hn3 hh₀ a h0
    · have hn2 : n = 2 := by omega
      subst hn2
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
        change J * x.1 * (-J) = -x.1ᵀ
        ext r c
        fin_cases r <;> fin_cases c <;> simp [J, Matrix.mul_apply, h11]
      refine ⟨a * j, lm0_pos_of_conj hh₀ φ hφ (a * j) fun x ↦ ?_⟩
      rw [hconjt x, Units.val_mul, mul_inv_rev, Units.val_mul]
      calc
        -(a.val * x.1ᵀ * (a⁻¹).val) = a.val * (-x.1ᵀ) * (a⁻¹).val := by
          rw [Matrix.mul_neg, Matrix.neg_mul]
        _ = a.val * (j.val * x.1 * (j⁻¹).val) * (a⁻¹).val := by rw [hj_conj x]
        _ = a.val * j.val * x.1 * ((j⁻¹).val * (a⁻¹).val) := by
          simp only [Matrix.mul_assoc]

/-- **Lemma 3.2**: any Lie automorphism of `sl (Fin n) K` (`2 ≤ n`) sending a strongly regular
element `h₀` to `-h₀` is negative transpose-conjugation by an invertible diagonal matrix. -/
theorem lm0 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 2 ≤ n)
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) (hφ : φ h₀ = -h₀) :
    ∃ a : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ i j : Fin n, i ≠ j → a.val i j = 0) ∧
      ∀ x : sl (Fin n) K, (φ x).1 = -(a.val * x.1ᵀ * (a⁻¹).val) := by
  let ψ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K := φ.trans (negTransposeSl (Fin n) K)
  have hψ : ψ h₀ = h₀ := by
    apply Subtype.ext
    change (negTransposeSl (Fin n) K (φ h₀)).1 = h₀.1
    rw [hφ, coe_negTransposeSl, NegMemClass.coe_neg, Matrix.transpose_neg, neg_neg]
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · rw [Matrix.transpose_apply,
        mem_diagonalCartan_iff_apply.mp hh₀.mem_diagonalCartan c r (Ne.symm hrc),
        mem_diagonalCartan_iff_apply.mp hh₀.mem_diagonalCartan r c hrc]
  obtain ⟨b, hb_diag, hb_conj, _, _⟩ := lm0_pos hn hh₀ ψ hψ
  obtain ⟨hbinv_diag, _⟩ := gl_inv_diag_of_diag b hb_diag
  refine ⟨b⁻¹, hbinv_diag, fun x ↦ ?_⟩
  have h1 : -(φ x).1ᵀ = b.val * x.1 * (b⁻¹).val := by
    have hx := hb_conj x
    change (negTransposeSl (Fin n) K (φ x)).1 = _ at hx
    rwa [coe_negTransposeSl] at hx
  have h2 : (φ x).1ᵀ = -(b.val * x.1 * (b⁻¹).val) := neg_eq_iff_eq_neg.mp h1
  have h3 := congrArg Matrix.transpose h2
  rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_mul] at h3
  have hdiagT : ∀ M : Matrix (Fin n) (Fin n) K, (∀ i j, i ≠ j → M i j = 0) → Mᵀ = M :=
    fun M hM ↦ Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; rfl
      · rw [Matrix.transpose_apply, hM j i (Ne.symm hij), hM i j hij]
  rw [hdiagT b.val hb_diag, hdiagT (b⁻¹).val hbinv_diag] at h3
  simpa [inv_inv, Matrix.mul_assoc] using h3

/-- Under the hypotheses of `lm0`, `φ` negates every element of `diagonalCartan (Fin n) K`. -/
theorem lm0_diagonalCartan {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) (hφ : φ h₀ = -h₀) :
    ∀ h ∈ diagonalCartan (Fin n) K, φ h = -h := by
  obtain ⟨a, ha_diag, hconj⟩ := lm0 hn hh₀ φ hφ
  obtain ⟨hainv_diag, ha_inv_mul⟩ := gl_inv_diag_of_diag a ha_diag
  intro h hh
  apply Subtype.ext
  ext r c
  rw [NegMemClass.coe_neg, Matrix.neg_apply, hconj h, Matrix.neg_apply,
    diag_mul_mul_diag_apply ha_diag hainv_diag h.1ᵀ r c, Matrix.transpose_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [mul_right_comm, ha_inv_mul r, one_mul]
  · rw [mem_diagonalCartan_iff_apply.mp hh c r (Ne.symm hrc),
      mem_diagonalCartan_iff_apply.mp hh r c hrc, mul_zero, zero_mul, neg_zero]

/-- Under the hypotheses of `lm0`, `φ` sends each root vector `single i j hij 1` to a nonzero
scalar multiple of `single j i hij.symm 1`. -/
theorem lm0_single {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (φ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) (hφ : φ h₀ = -h₀)
    (i j : Fin n) (hij : i ≠ j) :
    ∃ c : K, c ≠ 0 ∧ φ (single i j hij (1 : K)) = c • single j i hij.symm (1 : K) := by
  obtain ⟨a, ha_diag, hconj⟩ := lm0 hn hh₀ φ hφ
  obtain ⟨hainv_diag, ha_inv_mul⟩ := gl_inv_diag_of_diag a ha_diag
  refine ⟨-(a.val j j * (a⁻¹).val i i), ?_, ?_⟩
  · exact neg_ne_zero.mpr (mul_ne_zero (left_ne_zero_of_mul_eq_one (ha_inv_mul j))
      (right_ne_zero_of_mul_eq_one (ha_inv_mul i)))
  · apply Subtype.ext
    ext r c
    rw [hconj (single i j hij 1), Matrix.neg_apply,
      diag_mul_mul_diag_apply ha_diag hainv_diag _ r c, Matrix.transpose_apply,
      SetLike.val_smul, val_single, Matrix.smul_apply, smul_eq_mul, val_single,
      Matrix.single_apply, Matrix.single_apply]
    by_cases hrc : j = r ∧ i = c
    · rcases hrc with ⟨rfl, rfl⟩
      simp
    · have hrc' : ¬ (i = c ∧ j = r) := fun ⟨h1, h2⟩ ↦ hrc ⟨h2, h1⟩
      simp [hrc, hrc']

end DiagonalAutomorphisms

section SemidirectReductions

open LieAlgebra.SpecialLinear RightLeibnizSemidirect

/-- Any nontrivial `sl (Fin n) K`-module forces `2 ≤ n`. -/
theorem two_le_of_not_isTrivial_sl {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [LieRingModule (sl (Fin n) K) V]
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V) : 2 ≤ n := by
  by_contra hlt
  have hle : n ≤ 1 := by omega
  have hsub : Subsingleton (sl (Fin n) K) :=
    subsingleton_sl_of_card_le_one (by simpa using hle)
  apply hnt
  refine ⟨fun X v ↦ ?_⟩
  rw [Subsingleton.elim X 0, zero_lie]

/-- On an irreducible `sl (Fin n) K`-module `V`, having Leibniz kernel equal to `range (inr K)`
forces the module action to be nontrivial. -/
theorem not_isTrivial_of_leibnizKernel_eq_range_inr {K : Type*} [CommRing K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V))) :
    ¬ LieModule.IsTrivial (sl (Fin n) K) V := by
  intro htriv
  have hntV : Nontrivial V := LieModule.nontrivial_of_isIrreducible K (sl (Fin n) K) V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hbot : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      ⊥ := by
    rw [RightLeibnizAlgebra.leibnizKernel_eq_bot_iff]
    exact fun x ↦ by ext <;> simp [htriv.trivial]
  have hmem : inr K (G := sl (Fin n) K) v ∈
      RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) :=
    hker ▸ ⟨v, rfl⟩
  rw [hbot] at hmem
  exact hv (by simpa using congrArg snd hmem)

/-- **Lemma 3.3 (module block)**: if an automorphism `Φ` of `sl (Fin n) K ⋉ V` fixes a strongly
regular element `h₀` modulo `range (inr K)`, then `blockV hker Φ` scales any highest weight vector
`y` by a nonzero scalar. -/
theorem spi_blockV {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V))
    (hΦ : blockS hker Φ h₀ = h₀)
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0) :
    ∃ c : K, c ≠ 0 ∧ blockV hker Φ y = c • y := by
  have hnt := not_isTrivial_of_leibnizKernel_eq_range_inr hker
  have hn : 2 ≤ n := two_le_of_not_isTrivial_sl hnt
  obtain ⟨_, _, _, _, hsingle⟩ := lm0_pos hn hh₀ (blockS hker Φ) hΦ
  let w := blockV hker Φ y
  have hw_ne : w ≠ 0 := fun h0 ↦ hy_ne ((blockV hker Φ).injective (by simpa [w] using h0))
  have hw_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), w⁆ = 0 := by
    intro i j hij
    obtain ⟨c, hc, hce⟩ := hsingle i j hij.ne
    have hbr : c • ⁅single i j hij.ne (1 : K), w⁆ = 0 := by
      calc
        c • ⁅single i j hij.ne (1 : K), w⁆
          = ⁅c • single i j hij.ne (1 : K), w⁆ := (smul_lie _ _ _).symm
        _ = ⁅blockS hker Φ (single i j hij.ne (1 : K)), blockV hker Φ y⁆ := by rw [← hce]
        _ = blockV hker Φ ⁅single i j hij.ne (1 : K), y⁆ := (blockV_lie hker Φ _ _).symm
        _ = 0 := by rw [hy_up i j hij, map_zero]
    exact (smul_eq_zero.mp hbr).resolve_left hc
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (highestWeight_annihilator_eq_span hy_ne hy_diag hy_up hw_up)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hw_ne (by rw [← hc, hc0, zero_smul])
  exact ⟨c, hc_ne, hc.symm⟩

/-- **Lemma 3.3**: if `Φ` is an automorphism of `sl (Fin n) K ⋉ V` with `blockS hker Φ h₀ = h₀`
for a strongly regular element `h₀`, then `Φ` scales `inr K y` by a nonzero scalar for any highest
weight vector `y`. -/
theorem spi {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀)
    (Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V))
    (hΦ : blockS hker Φ h₀ = h₀)
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0) :
    ∃ c : K, c ≠ 0 ∧ Φ (inr K y) = inr K (c • y) := by
  obtain ⟨c, hc, heq⟩ := spi_blockV hker hh₀ Φ hΦ hy_ne hy_diag hy_up
  refine ⟨c, hc, ?_⟩
  rw [apply_inr_eq_block hker Φ y, heq]

/-- If a local automorphism `Δ` of `sl (Fin n) K ⋉ V` fixes a strongly regular element `h₀` modulo
`range (inr K)` (`localBlockS Δ h₀ = h₀`), then `localBlockV Δ` sends any highest weight vector
`y` to `c • y + y₀` with `c ≠ 0` and `y₀` of weight `0`. -/
theorem localBlockV_highestWeight_add_zeroWeight {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    {h₀ : sl (Fin n) K} (hh₀ : IsStronglyRegular h₀) (hΔh0 : localBlockS Δ h₀ = h₀)
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0) :
    ∃ (c : K) (y₀ : V), c ≠ 0 ∧
      (∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y₀⁆ = 0) ∧
      localBlockV Δ y = c • y + y₀ := by
  have hn : 2 ≤ n := two_le_of_not_isTrivial_sl hnt
  obtain ⟨Φ₀, hΦ₀⟩ := hΔ (inl K h₀)
  have hΦ₀_h0 : blockS hker Φ₀ h₀ = h₀ := by
    rw [blockS_apply, ← hΦ₀, ← localBlockS_apply, hΔh0]
  obtain ⟨Φ, hΦ⟩ := hΔ (inl K h₀ + inr K y)
  have hsplit : inl K (V := V) h₀ + inr K (G := sl (Fin n) K) y = ⟨h₀, y⟩ := by
    ext <;> simp
  rw [hsplit] at hΦ
  have hΔ_eq := hΦ.trans (apply_mk_eq_block hker Φ h₀ y)
  rw [localBlock_apply_mk hker hΔ h₀ y] at hΔ_eq
  have hΦ_h0 : blockS hker Φ h₀ = h₀ := by
    have hfst : localBlockS Δ h₀ = blockS hker Φ h₀ := congrArg fst hΔ_eq
    exact hfst.symm.trans hΔh0
  have hSV0 : localBlockSV Δ h₀ = blockSV Φ₀ h₀ := by
    rw [localBlockSV_apply, blockSV_apply, hΦ₀]
  have hsnd_eq : blockSV Φ₀ h₀ + localBlockV Δ y = blockSV Φ h₀ + blockV hker Φ y := by
    have hsnd : localBlockSV Δ h₀ + localBlockV Δ y = blockSV Φ h₀ + blockV hker Φ y :=
      congrArg snd hΔ_eq
    rwa [hSV0] at hsnd
  have h_zero_wt : ∀ (Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V)),
      blockS hker Ψ h₀ = h₀ →
      ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), blockSV Ψ h₀⁆ = 0 := by
    intro Ψ hΨ h
    obtain ⟨_, _, _, hfix, _⟩ := lm0_pos hn hh₀ (blockS hker Ψ) hΨ
    have hbr := blockSV_lie hker Ψ h.1 h₀
    rw [hfix h.1 h.2, lie_eq_zero_of_mem_diagonalCartan h.2 hh₀.mem_diagonalCartan,
      map_zero] at hbr
    exact hbr.symm
  obtain ⟨c, hc, hΦy⟩ := spi_blockV hker hh₀ Φ hΦ_h0 hy_ne hy_diag hy_up
  refine ⟨c, blockSV Φ h₀ - blockSV Φ₀ h₀, hc, fun h ↦ ?_, ?_⟩
  · rw [lie_sub, h_zero_wt Φ hΦ_h0 h, h_zero_wt Φ₀ hΦ₀_h0 h, sub_self]
  · have hloc : localBlockV Δ y = blockV hker Φ y + (blockSV Φ h₀ - blockSV Φ₀ h₀) := by
      calc
        localBlockV Δ y = blockSV Φ₀ h₀ + localBlockV Δ y - blockSV Φ₀ h₀ := by abel
        _ = blockSV Φ h₀ + blockV hker Φ y - blockSV Φ₀ h₀ := by rw [hsnd_eq]
        _ = blockV hker Φ y + (blockSV Φ h₀ - blockSV Φ₀ h₀) := by abel
    rwa [hΦy] at hloc

private theorem lie_localBlockS_localBlockSV_eq_zero {K : Type*} [Field K]
    {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (x : sl (Fin n) K) :
    ⁅localBlockS Δ x, localBlockSV Δ x⁆ = 0 := by
  obtain ⟨Φ, hΦ⟩ := hΔ (inl K x)
  have h0 : ⁅Δ (inl K x), Δ (inl K x)⁆ = 0 := by
    rw [hΦ, ← RightLeibnizEquiv.map_lie, inl_lie, lie_self, map_zero, map_zero]
  have hsnd := congrArg snd h0
  rw [localBlock_apply_inl] at hsnd
  simpa using hsnd

private theorem eq_zero_of_add_eq_zero_of_diagonalCartan_weight
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V]
    {u₁ u₂ : V} {ν₁ ν₂ : diagonalCartan (Fin n) K →ₗ[K] K}
    (hsum : u₁ + u₂ = 0)
    (hw₁ : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), u₁⁆ = ν₁ h • u₁)
    (hw₂ : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), u₂⁆ = ν₂ h • u₂)
    (hne : ν₁ ≠ ν₂) : u₁ = 0 := by
  have hex : ∃ h : diagonalCartan (Fin n) K, ν₁ h ≠ ν₂ h := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  obtain ⟨h, hh⟩ := hex
  have h0 : ⁅(h : sl (Fin n) K), u₁ + u₂⁆ - ν₂ h • (u₁ + u₂) = 0 := by
    rw [hsum, lie_zero, smul_zero, sub_zero]
  rw [lie_add, hw₁ h, hw₂ h, smul_add, add_sub_add_comm, sub_self, add_zero, ← sub_smul] at h0
  exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hh)

private theorem lm1_aux {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hS : ∀ x : sl (Fin n) K, (localBlockS Δ x).1 = x.1ᵀ) :
    ¬ RightLeibnizAlgebra.IsLocalAutomorphism K (RightLeibnizSemidirect (sl (Fin n) K) V) Δ := by
  intro hΔ
  have hn : 2 ≤ n := two_le_of_not_isTrivial_sl hnt
  have hΔh0 : localBlockS Δ (stronglyRegularElement n K) = stronglyRegularElement n K := by
    apply Subtype.ext
    rw [hS, stronglyRegularElement_val, Matrix.diagonal_transpose]
  obtain ⟨μ, y, hy_ne, hy_diag, hy_up⟩ := exists_highestWeightVector (K := K) (n := n) (V := V)
  have hμ_ne : μ ≠ 0 := highestWeight_ne_zero hnt hy_ne hy_diag hy_up
  obtain ⟨c, y₀, hc, hy₀, hΔy⟩ :=
    localBlockV_highestWeight_add_zeroWeight hker hnt hΔ
      (stronglyRegularElement_isStronglyRegular n K) hΔh0 hy_ne hy_diag hy_up
  have hy_lo : ∀ (i j : Fin n) (hij : i < j), ⁅single j i hij.ne.symm (1 : K), y⁆ = 0 := by
    intro i j hij
    let ePos := single i j hij.ne (1 : K)
    let eNeg := single j i hij.ne.symm (1 : K)
    have hSe : localBlockS Δ ePos = eNeg := by
      apply Subtype.ext
      rw [hS]
      simp [ePos, eNeg, val_single]
    let w₀ : RightLeibnizSemidirect (sl (Fin n) K) V := ⟨ePos, y⟩
    have hzz : ⁅w₀, w₀⁆ = 0 := by
      ext <;> simp [w₀, ePos, hy_up i j hij]
    obtain ⟨Φ, hΦ⟩ := hΔ w₀
    have hΔzz : ⁅Δ w₀, Δ w₀⁆ = 0 := by
      rw [hΦ, ← RightLeibnizEquiv.map_lie, hzz, map_zero]
    have hsnd : (⁅Δ ⟨ePos, y⟩, Δ ⟨ePos, y⟩⁆ : RightLeibnizSemidirect (sl (Fin n) K) V).snd =
        (0 : RightLeibnizSemidirect (sl (Fin n) K) V).snd := congrArg snd hΔzz
    rw [localBlock_apply_mk hker hΔ ePos y, hSe, hΔy, bracket_snd, zero_snd, neg_eq_zero,
      lie_add, lie_add, show ⁅eNeg, localBlockSV Δ ePos⁆ = 0 by
        simpa [hSe] using lie_localBlockS_localBlockSV_eq_zero hΔ ePos,
      zero_add, lie_smul] at hsnd
    have hw₁ : ∀ h : diagonalCartan (Fin n) K,
        ⁅(h : sl (Fin n) K), c • ⁅eNeg, y⁆⁆ = (μ + rootWeight (R := K) j i) h •
          (c • ⁅eNeg, y⁆) := fun h ↦ by
      rw [lie_smul, leibniz_lie, lie_single_of_mem_diagonalCartan h.2 hij.ne.symm 1, smul_lie,
        hy_diag h, lie_smul, ← add_smul, smul_comm c]
      congr 1
      simp only [LinearMap.add_apply, rootWeight_apply]
      ring
    have hw₂ : ∀ h : diagonalCartan (Fin n) K,
        ⁅(h : sl (Fin n) K), ⁅eNeg, y₀⁆⁆ = rootWeight (R := K) j i h • ⁅eNeg, y₀⁆ := fun h ↦ by
      rw [leibniz_lie, lie_single_of_mem_diagonalCartan h.2 hij.ne.symm 1, smul_lie, hy₀ h,
        lie_zero, add_zero, rootWeight_apply]
    have hne : μ + rootWeight (R := K) j i ≠ rootWeight (R := K) j i := by
      intro heq
      exact hμ_ne (add_eq_right.mp heq)
    have hcu := eq_zero_of_add_eq_zero_of_diagonalCartan_weight hsnd hw₁ hw₂ hne
    exact (smul_eq_zero.mp hcu).resolve_left hc
  let i₀ : Fin n := ⟨0, by omega⟩
  have hy_sub : ∀ (j : Fin n) (hj : i₀ < j),
      ⁅singleSubSingle i₀ j (1 : K), y⁆ = 0 := by
    intro j hj
    have hbr : singleSubSingle i₀ j (1 : K) =
        ⁅single i₀ j hj.ne (1 : K), single j i₀ hj.ne.symm (1 : K)⁆ := by
      apply Subtype.ext; ext a b
      rw [lie_single_right_apply]
      simp only [val_single, val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
        true_and, and_true, mul_one, one_mul]
      by_cases ha0 : i₀ = a <;> by_cases hb0 : i₀ = b <;>
        by_cases haj : j = a <;> by_cases hbj : j = b <;>
        simp [ha0, hb0, haj, hbj]
    rw [hbr, lie_lie, hy_up i₀ j hj, hy_lo i₀ j hj, lie_zero, lie_zero, sub_self]
  have hy_diag0 : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = 0 := by
    intro h
    have hsum : h.1 = ∑ j : Fin n, (-h.1.1 j j) • singleSubSingle i₀ j (1 : K) := by
      apply Subtype.ext
      ext a b
      have hval_sum : ∀ (s : Finset (Fin n)) (f : Fin n → sl (Fin n) K),
          (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := fun s f ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih => simp [Finset.sum_insert hx, ih]
      rw [hval_sum, Matrix.sum_apply]
      simp only [SetLike.val_smul, val_singleSubSingle, Matrix.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.single_apply]
      by_cases hab : a = b
      · subst hab
        have hdiag_pick : ∑ j : Fin n, (-h.1.1 j j) * (if j = a then (1 : K) else 0) =
            -h.1.1 a a := by
          rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj]) (by simp)]
          simp
        by_cases ha0 : a = i₀
        · subst ha0
          have htr : ∑ j : Fin n, h.1.1 j j = 0 := mem_sl_iff.mp h.1.2
          simp only [↓reduceIte, and_self, mul_sub, mul_one, Finset.sum_sub_distrib]
          rw [Finset.sum_neg_distrib, htr, neg_zero, zero_sub, hdiag_pick, neg_neg]
        · simp only [Ne.symm ha0, and_self, ↓reduceIte, zero_sub, mul_neg]
          rw [Finset.sum_neg_distrib, hdiag_pick, neg_neg]
      · rw [mem_diagonalCartan_iff_apply.mp h.2 a b hab]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h1 : ¬ (i₀ = a ∧ i₀ = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
        have h2 : ¬ (j = a ∧ j = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
        simp [h1, h2]
    have hsum_lie : ∀ (s : Finset (Fin n)) (f : Fin n → sl (Fin n) K),
        ⁅∑ j ∈ s, f j, y⁆ = ∑ j ∈ s, ⁅f j, y⁆ := fun s f ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, add_lie, ih]
    rw [hsum, hsum_lie]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_lie]
    by_cases hj0 : j = i₀
    · subst hj0
      have hss0 : singleSubSingle i₀ i₀ (1 : K) = 0 := by apply Subtype.ext; simp
      rw [hss0, zero_lie, smul_zero]
    · have hjpos : i₀ < j := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦ hj0 (Fin.ext h0))
      rw [hy_sub j hjpos, smul_zero]
  exact hy_ne (eq_zero_of_forall_diagonalCartan_of_forall_upper_lie_eq_zero hnt hy_diag0 hy_up)

/-- **Lemma 3.4**: on a simple right Leibniz algebra `sl (Fin n) K ⋉ V`, no local automorphism
can induce matrix transposition `x ↦ xᵀ` on the `sl (Fin n) K` factor. -/
theorem lm1 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hsimp : IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin n) K) V))
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hS : ∀ x : sl (Fin n) K, (localBlockS Δ x).1 = x.1ᵀ) :
    ¬ RightLeibnizAlgebra.IsLocalAutomorphism K (RightLeibnizSemidirect (sl (Fin n) K) V) Δ :=
  @lm1_aux K _ _ _ n V _ _ _ _ _ hsimp.isIrreducible_rightLeibnizSemidirect
    hsimp.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
    hsimp.not_isTrivial_rightLeibnizSemidirect Δ hS

private theorem lm2_aux {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hS : localBlockS Δ = -LinearMap.id) :
    ¬ RightLeibnizAlgebra.IsLocalAutomorphism K (RightLeibnizSemidirect (sl (Fin n) K) V) Δ := by
  intro hΔ
  have hn : 2 ≤ n := two_le_of_not_isTrivial_sl hnt
  obtain ⟨μ, y, hy_ne, hy_diag, hy_up⟩ := exists_highestWeightVector (K := K) (n := n) (V := V)
  have hμ_ne : μ ≠ 0 := highestWeight_ne_zero hnt hy_ne hy_diag hy_up
  let h₀ := stronglyRegularElement n K
  obtain ⟨Φ₀, hΦ₀⟩ := hΔ (inl K h₀)
  have hΦ₀_h0 : blockS hker Φ₀ h₀ = -h₀ := by
    rw [blockS_apply, ← hΦ₀, ← localBlockS_apply, hS, LinearMap.neg_apply, LinearMap.id_apply]
  obtain ⟨Φ, hΦ⟩ := hΔ (inl K h₀ + inr K y)
  have hsplit : inl K (V := V) h₀ + inr K (G := sl (Fin n) K) y = ⟨h₀, y⟩ := by
    ext <;> simp
  rw [hsplit] at hΦ
  have hΔ_eq := hΦ.trans (apply_mk_eq_block hker Φ h₀ y)
  rw [localBlock_apply_mk hker hΔ h₀ y, hS, LinearMap.neg_apply, LinearMap.id_apply] at hΔ_eq
  have hΦ_h0 : blockS hker Φ h₀ = -h₀ := (congrArg fst hΔ_eq).symm
  have hSV0 : localBlockSV Δ h₀ = blockSV Φ₀ h₀ := by rw [localBlockSV_apply, blockSV_apply, hΦ₀]
  have hsnd_eq : blockSV Φ₀ h₀ + localBlockV Δ y = blockSV Φ h₀ + blockV hker Φ y := by
    have hsnd : localBlockSV Δ h₀ + localBlockV Δ y = blockSV Φ h₀ + blockV hker Φ y :=
      congrArg snd hΔ_eq
    rwa [hSV0] at hsnd
  have h_zero_wt : ∀ (Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V)),
      blockS hker Ψ h₀ = -h₀ →
      ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), blockSV Ψ h₀⁆ = 0 := by
    intro Ψ hΨ h
    have hneg := lm0_diagonalCartan hn (stronglyRegularElement_isStronglyRegular n K)
      (blockS hker Ψ) hΨ h.1 h.2
    have hbr := blockSV_lie hker Ψ h.1 h₀
    rw [hneg, lie_eq_zero_of_mem_diagonalCartan h.2
      (stronglyRegularElement_mem_diagonalCartan n K), map_zero, neg_lie] at hbr
    exact neg_eq_zero.mp hbr.symm
  let z := blockV hker Φ y
  let y₀ := blockSV Φ h₀ - blockSV Φ₀ h₀
  have hz_ne : z ≠ 0 := fun h0 ↦ hy_ne ((blockV hker Φ).injective (by simpa [z] using h0))
  have hz_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), z⁆ = (-μ h) • z := by
    intro h
    have hneg := lm0_diagonalCartan hn (stronglyRegularElement_isStronglyRegular n K)
      (blockS hker Φ) hΦ_h0 h.1 h.2
    have hbr := blockV_lie hker Φ h.1 y
    rw [hneg, neg_lie, hy_diag h, map_smul] at hbr
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp hbr.symm
  have hy₀_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y₀⁆ = 0 := fun h ↦ by
    rw [lie_sub, h_zero_wt Φ hΦ_h0 h, h_zero_wt Φ₀ hΦ₀_h0 h, sub_self]
  have hloc : localBlockV Δ y = z + y₀ := by
    calc
      localBlockV Δ y = blockSV Φ₀ h₀ + localBlockV Δ y - blockSV Φ₀ h₀ := by abel
      _ = blockSV Φ h₀ + z - blockSV Φ₀ h₀ := by rw [hsnd_eq]
      _ = z + y₀ := by dsimp only [y₀]; abel
  have hz_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), z⁆ = 0 := by
    intro i j hij
    let ePos := single i j hij.ne (1 : K)
    have hSe : localBlockS Δ ePos = -ePos := by rw [hS, LinearMap.neg_apply, LinearMap.id_apply]
    let w₀ : RightLeibnizSemidirect (sl (Fin n) K) V := ⟨ePos, y⟩
    have hzz : ⁅w₀, w₀⁆ = 0 := by ext <;> simp [w₀, ePos, hy_up i j hij]
    obtain ⟨Φe, hΦe⟩ := hΔ w₀
    have hΔzz : ⁅Δ w₀, Δ w₀⁆ = 0 := by rw [hΦe, ← RightLeibnizEquiv.map_lie, hzz, map_zero]
    have hsnd : (⁅Δ ⟨ePos, y⟩, Δ ⟨ePos, y⟩⁆ : RightLeibnizSemidirect (sl (Fin n) K) V).snd =
        (0 : RightLeibnizSemidirect (sl (Fin n) K) V).snd := congrArg snd hΔzz
    rw [localBlock_apply_mk hker hΔ ePos y, hSe, hloc, bracket_snd, zero_snd, neg_eq_zero,
      lie_add, lie_add, show ⁅-ePos, localBlockSV Δ ePos⁆ = 0 by
        simpa [hSe] using lie_localBlockS_localBlockSV_eq_zero hΔ ePos,
      zero_add, neg_lie, neg_lie, ← neg_add, neg_eq_zero] at hsnd
    have hw₁ : ∀ h : diagonalCartan (Fin n) K,
        ⁅(h : sl (Fin n) K), ⁅ePos, z⁆⁆ = (-μ + rootWeight (R := K) i j) h • ⁅ePos, z⁆ :=
      fun h ↦ by
        rw [leibniz_lie, lie_single_of_mem_diagonalCartan h.2 hij.ne 1, smul_lie, hz_diag h,
          lie_smul, ← add_smul]
        congr 1
        simp only [LinearMap.add_apply, LinearMap.neg_apply, rootWeight_apply]
        ring
    have hw₂ : ∀ h : diagonalCartan (Fin n) K,
        ⁅(h : sl (Fin n) K), ⁅ePos, y₀⁆⁆ = rootWeight (R := K) i j h • ⁅ePos, y₀⁆ := fun h ↦ by
      rw [leibniz_lie, lie_single_of_mem_diagonalCartan h.2 hij.ne 1, smul_lie, hy₀_diag h,
        lie_zero, add_zero, rootWeight_apply]
    have hne : -μ + rootWeight (R := K) i j ≠ rootWeight (R := K) i j :=
      fun heq ↦ hμ_ne (neg_eq_zero.mp (add_eq_right.mp heq))
    exact eq_zero_of_add_eq_zero_of_diagonalCartan_weight hsnd hw₁ hw₂ hne
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (highestWeight_annihilator_eq_span hy_ne hy_diag hy_up hz_up)
  apply hμ_ne
  ext h
  have h1 : (-μ h) • z = (μ h) • z := by
    calc
      (-μ h) • z = ⁅(h : sl (Fin n) K), z⁆ := (hz_diag h).symm
      _ = ⁅(h : sl (Fin n) K), c • y⁆ := by rw [← hc]
      _ = c • ⁅(h : sl (Fin n) K), y⁆ := lie_smul _ _ _
      _ = c • (μ h • y) := by rw [hy_diag h]
      _ = (μ h) • z := by rw [smul_comm, hc]
  have h2 : (-μ h - μ h) • z = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : -μ h - μ h = 0 := (smul_eq_zero.mp h2).resolve_right hz_ne
  have h4 : (2 : K) * μ h = 0 := by linear_combination -h3
  exact (mul_eq_zero.mp h4).resolve_left two_ne_zero

/-- **Lemma 3.5**: on a simple right Leibniz algebra `sl (Fin n) K ⋉ V`, no local automorphism
can act as `-id` on the `sl (Fin n) K` factor. -/
theorem lm2 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hsimp : IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin n) K) V))
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hS : localBlockS Δ = -LinearMap.id) :
    ¬ RightLeibnizAlgebra.IsLocalAutomorphism K (RightLeibnizSemidirect (sl (Fin n) K) V) Δ :=
  @lm2_aux K _ _ _ n V _ _ _ _ _ hsimp.isIrreducible_rightLeibnizSemidirect
    hsimp.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
    hsimp.not_isTrivial_rightLeibnizSemidirect Δ hS

end SemidirectReductions

end Papers.arxiv_1803_03142
