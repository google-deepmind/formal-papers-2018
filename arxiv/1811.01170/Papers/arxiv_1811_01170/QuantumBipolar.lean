module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01170.WeakQuantumTopology

import Mathlib.Analysis.LocallyConvex.Polar
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Effros–Webster Bipolar Theorem for Quantum Sets (Section 2.1)

Formalization of the Effros–Webster bipolar theorem (`\label{BiT}`) for absolutely matrix convex
quantum sets in dual pairs `(V, W)` from Section 2.1 (`\label{subsecDD}`) of Anar Dosi's paper
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking
maps* (`arXiv:1811.01170`).

## Main declarations

* `Papers.«arxiv-1811.01170».BiT`: Effros–Webster bipolar theorem `(B^{⊙})^{⊙} = B⁻` for
  absolutely matrix convex quantum sets `B` having at least one nonempty matrix level.

## Source correspondence

* `main.tex`, Section 2.1 (lines 363–392): `\label{BiT}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder Matrix MatrixOrder Topology Papers.arxiv_1811_01170

noncomputable section

/-- Every continuous linear functional on `Matrix (Fin n) (Fin n) (WeakBilin pair)` is given by
`scalarMatrixPairing pair n n · w` for some `w : Matrix (Fin n) (Fin n) W`. -/
private lemma exists_matrix_eq_of_continuous_weak {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {n : ℕ}
    (f : Matrix (Fin n) (Fin n) (WeakBilin pair) →L[ℂ] ℂ) :
    ∃ w : Matrix (Fin n) (Fin n) W,
      ∀ v : Matrix (Fin n) (Fin n) V, f v = scalarMatrixPairing pair n n v w := by
  have hcomp : ∀ i j : Fin n, ∃ w_ij : W, ∀ x : V,
      f (Matrix.single i j (x : WeakBilin pair)) = pair x w_ij := by
    intro i j
    let ιL : WeakBilin pair →ₗ[ℂ] Matrix (Fin n) (Fin n) (WeakBilin pair) :=
      { toFun := fun x ↦ Matrix.single i j x
        map_add' := fun x y ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [h]
        map_smul' := fun c x ↦ by ext a b; by_cases h : i = a ∧ j = b <;> simp [h] }
    let ι : WeakBilin pair →L[ℂ] Matrix (Fin n) (Fin n) (WeakBilin pair) :=
      { toLinearMap := ιL
        cont := continuous_pi fun a ↦ continuous_pi fun b ↦ by
          by_cases h : i = a ∧ j = b
          · rcases h with ⟨rfl, rfl⟩
            exact continuous_id.congr fun x ↦ by simp [ιL]
          · exact continuous_const.congr fun x ↦ by
              change (0 : WeakBilin pair) = Matrix.single i j x a b
              simp [h] }
    let g : StrongDual ℂ (WeakBilin pair) := f.comp ι
    obtain ⟨w_ij, hw_ij⟩ := LinearMap.dualEmbedding_surjective pair g
    refine ⟨w_ij, fun x ↦ ?_⟩
    have hval := congrArg (fun φ : StrongDual ℂ (WeakBilin pair) ↦ φ (x : WeakBilin pair)) hw_ij
    change pair x w_ij = f (Matrix.single i j (x : WeakBilin pair)) at hval
    exact hval.symm
  choose w hw using hcomp
  refine ⟨Matrix.of w, fun v ↦ ?_⟩
  let v' : Matrix (Fin n) (Fin n) (WeakBilin pair) := v
  have hv : v' = ∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (v' i j) :=
    Matrix.matrix_eq_sum_single v'
  change f v' = scalarMatrixPairing pair n n v (Matrix.of w)
  have hmap : f v' = ∑ i : Fin n, ∑ j : Fin n, f (Matrix.single i j (v' i j)) := by
    calc f v' = f (∑ i : Fin n, ∑ j : Fin n, Matrix.single i j (v' i j)) := congrArg f hv
      _ = ∑ i : Fin n, f (∑ j : Fin n, Matrix.single i j (v' i j)) := map_sum f _ Finset.univ
      _ = ∑ i : Fin n, ∑ j : Fin n, f (Matrix.single i j (v' i j)) :=
          Finset.sum_congr rfl fun i _ ↦ map_sum f _ Finset.univ
  rw [hmap]
  simp only [scalarMatrixPairing_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hw i j (v i j)

/-- Real submodule of Hermitian `n × n` complex matrices. -/
private def hermSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A : Matrix (Fin n) (Fin n) ℂ | A.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' ha hb := ha.add hb
  smul_mem' c A hA := by
    change ((c : ℂ) • A).IsHermitian
    exact hA.smul (Complex.conj_ofReal c)

private lemma continuous_l2OpNorm (n : ℕ) :
    Continuous (Matrix.l2OpNorm : Matrix (Fin n) (Fin n) ℂ → ℝ) := by
  let p : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { toFun := Matrix.l2OpNorm
      map_zero' := Matrix.l2OpNorm_zero
      add_le' := Matrix.l2OpNorm_add_le
      neg' := Matrix.l2OpNorm_neg
      smul' := Matrix.l2OpNorm_smul }
  have hle : ∀ A : Matrix (Fin n) (Fin n) ℂ, p A ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ := by
    intro A
    change Matrix.l2OpNorm A ≤ _
    rw [Matrix.l2OpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun ξ ↦ ?_
    let T := Matrix.toEuclideanRectCLM A
    have h1 : ∀ i : Fin n, ‖(T ξ).ofLp i‖ ≤ (∑ j : Fin n, ‖A i j‖) * ‖ξ‖ := fun i ↦ by
      change ‖∑ j : Fin n, A i j * ξ.ofLp j‖ ≤ _
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul]
      have hξj : ‖ξ.ofLp j‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
      exact mul_le_mul_of_nonneg_left hξj (norm_nonneg _)
    have h2 : ‖T ξ‖ ≤ ∑ i : Fin n, ‖(T ξ).ofLp i‖ := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    refine h2.trans ((Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq ?_)
    rw [← Finset.sum_mul]
  have hsum_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦
      ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) := by
    fun_prop
  refine p.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro ε hε
  have h0 : (∑ i : Fin n, ∑ j : Fin n, ‖(0 : Matrix (Fin n) (Fin n) ℂ) i j‖) = 0 := by simp
  refine ((hsum_cont.tendsto 0).eventually (Metric.ball_mem_nhds _ hε)).mono fun A hA ↦ ?_
  rw [h0, dist_zero_right] at hA
  rw [dist_zero_right, Real.norm_of_nonneg (apply_nonneg p A)]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnonneg] at hA
  exact (hle A).trans_lt hA

private def hermSym {n : ℕ} (i j : Fin n) : hermSubmodule n :=
  ⟨Matrix.single i j 1 + Matrix.single j i 1, by
    change (Matrix.single i j (1 : ℂ) + Matrix.single j i 1)ᴴ =
      Matrix.single i j 1 + Matrix.single j i 1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_one, add_comm]⟩

private def hermSkew {n : ℕ} (i j : Fin n) : hermSubmodule n :=
  ⟨Complex.I • (Matrix.single i j 1 - Matrix.single j i 1), by
    change (Complex.I • (Matrix.single i j (1 : ℂ) - Matrix.single j i 1))ᴴ =
      Complex.I • (Matrix.single i j 1 - Matrix.single j i 1)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one,
      RCLike.star_def, Complex.conj_I, neg_smul]
    ext a b
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases h1 : j = a ∧ i = b <;> by_cases h2 : i = a ∧ j = b <;> simp [h1, h2] <;> ring⟩

private noncomputable def hermReprMat {n : ℕ} (L : hermSubmodule n →ₗ[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j i ↦
    ((1 / 2 : ℂ) * ((L (hermSym i j) : ℂ) - Complex.I * (L (hermSkew i j) : ℂ)))

private lemma hermReprMat_isHermitian {n : ℕ} (L : hermSubmodule n →ₗ[ℝ] ℝ) :
    (hermReprMat L).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermReprMat, Matrix.of_apply, RCLike.star_def,
    map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, sub_neg_eq_add]
  have hsym : hermSym j i = hermSym i j := by
    ext a b; simp [hermSym, add_comm]
  have hskew : hermSkew j i = -hermSkew i j := by
    ext a b; simp [hermSkew, sub_eq_add_neg]
  rw [hsym, hskew, map_neg, Complex.ofReal_neg]
  ring

private lemma hermReprMat_trace_re {n : ℕ} (L : hermSubmodule n →ₗ[ℝ] ℝ)
    (P : hermSubmodule n) :
    ((hermReprMat L * P.1).trace).re = L P := by
  have hdecomp : (2 : ℝ) • P =
      ∑ i : Fin n, ∑ j : Fin n,
        ((P.1 i j).re • hermSym i j + (P.1 i j).im • hermSkew i j) := by
    ext a b
    simp only [Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul, hermSym, hermSkew,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.single_apply, smul_eq_mul, Complex.real_smul]
    have hPab : P.1 b a = star (P.1 a b) := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M b a) P.2.eq
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hsingle₁ : ∀ (f : Fin n → Fin n → ℂ),
        ∑ i : Fin n, ∑ j : Fin n, f i j * (if i = a ∧ j = b then (1 : ℂ) else 0) = f a b := by
      intro f
      have hi₀ : ∀ i ∈ Finset.univ, i ≠ a →
          ∑ j : Fin n, f i j * (if i = a ∧ j = b then (1 : ℂ) else 0) = 0 := fun i _ hi ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      rw [Finset.sum_eq_single a hi₀ (fun h ↦ (h (Finset.mem_univ a)).elim)]
      have hj₀ : ∀ j ∈ Finset.univ, j ≠ b →
          f a j * (if a = a ∧ j = b then (1 : ℂ) else 0) = 0 := fun j _ hj ↦ by simp [hj]
      rw [Finset.sum_eq_single b hj₀ (fun h ↦ (h (Finset.mem_univ b)).elim)]
      simp
    have hsingle₂ : ∀ (f : Fin n → Fin n → ℂ),
        ∑ i : Fin n, ∑ j : Fin n, f i j * (if j = a ∧ i = b then (1 : ℂ) else 0) = f b a := by
      intro f
      have hi₀ : ∀ i ∈ Finset.univ, i ≠ b →
          ∑ j : Fin n, f i j * (if j = a ∧ i = b then (1 : ℂ) else 0) = 0 := fun i _ hi ↦
        Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      rw [Finset.sum_eq_single b hi₀ (fun h ↦ (h (Finset.mem_univ b)).elim)]
      have hj₀ : ∀ j ∈ Finset.univ, j ≠ a →
          f b j * (if j = a ∧ b = b then (1 : ℂ) else 0) = 0 := fun j _ hj ↦ by simp [hj]
      rw [Finset.sum_eq_single a hj₀ (fun h ↦ (h (Finset.mem_univ a)).elim)]
      simp
    calc (2 : ℂ) * P.1 a b
        = ((P.1 a b).re + (P.1 b a).re : ℂ) +
            Complex.I * ((P.1 a b).im - (P.1 b a).im : ℂ) := by
          apply Complex.ext <;> simp [hPab] <;> ring
      _ = ∑ i : Fin n, ∑ j : Fin n,
            ((P.1 i j).re : ℂ) * ((if i = a ∧ j = b then 1 else 0) +
              (if j = a ∧ i = b then 1 else 0)) +
          ∑ i : Fin n, ∑ j : Fin n,
            ((P.1 i j).im : ℂ) * (Complex.I * ((if i = a ∧ j = b then 1 else 0) -
              (if j = a ∧ i = b then 1 else 0))) := by
          congr 1
          · simp_rw [mul_add, Finset.sum_add_distrib]
            rw [hsingle₁ (fun i j ↦ ((P.1 i j).re : ℂ)),
              hsingle₂ (fun i j ↦ ((P.1 i j).re : ℂ))]
          · simp_rw [mul_sub, ← mul_assoc, mul_comm _ Complex.I, Finset.sum_sub_distrib]
            rw [hsingle₁ (fun i j ↦ Complex.I * ((P.1 i j).im : ℂ)),
              hsingle₂ (fun i j ↦ Complex.I * ((P.1 i j).im : ℂ))]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            (((P.1 i j).re : ℂ) * ((if i = a ∧ j = b then 1 else 0) +
                (if j = a ∧ i = b then 1 else 0)) +
              ((P.1 i j).im : ℂ) * (Complex.I * ((if i = a ∧ j = b then 1 else 0) -
                (if j = a ∧ i = b then 1 else 0)))) := by
          simp_rw [← Finset.sum_add_distrib]
  have hL : (2 : ℝ) * L P =
      ∑ i : Fin n, ∑ j : Fin n,
        ((P.1 i j).re * L (hermSym i j) + (P.1 i j).im * L (hermSkew i j)) := by
    have h1 := congrArg L hdecomp
    simp only [map_sum, map_add, map_smul, smul_eq_mul] at h1
    exact h1
  have htr : ((hermReprMat L * P.1).trace).re =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ((P.1 i j).re * L (hermSym i j) + (P.1 i j).im * L (hermSkew i j)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hermReprMat, Matrix.of_apply,
      Complex.re_sum, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, ← hL]
  ring

private lemma posSemidef_of_trace_nonneg {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.IsHermitian)
    (hpos : ∀ P : hermSubmodule n, P.1.PosSemidef → 0 ≤ (R * P.1).trace.re) :
    R.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hR, fun ξ ↦ ?_⟩
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ξ i * star (ξ j)
  have hPherm : P.IsHermitian := by
    ext i j
    simp [P, mul_comm]
  have hPpsd : P.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hPherm, fun x ↦ ?_⟩
    have hval : star x ⬝ᵥ (P *ᵥ x) =
        star (∑ i : Fin n, star (ξ i) * x i) * (∑ j : Fin n, star (ξ j) * x j) := by
      simp only [dotProduct, Matrix.mulVec, P, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul, star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hval]
    exact star_mul_self_nonneg _
  have him : (star ξ ⬝ᵥ (R *ᵥ ξ)).im = 0 := hR.im_star_dotProduct_mulVec_self ξ
  have htr : (R * P).trace = star ξ ⬝ᵥ (R *ᵥ ξ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hre : 0 ≤ (star ξ ⬝ᵥ (R *ᵥ ξ)).re := by
    rw [← htr]
    exact hpos ⟨P, hPherm⟩ hPpsd
  rw [Complex.nonneg_iff]
  exact ⟨hre, him.symm⟩

private lemma posSemidef_add_smul_one_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (S + (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have h1 : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.smul (Complex.conj_ofReal c), fun x hx ↦ ?_⟩
    have hval : star x ⬝ᵥ (((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ x) =
        ((c : ℝ) : ℂ) * ∑ i : Fin n, star (x i) * x i := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      rfl
    rw [hval]
    have hsum_pos : 0 < ∑ i : Fin n, Complex.normSq (x i) := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ ↦ Complex.normSq_nonneg (x j))
        ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
    have hsum_eq : (∑ i : Fin n, star (x i) * x i) =
        ((∑ i : Fin n, Complex.normSq (x i) : ℝ) : ℂ) := by
      simp [Complex.normSq_eq_conj_mul_self]
    rw [hsum_eq, ← Complex.ofReal_mul, Complex.zero_lt_real]
    exact mul_pos hc hsum_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hS.1.add h1.1, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  have hSx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 x
  have h1x := (Matrix.posDef_iff_dotProduct_mulVec.mp h1).2 hx
  exact add_pos_of_nonneg_of_pos hSx h1x

private def matAddH {n m₁ m₂ : ℕ} (α₁ : Matrix (Fin n) (Fin m₁) ℂ)
    (α₂ : Matrix (Fin n) (Fin m₂) ℂ) : Matrix (Fin n) (Fin (m₁ + m₂)) ℂ :=
  Matrix.of fun i k ↦ Fin.addCases (motive := fun _ ↦ ℂ) (fun k₁ ↦ α₁ i k₁) (fun k₂ ↦ α₂ i k₂) k

private def matAddV {n m₁ m₂ : ℕ} (β₁ : Matrix (Fin m₁) (Fin n) ℂ)
    (β₂ : Matrix (Fin m₂) (Fin n) ℂ) : Matrix (Fin (m₁ + m₂)) (Fin n) ℂ :=
  Matrix.of fun k j ↦ Fin.addCases (motive := fun _ ↦ ℂ) (fun k₁ ↦ β₁ k₁ j) (fun k₂ ↦ β₂ k₂ j) k

private lemma opBimodule_finBlockDiag_add_right {V : Type*} [AddCommMonoid V] [Module ℂ V]
    {n m₁ m₂ : ℕ} (α₁ : Matrix (Fin n) (Fin m₁) ℂ) (α₂ : Matrix (Fin n) (Fin m₂) ℂ)
    (u₁ : Matrix (Fin m₁) (Fin m₁) V) (u₂ : Matrix (Fin m₂) (Fin m₂) V)
    (β₁ : Matrix (Fin m₁) (Fin n) ℂ) (β₂ : Matrix (Fin m₂) (Fin n) ℂ) :
    Matrix.opBimodule (matAddH α₁ α₂) (Matrix.finBlockDiag u₁ u₂) (matAddV β₁ β₂) =
      Matrix.opBimodule α₁ u₁ β₁ + Matrix.opBimodule α₂ u₂ β₂ := by
  ext i j
  simp only [Matrix.opBimodule_apply, Matrix.add_apply, matAddH, matAddV, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Fin.sum_univ_add]
    have h2 : ∑ l₂ : Fin m₂,
        (Fin.addCases (motive := fun _ ↦ ℂ) (fun k₁' ↦ α₁ i k₁') (fun k₂' ↦ α₂ i k₂')
            (Fin.castAdd m₂ k₁) *
          Fin.addCases (motive := fun _ ↦ ℂ) (fun l₁' ↦ β₁ l₁' j) (fun l₂' ↦ β₂ l₂' j)
            (Fin.natAdd m₁ l₂)) •
          Matrix.finBlockDiag u₁ u₂ (Fin.castAdd m₂ k₁) (Fin.natAdd m₁ l₂) = 0 :=
      Finset.sum_eq_zero fun l₂ _ ↦ by rw [Matrix.finBlockDiag_castAdd_natAdd, smul_zero]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Matrix.finBlockDiag_castAdd_castAdd]
    simp
  · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Fin.sum_univ_add]
    have h1 : ∑ l₁ : Fin m₁,
        (Fin.addCases (motive := fun _ ↦ ℂ) (fun k₁' ↦ α₁ i k₁') (fun k₂' ↦ α₂ i k₂')
            (Fin.natAdd m₁ k₂) *
          Fin.addCases (motive := fun _ ↦ ℂ) (fun l₁' ↦ β₁ l₁' j) (fun l₂' ↦ β₂ l₂' j)
            (Fin.castAdd m₂ l₁)) •
          Matrix.finBlockDiag u₁ u₂ (Fin.natAdd m₁ k₂) (Fin.castAdd m₂ l₁) = 0 :=
      Finset.sum_eq_zero fun l₁ _ ↦ by rw [Matrix.finBlockDiag_natAdd_castAdd, smul_zero]
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [Matrix.finBlockDiag_natAdd_natAdd]
    simp

private lemma mul_conjTranspose_finBlock {n m₁ m₂ : ℕ}
    (α₁ : Matrix (Fin n) (Fin m₁) ℂ) (α₂ : Matrix (Fin n) (Fin m₂) ℂ) :
    matAddH α₁ α₂ * (matAddH α₁ α₂)ᴴ = α₁ * α₁ᴴ + α₂ * α₂ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, matAddH,
    Matrix.of_apply]
  rw [Fin.sum_univ_add]
  simp

private lemma conjTranspose_mul_finBlock {n m₁ m₂ : ℕ}
    (β₁ : Matrix (Fin m₁) (Fin n) ℂ) (β₂ : Matrix (Fin m₂) (Fin n) ℂ) :
    (matAddV β₁ β₂)ᴴ * matAddV β₁ β₂ = β₁ᴴ * β₁ + β₂ᴴ * β₂ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, matAddV,
    Matrix.of_apply]
  rw [Fin.sum_univ_add]
  simp

private lemma l2OpNorm_conjTranspose_mul_self' {m n : ℕ} (α : Matrix (Fin m) (Fin n) ℂ) :
    Matrix.l2OpNorm (αᴴ * α) = Matrix.l2OpNorm α * Matrix.l2OpNorm α := by
  open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_conjTranspose_mul_self α

private lemma posSemidef_mul_conjTranspose_self' {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * Aᴴ).PosSemidef := by
  simpa using Matrix.posSemidef_conjTranspose_mul_self Aᴴ

private lemma posSemidef_trace_mul_nonneg {n : ℕ} {S P : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (hP : P.PosSemidef) : 0 ≤ (S * P).trace.re := by
  let X := CFC.sqrt P
  have hXherm : X.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hXX : X * X = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have htr : (S * P).trace = ∑ i : Fin n, star (fun j ↦ X j i) ⬝ᵥ (S *ᵥ fun k ↦ X k i) := by
    calc (S * P).trace = ((S * X) * X).trace := by rw [← hXX, Matrix.mul_assoc]
      _ = (X * (S * X)).trace := Matrix.trace_mul_comm (S * X) X
      _ = (X * S * X).trace := by rw [Matrix.mul_assoc]
      _ = ∑ i : Fin n, star (fun j ↦ X j i) ⬝ᵥ (S *ᵥ fun k ↦ X k i) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hXij : X i j = star (X j i) := by
            have := congrArg (fun M ↦ M i j) hXherm.eq
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hXij]; ring
  rw [htr, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hS).2 _)).1

/-- Separates a non-vanishing matrix-bimodule linear functional on an absolutely matrix convex set
by two positive semidefinite matrices `σ₁, σ₂` with `tr(σ₁ + σ₂) ≤ 2` (Effros–Webster key lemma). -/
private lemma sep_herm_matrices_of_absMatrixConvex {V : Type*} [AddCommGroup V] [Module ℂ V]
    {B : QuantumSet V} (hB : B.IsAbsMatrixConvex) (hne : ∃ m, (B m).Nonempty) {n : ℕ}
    (f₀ : Matrix (Fin n) (Fin n) V →ₗ[ℂ] ℂ) (hf₀_le : ∀ u ∈ B n, ‖f₀ u‖ ≤ 1)
    (hne0 : ∃ (m₀ : ℕ) (u₀ : Matrix (Fin m₀) (Fin m₀) V)
      (α₀ : Matrix (Fin n) (Fin m₀) ℂ) (β₀ : Matrix (Fin m₀) (Fin n) ℂ),
      u₀ ∈ B m₀ ∧ f₀ (Matrix.opBimodule α₀ u₀ β₀) ≠ 0) :
    ∃ σ₁ σ₂ : Matrix (Fin n) (Fin n) ℂ,
      σ₁.PosSemidef ∧ σ₂.PosSemidef ∧ σ₁.trace.re + σ₂.trace.re ≤ 2 ∧
      ∀ (m : ℕ) (u : Matrix (Fin m) (Fin m) V)
        (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ),
        u ∈ B m → ‖f₀ (Matrix.opBimodule α u β)‖ ≤
          Real.sqrt ((σ₁ * (α * αᴴ)).trace.re * (σ₂ * (βᴴ * β)).trace.re) := by
  obtain ⟨m₀, u₀, α₀, β₀, hu₀, hne0'⟩ := hne0
  let E₀ := hermSubmodule n × hermSubmodule n
  let U₀ : Set E₀ := {p | Matrix.l2OpNorm p.1.1 < 1 ∧ Matrix.l2OpNorm p.2.1 < 1}
  let G₀ : Set E₀ := {p | ∃ (m : ℕ) (u : Matrix (Fin m) (Fin m) V)
    (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ),
    u ∈ B m ∧ p.1.1 = α * αᴴ ∧ p.2.1 = βᴴ * β ∧ 1 < (f₀ (Matrix.opBimodule α u β)).re}
  have hU₀_conv : Convex ℝ U₀ := by
    have hball : ∀ P₁ P₂ : hermSubmodule n, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        Matrix.l2OpNorm P₁.1 < 1 → Matrix.l2OpNorm P₂.1 < 1 →
        Matrix.l2OpNorm ((a • P₁ + b • P₂).1) < 1 := by
      intro P₁ P₂ a b ha hb hab hP₁ hP₂
      calc Matrix.l2OpNorm ((a • P₁ + b • P₂).1)
          ≤ Matrix.l2OpNorm ((a : ℂ) • P₁.1) + Matrix.l2OpNorm ((b : ℂ) • P₂.1) :=
            Matrix.l2OpNorm_add_le _ _
        _ = a * Matrix.l2OpNorm P₁.1 + b * Matrix.l2OpNorm P₂.1 := by
            rw [Matrix.l2OpNorm_smul, Matrix.l2OpNorm_smul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * 1 + b * 1 := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · rw [zero_add] at hab; rw [hab]; simpa using hP₂
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · rw [add_zero] at hab; rw [hab]; simpa using hP₁
              · exact add_lt_add (mul_lt_mul_of_pos_left hP₁ ha')
                  (mul_lt_mul_of_pos_left hP₂ hb')
        _ = 1 := by linarith
    rintro ⟨P₁, Q₁⟩ ⟨hP₁, hQ₁⟩ ⟨P₂, Q₂⟩ ⟨hP₂, hQ₂⟩ a b ha hb hab
    exact ⟨hball P₁ P₂ a b ha hb hab hP₁ hP₂, hball Q₁ Q₂ a b ha hb hab hQ₁ hQ₂⟩
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen {P : hermSubmodule n | Matrix.l2OpNorm P.1 < 1} :=
      isOpen_Iio.preimage ((continuous_l2OpNorm n).comp continuous_subtype_val)
    exact (h1.preimage continuous_fst).inter (h1.preimage continuous_snd)
  have hG₀_ne : G₀.Nonempty := by
    let z₀ := f₀ (Matrix.opBimodule α₀ u₀ β₀)
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hne0'
    let c₀ : ℂ := ((2 / ‖z₀‖ : ℝ) : ℂ) * (star z₀ / (‖z₀‖ : ℂ))
    let α₁ := c₀ • α₀
    have hre₁ : (f₀ (Matrix.opBimodule α₁ u₀ β₀)).re = 2 := by
      have hop : Matrix.opBimodule α₁ u₀ β₀ = c₀ • Matrix.opBimodule α₀ u₀ β₀ := by
        ext i j; simp [α₁, Matrix.opBimodule_apply, Finset.smul_sum, smul_smul, mul_assoc]
      rw [hop, map_smul, smul_eq_mul]
      have hz_sq : star z₀ * z₀ = ((‖z₀‖ : ℝ) : ℂ) ^ 2 := by
        rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
      have hnz : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
      have hval : c₀ * z₀ = (2 : ℂ) := by
        calc c₀ * z₀ = ((2 / ‖z₀‖ : ℝ) : ℂ) * (star z₀ * z₀ / (‖z₀‖ : ℂ)) := by
              simp only [c₀]; ring
          _ = ((2 : ℂ) / (‖z₀‖ : ℂ)) * (((‖z₀‖ : ℂ) ^ 2) / (‖z₀‖ : ℂ)) := by
              rw [hz_sq]; push_cast; rfl
          _ = (2 : ℂ) := by field_simp [hnz]
      rw [hval]; simp
    refine ⟨(⟨α₁ * α₁ᴴ, Matrix.isHermitian_mul_conjTranspose_self _⟩,
        ⟨β₀ᴴ * β₀, Matrix.isHermitian_conjTranspose_mul_self _⟩),
      m₀, u₀, α₁, β₀, hu₀, rfl, rfl, by linarith⟩
  have hG₀_conv : Convex ℝ G₀ := by
    rintro ⟨P₁, Q₁⟩ ⟨m₁, u₁, α₁, β₁, hu₁, hP₁, hQ₁, hr₁⟩
      ⟨P₂, Q₂⟩ ⟨m₂, u₂, α₂, β₂, hu₂, hP₂, hQ₂, hr₂⟩ a b ha hb hab
    let α := matAddH ((Real.sqrt a : ℂ) • α₁) ((Real.sqrt b : ℂ) • α₂)
    let β := matAddV ((Real.sqrt a : ℂ) • β₁) ((Real.sqrt b : ℂ) • β₂)
    let u := Matrix.finBlockDiag u₁ u₂
    have hu : u ∈ B (m₁ + m₂) := hB.1 hu₁ hu₂
    have hα_eq : α * αᴴ = a • P₁.1 + b • P₂.1 := by
      rw [mul_conjTranspose_finBlock ((Real.sqrt a : ℂ) • α₁) ((Real.sqrt b : ℂ) • α₂), hP₁, hP₂]
      simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      rfl
    have hβ_eq : βᴴ * β = a • Q₁.1 + b • Q₂.1 := by
      rw [conjTranspose_mul_finBlock ((Real.sqrt a : ℂ) • β₁) ((Real.sqrt b : ℂ) • β₂), hQ₁, hQ₂]
      simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      rfl
    have hop : Matrix.opBimodule α u β =
        (a : ℂ) • Matrix.opBimodule α₁ u₁ β₁ + (b : ℂ) • Matrix.opBimodule α₂ u₂ β₂ := by
      rw [opBimodule_finBlockDiag_add_right ((Real.sqrt a : ℂ) • α₁) ((Real.sqrt b : ℂ) • α₂)
        u₁ u₂ ((Real.sqrt a : ℂ) • β₁) ((Real.sqrt b : ℂ) • β₂)]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.opBimodule_apply, smul_eq_mul,
        Finset.smul_sum, smul_smul]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show (Real.sqrt a : ℂ) * α₁ i k * ((Real.sqrt a : ℂ) * β₁ l j) =
          ((Real.sqrt a * Real.sqrt a : ℝ) : ℂ) * (α₁ i k * β₁ l j) by
          push_cast; ring, Real.mul_self_sqrt ha]
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show (Real.sqrt b : ℂ) * α₂ i k * ((Real.sqrt b : ℂ) * β₂ l j) =
          ((Real.sqrt b * Real.sqrt b : ℝ) : ℂ) * (α₂ i k * β₂ l j) by
          push_cast; ring, Real.mul_self_sqrt hb]
    refine ⟨m₁ + m₂, u, α, β, hu, hα_eq.symm, hβ_eq.symm, ?_⟩
    rw [hop, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hr₂
    · have h2 : b ≤ b * (f₀ (Matrix.opBimodule α₂ u₂ β₂)).re := by
        simpa using mul_le_mul_of_nonneg_left hr₂.le hb
      linarith [mul_lt_mul_of_pos_left hr₁ ha']
  have hdisj : Disjoint U₀ G₀ := by
    rw [Set.disjoint_left]
    rintro ⟨P, Q⟩ ⟨hP, hQ⟩ ⟨m, u, α, β, hu, hPeq, hQeq, hre⟩
    have hα_norm : Matrix.l2OpNorm α ≤ 1 := by
      have hsq : Matrix.l2OpNorm α * Matrix.l2OpNorm α = Matrix.l2OpNorm (α * αᴴ) := by
        have := l2OpNorm_conjTranspose_mul_self' αᴴ
        simpa [Matrix.conjTranspose_conjTranspose, Matrix.l2OpNorm_conjTranspose] using this.symm
      rw [← hPeq] at hsq
      nlinarith [Matrix.l2OpNorm_nonneg α]
    have hβ_norm : Matrix.l2OpNorm β ≤ 1 := by
      have hsq : Matrix.l2OpNorm β * Matrix.l2OpNorm β = Matrix.l2OpNorm (βᴴ * β) :=
        (l2OpNorm_conjTranspose_mul_self' β).symm
      rw [← hQeq] at hsq
      nlinarith [Matrix.l2OpNorm_nonneg β]
    have hle1 : ‖f₀ (Matrix.opBimodule α u β)‖ ≤ 1 := hf₀_le _ (hB.2 hα_norm hβ_norm hu)
    linarith [Complex.re_le_norm (f₀ (Matrix.opBimodule α u β))]
  obtain ⟨L, t, hLU, hLG⟩ := geometric_hahn_banach_open hU₀_conv hU₀_open hG₀_conv hdisj
  have ht_pos : 0 < t := by
    have h0U : (0 : E₀) ∈ U₀ := ⟨by simp, by simp⟩
    simpa using hLU 0 h0U
  let L₁ : hermSubmodule n →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦ L (P, 0)
      map_add' := fun P₁ P₂ ↦ by
        have : ((P₁ + P₂, (0 : hermSubmodule n)) : E₀) = (P₁, 0) + (P₂, 0) := by ext <;> simp
        rw [this, map_add]
      map_smul' := fun r P ↦ by
        have : ((r • P, (0 : hermSubmodule n)) : E₀) = r • (P, 0) := by ext <;> simp
        rw [this, map_smul]; rfl }
  let L₂ : hermSubmodule n →ₗ[ℝ] ℝ :=
    { toFun := fun Q ↦ L (0, Q)
      map_add' := fun Q₁ Q₂ ↦ by
        have : (((0 : hermSubmodule n), Q₁ + Q₂) : E₀) = (0, Q₁) + (0, Q₂) := by ext <;> simp
        rw [this, map_add]
      map_smul' := fun r Q ↦ by
        have : (((0 : hermSubmodule n), r • Q) : E₀) = r • (0, Q) := by ext <;> simp
        rw [this, map_smul]; rfl }
  have hL_split : ∀ P Q : hermSubmodule n, L (P, Q) = L₁ P + L₂ Q := fun P Q ↦ by
    have hPQ : (P, Q) = (P, (0 : hermSubmodule n)) + ((0 : hermSubmodule n), Q) := by ext <;> simp
    rw [hPQ, map_add]; rfl
  let R₁ := hermReprMat L₁
  let R₂ := hermReprMat L₂
  have hR₁_herm : R₁.IsHermitian := hermReprMat_isHermitian L₁
  have hR₂_herm : R₂.IsHermitian := hermReprMat_isHermitian L₂
  obtain ⟨p₀, m₁, u₁, α₁, β₁, hu₁, hp₀_1, hp₀_2, hr₁⟩ := hG₀_ne
  have hL₁_nonneg : ∀ P : hermSubmodule n, P.1.PosSemidef → 0 ≤ L₁ P := by
    intro P hP
    let X := CFC.sqrt P.1
    have hXherm : X.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P.1)).isHermitian
    have hXX : X * Xᴴ = P.1 := by rw [hXherm.eq]; exact CFC.sqrt_mul_sqrt_self P.1 hP.nonneg
    by_contra hneg; push Not at hneg
    let r : ℝ := Real.sqrt ((|L (p₀.1, p₀.2)| + t + 1) / (-L₁ P))
    let α := matAddH α₁ ((r : ℂ) • X)
    let β := matAddV β₁ (0 : Matrix (Fin n) (Fin n) ℂ)
    have hu : Matrix.finBlockDiag u₁ (0 : Matrix (Fin n) (Fin n) V) ∈ B (m₁ + n) :=
      hB.1 hu₁ (hB.zero_mem hne n)
    have hop : Matrix.opBimodule α (Matrix.finBlockDiag u₁ 0) β = Matrix.opBimodule α₁ u₁ β₁ := by
      rw [opBimodule_finBlockDiag_add_right α₁ ((r : ℂ) • X) u₁ 0 β₁ 0]
      simp
    have hα_eq : α * αᴴ = p₀.1.1 + (r ^ 2) • P.1 := by
      rw [mul_conjTranspose_finBlock α₁ ((r : ℂ) • X), hp₀_1]
      simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hXX]
      rw [← Complex.ofReal_pow]; rfl
    have hβ_eq : βᴴ * β = p₀.2.1 := by
      rw [conjTranspose_mul_finBlock β₁ (0 : Matrix (Fin n) (Fin n) ℂ), hp₀_2]; simp
    have hbound := hLG (p₀.1 + (r ^ 2) • P, p₀.2)
      ⟨m₁ + n, _, α, β, hu, hα_eq.symm, hβ_eq.symm, by rw [hop]; exact hr₁⟩
    have hLpr : L (p₀.1 + (r ^ 2) • P, p₀.2) = L (p₀.1, p₀.2) + r ^ 2 * L₁ P := by
      rw [hL_split, map_add, map_smul, smul_eq_mul, hL_split p₀.1 p₀.2]; ring
    have hr_sq : r ^ 2 = (|L (p₀.1, p₀.2)| + t + 1) / (-L₁ P) :=
      Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
    rw [hLpr, hr_sq] at hbound
    have hP_ne : L₁ P ≠ 0 := hneg.ne
    have hsimp : (|L (p₀.1, p₀.2)| + t + 1) / (-L₁ P) * L₁ P =
        -(|L (p₀.1, p₀.2)| + t + 1) := by field_simp [hP_ne]
    rw [hsimp] at hbound
    linarith [le_abs_self (L (p₀.1, p₀.2))]
  have hL₂_nonneg : ∀ Q : hermSubmodule n, Q.1.PosSemidef → 0 ≤ L₂ Q := by
    intro Q hQ
    let Y := CFC.sqrt Q.1
    have hYherm : Y.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q.1)).isHermitian
    have hYY : Yᴴ * Y = Q.1 := by rw [hYherm.eq]; exact CFC.sqrt_mul_sqrt_self Q.1 hQ.nonneg
    by_contra hneg; push Not at hneg
    let r : ℝ := Real.sqrt ((|L (p₀.1, p₀.2)| + t + 1) / (-L₂ Q))
    let α := matAddH α₁ (0 : Matrix (Fin n) (Fin n) ℂ)
    let β := matAddV β₁ ((r : ℂ) • Y)
    have hu : Matrix.finBlockDiag u₁ (0 : Matrix (Fin n) (Fin n) V) ∈ B (m₁ + n) :=
      hB.1 hu₁ (hB.zero_mem hne n)
    have hop : Matrix.opBimodule α (Matrix.finBlockDiag u₁ 0) β = Matrix.opBimodule α₁ u₁ β₁ := by
      rw [opBimodule_finBlockDiag_add_right α₁ 0 u₁ 0 β₁ ((r : ℂ) • Y)]
      simp
    have hα_eq : α * αᴴ = p₀.1.1 := by
      rw [mul_conjTranspose_finBlock α₁ (0 : Matrix (Fin n) (Fin n) ℂ), hp₀_1]; simp
    have hβ_eq : βᴴ * β = p₀.2.1 + (r ^ 2) • Q.1 := by
      rw [conjTranspose_mul_finBlock β₁ ((r : ℂ) • Y), hp₀_2]
      simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hYY]
      rw [← Complex.ofReal_pow]; rfl
    have hbound := hLG (p₀.1, p₀.2 + (r ^ 2) • Q)
      ⟨m₁ + n, _, α, β, hu, hα_eq.symm, hβ_eq.symm, by rw [hop]; exact hr₁⟩
    have hLpr : L (p₀.1, p₀.2 + (r ^ 2) • Q) = L (p₀.1, p₀.2) + r ^ 2 * L₂ Q := by
      rw [hL_split, map_add, map_smul, smul_eq_mul, hL_split p₀.1 p₀.2]; ring
    have hr_sq : r ^ 2 = (|L (p₀.1, p₀.2)| + t + 1) / (-L₂ Q) :=
      Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
    rw [hLpr, hr_sq] at hbound
    have hQ_ne : L₂ Q ≠ 0 := hneg.ne
    have hsimp : (|L (p₀.1, p₀.2)| + t + 1) / (-L₂ Q) * L₂ Q =
        -(|L (p₀.1, p₀.2)| + t + 1) := by field_simp [hQ_ne]
    rw [hsimp] at hbound
    linarith [le_abs_self (L (p₀.1, p₀.2))]
  have hR₁_psd : R₁.PosSemidef := posSemidef_of_trace_nonneg hR₁_herm fun P hP ↦ by
    rw [hermReprMat_trace_re L₁ P]; exact hL₁_nonneg P hP
  have hR₂_psd : R₂.PosSemidef := posSemidef_of_trace_nonneg hR₂_herm fun Q hQ ↦ by
    rw [hermReprMat_trace_re L₂ Q]; exact hL₂_nonneg Q hQ
  let I_herm : hermSubmodule n := ⟨1, Matrix.isHermitian_one⟩
  have htrace_le : R₁.trace.re + R₂.trace.re ≤ t := by
    have hR₁_tr : R₁.trace.re = L₁ I_herm := by
      simpa [I_herm] using hermReprMat_trace_re L₁ I_herm
    have hR₂_tr : R₂.trace.re = L₂ I_herm := by
      simpa [I_herm] using hermReprMat_trace_re L₂ I_herm
    rw [hR₁_tr, hR₂_tr]
    by_contra hgt; push Not at hgt
    let S_sum := L₁ I_herm + L₂ I_herm
    have hS_pos : 0 < S_sum := lt_trans ht_pos hgt
    let ε : ℝ := (S_sum - t) / (2 * S_sum)
    have hc_pos : 0 < 1 - ε := by
      have h1 : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hmem_U : ((1 - ε) • I_herm, (1 - ε) • I_herm) ∈ U₀ := by
      have hnorm : Matrix.l2OpNorm (((1 - ε) • I_herm).1) ≤ 1 - ε := by
        change Matrix.l2OpNorm (((1 - ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ≤ 1 - ε
        rw [Matrix.l2OpNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        exact mul_le_of_le_one_right hc_pos.le Matrix.l2OpNorm_one_le
      have hlt : 1 - ε < 1 := by
        have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
        linarith
      exact ⟨hnorm.trans_lt hlt, hnorm.trans_lt hlt⟩
    have hLU_c := hLU ((1 - ε) • I_herm, (1 - ε) • I_herm) hmem_U
    rw [hL_split, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_add] at hLU_c
    have heq : (1 - ε) * S_sum = S_sum - (S_sum - t) / 2 := by
      simp only [ε]; field_simp [hS_pos.ne']
    change (1 - ε) * S_sum < t at hLU_c
    rw [heq] at hLU_c; linarith
  have hkey_R : ∀ (m : ℕ) (u : Matrix (Fin m) (Fin m) V)
      (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ),
      u ∈ B m → t * ‖f₀ (Matrix.opBimodule α u β)‖ ≤
        2 * Real.sqrt ((R₁ * (α * αᴴ)).trace.re * (R₂ * (βᴴ * β)).trace.re) := by
    intro m u α β hu
    let z := f₀ (Matrix.opBimodule α u β)
    by_cases hz : z = 0
    · change t * ‖z‖ ≤ _; rw [hz, norm_zero, mul_zero]; positivity
    have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let r := ‖z‖
    let c : ℂ := star z / (r : ℂ)
    let a₁ : ℝ := (R₁ * (α * αᴴ)).trace.re
    let b₁ : ℝ := (R₂ * (βᴴ * β)).trace.re
    have ha₁ : 0 ≤ a₁ := by
      have h := hermReprMat_trace_re L₁ ⟨α * αᴴ, Matrix.isHermitian_mul_conjTranspose_self α⟩
      change a₁ = L₁ ⟨α * αᴴ, Matrix.isHermitian_mul_conjTranspose_self α⟩ at h
      rw [h]; exact hL₁_nonneg _ (posSemidef_mul_conjTranspose_self' α)
    have hb₁ : 0 ≤ b₁ := by
      have h := hermReprMat_trace_re L₂ ⟨βᴴ * β, Matrix.isHermitian_conjTranspose_mul_self β⟩
      change b₁ = L₂ ⟨βᴴ * β, Matrix.isHermitian_conjTranspose_mul_self β⟩ at h
      rw [h]; exact hL₂_nonneg _ (Matrix.posSemidef_conjTranspose_mul_self β)
    have hδ_bound : ∀ δ : ℝ, 0 < δ →
        t * r ≤ (1 + δ) * (2 * Real.sqrt ((a₁ + δ) * (b₁ + δ))) := by
      intro δ hδ
      let a' := a₁ + δ; let b' := b₁ + δ; let M := 1 + δ
      have ha' : 0 < a' := by linarith
      have hb' : 0 < b' := by linarith
      let s : ℝ := Real.sqrt (M / r) * Real.sqrt (Real.sqrt (b' / a'))
      let q : ℝ := Real.sqrt (M / r) * Real.sqrt (Real.sqrt (a' / b'))
      let α' : Matrix (Fin n) (Fin m) ℂ := ((s : ℂ) * c) • α
      let β' : Matrix (Fin m) (Fin n) ℂ := (q : ℂ) • β
      have hzz : star z * z = ((r : ℝ) : ℂ) ^ 2 := by
        rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hα'α' : α' * α'ᴴ = (s ^ 2) • (α * αᴴ) := by
        have hc_sq : c * star c = 1 := by
          calc c * star c = (star z * z) / ((r : ℂ) * (r : ℂ)) := by
                simp only [c, star_div₀, RCLike.star_def, Complex.conj_ofReal]
                rw [div_mul_div_comm, starRingEnd_self_apply]
            _ = 1 := by rw [hzz, sq, div_self (mul_ne_zero hr_c hr_c)]
        have hs_eq : star ((s : ℂ) * c) * ((s : ℂ) * c) = ((s ^ 2 : ℝ) : ℂ) := by
          rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
          calc (star c * (s : ℂ)) * ((s : ℂ) * c) = (s : ℂ) * (s : ℂ) * (c * star c) := by ring
            _ = ((s ^ 2 : ℝ) : ℂ) := by rw [hc_sq, mul_one]; push_cast; ring
        simp only [α', Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hs_eq]
        rfl
      have hβ'β' : β'ᴴ * β' = (q ^ 2) • (βᴴ * β) := by
        simp only [β', Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [show (q : ℂ) * (q : ℂ) = ((q ^ 2 : ℝ) : ℂ) by push_cast; ring]
        rfl
      have hre_op' : (f₀ (Matrix.opBimodule α' u β')).re = M := by
        have hop' : Matrix.opBimodule α' u β' = (((s : ℂ) * c) * (q : ℂ)) •
            Matrix.opBimodule α u β := by
          ext i j
          simp only [α', β', Matrix.opBimodule_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          congr 1; ring
        rw [hop', map_smul, smul_eq_mul]
        have hcz : c * z = (r : ℂ) := by
          simp only [c]; rw [div_mul_eq_mul_div, hzz]; field_simp [hr_c]
        have hsq_eq : s * q = M / r := by
          have h1 : Real.sqrt (Real.sqrt (b' / a')) * Real.sqrt (Real.sqrt (a' / b')) = 1 := by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
              show (b' / a') * (a' / b') = 1 by field_simp [ha'.ne', hb'.ne'],
              Real.sqrt_one, Real.sqrt_one]
          calc (Real.sqrt (M / r) * Real.sqrt (Real.sqrt (b' / a'))) *
                (Real.sqrt (M / r) * Real.sqrt (Real.sqrt (a' / b')))
              = (Real.sqrt (M / r) * Real.sqrt (M / r)) *
                  (Real.sqrt (Real.sqrt (b' / a')) * Real.sqrt (Real.sqrt (a' / b'))) := by ring
            _ = M / r := by rw [Real.mul_self_sqrt (by positivity), h1, mul_one]
        have hprod : ((s : ℂ) * c * (q : ℂ)) * z = (M : ℂ) := by
          calc ((s : ℂ) * c * (q : ℂ)) * z = ((s * q : ℝ) : ℂ) * (c * z) := by push_cast; ring
            _ = ((M / r : ℝ) : ℂ) * (r : ℂ) := by rw [hsq_eq, hcz]
            _ = (M : ℂ) := by push_cast; field_simp [hr_c]
        change (((s : ℂ) * c * (q : ℂ)) * z).re = M
        rw [hprod]; simp
      have hLG_δ := hLG (⟨α' * α'ᴴ, Matrix.isHermitian_mul_conjTranspose_self _⟩,
          ⟨β'ᴴ * β', Matrix.isHermitian_conjTranspose_mul_self _⟩)
        ⟨m, u, α', β', hu, rfl, rfl, by linarith⟩
      have hLp_δ : L (⟨α' * α'ᴴ, Matrix.isHermitian_mul_conjTranspose_self _⟩,
          ⟨β'ᴴ * β', Matrix.isHermitian_conjTranspose_mul_self _⟩) = s ^ 2 * a₁ + q ^ 2 * b₁ := by
        rw [hL_split]
        have h1 : L₁ ⟨α' * α'ᴴ, Matrix.isHermitian_mul_conjTranspose_self _⟩ = s ^ 2 * a₁ := by
          rw [← hermReprMat_trace_re L₁]
          change (R₁ * (α' * α'ᴴ)).trace.re = _
          rw [hα'α', Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h2 : L₂ ⟨β'ᴴ * β', Matrix.isHermitian_conjTranspose_mul_self _⟩ = q ^ 2 * b₁ := by
          rw [← hermReprMat_trace_re L₂]
          change (R₂ * (β'ᴴ * β')).trace.re = _
          rw [hβ'β', Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [h1, h2]
      rw [hLp_δ] at hLG_δ
      have hle' : t ≤ s ^ 2 * a' + q ^ 2 * b' := by
        have : s ^ 2 * a₁ + q ^ 2 * b₁ ≤ s ^ 2 * a' + q ^ 2 * b' := by
          nlinarith [sq_nonneg s, sq_nonneg q]
        linarith
      have hs_sq_a : s ^ 2 * a' = (M / r) * Real.sqrt (a' * b') := by
        simp only [s, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M / r),
          Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt (b' / a'))]
        rw [mul_assoc]
        conv_lhs => rhs; rhs; rw [← Real.sqrt_sq ha'.le]
        rw [← Real.sqrt_mul (by positivity)]
        congr 2; field_simp [ha'.ne']
      have hq_sq_b : q ^ 2 * b' = (M / r) * Real.sqrt (a' * b') := by
        simp only [q, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ M / r),
          Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt (a' / b'))]
        rw [mul_assoc]
        conv_lhs => rhs; rhs; rw [← Real.sqrt_sq hb'.le]
        rw [← Real.sqrt_mul (by positivity)]
        congr 2; field_simp [hb'.ne']
      rw [hs_sq_a, hq_sq_b] at hle'
      have hmul := mul_le_mul_of_nonneg_right hle' hr_pos.le
      have hr_ne : r ≠ 0 := hr_pos.ne'
      calc t * r ≤ ((M / r) * Real.sqrt (a' * b') + (M / r) * Real.sqrt (a' * b')) * r := hmul
        _ = (1 + δ) * (2 * Real.sqrt ((a₁ + δ) * (b₁ + δ))) := by
            simp only [M, a', b']; field_simp [hr_ne]; ring
    have htend : Filter.Tendsto (fun δ : ℝ ↦ (1 + δ) * (2 * Real.sqrt ((a₁ + δ) * (b₁ + δ))))
        (𝓝[>] 0) (𝓝 ((1 + 0) * (2 * Real.sqrt ((a₁ + 0) * (b₁ + 0))))) :=
      Continuous.continuousWithinAt (by fun_prop)
    have hlim : t * r ≤ (1 + 0) * (2 * Real.sqrt ((a₁ + 0) * (b₁ + 0))) :=
      ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hδ_bound δ hδ)
    simpa using hlim
  let σ₁ : Matrix (Fin n) (Fin n) ℂ := ((2 / t : ℝ) : ℂ) • R₁
  let σ₂ : Matrix (Fin n) (Fin n) ℂ := ((2 / t : ℝ) : ℂ) • R₂
  have hσ₁_psd : σ₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hR₁_herm.smul (Complex.conj_ofReal (2 / t)), fun ξ ↦ ?_⟩
    have heq : star ξ ⬝ᵥ (σ₁ *ᵥ ξ) = ((2 / t : ℝ) : ℂ) * (star ξ ⬝ᵥ (R₁ *ᵥ ξ)) := by
      simp [σ₁, Matrix.smul_mulVec, dotProduct_smul]
    rw [heq]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hR₁_psd).2 ξ)
  have hσ₂_psd : σ₂.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hR₂_herm.smul (Complex.conj_ofReal (2 / t)), fun ξ ↦ ?_⟩
    have heq : star ξ ⬝ᵥ (σ₂ *ᵥ ξ) = ((2 / t : ℝ) : ℂ) * (star ξ ⬝ᵥ (R₂ *ᵥ ξ)) := by
      simp [σ₂, Matrix.smul_mulVec, dotProduct_smul]
    rw [heq]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨by rw [Complex.ofReal_re]; positivity, rfl⟩)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hR₂_psd).2 ξ)
  have hσ_tr : σ₁.trace.re + σ₂.trace.re ≤ 2 := by
    have h1 : σ₁.trace.re = (2 / t) * R₁.trace.re := by simp [σ₁, Matrix.trace_smul]
    have h2 : σ₂.trace.re = (2 / t) * R₂.trace.re := by simp [σ₂, Matrix.trace_smul]
    rw [h1, h2, ← mul_add]
    calc (2 / t) * (R₁.trace.re + R₂.trace.re) ≤ (2 / t) * t :=
          mul_le_mul_of_nonneg_left htrace_le (by positivity)
      _ = 2 := by field_simp [ht_pos.ne']
  refine ⟨σ₁, σ₂, hσ₁_psd, hσ₂_psd, hσ_tr, fun m u α β hu ↦ ?_⟩
  have hk := hkey_R m u α β hu
  have h1 : (σ₁ * (α * αᴴ)).trace.re = (2 / t) * (R₁ * (α * αᴴ)).trace.re := by
    simp [σ₁, Matrix.trace_smul]
  have h2 : (σ₂ * (βᴴ * β)).trace.re = (2 / t) * (R₂ * (βᴴ * β)).trace.re := by
    simp [σ₂, Matrix.trace_smul]
  rw [h1, h2]
  have ha_nn : 0 ≤ (R₁ * (α * αᴴ)).trace.re := by
    rw [hermReprMat_trace_re L₁ ⟨α * αᴴ, Matrix.isHermitian_mul_conjTranspose_self α⟩]
    exact hL₁_nonneg _ (posSemidef_mul_conjTranspose_self' α)
  have hb_nn : 0 ≤ (R₂ * (βᴴ * β)).trace.re := by
    rw [hermReprMat_trace_re L₂ ⟨βᴴ * β, Matrix.isHermitian_conjTranspose_mul_self β⟩]
    exact hL₂_nonneg _ (Matrix.posSemidef_conjTranspose_mul_self β)
  have hsqrt : Real.sqrt (((2 / t) * (R₁ * (α * αᴴ)).trace.re) *
      ((2 / t) * (R₂ * (βᴴ * β)).trace.re)) =
      (2 / t) * Real.sqrt ((R₁ * (α * αᴴ)).trace.re * (R₂ * (βᴴ * β)).trace.re) := by
    calc Real.sqrt (((2 / t) * (R₁ * (α * αᴴ)).trace.re) *
          ((2 / t) * (R₂ * (βᴴ * β)).trace.re))
        = Real.sqrt ((2 / t) ^ 2 * ((R₁ * (α * αᴴ)).trace.re *
            (R₂ * (βᴴ * β)).trace.re)) := by congr 1; ring
      _ = (2 / t) * Real.sqrt ((R₁ * (α * αᴴ)).trace.re * (R₂ * (βᴴ * β)).trace.re) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [hsqrt, div_mul_eq_mul_div]
  refine (le_div_iff₀ ht_pos).mpr ?_
  calc ‖f₀ (Matrix.opBimodule α u β)‖ * t = t * ‖f₀ (Matrix.opBimodule α u β)‖ := mul_comm _ _
    _ ≤ 2 * Real.sqrt ((R₁ * (α * αᴴ)).trace.re * (R₂ * (βᴴ * β)).trace.re) := hk

/-- **Theorem `\label{BiT}` (Effros–Webster Bipolar Theorem)**:
Let `(V, W)` be a dual pair with pairing `pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ`, and let `B` be an
absolutely matrix convex quantum set on `V` such that `(B m).Nonempty` for some `m` (so `0 ∈ B n`
for all `n`). Then `(B^{⊙})^{⊙} = B⁻`, where `B⁻` is the levelwise `σ(V, W)^{n²}`-closure of
`B`. -/
theorem BiT {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {B : QuantumSet V} (hB : B.IsAbsMatrixConvex) (hne : ∃ m, (B m).Nonempty) :
    let _ : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
    QuantumSet.absMatrixPolar pair.flip (QuantumSet.absMatrixPolar pair B) = B.closure := by
  let tV : TopologicalSpace V := inferInstanceAs (TopologicalSpace (WeakBilin pair))
  let _ : TopologicalSpace V := tV
  ext n v
  let eₘ : Matrix (Fin n) (Fin n) V ≃ₜ Matrix (Fin n) (Fin n) (WeakBilin pair) :=
    { toFun := fun u ↦ u
      invFun := fun u ↦ u
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  constructor
  · intro hv
    by_contra hnot
    let _ : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) (WeakBilin pair)) :=
      (withSeminorms_pi (fun _ : Fin n ↦
        withSeminorms_pi (fun _ : Fin n ↦ pair.weakBilin_withSeminorms))).toLocallyConvexSpace
    have hconv : AbsConvex ℂ (B n) := hB.absConvex n
    have hne_n : (B n).Nonempty := ⟨0, hB.zero_mem hne n⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · apply hnot
      change v ∈ _root_.closure (B 0)
      have hv0 : v = 0 := Subsingleton.elim _ _
      rw [hv0]
      exact subset_closure (hB.zero_mem hne 0)
    have : NeZero n := ⟨hn_pos.ne'⟩
    let B' : Set (Matrix (Fin n) (Fin n) (WeakBilin pair)) := eₘ '' (B n)
    have hB' : AbsConvex ℂ B' := by
      have hconv_eq : B' = (B n : Set (Matrix (Fin n) (Fin n) (WeakBilin pair))) := by
        ext u
        exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ⟨eₘ.symm u, hu, eₘ.apply_symm_apply u⟩⟩
      rw [hconv_eq]
      exact hconv
    have hne_B' : B'.Nonempty := hne_n.image eₘ
    have hv' : eₘ v ∉ _root_.closure B' := by
      intro hcl
      apply hnot
      change v ∈ _root_.closure (B n)
      have hcl' : eₘ v ∈ eₘ '' _root_.closure (B n) := by
        rwa [eₘ.image_closure]
      obtain ⟨u, hu, heu⟩ := hcl'
      rwa [← eₘ.injective heu]
    obtain ⟨f, hfpol, hfv⟩ := hB'.exists_mem_polar_norm_apply_gt_one hne_B' hv'
    obtain ⟨w, hw_eq⟩ := exists_matrix_eq_of_continuous_weak pair f
    let f₀ : Matrix (Fin n) (Fin n) V →ₗ[ℂ] ℂ := (scalarMatrixPairing pair n n).flip w
    have hf₀_le : ∀ u ∈ B n, ‖f₀ u‖ ≤ 1 := fun u hu ↦ by
      have h1 : f (eₘ u) = f₀ u := hw_eq u
      rw [← h1]
      exact (StrongDual.mem_polar_iff ℂ B').mp hfpol (eₘ u) (Set.mem_image_of_mem eₘ hu)
    have hf₀_v : 1 < ‖f₀ v‖ := by
      have h1 : f (eₘ v) = f₀ v := hw_eq v
      rwa [← h1]
    by_cases hvanish : ∀ (m : ℕ) (u : Matrix (Fin m) (Fin m) V)
        (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ),
        u ∈ B m → f₀ (Matrix.opBimodule α u β) = 0
    · have hzero_B : ∀ (m : ℕ) (u : Matrix (Fin m) (Fin m) V), u ∈ B m →
          Matrix.l2OpNorm (matrixPairingProd pair u w) = 0 := by
        intro m u hu
        refine le_antisymm ?_ (Matrix.l2OpNorm_nonneg _)
        rw [l2OpNorm_matrixPairingProd_le_iff pair u w le_rfl]
        intro ξ η _ _
        let α : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun s i ↦ star (η (i, s))
        let β : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun j t ↦ ξ (j, t)
        have hsum : ∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin m, ∑ t : Fin n,
            star (η (i, s)) * pair (u i j) (w s t) * ξ (j, t) =
            f₀ (Matrix.opBimodule α u β) := by
          simp only [f₀, LinearMap.flip_apply, scalarMatrixPairing_apply, Matrix.opBimodule_apply,
            map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply, α, β,
            Matrix.of_apply]
          calc ∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin m, ∑ t : Fin n,
                star (η (i, s)) * pair (u i j) (w s t) * ξ (j, t)
              = ∑ s : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin n,
                  star (η (i, s)) * pair (u i j) (w s t) * ξ (j, t) := Finset.sum_comm
            _ = ∑ s : Fin n, ∑ i : Fin m, ∑ t : Fin n, ∑ j : Fin m,
                  star (η (i, s)) * pair (u i j) (w s t) * ξ (j, t) :=
                Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = ∑ s : Fin n, ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin m,
                  star (η (i, s)) * pair (u i j) (w s t) * ξ (j, t) :=
                Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
                  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                ring
        rw [hsum, hvanish m u α β hu, norm_zero]
      have hv_ne0 : matrixPairingProd pair v w ≠ 0 := by
        intro h0
        have hf0v : f₀ v = 0 := by
          simp only [f₀, LinearMap.flip_apply, scalarMatrixPairing_apply]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
          have hij := congrArg (fun M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ ↦
            M (i, i) (j, j)) h0
          simpa [matrixPairingProd_apply] using hij
        rw [hf0v, norm_zero] at hf₀_v
        linarith
      have hnorm_pos : 0 < Matrix.l2OpNorm (matrixPairingProd pair v w) :=
        lt_of_le_of_ne (Matrix.l2OpNorm_nonneg _)
          (fun h ↦ hv_ne0 ((Matrix.l2OpNorm_eq_zero_iff _).mp h.symm))
      let c : ℂ := ((2 / Matrix.l2OpNorm (matrixPairingProd pair v w) : ℝ) : ℂ)
      let w' : Matrix (Fin n) (Fin n) W := c • w
      have hw'_pol : w' ∈ QuantumSet.absMatrixPolar pair B n := by
        intro m u hu
        have heq : matrixPairingProd pair u w' = c • matrixPairingProd pair u w := by
          ext ⟨i, s⟩ ⟨j, t⟩; simp [w']
        rw [heq, Matrix.l2OpNorm_smul, hzero_B m u hu, mul_zero]
        exact zero_le_one
      have hvw' := hv n w' hw'_pol
      have hre : Matrix.l2OpNorm (matrixPairingProd pair.flip w' v) =
          Matrix.l2OpNorm (matrixPairingProd pair v w') := by
        let e₁ : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodComm (Fin n) (Fin n)
        have heq : matrixPairingProd pair.flip w' v =
            Matrix.reindex e₁.symm e₁.symm (matrixPairingProd pair v w') := by
          ext ⟨s, i⟩ ⟨t, j⟩
          simp [matrixPairingProd_apply, LinearMap.flip_apply, e₁]
        rw [heq, Matrix.l2OpNorm_reindex]
      rw [hre] at hvw'
      have heq_v : matrixPairingProd pair v w' = c • matrixPairingProd pair v w := by
        ext ⟨i, s⟩ ⟨j, t⟩; simp [w']
      rw [heq_v, Matrix.l2OpNorm_smul] at hvw'
      have hc_norm : ‖c‖ = 2 / Matrix.l2OpNorm (matrixPairingProd pair v w) := by
        simp [c, Complex.norm_real, abs_of_nonneg (Matrix.l2OpNorm_nonneg _)]
      rw [hc_norm, div_mul_cancel₀ _ hnorm_pos.ne'] at hvw'
      linarith
    push Not at hvanish
    obtain ⟨σ₁, σ₂, hσ₁_psd, hσ₂_psd, hσ_tr, hkey_σ⟩ :=
      sep_herm_matrices_of_absMatrixConvex hB hne f₀ hf₀_le hvanish
    let δ : ℝ := (‖f₀ v‖ - 1) / 2
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hf₀_v) zero_lt_two
    have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    let Q₁ : Matrix (Fin n) (Fin n) ℂ :=
      σ₁ + ((δ / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    let Q₂ : Matrix (Fin n) (Fin n) ℂ :=
      σ₂ + ((δ / (n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hQ₁_pd : Q₁.PosDef := posSemidef_add_smul_one_posDef hσ₁_psd (div_pos hδ_pos hn_pos')
    have hQ₂_pd : Q₂.PosDef := posSemidef_add_smul_one_posDef hσ₂_psd (div_pos hδ_pos hn_pos')
    have hQ_tr : Q₁.trace.re + Q₂.trace.re ≤ 2 + 2 * δ := by
      have h1 : Q₁.trace.re = σ₁.trace.re + δ := by
        simp only [Q₁, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        field_simp [hn_pos'.ne']
      have h2 : Q₂.trace.re = σ₂.trace.re + δ := by
        simp only [Q₂, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
        field_simp [hn_pos'.ne']
      linarith
    have hkey_Q : ∀ (m : ℕ) (u : Matrix (Fin m) (Fin m) V)
        (α : Matrix (Fin n) (Fin m) ℂ) (β : Matrix (Fin m) (Fin n) ℂ),
        u ∈ B m → ‖f₀ (Matrix.opBimodule α u β)‖ ≤
          Real.sqrt ((Q₁ * (α * αᴴ)).trace.re * (Q₂ * (βᴴ * β)).trace.re) := by
      intro m u α β hu
      have hσ_le := hkey_σ m u α β hu
      have hα_tr : 0 ≤ (α * αᴴ).trace.re := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
        have hmul : α i k * star (α i k) = ((‖α i k‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, RCLike.mul_conj]; norm_cast
        rw [hmul, Complex.ofReal_re]
        positivity
      have hβ_tr : 0 ≤ (βᴴ * β).trace.re := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
        have hmul : star (β k i) * β k i = ((‖β k i‖ ^ 2 : ℝ) : ℂ) := by
          rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
        rw [hmul, Complex.ofReal_re]
        positivity
      have hQ₁_ge : (σ₁ * (α * αᴴ)).trace.re ≤ (Q₁ * (α * αᴴ)).trace.re := by
        have : (Q₁ * (α * αᴴ)).trace.re =
            (σ₁ * (α * αᴴ)).trace.re + (δ / n) * (α * αᴴ).trace.re := by
          simp only [Q₁, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
            Matrix.one_mul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [div_pos hδ_pos hn_pos']
      have hQ₂_ge : (σ₂ * (βᴴ * β)).trace.re ≤ (Q₂ * (βᴴ * β)).trace.re := by
        have : (Q₂ * (βᴴ * β)).trace.re =
            (σ₂ * (βᴴ * β)).trace.re + (δ / n) * (βᴴ * β).trace.re := by
          simp only [Q₂, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
            Matrix.one_mul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [div_pos hδ_pos hn_pos']
      have hσ₁_tr_nn : 0 ≤ (σ₁ * (α * αᴴ)).trace.re :=
        posSemidef_trace_mul_nonneg hσ₁_psd (posSemidef_mul_conjTranspose_self' α)
      have hσ₂_tr_nn : 0 ≤ (σ₂ * (βᴴ * β)).trace.re :=
        posSemidef_trace_mul_nonneg hσ₂_psd (Matrix.posSemidef_conjTranspose_mul_self β)
      exact hσ_le.trans (Real.sqrt_le_sqrt (mul_le_mul hQ₁_ge hQ₂_ge hσ₂_tr_nn (by linarith)))
    let M₁ := CFC.sqrt Q₁ᵀ
    let M₂ := CFC.sqrt Q₂ᵀ
    have hM₁_herm : M₁.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q₁ᵀ)).isHermitian
    have hM₂_herm : M₂.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q₂ᵀ)).isHermitian
    have hM₁_sq : M₁ * M₁ = Q₁ᵀ := CFC.sqrt_mul_sqrt_self Q₁ᵀ hQ₁_pd.transpose.posSemidef.nonneg
    have hM₂_sq : M₂ * M₂ = Q₂ᵀ := CFC.sqrt_mul_sqrt_self Q₂ᵀ hQ₂_pd.transpose.posSemidef.nonneg
    have hM₁_det : IsUnit M₁.det := by
      have hdet : M₁.det * M₁.det = Q₁ᵀ.det := by rw [← Matrix.det_mul, hM₁_sq]
      have hpos : 0 < Q₁ᵀ.det := hQ₁_pd.transpose.det_pos
      have hne0 : M₁.det ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hdet; rw [← hdet] at hpos; exact lt_irrefl 0 hpos
      exact isUnit_iff_ne_zero.mpr hne0
    have hM₂_det : IsUnit M₂.det := by
      have hdet : M₂.det * M₂.det = Q₂ᵀ.det := by rw [← Matrix.det_mul, hM₂_sq]
      have hpos : 0 < Q₂ᵀ.det := hQ₂_pd.transpose.det_pos
      have hne0 : M₂.det ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hdet; rw [← hdet] at hpos; exact lt_irrefl 0 hpos
      exact isUnit_iff_ne_zero.mpr hne0
    let A := M₁⁻¹
    let B_mat := M₂⁻¹
    have hA_herm : A.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM₁_herm.eq]
    have hB_herm : B_mat.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, hM₂_herm.eq]
    have hAM₁ : A * M₁ = 1 := Matrix.nonsing_inv_mul M₁ hM₁_det
    have hM₁A : M₁ * A = 1 := Matrix.mul_nonsing_inv M₁ hM₁_det
    have hBM₂ : B_mat * M₂ = 1 := Matrix.nonsing_inv_mul M₂ hM₂_det
    have hM₂B : M₂ * B_mat = 1 := Matrix.mul_nonsing_inv M₂ hM₂_det
    have hAQ₁A : A * Q₁ᵀ * Aᴴ = 1 := by
      rw [hA_herm.eq, ← hM₁_sq]
      calc A * (M₁ * M₁) * A = (A * M₁) * (M₁ * A) := by simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [hAM₁, hM₁A]
        _ = 1 := one_mul 1
    have hBQ₂B : B_matᴴ * Q₂ᵀ * B_mat = 1 := by
      rw [hB_herm.eq, ← hM₂_sq]
      calc B_mat * (M₂ * M₂) * B_mat = (B_mat * M₂) * (M₂ * B_mat) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * 1 := by rw [hBM₂, hM₂B]
        _ = 1 := one_mul 1
    let w' : Matrix (Fin n) (Fin n) W := Matrix.opBimodule A w B_mat
    have hpairing_id : ∀ (m : ℕ) (u : Matrix (Fin m) (Fin m) V)
        (ξ η : Fin m × Fin n → ℂ),
        ∑ i : Fin m, ∑ s' : Fin n, ∑ j : Fin m, ∑ t' : Fin n,
          star (η (i, s')) * pair (u i j) (w' s' t') * ξ (j, t') =
          f₀ (Matrix.opBimodule
            (Matrix.of fun s i ↦ ∑ s' : Fin n, star (η (i, s')) * A s' s) u
            (Matrix.of fun j t ↦ ∑ t' : Fin n, B_mat t t' * ξ (j, t'))) := by
      intro m u ξ η
      simp only [w', Matrix.opBimodule_apply, f₀, LinearMap.flip_apply, scalarMatrixPairing_apply,
        map_sum, map_smul, smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply,
        Matrix.of_apply]
      calc ∑ i : Fin m, ∑ s' : Fin n, ∑ j : Fin m, ∑ t' : Fin n,
            star (η (i, s')) * (∑ s : Fin n, ∑ t : Fin n, (A s' s * B_mat t t') *
              pair (u i j) (w s t)) * ξ (j, t')
          = ∑ i : Fin m, ∑ s' : Fin n, ∑ j : Fin m, ∑ t' : Fin n, ∑ s : Fin n, ∑ t : Fin n,
              (star (η (i, s')) * A s' s) * (B_mat t t' * ξ (j, t')) * pair (u i j) (w s t) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s' _ ↦
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ s : Fin n, ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin m,
              ((∑ s' : Fin n, star (η (i, s')) * A s' s) *
                (∑ t' : Fin n, B_mat t t' * ξ (j, t'))) * pair (u i j) (w s t) := by
            have hswap : ∀ (F : Fin m → Fin n → Fin m → Fin n → Fin n → Fin n → ℂ),
                ∑ i : Fin m, ∑ s' : Fin n, ∑ j : Fin m, ∑ t' : Fin n, ∑ s : Fin n, ∑ t : Fin n,
                  F i s' j t' s t =
                ∑ s : Fin n, ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ s' : Fin n, ∑ t' : Fin n,
                  F i s' j t' s t := by
              intro F
              calc ∑ i, ∑ s', ∑ j, ∑ t', ∑ s, ∑ t, F i s' j t' s t
                  = ∑ i, ∑ s', ∑ j, ∑ s, ∑ t, ∑ t', F i s' j t' s t := by
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s' _ ↦
                      Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
                _ = ∑ i, ∑ s', ∑ s, ∑ t, ∑ j, ∑ t', F i s' j t' s t := by
                    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
                _ = ∑ s, ∑ t, ∑ i, ∑ s', ∑ j, ∑ t', F i s' j t' s t := by
                    calc ∑ i, ∑ s', ∑ s, ∑ t, ∑ j, ∑ t', F i s' j t' s t
                        = ∑ i, ∑ s, ∑ s', ∑ t, ∑ j, ∑ t', F i s' j t' s t :=
                          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                      _ = ∑ s, ∑ i, ∑ s', ∑ t, ∑ j, ∑ t', F i s' j t' s t := Finset.sum_comm
                      _ = ∑ s, ∑ i, ∑ t, ∑ s', ∑ j, ∑ t', F i s' j t' s t :=
                          Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
                            Finset.sum_comm
                      _ = ∑ s, ∑ t, ∑ i, ∑ s', ∑ j, ∑ t', F i s' j t' s t :=
                          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
                _ = ∑ s, ∑ t, ∑ i, ∑ j, ∑ s', ∑ t', F i s' j t' s t :=
                    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
                      Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t' _ ↦ ?_
            ring
    have htrace_bound : ∀ (m : ℕ) (ξ η : EuclideanSpace ℂ (Fin m × Fin n)),
        ‖ξ‖ ≤ 1 → ‖η‖ ≤ 1 →
        let α_η : Matrix (Fin n) (Fin m) ℂ :=
          Matrix.of fun s i ↦ ∑ s' : Fin n, star (η (i, s')) * A s' s
        let β_ξ : Matrix (Fin m) (Fin n) ℂ :=
          Matrix.of fun j t ↦ ∑ t' : Fin n, B_mat t t' * ξ (j, t')
        (Q₁ * (α_η * α_ηᴴ)).trace.re ≤ 1 ∧ (Q₂ * (β_ξᴴ * β_ξ)).trace.re ≤ 1 := by
      intro m ξ η hξ hη
      dsimp only
      set α_η : Matrix (Fin n) (Fin m) ℂ :=
        Matrix.of fun s i ↦ ∑ s' : Fin n, star (η (i, s')) * A s' s
      set β_ξ : Matrix (Fin m) (Fin n) ℂ :=
        Matrix.of fun j t ↦ ∑ t' : Fin n, B_mat t t' * ξ (j, t')
      let E_η : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun s' i ↦ star (η.ofLp (i, s'))
      have hα_fac : α_η = Aᵀ * E_η := by
        ext s i
        simp only [α_η, E_η, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun s' _ ↦ mul_comm _ _
      have hα_tr : (Q₁ * (α_η * α_ηᴴ)).trace.re = ‖η‖ ^ 2 := by
        have htr_c : (Q₁ * (α_η * α_ηᴴ)).trace = (E_η * E_ηᴴ).trace := by
          rw [hα_fac, Matrix.conjTranspose_mul]
          calc (Q₁ * (Aᵀ * E_η * (E_ηᴴ * (Aᵀ)ᴴ))).trace
              = (Q₁ * (Aᵀ * (E_η * E_ηᴴ) * (Aᵀ)ᴴ)).trace := by simp only [Matrix.mul_assoc]
            _ = (Q₁ * (Aᵀ * (E_η * E_ηᴴ) * (Aᵀ)ᴴ))ᵀ.trace := (Matrix.trace_transpose _).symm
            _ = (((Aᵀ)ᴴ)ᵀ * (E_η * E_ηᴴ)ᵀ * A * Q₁ᵀ).trace := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            _ = (Aᴴ * ((E_η * E_ηᴴ)ᵀ * (A * Q₁ᵀ))).trace := by
                have hAT : ((Aᵀ)ᴴ)ᵀ = Aᴴ := by ext i j; simp
                rw [hAT]; simp only [Matrix.mul_assoc]
            _ = ((E_η * E_ηᴴ)ᵀ * (A * Q₁ᵀ * Aᴴ)).trace := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = (E_η * E_ηᴴ).trace := by rw [hAQ₁A, Matrix.mul_one, Matrix.trace_transpose]
        rw [htr_c, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, E_η,
          Matrix.of_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_star, RCLike.star_def, RCLike.conj_mul]
        simp [sq, Complex.mul_re]
      let E_ξ : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun j t' ↦ ξ.ofLp (j, t')
      have hβ_fac : β_ξ = E_ξ * B_matᵀ := by
        ext j t
        simp only [β_ξ, E_ξ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
        exact Finset.sum_congr rfl fun t' _ ↦ mul_comm _ _
      have hβ_tr : (Q₂ * (β_ξᴴ * β_ξ)).trace.re = ‖ξ‖ ^ 2 := by
        have htr_c : (Q₂ * (β_ξᴴ * β_ξ)).trace = (E_ξᴴ * E_ξ).trace := by
          rw [hβ_fac, Matrix.conjTranspose_mul]
          calc (Q₂ * ((B_matᵀ)ᴴ * E_ξᴴ * (E_ξ * B_matᵀ))).trace
              = (Q₂ * ((B_matᵀ)ᴴ * (E_ξᴴ * E_ξ) * B_matᵀ)).trace := by
                simp only [Matrix.mul_assoc]
            _ = (Q₂ * ((B_matᵀ)ᴴ * (E_ξᴴ * E_ξ) * B_matᵀ))ᵀ.trace :=
                (Matrix.trace_transpose _).symm
            _ = (B_mat * ((E_ξᴴ * E_ξ)ᵀ * (B_matᴴ * Q₂ᵀ))).trace := by
                have hBT : ((B_matᵀ)ᴴ)ᵀ = B_matᴴ := by ext i j; simp
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hBT, Matrix.mul_assoc]
            _ = ((E_ξᴴ * E_ξ)ᵀ * (B_matᴴ * Q₂ᵀ * B_mat)).trace := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
            _ = (E_ξᴴ * E_ξ).trace := by rw [hBQ₂B, Matrix.mul_one, Matrix.trace_transpose]
        rw [htr_c, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, E_ξ,
          Matrix.of_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.star_def, RCLike.conj_mul]
        simp [sq, Complex.mul_re]
      exact ⟨hα_tr ▸ (sq_le_one_iff₀ (norm_nonneg η)).mpr hη,
        hβ_tr ▸ (sq_le_one_iff₀ (norm_nonneg ξ)).mpr hξ⟩
    have hw'_pol : w' ∈ QuantumSet.absMatrixPolar pair B n := by
      intro m u hu
      rw [l2OpNorm_matrixPairingProd_le_iff pair u w' zero_le_one]
      intro ξ η hξ hη
      rw [hpairing_id m u ξ η]
      let α_η : Matrix (Fin n) (Fin m) ℂ :=
        Matrix.of fun s i ↦ ∑ s', star (η.ofLp (i, s')) * A s' s
      let β_ξ : Matrix (Fin m) (Fin n) ℂ :=
        Matrix.of fun j t ↦ ∑ t', B_mat t t' * ξ.ofLp (j, t')
      obtain ⟨h1, h2⟩ := htrace_bound m ξ η hξ hη
      have h2_nn : 0 ≤ (Q₂ * (β_ξᴴ * β_ξ)).trace.re :=
        posSemidef_trace_mul_nonneg hQ₂_pd.posSemidef (Matrix.posSemidef_conjTranspose_mul_self β_ξ)
      calc ‖f₀ (Matrix.opBimodule α_η u β_ξ)‖
          ≤ Real.sqrt ((Q₁ * (α_η * α_ηᴴ)).trace.re * (Q₂ * (β_ξᴴ * β_ξ)).trace.re) :=
            hkey_Q m u α_η β_ξ hu
        _ ≤ Real.sqrt (1 * 1) := Real.sqrt_le_sqrt (mul_le_mul h1 h2 h2_nn zero_le_one)
        _ = 1 := by simp
    have hvw' := hv n w' hw'_pol
    have hre_v : Matrix.l2OpNorm (matrixPairingProd pair.flip w' v) =
        Matrix.l2OpNorm (matrixPairingProd pair v w') := by
      let e₁ : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodComm (Fin n) (Fin n)
      have heq : matrixPairingProd pair.flip w' v =
          Matrix.reindex e₁.symm e₁.symm (matrixPairingProd pair v w') := by
        ext ⟨s, i⟩ ⟨t, j⟩
        simp [matrixPairingProd_apply, LinearMap.flip_apply, e₁]
      rw [heq, Matrix.l2OpNorm_reindex]
    rw [hre_v] at hvw'
    have hw_eq_op : w = Matrix.opBimodule M₁ w' M₂ := by
      dsimp only [w']
      rw [Matrix.opBimodule_opBimodule, hM₁A, hBM₂, Matrix.opBimodule_one_one]
    let ηᵥ : EuclideanSpace ℂ (Fin n × Fin n) :=
      WithLp.toLp 2 fun p : Fin n × Fin n ↦ star (M₁ p.1 p.2)
    let ξᵥ : EuclideanSpace ℂ (Fin n × Fin n) :=
      WithLp.toLp 2 fun p : Fin n × Fin n ↦ M₂ p.2 p.1
    have hηᵥ_sq : ‖ηᵥ‖ ^ 2 = Q₁.trace.re := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have h1 : ∀ i a : Fin n, ((‖star (M₁ i a)‖ ^ 2 : ℝ) : ℂ) = M₁ i a * star (M₁ i a) := by
        intro i a
        rw [norm_star, RCLike.star_def, RCLike.mul_conj]; norm_cast
      have hsum_c : ((∑ i : Fin n, ∑ a : Fin n, ‖star (M₁ i a)‖ ^ 2 : ℝ) : ℂ) = Q₁ᵀ.trace := by
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, h1]
        simp only [← hM₁_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hM₁_sym : M₁ a i = star (M₁ i a) := by
          have := congrArg (fun M ↦ M a i) hM₁_herm.eq
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hM₁_sym]
      have hre := congrArg Complex.re hsum_c
      simp only [Complex.ofReal_re, Matrix.trace_transpose] at hre
      simpa [ηᵥ] using hre
    have hξᵥ_sq : ‖ξᵥ‖ ^ 2 = Q₂.trace.re := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have h1 : ∀ j b : Fin n, ((‖M₂ b j‖ ^ 2 : ℝ) : ℂ) = M₂ j b * M₂ b j := by
        intro j b
        have hM₂_sym : M₂ j b = star (M₂ b j) := by
          have := congrArg (fun M ↦ M j b) hM₂_herm.eq
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hM₂_sym, RCLike.star_def, RCLike.conj_mul]; norm_cast
      have hsum_c : ((∑ j : Fin n, ∑ b : Fin n, ‖M₂ b j‖ ^ 2 : ℝ) : ℂ) = Q₂ᵀ.trace := by
        rw [Complex.ofReal_sum]
        simp_rw [Complex.ofReal_sum, h1]
        simp only [← hM₂_sq, Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hre := congrArg Complex.re hsum_c
      simp only [Complex.ofReal_re, Matrix.trace_transpose] at hre
      simpa [ξᵥ] using hre
    have hf₀v_form : f₀ v = ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin n,
        star (ηᵥ (i, a)) * pair (v i j) (w' a b) * ξᵥ (j, b) := by
      simp only [f₀, LinearMap.flip_apply, scalarMatrixPairing_apply, hw_eq_op,
        Matrix.opBimodule_apply, map_sum, map_smul, smul_eq_mul, ηᵥ, ξᵥ, star_star]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    have hf₀v_bound : ‖f₀ v‖ ≤ Matrix.l2OpNorm (matrixPairingProd pair v w') * (‖ηᵥ‖ * ‖ξᵥ‖) := by
      set T := Matrix.toEuclideanRectCLM (matrixPairingProd pair v w')
      have hT_eq : f₀ v = inner ℂ ηᵥ (T ξᵥ) := by
        rw [hf₀v_form, PiLp.inner_apply]
        simp only [Fintype.sum_prod_type, RCLike.inner_apply, starRingEnd_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hTa : (T ξᵥ).ofLp (i, a) =
            ∑ j : Fin n, ∑ b : Fin n, pair (v i j) (w' a b) * ξᵥ (j, b) := by
          have h1 : (T ξᵥ).ofLp (i, a) =
              ∑ x : Fin n × Fin n, matrixPairingProd pair v w' (i, a) x * ξᵥ.ofLp x := rfl
          rw [h1, Fintype.sum_prod_type]
          rfl
        rw [hTa]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hT_eq]
      calc ‖inner ℂ ηᵥ (T ξᵥ)‖ ≤ ‖ηᵥ‖ * ‖T ξᵥ‖ := norm_inner_le_norm ηᵥ (T ξᵥ)
        _ ≤ ‖ηᵥ‖ * (‖T‖ * ‖ξᵥ‖) := mul_le_mul_of_nonneg_left (T.le_opNorm ξᵥ) (norm_nonneg ηᵥ)
        _ = Matrix.l2OpNorm (matrixPairingProd pair v w') * (‖ηᵥ‖ * ‖ξᵥ‖) := by
            rw [Matrix.l2OpNorm_def]; ring
    have hηξ_le : ‖ηᵥ‖ * ‖ξᵥ‖ ≤ 1 + δ := by
      have hsum_sq : ‖ηᵥ‖ ^ 2 + ‖ξᵥ‖ ^ 2 ≤ 2 + 2 * δ := by linarith [hηᵥ_sq, hξᵥ_sq, hQ_tr]
      nlinarith [sq_nonneg (‖ηᵥ‖ - ‖ξᵥ‖)]
    have hf₀v_lt : ‖f₀ v‖ ≤ 1 + δ := by
      calc ‖f₀ v‖ ≤ Matrix.l2OpNorm (matrixPairingProd pair v w') * (‖ηᵥ‖ * ‖ξᵥ‖) := hf₀v_bound
        _ ≤ 1 * (1 + δ) := mul_le_mul hvw' hηξ_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            zero_le_one
        _ = 1 + δ := one_mul _
    have hcontra : ‖f₀ v‖ ≤ 1 + (‖f₀ v‖ - 1) / 2 := hf₀v_lt
    linarith
  · intro hv m w hw
    have hre : Matrix.l2OpNorm (matrixPairingProd pair.flip w v) =
        Matrix.l2OpNorm (matrixPairingProd pair v w) := by
      let e₁ : Fin m × Fin n ≃ Fin n × Fin m := Equiv.prodComm (Fin m) (Fin n)
      have heq : matrixPairingProd pair.flip w v =
          Matrix.reindex e₁.symm e₁.symm (matrixPairingProd pair v w) := by
        ext ⟨s, i⟩ ⟨t, j⟩
        simp [matrixPairingProd_apply, LinearMap.flip_apply, e₁]
      rw [heq, Matrix.l2OpNorm_reindex]
    rw [hre]
    let S_closed : Set (Matrix (Fin n) (Fin n) V) :=
      {u : Matrix (Fin n) (Fin n) V | Matrix.l2OpNorm (matrixPairingProd pair u w) ≤ 1}
    have hclosed : _root_.IsClosed S_closed := by
      let p_w : Seminorm ℂ (Matrix (Fin n) (Fin n) (WeakBilin pair)) :=
        weakQuantumSeminorm pair w n
      have hle : ∀ u : Matrix (Fin n) (Fin n) (WeakBilin pair),
          p_w u ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m, ∑ t : Fin m,
            ‖pair (u i j : V) (w s t)‖ := fun u ↦ by
        change Matrix.l2OpNorm (matrixPairingProd pair (u : Matrix (Fin n) (Fin n) V) w) ≤ _
        rw [l2OpNorm_matrixPairingProd_le_iff pair (u : Matrix (Fin n) (Fin n) V) w
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        intro ξ η hξ hη
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (norm_sum_le _ _).trans ?_
        calc ∑ s : Fin m, ‖∑ j : Fin n, ∑ t : Fin m,
                star (η (i, s)) * pair (u i j : V) (w s t) * ξ (j, t)‖
            ≤ ∑ s : Fin m, ∑ j : Fin n, ∑ t : Fin m,
                ‖pair (u i j : V) (w s t)‖ := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
              have hη_le : ‖star (η (i, s))‖ ≤ 1 := by
                rw [norm_star]; exact (PiLp.norm_apply_le η (i, s)).trans hη
              have hξ_le : ‖ξ (j, t)‖ ≤ 1 := (PiLp.norm_apply_le ξ (j, t)).trans hξ
              calc ‖star (η (i, s)) * pair (u i j : V) (w s t) * ξ (j, t)‖
                  = ‖star (η (i, s))‖ * ‖pair (u i j : V) (w s t)‖ * ‖ξ (j, t)‖ := by simp
                _ ≤ 1 * ‖pair (u i j : V) (w s t)‖ * 1 := mul_le_mul
                    (mul_le_mul_of_nonneg_right hη_le (norm_nonneg _))
                    hξ_le (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
                _ = ‖pair (u i j : V) (w s t)‖ := by ring
          _ = ∑ j : Fin n, ∑ s : Fin m, ∑ t : Fin m,
                ‖pair (u i j : V) (w s t)‖ := Finset.sum_comm
      have hsum_cont : Continuous (fun u : Matrix (Fin n) (Fin n) (WeakBilin pair) ↦
          ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m, ∑ t : Fin m,
            ‖pair (u i j : V) (w s t)‖) := by
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
        refine continuous_finsetSum Finset.univ fun s _ ↦ ?_
        refine continuous_finsetSum Finset.univ fun t _ ↦ ?_
        exact ((WeakBilin.eval_continuous pair (w s t)).comp
          ((continuous_apply j).comp (continuous_apply i))).norm
      have hcont0 : ContinuousAt p_w 0 := by
        rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
        intro ε hε
        have h0 : (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m, ∑ t : Fin m,
            ‖pair ((0 : Matrix (Fin n) (Fin n) (WeakBilin pair)) i j : V) (w s t)‖) = 0 := by
          change (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m, ∑ t : Fin m,
              ‖pair (0 : V) (w s t)‖) = 0
          simp
        have hmem := (hsum_cont.tendsto 0).eventually (Metric.ball_mem_nhds _ hε)
        refine hmem.mono fun u hu ↦ ?_
        rw [h0, dist_zero_right] at hu
        rw [dist_zero_right, Real.norm_of_nonneg (apply_nonneg p_w u)]
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hu
        exact (hle u).trans_lt hu
      have hcont_V : Continuous (fun u : Matrix (Fin n) (Fin n) V ↦
          Matrix.l2OpNorm (matrixPairingProd pair u w)) :=
        (p_w.continuous_of_continuousAt_zero hcont0).comp eₘ.continuous
      exact isClosed_le hcont_V continuous_const
    exact closure_minimal (fun u hu ↦ by
      change Matrix.l2OpNorm (matrixPairingProd pair u w) ≤ 1
      exact hw n u hu) hclosed hv

end

end Papers.arxiv_1811_01170
