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

public import Papers.arxiv_1811_01170.OperatorHilbertBipolar

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Paulsen 2×2 Block Positivity, Self-Duality of `H_o`, and `SOH(n)` Uniqueness (Section 3.6)

Formalization of the second half of Section 3.6 (lines 2258–2488) of Anar Dosi, *Separable
morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking maps*
(`arXiv:1811.01170v2`): Paulsen 2×2 cone unit balls `paulsenMatrix` and `coneUnitBall`, Theorem
`\label{tMm1}` (`H_o` as a self-dual operator system with
`\mathfrak{C}_o^⊞ = \overline{\mathfrak{C}}_o`), Remarks `\label{remBPL1}` and
`\label{remBPL2}`, and `\mathrm{SOH}(n)` uniqueness.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 4. Paulsen 2×2 Block Positivity, Self-Duality, and Theorem `\label{tMm1}` -/

section TheoremTMm1

private lemma dotProduct_toEuclideanRectCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪u, Matrix.toEuclideanRectCLM A v⟫_ℂ := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change star (u.ofLp i) * (A *ᵥ v.ofLp) i = (A *ᵥ v.ofLp) i * star (u.ofLp i); ring

private lemma dotProduct_self_norm_sq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    star v.ofLp ⬝ᵥ v.ofLp = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]; push_cast; simp only [dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.star_def, Complex.conj_mul']

private lemma inv_mul_self_complex {r : ℝ} (hr : r ≠ 0) : (r⁻¹ : ℂ) * (r : ℂ) = 1 := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one]

section PaulsenConeUnitBall

variable {V W : Type*}

/-- Paulsen 2×2 self-adjoint block matrix `[[e_n, ζ], [ζ^*, e_n]]` over `Fin (n + n)`. -/
def paulsenMatrix [AddCommGroup V] [StarAddMonoid V] {n : ℕ} (e : V)
    (ζ : Matrix (Fin n) (Fin n) V) : Matrix (Fin (n + n)) (Fin (n + n)) V :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin n ↦ e) ζ ζᴴ
      (Matrix.diagonal fun _ : Fin n ↦ e))

theorem paulsenMatrix_def [AddCommGroup V] [StarAddMonoid V] {n : ℕ} (e : V)
    (ζ : Matrix (Fin n) (Fin n) V) :
    paulsenMatrix e ζ = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (Matrix.diagonal fun _ : Fin n ↦ e) ζ ζᴴ
        (Matrix.diagonal fun _ : Fin n ↦ e)) := rfl

theorem paulsenMatrix_conjTranspose [AddCommGroup V] [StarAddMonoid V] {e : V}
    (he_star : star e = e) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) V) :
    (paulsenMatrix e ζ)ᴴ = paulsenMatrix e ζ := by
  simp only [paulsenMatrix, Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_conjTranspose, diag_conjTranspose he_star]

/-- Paulsen cone unit ball `\widehat{C} = \{ζ ∈ M_n(V) | [[e_n, ζ], [ζ^*, e_n]] ∈ C_{2n}\}`. -/
def coneUnitBall [AddCommGroup V] [StarAddMonoid V] (e : V) (C : QuantumSet V) :
    QuantumSet V :=
  fun n ↦ {ζ : Matrix (Fin n) (Fin n) V | paulsenMatrix e ζ ∈ C (n + n)}

theorem coneUnitBall_def [AddCommGroup V] [StarAddMonoid V] (e : V) (C : QuantumSet V) :
    coneUnitBall e C = fun n ↦ {ζ : Matrix (Fin n) (Fin n) V | paulsenMatrix e ζ ∈ C (n + n)} :=
  rfl

@[simp] theorem mem_coneUnitBall_iff [AddCommGroup V] [StarAddMonoid V] (e : V)
    (C : QuantumSet V) {n : ℕ} (ζ : Matrix (Fin n) (Fin n) V) :
    ζ ∈ coneUnitBall e C n ↔ paulsenMatrix e ζ ∈ C (n + n) := Iff.rfl

private lemma sum_smul_one_eq [AddCommMonoid V] [Module ℂ V] {n : ℕ} (M : Matrix (Fin n) (Fin n) V)
    (i j : Fin n) (c₁ c₂ : ℂ) :
    (∑ k : Fin n, ∑ l : Fin n,
      ((c₁ • (1 : Matrix (Fin n) (Fin n) ℂ)) i k *
        (c₂ • (1 : Matrix (Fin n) (Fin n) ℂ)) l j) • M k l) =
      (c₁ * c₂) • M i j := by
  rw [Finset.sum_eq_single i (fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ by
    simp [Matrix.one_apply, hk.symm]) (by simp),
    Finset.sum_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp

private lemma posSemidef_fromBlocks_one_iff_l2OpNorm_le_one {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (B : Matrix m n ℂ) :
    (Matrix.fromBlocks (1 : Matrix m m ℂ) B Bᴴ (1 : Matrix n n ℂ)).PosSemidef ↔
      Matrix.l2OpNorm B ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [Matrix.posSemidef_fromBlocks_one_conjTranspose_iff_l2_opNorm_le_one,
    Matrix.l2OpNorm_def, Matrix.l2_opNorm_def]

private lemma hermitian_l2OpNorm_le_one_iff_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) :
    Matrix.l2OpNorm B ≤ 1 ↔ (1 + B).PosSemidef ∧ (1 - B).PosSemidef := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Matrix.toEuclideanRectCLM B
  have hT_sym : T.IsSymmetric := by
    intro x y
    change ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ
    simp only [T, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    change (∑ i, y.ofLp i * star ((B *ᵥ x.ofLp) i)) = ∑ i, (B *ᵥ y.ofLp) i * star (x.ofLp i)
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (B j i) = B i j := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hB
    rw [hij]; ring
  have hre_self : ∀ v : EuclideanSpace ℂ ι, (⟪v, T v⟫_ℂ).im = 0 := fun v ↦ by
    rw [← dotProduct_toEuclideanRectCLM B v v]
    simpa using hB.im_star_dotProduct_mulVec_self v.ofLp
  have hnorm_iff : Matrix.l2OpNorm B ≤ 1 ↔
      ∀ v : EuclideanSpace ℂ ι, |(⟪v, T v⟫_ℂ).re| ≤ ‖v‖ ^ 2 := by
    rw [Matrix.l2OpNorm_def,
      show ‖T‖ = ⨆ x, |T.rayleighQuotient x| from
        ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT_sym]
    constructor
    · intro h v
      by_cases hv : v = 0
      · subst hv; simp [T]
      · have hv2 : 0 < ‖v‖ ^ 2 := by positivity
        have hray : |T.rayleighQuotient v| ≤ 1 :=
          (le_ciSup (T.bddAbove_rayleighQuotient) v).trans h
        rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hv2,
          div_le_one hv2, ContinuousLinearMap.reApplyInnerSelf_apply] at hray
        change |(⟪T v, v⟫_ℂ).re| ≤ ‖v‖ ^ 2 at hray
        rwa [show ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ from hT_sym v v] at hray
    · intro h
      refine ciSup_le fun v ↦ ?_
      by_cases hv : v = 0
      · subst hv; simp
      · have hv2 : 0 < ‖v‖ ^ 2 := by positivity
        rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hv2, div_le_one hv2,
          ContinuousLinearMap.reApplyInnerSelf_apply]
        change |(⟪T v, v⟫_ℂ).re| ≤ ‖v‖ ^ 2
        rw [show ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ from hT_sym v v]
        exact h v
  rw [hnorm_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  have hadd_h : (1 + B).IsHermitian := Matrix.isHermitian_one.add hB
  have hsub_h : (1 - B).IsHermitian := Matrix.isHermitian_one.sub hB
  constructor
  · intro h
    refine ⟨⟨hadd_h, fun ξ ↦ ?_⟩, ⟨hsub_h, fun ξ ↦ ?_⟩⟩
    · let v : EuclideanSpace ℂ ι := WithLp.toLp 2 ξ
      have h1 : star ξ ⬝ᵥ ((1 + B) *ᵥ ξ) =
          ((‖v‖ ^ 2 + (⟪v, T v⟫_ℂ).re : ℝ) : ℂ) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_self_norm_sq v,
          dotProduct_toEuclideanRectCLM B v v]
        exact Complex.ext rfl (by simpa [T] using hre_self v)
      rw [h1, Complex.nonneg_iff]
      exact ⟨by simp only [Complex.ofReal_re]; linarith [(abs_le.mp (h v)).1], rfl⟩
    · let v : EuclideanSpace ℂ ι := WithLp.toLp 2 ξ
      have h1 : star ξ ⬝ᵥ ((1 - B) *ᵥ ξ) =
          ((‖v‖ ^ 2 - (⟪v, T v⟫_ℂ).re : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_self_norm_sq v,
          dotProduct_toEuclideanRectCLM B v v]
        exact Complex.ext rfl (by simpa [T] using hre_self v)
      rw [h1, Complex.nonneg_iff]
      exact ⟨by simp only [Complex.ofReal_re]; linarith [(abs_le.mp (h v)).2], rfl⟩
  · rintro ⟨⟨_, hp⟩, ⟨_, hm⟩⟩ v
    have h1 := (Complex.nonneg_iff.mp (hp v.ofLp)).1
    have h2 := (Complex.nonneg_iff.mp (hm v.ofLp)).1
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_self_norm_sq v,
      dotProduct_toEuclideanRectCLM B v v, Complex.add_re, Complex.ofReal_re] at h1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_self_norm_sq v,
      dotProduct_toEuclideanRectCLM B v v, Complex.sub_re, Complex.ofReal_re] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma eq_zero_of_posSemidef_diag_zero {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i : ι, A i i = 0) : A = 0 := by
  ext i j; exact hA.eq_zero_of_apply_self_eq_zero_left (hdiag i)

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  push_cast; rfl

private lemma half_smul_add_self {V : Type*} [AddCommGroup V] [Module ℂ V] (v : V) :
    (2⁻¹ : ℂ) • v + (2⁻¹ : ℂ) • v = v := by
  rw [← add_smul]; norm_num

private lemma posSemidef_map_star {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : (A.map star).PosSemidef := by
  have := Fintype.ofFinite ι; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨by ext i j; simpa [Matrix.conjTranspose_apply] using
      congrArg star (congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hA.1), fun x ↦ ?_⟩
  have h : star x ⬝ᵥ (A.map star *ᵥ x) = star (star (star x) ⬝ᵥ (A *ᵥ star x)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum]
  have hx := Complex.nonneg_iff.mp (hA.2 (star x))
  rw [h, Complex.nonneg_iff]; simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im]
  exact ⟨hx.1, by linarith [hx.2]⟩

private lemma paulsenMatrix_hadamard_eq [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    {e : V} {n : ℕ}
    {U : Matrix (Fin n) (Fin n) V} (hU_herm : Uᴴ = U) :
    ∃ W : Matrix (Fin (n + n)) (Fin (n + n)) ℂ,
      paulsenMatrix e U = Matrix.opBimodule Wᴴ
        (Matrix.finBlockDiag (Matrix.diagonal (fun _ : Fin n ↦ e) + U)
          (Matrix.diagonal (fun _ : Fin n ↦ e) - U)) W := by
  let e_n : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun _ : Fin n ↦ e
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  let c1 : Matrix (Fin n) (Fin n) ℂ := c • 1
  let W : Matrix (Fin (n + n)) (Fin (n + n)) ℂ := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks c1 c1 c1 (-c1))
  have hsc : star c = c := by simp [c, RCLike.star_def]
  have hc1_h : c1ᴴ = c1 := by simp [c1, Matrix.conjTranspose_smul, hsc]
  have hW_herm : Wᴴ = W := by
    simp only [W, Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, hc1_h,
      Matrix.conjTranspose_neg]
  refine ⟨W, ?_⟩; rw [hW_herm]; ext k l
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective k; obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective l
  have hW : ∀ x y : Fin n ⊕ Fin n,
      W (finSumFinEquiv x) (finSumFinEquiv y) = Matrix.fromBlocks c1 c1 c1 (-c1) x y :=
    fun x y ↦ by simp [W, Matrix.reindex_apply]
  have hD : ∀ x y : Fin n ⊕ Fin n,
      Matrix.finBlockDiag (e_n + U) (e_n - U) (finSumFinEquiv x) (finSumFinEquiv y) =
        Matrix.fromBlocks (e_n + U) 0 0 (e_n - U) x y := fun x y ↦ by
    rw [Matrix.finBlockDiag_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hP : paulsenMatrix e U (finSumFinEquiv a) (finSumFinEquiv b) =
      Matrix.fromBlocks e_n U U e_n a b := by
    rw [paulsenMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, hU_herm]
  rw [hP, Matrix.opBimodule_apply, ← Equiv.sum_comp finSumFinEquiv]
  simp_rw [← Equiv.sum_comp finSumFinEquiv]
  rw [show (∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n,
      (W (finSumFinEquiv a) (finSumFinEquiv x) * W (finSumFinEquiv y) (finSumFinEquiv b)) •
        Matrix.finBlockDiag (e_n + U) (e_n - U) (finSumFinEquiv x) (finSumFinEquiv y)) =
      ∑ x : Fin n ⊕ Fin n, ∑ y : Fin n ⊕ Fin n,
        (Matrix.fromBlocks c1 c1 c1 (-c1) a x * Matrix.fromBlocks c1 c1 c1 (-c1) y b) •
          Matrix.fromBlocks (e_n + U) 0 0 (e_n - U) x y by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hW a x, hW y b, hD x y]]
  simp_rw [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, smul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  have hc1_neg : ∀ x y : Fin n, (-c1) x y = ((-c) • (1 : Matrix (Fin n) (Fin n) ℂ)) x y :=
    fun x y ↦ by simp [c1]
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
  · rw [sum_smul_one_eq (e_n + U) i j c c, sum_smul_one_eq (e_n - U) i j c c,
      inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.sub_apply, smul_add, smul_sub,
      show (2⁻¹ : ℂ) • e_n i j + (2⁻¹ : ℂ) • U i j + ((2⁻¹ : ℂ) • e_n i j - (2⁻¹ : ℂ) • U i j) =
        (2⁻¹ : ℂ) • e_n i j + (2⁻¹ : ℂ) • e_n i j by abel, half_smul_add_self]
  · simp_rw [hc1_neg]
    rw [sum_smul_one_eq (e_n + U) i j c c, sum_smul_one_eq (e_n - U) i j c (-c), mul_neg,
      inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.sub_apply, smul_add, smul_sub]
    module
  · simp_rw [hc1_neg]
    rw [sum_smul_one_eq (e_n + U) i j c c, sum_smul_one_eq (e_n - U) i j (-c) c, neg_mul,
      inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.sub_apply, smul_add, smul_sub]
    module
  · simp_rw [hc1_neg]
    rw [sum_smul_one_eq (e_n + U) i j c c, sum_smul_one_eq (e_n - U) i j (-c) (-c), neg_mul_neg,
      inv_sqrt_two_mul_self, Matrix.add_apply, Matrix.sub_apply, smul_add, smul_sub]
    module

private lemma diag_add_mem_of_coneUnitBall_mem [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    {e : V} {C : QuantumSet V} (hC : IsQuantumCone C) {n : ℕ}
    {U : Matrix (Fin n) (Fin n) V} (hU_herm : Uᴴ = U) (hU : U ∈ coneUnitBall e C n) :
    Matrix.diagonal (fun _ : Fin n ↦ e) + U ∈ C n := by
  let e_n : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun _ : Fin n ↦ e
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  let V₁ : Matrix (Fin (n + n)) (Fin n) ℂ := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
    (Matrix.of fun a j ↦ (c • (1 : Matrix (Fin n) (Fin n) ℂ)) (Sum.elim id id a) j)
  have hplus : e_n + U = Matrix.opBimodule V₁ᴴ (paulsenMatrix e U) V₁ := by
    have hcc : c * c = (2⁻¹ : ℂ) := inv_sqrt_two_mul_self
    ext i j; simp only [Matrix.opBimodule_apply, Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp finSumFinEquiv]; simp_rw [← Equiv.sum_comp finSumFinEquiv]
    have hV₁ : ∀ a k, V₁ (finSumFinEquiv a) k = (c • (1 : Matrix (Fin n) (Fin n) ℂ))
        (Sum.elim id id a) k := fun a k ↦ by simp [V₁, Matrix.reindex_apply]
    have hV₁s : ∀ a k, star (V₁ (finSumFinEquiv a) k) = (c • (1 : Matrix (Fin n) (Fin n) ℂ))
        k (Sum.elim id id a) := fun a k ↦ by
      rw [hV₁]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, eq_comm]
      split_ifs <;> simp [c]
    have hP : ∀ a b, paulsenMatrix e U (finSumFinEquiv a) (finSumFinEquiv b) =
        Matrix.fromBlocks e_n U U e_n a b := fun a b ↦ by
      rw [paulsenMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply, hU_herm]
    simp_rw [hV₁s, hV₁, hP, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, id_eq,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib, sum_smul_one_eq _ i j c c, hcc]
    rw [Matrix.add_apply, show (2⁻¹ : ℂ) • e_n i j + (2⁻¹ : ℂ) • U i j +
        ((2⁻¹ : ℂ) • U i j + (2⁻¹ : ℂ) • e_n i j) =
        ((2⁻¹ : ℂ) • e_n i j + (2⁻¹ : ℂ) • e_n i j) + ((2⁻¹ : ℂ) • U i j + (2⁻¹ : ℂ) • U i j) by
      abel, half_smul_add_self, half_smul_add_self]
  exact hplus ▸ hC.opBimodule_mem V₁ hU

private lemma posSemidef_matrixPairingProd_flip_paulsenMatrix [AddCommGroup V] [Module ℂ V]
    [StarAddMonoid V] [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hp : IsDualStarPair pair) {e : V} {n m : ℕ}
    (ζ : Matrix (Fin n) (Fin n) V) {w : Matrix (Fin m) (Fin m) W}
    (hw_herm : wᴴ = w) (hw_unit : ∀ i j : Fin m, pair e (w i j) = if i = j then 1 else 0) :
    (matrixPairingProd pair.flip w (paulsenMatrix e ζ)).PosSemidef ↔
      Matrix.l2OpNorm (matrixPairingProd pair ζ w) ≤ 1 := by
  let eIdx : (Fin n ⊕ Fin n) × Fin m ≃ Fin (n + n) × Fin m :=
    Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin m))
  let eFlip : Fin m × Fin (n + n) ≃ (Fin n × Fin m) ⊕ (Fin n × Fin m) :=
    ((Equiv.prodComm (Fin m) (Fin (n + n))).trans eIdx.symm).trans
      (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m))
  let B : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := matrixPairingProd pair ζ w
  have hB_conj : matrixPairingProd pair ζᴴ w = Bᴴ := by
    have h1 := hp.matrixPairingProd_conjTranspose_conjTranspose ζ w; rwa [hw_herm] at h1
  rw [show matrixPairingProd pair.flip w (paulsenMatrix e ζ) =
      (Matrix.fromBlocks (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) B Bᴴ 1).submatrix
        eFlip eFlip by
    ext ⟨s, k⟩ ⟨t, l⟩
    obtain ⟨ak, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨al, rfl⟩ := finSumFinEquiv.surjective l
    have hflip : ∀ (a : Fin n ⊕ Fin n) (u : Fin m),
        eFlip (u, finSumFinEquiv a) = Sum.map (·, u) (·, u) a := fun a u ↦ by
      dsimp only [eFlip, eIdx]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_symm,
        Equiv.prodCongr_apply]
      change Equiv.sumProdDistrib (Fin n) (Fin n) (Fin m)
        (finSumFinEquiv.symm (finSumFinEquiv a), u) = Sum.map (·, u) (·, u) a
      rw [Equiv.symm_apply_apply]; rcases a with x | x <;> rfl
    rw [Matrix.submatrix_apply, hflip ak s, hflip al t, matrixPairingProd_apply,
      LinearMap.flip_apply, paulsenMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases ak with i | i <;> rcases al with j | j <;>
      simp only [Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, B, ← hB_conj,
        matrixPairingProd_apply]
    · by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, hw_unit s t]
        by_cases hst : s = t <;> simp [Matrix.one_apply, hst]
      · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Matrix.one_apply]
        simp [hij]
    · by_cases hij : i = j
      · subst hij; rw [Matrix.diagonal_apply_eq, hw_unit s t]
        by_cases hst : s = t <;> simp [Matrix.one_apply, hst]
      · rw [Matrix.diagonal_apply_ne _ hij, map_zero, Matrix.one_apply]
        simp [hij],
    Matrix.posSemidef_submatrix_equiv, posSemidef_fromBlocks_one_iff_l2OpNorm_le_one]

/-- **Paulsen–quantum-polar bridge**: for `S ⊆q M(W)_{he}`, `\widehat{S^⊞} = S^⊙`
(lines 2288–2295). -/
theorem coneUnitBall_quantumPolar_eq_absMatrixPolar [AddCommGroup V] [Module ℂ V]
    [StarAddMonoid V] [AddCommGroup W] [Module ℂ W] [StarAddMonoid W]
    {pair : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}
    (hp : IsDualStarPair pair) {e : V} (he_star : star e = e)
    {S : QuantumSet W} (hS : S ⊆q hermUnitSlice pair e) :
    coneUnitBall e (quantumPolar pair.flip S) = QuantumSet.absMatrixPolar pair.flip S := by
  ext n ζ; rw [mem_coneUnitBall_iff, mem_quantumPolar_iff, QuantumSet.mem_absMatrixPolar_iff]
  refine ⟨fun ⟨_, hpsd⟩ m w hw ↦ ?_, fun hnorm ↦ ⟨paulsenMatrix_conjTranspose he_star ζ,
    fun m w hw ↦ ?_⟩⟩
  · have hw_slice := (mem_hermUnitSlice_iff pair e w).mp (hS m hw)
    rw [l2OpNorm_matrixPairingProd_flip_eq]
    exact (posSemidef_matrixPairingProd_flip_paulsenMatrix hp ζ hw_slice.1 hw_slice.2).mp
      (hpsd m w hw)
  · have hw_slice := (mem_hermUnitSlice_iff pair e w).mp (hS m hw)
    rw [posSemidef_matrixPairingProd_flip_paulsenMatrix hp ζ hw_slice.1 hw_slice.2,
      ← l2OpNorm_matrixPairingProd_flip_eq]
    exact hnorm m w hw

end PaulsenConeUnitBall

section SelfDualityAndTMm1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

omit [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] in
private lemma ohMatrixNorm_map_toConj {m n : ℕ} (ζ : Matrix (Fin m) (Fin n) H) :
    ohMatrixNorm (ζ.map toConj) = ohMatrixNorm ζ := by
  refine (sq_eq_sq₀ (ohMatrixNorm_nonneg _) (ohMatrixNorm_nonneg _)).mp ?_
  rw [ohMatrixNorm_sq, ohMatrixNorm_sq,
    show matrixPairingProd hilbertPairing (ζ.map toConj) ((ζ.map toConj).map toConj) =
        Matrix.reindex (Equiv.prodComm _ _).symm (Equiv.prodComm _ _).symm
          (matrixPairingProd hilbertPairing ζ (ζ.map toConj)) by
      ext ⟨i, s⟩ ⟨j, t⟩; simp [matrixPairingProd_apply], Matrix.l2OpNorm_reindex]

omit [StarModule ℂ H] [IsHilbertStarSpace H] in
private lemma mem_ohHermPerpBall_toConj_iff {e : H} {n : ℕ}
    (w : Matrix (Fin n) (Fin n) (ConjHilbert H)) :
    w ∈ ohHermPerpBall (toConj e) n ↔ w.map ConjHilbert.ofConj ∈ ohHermPerpBall e n := by
  let η : Matrix (Fin n) (Fin n) H := w.map ConjHilbert.ofConj
  have hw : w = η.map toConj := by ext i j; rfl
  have hnorm : ohMatrixNorm η = ohMatrixNorm w := by conv_rhs => rw [hw, ohMatrixNorm_map_toConj]
  rw [mem_ohHermPerpBall_iff, mem_ohHermPerpBall_iff, hnorm]
  have hperp : coeffMatrix w (toConj e) = 0 ↔ coeffMatrix η e = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i j <;>
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) h <;>
      simp only [η, coeffMatrix_apply, Matrix.map_apply, inner_conjHilbert, ofConj_toConj,
        Matrix.zero_apply] at hij ⊢ <;> rw [← inner_conj_symm, hij, map_zero]
  exact and_congr Iff.rfl (and_congr
    ⟨fun h ↦ by ext i j; exact congrArg ConjHilbert.ofConj (congrArg (fun M ↦ M i j) h),
     fun h ↦ by rw [hw, map_toConj_conjTranspose η]; exact congrArg (Matrix.map · toConj) h⟩ hperp)

/-- `\widehat{\mathfrak{C}_o} = \mathfrak{B}_e` (lines 2323–2326). -/
theorem coneUnitBall_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    coneUnitBall e (ohQuantumCone e) = ohUnitBall e := by
  rw [ohQuantumCone_eq_quantumPolar he_star he_norm]
  exact coneUnitBall_quantumPolar_eq_absMatrixPolar isDualStarPair_hilbertPairing he_star
    (conjOhStateSet_subset_hermUnitSlice he_star he_norm)

/-- General inclusion `\mathcal{S}(C) ⊆q \widehat{C}^⊙ ∩q M(W)_{he}`. -/
theorem matricialStateSpace_subset_absMatrixPolar_coneUnitBall (e : H) (C : QuantumSet H) :
    matricialStateSpace hilbertPairing e C ⊆q
      QuantumSet.absMatrixPolar hilbertPairing (coneUnitBall e C) ∩q
        hermUnitSlice hilbertPairing e := fun m w ⟨hpol, hunit⟩ ↦
  ⟨fun n ζ hζ ↦ (posSemidef_matrixPairingProd_flip_paulsenMatrix
      isDualStarPair_hilbertPairing ζ hpol.1 ((mem_unitSlice_iff hilbertPairing e w).mp hunit)).mp
      (by rw [show matrixPairingProd hilbertPairing.flip w (paulsenMatrix e ζ) =
            (matrixPairingProd hilbertPairing (paulsenMatrix e ζ) w).submatrix
              (Equiv.prodComm _ _) (Equiv.prodComm _ _) by
            ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply], Matrix.posSemidef_submatrix_equiv]
          exact hpol.2 (n + n) (paulsenMatrix e ζ) hζ), ⟨hpol.1, hunit⟩⟩

/-- **Theorem `\label{tMm1}`**: `\mathcal{S}(\mathfrak{C}_o) = \overline{\mathfrak{B}_h^e} +
\overline{\mathfrak{e}}` (lines 2261–2262). -/
theorem matricialStateSpace_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    matricialStateSpace hilbertPairing e (ohQuantumCone e) = conjOhStateSet e := by
  refine QuantumSet.subset_antisymm ?_ fun n w hw ↦
    ⟨ohQuantumCone_eq_quantumPolar he_star he_norm ▸ subset_quantumBipolar hilbertPairing.flip
      (fun m u hu ↦ (conjOhStateSet_subset_hermUnitSlice he_star he_norm m hu).1) n hw,
     (conjOhStateSet_subset_hermUnitSlice he_star he_norm n hw).2⟩
  have h1 := matricialStateSpace_subset_absMatrixPolar_coneUnitBall e (ohQuantumCone e)
  rwa [coneUnitBall_ohQuantumCone he_star he_norm, lBP1 he_star he_norm] at h1

/-- Conjugate quantum cone identity `\mathfrak{C}_o^{\overline{H}}(\overline{e}) =
\overline{\mathfrak{C}_o}` (lines 2263–2265). -/
theorem ohQuantumCone_toConj_eq {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    ohQuantumCone (toConj e) = QuantumSet.map toConj (ohQuantumCone e) := by
  have hball_conj : ohHermPerpBall (toConj e) = QuantumSet.map toConj (ohHermPerpBall e) := by
    ext n w; rw [mem_ohHermPerpBall_toConj_iff]
    refine ⟨fun h ↦ ⟨w.map ConjHilbert.ofConj, h, by ext i j; rfl⟩, fun ⟨η', hη', heq⟩ ↦ ?_⟩
    rwa [show η' = w.map ConjHilbert.ofConj by
      ext i j; exact congrArg ConjHilbert.ofConj (congrArg (fun M ↦ M i j) heq)] at hη'
  have he_cs : star (toConj e) = toConj e := by rw [← toConj_star, he_star]
  ext n w; let η : Matrix (Fin n) (Fin n) H := w.map ConjHilbert.ofConj
  have hw : w = η.map toConj := by ext i j; rfl
  rw [ohQuantumCone_eq_quantumPolar he_cs (by simp [he_norm]), hball_conj, mem_quantumPolar_iff]
  refine ⟨fun ⟨hw_herm, hpsd⟩ ↦ ⟨η, ?_, hw.symm⟩, fun ⟨η', hη', heq⟩ ↦ ?_⟩
  · rw [ohQuantumCone_eq_quantumPolar he_star he_norm, mem_quantumPolar_iff]
    refine ⟨by ext i j; exact congrArg ConjHilbert.ofConj (congrArg (fun M ↦ M i j) hw_herm),
      fun m _ ⟨_, ⟨θ, hθ, rfl⟩, _, hu, hsum⟩ ↦ ?_⟩
    have hu' : _ = Matrix.diagonal (fun _ : Fin m ↦ toConj e) := hu; rw [hsum, hu']
    let z : Matrix (Fin m) (Fin m) (ConjHilbert (ConjHilbert H)) :=
      (θ.map toConj).map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e))
    rw [show matrixPairingProd hilbertPairing.flip
        (θ.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)) η =
        (matrixPairingProd hilbertPairing.flip z w).map star by
      ext ⟨s, i⟩ ⟨t, j⟩; by_cases hst : s = t <;> simp [z, hw, hst, matrixPairingProd_apply]]
    exact posSemidef_map_star (hpsd m z
      ⟨(θ.map toConj).map toConj, ⟨θ.map toConj, ⟨θ, hθ, rfl⟩, rfl⟩,
        Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e)), rfl, rfl⟩)
  · have hη_pol := (mem_quantumPolar_iff _ _ _).mp
      ((ohQuantumCone_eq_quantumPolar he_star he_norm ▸ hη'))
    refine ⟨heq ▸ map_toConj_conjTranspose η' ▸ congrArg (Matrix.map · toConj) hη_pol.1,
      fun m _ ⟨_, ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩, _, hu, hsum⟩ ↦ ?_⟩
    have hu' : _ = Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e)) := hu
    rw [← heq, hsum, hu']
    let u : Matrix (Fin m) (Fin m) (ConjHilbert H) :=
      θ.map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj e)
    rw [show matrixPairingProd hilbertPairing.flip
        ((θ.map toConj).map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e)))
        (η'.map toConj) = (matrixPairingProd hilbertPairing.flip u η').map star by
      ext ⟨s, i⟩ ⟨t, j⟩; by_cases hst : s = t <;> simp [u, hst, matrixPairingProd_apply]]
    exact posSemidef_map_star (hη_pol.2 m u
      ⟨θ.map toConj, ⟨θ, hθ, rfl⟩, Matrix.diagonal (fun _ : Fin m ↦ toConj e), rfl, rfl⟩)

omit [StarModule ℂ H] [IsHilbertStarSpace H] in
/-- `\mathfrak{B}_h^e + \mathfrak{e} ⊆q \mathfrak{C}_o` (lines 2460, 2480). -/
theorem ohStateSet_subset_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    ohStateSet e ⊆q ohQuantumCone e := by
  intro n ζ hζ
  obtain ⟨η₀, hη₀, rfl⟩ := (mem_ohStateSet_iff ζ).mp hζ; rw [mem_ohHermPerpBall_iff] at hη₀
  rw [mem_ohQuantumCone_iff]
  refine ⟨by rw [Matrix.conjTranspose_add, hη₀.2.1, diag_conjTranspose he_star], fun m a ↦ ?_⟩
  have h0_ij : ∀ i j, ⟪e, η₀ i j⟫_ℂ = 0 := fun i j ↦ congrArg (fun M ↦ M i j) hη₀.2.2
  have hee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he_norm]; norm_num
  rw [show (η₀ + Matrix.diagonal fun _ : Fin n ↦ e).map (projPerp e) = η₀ by
    ext i j; by_cases hij : i = j <;>
      simp [projPerp_apply, hij, inner_add_right, h0_ij, he_norm]]
  let S : ℝ := ∑ i : Fin n, ∑ k : Fin m, ‖a i k‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [show ((coeffMatrix (Matrix.opBimodule aᴴ
      (η₀ + Matrix.diagonal fun _ : Fin n ↦ e) a) e).trace).re = S by
    rw [show (coeffMatrix (Matrix.opBimodule aᴴ
        (η₀ + Matrix.diagonal fun _ : Fin n ↦ e) a) e).trace =
        ∑ i : Fin n, ∑ k : Fin m, ((‖a i k‖ ^ 2 : ℝ) : ℂ) by
      simp only [Matrix.trace, Matrix.diag, coeffMatrix_apply, Matrix.opBimodule_apply,
        Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.diagonal_apply, inner_sum,
        inner_smul_right, inner_add_right]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single i (fun l _ hl ↦ by
        simp [h0_ij i l, Ne.symm hl]) (by simp)]
      simp [h0_ij i i, Complex.conj_mul', he_norm]]
    simp only [S, Complex.re_sum, Complex.ofReal_re]]
  refine Real.sSup_le (fun _ ⟨_, ⟨θ, hθ, rfl⟩, hr⟩ ↦ hr ▸ ?_) hS_nn
  let B := matrixPairingProd hilbertPairing η₀ (θ.map toConj)
  have hB_norm : Matrix.l2OpNorm B ≤ 1 := (pisier_matrix_schwarz η₀ θ).trans <|
    (mul_le_mul hη₀.1 hθ (ohMatrixNorm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  let ξ : EuclideanSpace ℂ (Fin n × Fin m) := WithLp.toLp 2 fun p ↦ a p.1 p.2
  rw [scalarMatrixPairing_opBimodule_conjTranspose, dotProduct_toEuclideanRectCLM B ξ ξ]
  calc ‖⟪ξ, Matrix.toEuclideanRectCLM B ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖Matrix.toEuclideanRectCLM B ξ‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖Matrix.toEuclideanRectCLM B‖ * ‖ξ‖) :=
      mul_le_mul_of_nonneg_left ((Matrix.toEuclideanRectCLM B).le_opNorm ξ) (norm_nonneg ξ)
    _ = ‖ξ‖ ^ 2 * Matrix.l2OpNorm B := by rw [Matrix.l2OpNorm_def]; ring
    _ ≤ S * 1 := by
      rw [show ‖ξ‖ ^ 2 = S by rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]]
      exact mul_le_mul_of_nonneg_left hB_norm hS_nn
    _ = S := mul_one S

private lemma ohQuantumCone_toConj_eq_quantumPolar_ohStateSet {e : H}
    (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    ohQuantumCone (toConj e) = quantumPolar hilbertPairing (ohStateSet e) := by
  have he_cs : star (toConj e) = toConj e := by rw [← toConj_star, he_star]
  ext n w
  rw [ohQuantumCone_eq_quantumPolar he_cs (by simp [he_norm]), mem_quantumPolar_iff,
    mem_quantumPolar_iff]
  refine and_congr Iff.rfl ⟨fun h m ζ hζ ↦ ?_, fun h m z hz ↦ ?_⟩
  · obtain ⟨η, hη, rfl⟩ := (mem_ohStateSet_iff ζ).mp hζ
    let z : Matrix (Fin m) (Fin m) (ConjHilbert (ConjHilbert H)) :=
      (η.map toConj).map toConj + Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e))
    rw [show matrixPairingProd hilbertPairing (η + Matrix.diagonal fun _ : Fin m ↦ e) w =
        matrixPairingProd hilbertPairing.flip z w by
      ext ⟨i, s⟩ ⟨j, t⟩; by_cases hij : i = j <;> simp [z, hij, matrixPairingProd_apply]]
    exact h m z ⟨(η.map toConj).map toConj,
      ⟨η.map toConj, (mem_ohHermPerpBall_toConj_iff _).mpr hη, rfl⟩,
      Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e)), rfl, rfl⟩
  · obtain ⟨_, ⟨θ, hθ, rfl⟩, _, hu, rfl⟩ := hz
    rw [show _ = Matrix.diagonal (fun _ : Fin m ↦ toConj (toConj e)) from hu]
    let η : Matrix (Fin m) (Fin m) H := θ.map ConjHilbert.ofConj
    rw [show matrixPairingProd hilbertPairing.flip
        (θ.map toConj + Matrix.diagonal fun _ : Fin m ↦ toConj (toConj e)) w =
        matrixPairingProd hilbertPairing (η + Matrix.diagonal fun _ : Fin m ↦ e) w by
      ext ⟨i, s⟩ ⟨j, t⟩; by_cases hij : i = j <;> simp [η, hij, matrixPairingProd_apply]]
    exact h m (η + Matrix.diagonal fun _ : Fin m ↦ e)
      ((mem_ohStateSet_iff _).mpr ⟨η, (mem_ohHermPerpBall_toConj_iff θ).mp hθ, rfl⟩)

/-- **Self-duality of `\mathfrak{C}_o`** (lines 2331–2378):
`\mathfrak{C}_o^⊞ = \overline{\mathfrak{C}}_o` and
`\mathcal{S}(\overline{\mathfrak{C}}_o) = \mathfrak{B}_h^e + \mathfrak{e}`. -/
theorem quantumPolar_ohQuantumCone {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    quantumPolar hilbertPairing (ohQuantumCone e) = QuantumSet.map toConj (ohQuantumCone e) ∧
      matricialStateSpace hilbertPairing.flip (toConj e)
        (QuantumSet.map toConj (ohQuantumCone e)) = ohStateSet e := by
  have he_cs : star (toConj e) = toConj e := by rw [← toConj_star, he_star]
  have he_cn : ‖toConj e‖ = 1 := by simp [he_norm]
  let D := ohQuantumCone (toConj e)
  have hD_eq : D = QuantumSet.map toConj (ohQuantumCone e) :=
    ohQuantumCone_toConj_eq he_star he_norm
  have hD_pol : D = quantumPolar hilbertPairing (ohStateSet e) :=
    ohQuantumCone_toConj_eq_quantumPolar_ohStateSet he_star he_norm
  have hD_unital := isUnitalQuantumCone_ohQuantumCone he_cs he_cn
  have hSD_flip : matricialStateSpace hilbertPairing.flip (toConj e) D = ohStateSet e := by
    ext n ζ
    have hiff : ζ ∈ matricialStateSpace hilbertPairing.flip (toConj e) D n ↔
        (ζ.map toConj).map toConj ∈ matricialStateSpace hilbertPairing (toConj e) D n := by
      rw [mem_matricialStateSpace_iff, mem_matricialStateSpace_iff]
      refine and_congr ⟨fun ⟨hζ_h, hpsd⟩ ↦
          ⟨by rw [map_toConj_conjTranspose, map_toConj_conjTranspose, hζ_h], fun m w hw ↦ ?_⟩,
        fun ⟨h2_h, hpsd⟩ ↦
          ⟨by ext i j
              exact congrArg (fun z : ConjHilbert (ConjHilbert H) ↦ z.ofConj.ofConj)
                (congrArg (fun M ↦ M i j) h2_h), fun m w hw ↦ ?_⟩⟩
        (forall₂_congr fun i j ↦ by simp [hilbertPairing_apply])
      · rw [show matrixPairingProd hilbertPairing w ((ζ.map toConj).map toConj) =
          matrixPairingProd hilbertPairing.flip w ζ by
            ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply]]
        exact hpsd m w hw
      · rw [show matrixPairingProd hilbertPairing.flip w ζ =
          matrixPairingProd hilbertPairing w ((ζ.map toConj).map toConj) by
            ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply]]
        exact hpsd m w hw
    rw [hiff, matricialStateSpace_ohQuantumCone he_cs he_cn, mem_conjOhStateSet_iff,
      mem_ohStateSet_iff]
    refine ⟨fun ⟨θ, hθ, heq⟩ ↦ ⟨θ.map ConjHilbert.ofConj,
      (mem_ohHermPerpBall_toConj_iff θ).mp hθ, by
        ext i j; have hij := congrArg (fun M : Matrix (Fin n) (Fin n) (ConjHilbert (ConjHilbert H))
          ↦ (M i j).ofConj.ofConj) heq
        by_cases h : i = j <;> simpa [h] using hij⟩,
      fun ⟨η, hη, hζ_eq⟩ ↦ ⟨η.map toConj, (mem_ohHermPerpBall_toConj_iff _).mpr hη, by
        rw [hζ_eq]; ext i j; by_cases hij : i = j <;> simp [hij]⟩⟩
  have hpol_eq : quantumPolar hilbertPairing (ohQuantumCone e) = D := by
    refine QuantumSet.subset_antisymm
      (hD_pol ▸ quantumPolar_antitone hilbertPairing
        (ohStateSet_subset_ohQuantumCone he_star he_norm)) ?_
    have hD_closed : ∀ n,
        _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing.flip)) (D n) :=
      hD_pol ▸ isClosed_quantumPolar hilbertPairing isDualStarPair_hilbertPairing
        isDualPair_hilbertPairing.2 (ohStateSet e)
    have hD_bip : quantumPolar hilbertPairing (quantumPolar hilbertPairing.flip D) = D := by
      have h1 := t1_bipolar isDualStarPair_hilbertPairing.flip hD_unital.isQuantumCone hD_closed
        ⟨1, Matrix.diagonal fun _ : Fin 1 ↦ toConj e, hD_unital.unit_mem_level 1⟩
      rwa [LinearMap.flip_flip] at h1
    have hsub_C : ohQuantumCone e ⊆q quantumPolar hilbertPairing.flip D := by
      have hpolD_unital : IsUnitalQuantumCone e (quantumPolar hilbertPairing.flip D) :=
        (isUnitalQuantumCone_maxQuantization hilbertPairing
            (isUnitalCone_hilbertCone he_star he_norm)).mono
          (isQuantumCone_quantumPolar hilbertPairing.flip D)
          ((tmax32 he_star he_norm).2 ▸ quantumPolar_antitone hilbertPairing.flip
            (subset_minQuantization_of_quantization isDualStarPair_hilbertPairing.flip
              isDualPair_hilbertPairing.1 (isUnitalCone_hilbertCone he_cs he_cn)
              hD_unital.isQuantumCone (levelOneSlice_ohQuantumCone he_cs he_cn).le))
      have hS_eq : matricialStateSpace hilbertPairing e (quantumPolar hilbertPairing.flip D) =
          conjOhStateSet e := by
        refine QuantumSet.subset_antisymm ?_ fun n w hw ↦ ?_
        · intro n w ⟨hpol, hunit⟩; rw [hD_bip] at hpol
          obtain ⟨hη₀_h, hη₀_p, hw_dec⟩ := hermUnitSlice_hilbert_decomp he_star he_norm
            ⟨hD_unital.isQuantumCone.hermitian hpol, hunit⟩
          let η₀ : Matrix (Fin n) (Fin n) H :=
            w.map ConjHilbert.ofConj - Matrix.diagonal (fun _ : Fin n ↦ e)
          change η₀ᴴ = η₀ at hη₀_h; change coeffMatrix η₀ e = 0 at hη₀_p
          change w = η₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e) at hw_dec
          refine (mem_conjOhStateSet_iff w).mpr ⟨η₀, (mem_ohHermPerpBall_iff η₀).mpr
            ⟨ohMatrixNorm_le_one_of_scaled_l2OpNorm fun hpos ↦ ?_, hη₀_h, hη₀_p⟩, hw_dec⟩
          let ζ := ((ohMatrixNorm η₀)⁻¹ : ℂ) • η₀
          have hζ_mem := inv_norm_smul_mem_ohHermPerpBall hη₀_h hη₀_p hpos
          have hζ_neg : -ζ ∈ ohHermPerpBall e n := (mem_ohHermPerpBall_iff (-ζ)).mpr
            ⟨by rw [← neg_one_smul ℂ ζ, ohMatrixNorm_smul, norm_neg, norm_one, one_mul]
                exact hζ_mem.1,
             by rw [Matrix.conjTranspose_neg, hζ_mem.2.1],
             by ext i j; simp [coeffMatrix_apply, show ⟪e, ζ i j⟫_ℂ = 0 from
                  congrArg (fun M ↦ M i j) hζ_mem.2.2]⟩
          rw [hD_pol] at hpol
          let B := matrixPairingProd hilbertPairing ζ (η₀.map toConj)
          have h1p : (1 + B).PosSemidef := by
            have hp := hpol.2 n (ζ + Matrix.diagonal fun _ : Fin n ↦ e)
              ((mem_ohStateSet_iff _).mpr ⟨ζ, hζ_mem, rfl⟩)
            rwa [hw_dec, matrixPairingProd_add_diag_unit he_norm hζ_mem.2.2 hη₀_p] at hp
          have h1m : (1 - B).PosSemidef := by
            have hm := hpol.2 n (-ζ + Matrix.diagonal fun _ : Fin n ↦ e)
              ((mem_ohStateSet_iff _).mpr ⟨-ζ, hζ_neg, rfl⟩)
            rwa [hw_dec, matrixPairingProd_add_diag_unit he_norm hζ_neg.2.2 hη₀_p,
              show matrixPairingProd hilbertPairing (-ζ) (η₀.map toConj) = -B by
                ext ⟨i, s⟩ ⟨j, t⟩; simp [B, matrixPairingProd_apply, hilbertPairing_apply],
              ← sub_eq_add_neg] at hm
          exact (hermitian_l2OpNorm_le_one_iff_posSemidef
            (isDualStarPair_hilbertPairing.matrixPairingProd_isHermitian hζ_mem.2.1
              (by rw [map_toConj_conjTranspose, hη₀_h]))).mpr ⟨h1p, h1m⟩
        · refine ⟨?_, (conjOhStateSet_subset_hermUnitSlice he_star he_norm n hw).2⟩
          rw [hD_bip, hD_eq]; obtain ⟨η, hη, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw
          exact ⟨η + Matrix.diagonal fun _ : Fin n ↦ e,
            ohStateSet_subset_ohQuantumCone he_star he_norm n
              ((mem_ohStateSet_iff _).mpr ⟨η, hη, rfl⟩),
            by ext i j; by_cases hij : i = j <;> simp [hij]⟩
      have hpolD_eq := tUBP isDualStarPair_hilbertPairing hpolD_unital
        (isClosed_quantumPolar hilbertPairing.flip isDualStarPair_hilbertPairing.flip
          isDualPair_hilbertPairing.1 D)
      rw [hS_eq, conjOhStateSet_def, ← ohQuantumCone_eq_quantumPolar he_star he_norm] at hpolD_eq
      rw [hpolD_eq]; exact fun _ _ h ↦ h
    exact hD_bip ▸ quantumPolar_antitone hilbertPairing hsub_C
  exact ⟨hD_eq ▸ hpol_eq, hD_eq ▸ hSD_flip⟩

/-- **Theorem `\label{tMm1}`** (lines 2258–2267): `H_o` is a self-dual operator system with
positive cone `\mathfrak{C}_o`, `\mathcal{S}(\mathfrak{C}_o) = \overline{\mathfrak{B}_h^e} +
\overline{\mathfrak{e}}`, `\widehat{\mathfrak{C}_o} = \mathfrak{B}_e`,
`2⁻¹ ‖ζ‖_e ≤ ‖ζ‖_o ≤ 10 ‖ζ‖_e`, and `\mathfrak{C}_o^⊞ = \overline{\mathfrak{C}}_o`. -/
theorem tMm1 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    IsSeparatedQuantumCone (ohQuantumCone e) ∧
    (∀ n, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (ohQuantumCone e n)) ∧
    IsUnitalQuantumCone e (ohQuantumCone e) ∧
    matricialStateSpace hilbertPairing e (ohQuantumCone e) = conjOhStateSet e ∧
    coneUnitBall e (ohQuantumCone e) = ohUnitBall e ∧
    (∀ (p q : ℕ) (ζ : Matrix (Fin p) (Fin q) H),
      2⁻¹ * ohOrderMatrixNorm e ζ ≤ ohMatrixNorm ζ ∧
        ohMatrixNorm ζ ≤ 10 * ohOrderMatrixNorm e ζ) ∧
    quantumPolar hilbertPairing (ohQuantumCone e) = QuantumSet.map toConj (ohQuantumCone e) ∧
    matricialStateSpace hilbertPairing.flip (toConj e)
      (QuantumSet.map toConj (ohQuantumCone e)) = ohStateSet e :=
  ⟨isSeparatedQuantumCone_ohQuantumCone he_star he_norm,
   isClosed_ohQuantumCone he_star he_norm, isUnitalQuantumCone_ohQuantumCone he_star he_norm,
   matricialStateSpace_ohQuantumCone he_star he_norm, coneUnitBall_ohQuantumCone he_star he_norm,
   fun _ _ ζ ↦ lBP2 he_star he_norm ζ, (quantumPolar_ohQuantumCone he_star he_norm).1,
   (quantumPolar_ohQuantumCone he_star he_norm).2⟩

end SelfDualityAndTMm1

end TheoremTMm1

/-! ### 5. Remarks `\label{remBPL1}`, `\label{remBPL2}`, and `\mathrm{SOH}(n)` Uniqueness -/

section RemarksAndSOH

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]

/-- Two unital quantum cones on `(V, e)` with the same cone unit ball `\widehat{C}` are equal
(lines 2401–2403). -/
theorem eq_of_coneUnitBall_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V]
    [StarModule ℂ V] {e : V} {C₁ C₂ : QuantumSet V}
    (hC₁ : IsUnitalQuantumCone e C₁) (hC₂ : IsUnitalQuantumCone e C₂)
    (heq : coneUnitBall e C₁ = coneUnitBall e C₂) : C₁ = C₂ := by
  have hsub : ∀ (A B : QuantumSet V), IsUnitalQuantumCone e A → IsUnitalQuantumCone e B →
      coneUnitBall e A = coneUnitBall e B → A ⊆q B := fun A B hA hB hAB n x hx ↦ by
    have hx_h : xᴴ = x := hA.isQuantumCone.hermitian hx
    obtain ⟨r, hr, hneg⟩ := hA.2 n (-x) (by rw [Matrix.conjTranspose_neg, hx_h])
    let e_n : Matrix (Fin n) (Fin n) V := Matrix.diagonal fun _ : Fin n ↦ e
    let U : Matrix (Fin n) (Fin n) V := (r⁻¹ : ℂ) • (x - (r : ℂ) • e_n)
    have hrc := inv_mul_self_complex hr.ne'
    have hplus : e_n + U ∈ A n := by
      rw [show e_n + U = (r⁻¹ : ℝ) • x by
        ext i j; simp [U, e_n, smul_sub, smul_smul, hrc, ← Complex.coe_smul, Complex.ofReal_inv]]
      exact hA.isQuantumCone.smul_mem (inv_nonneg.mpr hr.le) hx
    have hminus : e_n - U ∈ A n := by
      rw [show e_n - U = (r⁻¹ : ℝ) • ((-x + (r : ℂ) • e_n) + (r : ℂ) • e_n) by
        ext i j; simp only [U, e_n, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, ← Complex.coe_smul, Complex.ofReal_inv, smul_add, smul_sub,
          smul_neg, smul_smul, hrc, one_smul]; abel]
      exact hA.isQuantumCone.smul_mem (inv_nonneg.mpr hr.le)
        (hA.isQuantumCone.add_mem hneg (hA.isQuantumCone.smul_mem hr.le (hA.unit_mem_level n)))
    have hU_h : Uᴴ = U := by
      simp [U, e_n, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hx_h,
        diag_conjTranspose hA.star_unit]
    obtain ⟨W, hW⟩ := paulsenMatrix_hadamard_eq (e := e) hU_h
    have hU_B : U ∈ coneUnitBall e B n := hAB ▸ (mem_coneUnitBall_iff _ _ _).mpr
      (hW ▸ hA.isQuantumCone.opBimodule_mem W (hA.isQuantumCone.isMatrixAdditive hplus hminus))
    have hmem := diag_add_mem_of_coneUnitBall_mem hB.isQuantumCone hU_h hU_B
    rw [show x = (r : ℝ) • (e_n + U) by
      ext i j; simp [U, e_n, ← Complex.coe_smul, smul_sub, smul_smul, hrc, mul_comm (r : ℂ)]]
    exact hB.isQuantumCone.smul_mem hr.le hmem
  exact QuantumSet.subset_antisymm (hsub C₁ C₂ hC₁ hC₂ heq) (hsub C₂ C₁ hC₂ hC₁ heq.symm)

omit [StarModule ℂ H] [IsHilbertStarSpace H] in
/-- The prematricial state space `\mathcal{S} = (2 \overline{\mathfrak{B}}) ∩ M(\overline{H})_{he}`
(Remark `\label{remBPL1}`, lines 2383–2384). -/
def ohPrematricialStateSpace (e : H) : QuantumSet (ConjHilbert H) :=
  ((2 : ℝ) •q QuantumSet.map toConj (ohBall (H := H))) ∩q hermUnitSlice hilbertPairing e

omit [StarModule ℂ H] [IsHilbertStarSpace H] in
theorem ohPrematricialStateSpace_def (e : H) : ohPrematricialStateSpace e =
    ((2 : ℝ) •q QuantumSet.map toConj (ohBall (H := H))) ∩q hermUnitSlice hilbertPairing e := rfl

/-- **Remark `\label{remBPL1}`** (lines 2381–2410): `\mathcal{S} = (2\overline{\mathfrak{B}})
∩ M(\overline{H})_{he}` satisfies
`\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}} ⊆q \mathcal{S} ⊆q
5 \mathrm{abc}(\overline{\mathfrak{B}_h^e} + \overline{\mathfrak{e}})`,
`5⁻¹ \mathfrak{B}_e ⊆q \mathcal{S}^⊙ ⊆q \mathfrak{B}_e`, and `\mathfrak{C} := \mathcal{S}^⊞`
is closed, unital, separated with `\widehat{\mathfrak{C}} = \mathcal{S}^⊙` and
`\mathcal{S} ⊆q \mathcal{S}(\mathfrak{C})`. -/
theorem remBPL1 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    conjOhStateSet e ⊆q ohPrematricialStateSpace e ∧
    (∀ n, ohPrematricialStateSpace e n ⊆ (5 : ℝ) • absConvexHull ℂ (conjOhStateSet e n)) ∧
    (5 : ℝ)⁻¹ •q ohUnitBall e ⊆q
      QuantumSet.absMatrixPolar hilbertPairing.flip (ohPrematricialStateSpace e) ∧
    QuantumSet.absMatrixPolar hilbertPairing.flip (ohPrematricialStateSpace e) ⊆q
      ohUnitBall e ∧
    coneUnitBall e (quantumPolar hilbertPairing.flip (ohPrematricialStateSpace e)) =
      QuantumSet.absMatrixPolar hilbertPairing.flip (ohPrematricialStateSpace e) ∧
    IsSeparatedQuantumCone (quantumPolar hilbertPairing.flip (ohPrematricialStateSpace e)) ∧
    (∀ n, _root_.IsClosed (X := Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing))
      (quantumPolar hilbertPairing.flip (ohPrematricialStateSpace e) n)) ∧
    IsUnitalQuantumCone e (quantumPolar hilbertPairing.flip (ohPrematricialStateSpace e)) ∧
    ohPrematricialStateSpace e ⊆q
      matricialStateSpace hilbertPairing e
        (quantumPolar hilbertPairing.flip (ohPrematricialStateSpace e)) := by
  have hsub₁ : conjOhStateSet e ⊆q ohPrematricialStateSpace e := fun n w hw ↦ by
    refine ⟨?_, conjOhStateSet_subset_hermUnitSlice he_star he_norm n hw⟩
    obtain ⟨η₀, hη₀, rfl⟩ := (mem_conjOhStateSet_iff w).mp hw; rw [mem_ohHermPerpBall_iff] at hη₀
    refine ⟨(((2 : ℝ)⁻¹ : ℂ) • (η₀ + Matrix.diagonal fun _ : Fin n ↦ e)).map toConj,
      ⟨_, ?_, rfl⟩, by ext i j; by_cases hij : i = j <;> simp [hij, ← Complex.coe_smul, smul_smul]⟩
    rw [mem_ohBall_iff, ohMatrixNorm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg zero_le_two]
    linarith [ohMatrixNorm_add_le η₀ (Matrix.diagonal fun _ : Fin n ↦ e),
      diag_unit_ohMatrixNorm_le_one he_norm n]
  have hsub₂ : ∀ n, ohPrematricialStateSpace e n ⊆
      (5 : ℝ) • absConvexHull ℂ (conjOhStateSet e n) := by
    intro n w ⟨⟨_, ⟨η, hη, rfl⟩, hw_eq⟩, hw_slice⟩; rw [mem_ohBall_iff] at hη
    obtain ⟨hη₀_herm, hη₀_perp, hw_decomp⟩ := hermUnitSlice_hilbert_decomp he_star he_norm hw_slice
    let u : Matrix (Fin n) (Fin n) (ConjHilbert H) := Matrix.diagonal fun _ : Fin n ↦ toConj e
    let η₀ : Matrix (Fin n) (Fin n) H :=
      w.map ConjHilbert.ofConj - Matrix.diagonal (fun _ : Fin n ↦ e)
    change η₀ᴴ = η₀ at hη₀_herm; change coeffMatrix η₀ e = 0 at hη₀_perp
    change w = η₀.map toConj + u at hw_decomp
    have hη₀_norm : ohMatrixNorm η₀ ≤ 3 := by
      rw [show η₀ = (2 : ℂ) • η + (-1 : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) by
        ext i j; have hij : w i j = (2 : ℝ) • toConj (η i j) := congrArg (fun M ↦ M i j) hw_eq
        simp [η₀, hij, ← Complex.coe_smul, sub_eq_add_neg]]
      refine (ohMatrixNorm_add_le _ _).trans ?_; rw [ohMatrixNorm_smul, ohMatrixNorm_smul]
      have := diag_unit_ohMatrixNorm_le_one he_norm n; norm_num; linarith
    have hu_mem : u ∈ conjOhStateSet e n := (mem_conjOhStateSet_iff u).mpr
      ⟨0, zero_mem_ohHermPerpBall e n, by ext i j; simp [u]⟩
    have hmem_abc : ∀ (c : ℂ) {z : Matrix (Fin n) (Fin n) (ConjHilbert H)},
        ‖c‖ ≤ 1 → z ∈ conjOhStateSet e n → c • z ∈ absConvexHull ℂ (conjOhStateSet e n) :=
      fun c z hc hz ↦ subset_convexHull ℝ _ <|
        Set.mem_iUnion₂.mpr ⟨c, hc, Set.mem_smul_set.mpr ⟨z, hz, rfl⟩⟩
    set r : ℝ := ohMatrixNorm η₀
    refine ⟨(5⁻¹ : ℝ) • w, ?_, by change (5 : ℝ) • (5⁻¹ : ℝ) • w = w; rw [smul_smul]; norm_num⟩
    by_cases hr0 : r ≤ 0
    · rw [show w = u by rw [hw_decomp, eq_zero_of_ohMatrixNorm_le_zero hr0]; ext i j; simp [u],
        ← Complex.coe_smul]
      exact hmem_abc ((5⁻¹ : ℝ) : ℂ) (by rw [Complex.norm_real]; norm_num) hu_mem
    · have hr_pos : 0 < r := lt_of_not_ge hr0
      let θ := ((r⁻¹ : ℂ) • η₀).map toConj + u
      have hθ_mem : θ ∈ conjOhStateSet e n := (mem_conjOhStateSet_iff θ).mpr
        ⟨(r⁻¹ : ℂ) • η₀, inv_norm_smul_mem_ohHermPerpBall hη₀_herm hη₀_perp hr_pos, rfl⟩
      let sgn : ℂ := if 0 ≤ 1 - r then 1 else -1
      have hsgn_u : (|1 - r| : ℝ) • (sgn • u) = (1 - r) • u := by
        rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul]; congr 1
        by_cases h : 0 ≤ 1 - r
        · simp [sgn, h, abs_of_nonneg h]
        · have hn : 1 - r < 0 := not_le.mp h
          simp [sgn, h, abs_of_neg hn, Complex.ofReal_sub]
      have hw_eq1 : w = r • θ + (1 - r) • u := by
        rw [show r • θ = η₀.map toConj + r • u by
          dsimp only [θ]; rw [smul_add]; congr 1
          ext i j
          rw [Matrix.smul_apply, ← Complex.coe_smul, ofConj_smul, Complex.star_def,
            Complex.conj_ofReal, Matrix.map_apply, ofConj_toConj, Matrix.smul_apply, smul_smul,
            ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
            Complex.ofReal_one, one_smul]; rfl,
          add_assoc, ← add_smul, add_sub_cancel, one_smul]; exact hw_decomp
      set s : ℝ := r / 5 + |1 - r| / 5
      have hsum_le : s ≤ 1 := by
        dsimp [s]; rcases le_total 0 (1 - r) with h | h <;>
          simp [abs_of_nonneg, abs_of_nonpos, h] <;> linarith
      have hs_pos : 0 < s := by dsimp [s]; positivity
      have hconv : Convex ℝ (absConvexHull ℂ (conjOhStateSet e n)) := convex_convexHull ℝ _
      have h1 : (r / 5 / s) + (|1 - r| / 5 / s) = 1 := by
        rw [← add_div, div_self hs_pos.ne']
      have hmid_abc := hconv (by simpa using hmem_abc 1 (by simp) hθ_mem)
        (hmem_abc sgn (by by_cases h : 0 ≤ 1 - r <;> simp [sgn, h]) hu_mem)
        (div_nonneg (div_nonneg hr_pos.le (by norm_num)) hs_pos.le)
        (div_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) hs_pos.le) h1
      rw [show (5⁻¹ : ℝ) • w =
          s • (((r / 5) / s) • θ + ((|1 - r| / 5) / s) • (sgn • u)) + (1 - s) • (0 : _) by
        rw [hw_eq1, smul_add (5⁻¹ : ℝ), ← hsgn_u, smul_add s, smul_smul, smul_smul, smul_smul,
          smul_smul, smul_zero, add_zero, mul_div_cancel₀ _ hs_pos.ne',
          mul_div_cancel₀ _ hs_pos.ne']
        congr 1 <;> congr 1 <;> ring]
      exact hconv hmid_abc (by simpa using hmem_abc 0 (by simp) hu_mem) hs_pos.le (by linarith)
        (by ring)
  have hpol_sup : (5 : ℝ)⁻¹ •q ohUnitBall e ⊆q
      QuantumSet.absMatrixPolar hilbertPairing.flip (ohPrematricialStateSpace e) := by
    rintro n _ ⟨x, hx, rfl⟩ m w hw; obtain ⟨y, hy, rfl⟩ := hsub₂ m hw
    have hy_K : y ∈ {z | Matrix.l2OpNorm (matrixPairingProd hilbertPairing.flip z x) ≤ 1} :=
      convexHull_min
        (by rintro _ ⟨_, ⟨c, rfl⟩, ⟨_, ⟨hc, rfl⟩, z, hz, rfl⟩⟩
            change Matrix.l2OpNorm (matrixPairingProd hilbertPairing.flip (c • z) x) ≤ 1
            rw [show matrixPairingProd hilbertPairing.flip (c • z) x =
                c • matrixPairingProd hilbertPairing.flip z x by
              ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply], Matrix.l2OpNorm_smul]
            exact (mul_le_mul hc (hx m z hz) (Matrix.l2OpNorm_nonneg _) zero_le_one).trans_eq
              (mul_one 1))
        (fun z₁ hz₁ z₂ hz₂ a b ha hb _ ↦ by
          change Matrix.l2OpNorm (matrixPairingProd hilbertPairing.flip (a • z₁ + b • z₂) x) ≤ 1
          rw [show matrixPairingProd hilbertPairing.flip (a • z₁ + b • z₂) x =
              ((a : ℂ) • matrixPairingProd hilbertPairing.flip z₁ x) +
              ((b : ℂ) • matrixPairingProd hilbertPairing.flip z₂ x) by
            ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply, ← Complex.coe_smul]]
          refine (Matrix.l2OpNorm_add_le _ _).trans ?_
          rw [Matrix.l2OpNorm_smul, Matrix.l2OpNorm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          nlinarith [show Matrix.l2OpNorm (matrixPairingProd hilbertPairing.flip z₁ x) ≤ 1 from hz₁,
            show Matrix.l2OpNorm (matrixPairingProd hilbertPairing.flip z₂ x) ≤ 1 from hz₂]) hy
    rwa [show matrixPairingProd hilbertPairing.flip ((5 : ℝ) • y) ((5 : ℝ)⁻¹ • x) =
        matrixPairingProd hilbertPairing.flip y x by
      ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply, ← Complex.coe_smul, mul_comm]]
  let C := quantumPolar hilbertPairing.flip (ohPrematricialStateSpace e)
  have hC_ball : coneUnitBall e C =
      QuantumSet.absMatrixPolar hilbertPairing.flip (ohPrematricialStateSpace e) :=
    coneUnitBall_quantumPolar_eq_absMatrixPolar isDualStarPair_hilbertPairing he_star
      fun _ _ hw ↦ hw.2
  have hC_sub : C ⊆q ohQuantumCone e :=
    ohQuantumCone_eq_quantumPolar he_star he_norm ▸ quantumPolar_antitone hilbertPairing.flip hsub₁
  have hC_cone : IsQuantumCone C := isQuantumCone_quantumPolar hilbertPairing.flip _
  have hC_zero : ∀ n, (0 : Matrix (Fin n) (Fin n) H) ∈ C n := fun n ↦
    ⟨by simp, fun m w _ ↦ by
      rw [show matrixPairingProd hilbertPairing.flip w (0 : Matrix (Fin n) (Fin n) H) = 0 by
        ext ⟨s, i⟩ ⟨t, j⟩; simp [matrixPairingProd_apply]]; exact Matrix.PosSemidef.zero⟩
  have hC_unital : IsUnitalQuantumCone e C := ⟨hC_cone, fun n x hx_herm ↦ by
    let r : ℝ := 5 * (ohOrderMatrixNorm e x + 1)
    have hr : 0 < r := by positivity [ohOrderMatrixNorm_nonneg e x]
    have hU_C : ((5 * r : ℝ)⁻¹ : ℂ) • x ∈ coneUnitBall e C n := by
      rw [show ((5 * r : ℝ)⁻¹ : ℂ) • x = (5 : ℝ)⁻¹ • ((r⁻¹ : ℂ) • x) by
        ext i j; simp [← Complex.coe_smul, smul_smul]; ring_nf, hC_ball]
      refine hpol_sup n ⟨(r⁻¹ : ℂ) • x, ?_, rfl⟩
      rw [mem_ohUnitBall_iff_ohOrderMatrixNorm he_norm, ohOrderMatrixNorm_smul he_norm,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
      dsimp [r]; linarith [ohOrderMatrixNorm_nonneg e x]
    refine ⟨5 * r, by positivity, ?_⟩
    have hmul : ((5 * r : ℝ) : ℂ) * ((5 * r : ℝ)⁻¹ : ℂ) = 1 :=
      mul_comm ((5 * r : ℝ) : ℂ) _ ▸ inv_mul_self_complex (by positivity)
    rw [show x + ((5 * r : ℝ) : ℂ) • Matrix.diagonal (fun _ : Fin n ↦ e) =
        (5 * r : ℝ) • (Matrix.diagonal (fun _ : Fin n ↦ e) + ((5 * r : ℝ)⁻¹ : ℂ) • x) by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, ← Complex.coe_smul, smul_add,
        smul_smul, hmul, one_smul]; abel]
    exact hC_cone.smul_mem (by positivity) (diag_add_mem_of_coneUnitBall_mem hC_cone
      (by simp [Matrix.conjTranspose_smul, hx_herm]) hU_C)⟩
  exact ⟨hsub₁, hsub₂, hpol_sup, QuantumSet.absMatrixPolar_antitone hilbertPairing.flip hsub₁,
    hC_ball, isSeparatedQuantumCone_iff.mpr ⟨hC_cone, hC_zero, fun n x hx hneg ↦
      (isSeparatedQuantumCone_iff.mp (isSeparatedQuantumCone_ohQuantumCone he_star he_norm)).2.2
        n x (hC_sub n hx) (hC_sub n hneg)⟩,
    isClosed_quantumPolar hilbertPairing.flip isDualStarPair_hilbertPairing.flip
      isDualPair_hilbertPairing.1 (ohPrematricialStateSpace e),
    hC_unital, fun n w hw ↦
      ⟨subset_quantumBipolar hilbertPairing.flip (C := ohPrematricialStateSpace e)
        (fun _ _ h ↦ h.2.1) n hw, hw.2.2⟩⟩

/-- **Remark `\label{remBPL2}`** (lines 2412–2446): `\mathfrak{B}^⊙ ∩ M(\overline{H})_{he} =
\overline{\mathfrak{B}} ∩ M(\overline{H})_{he} = \overline{\mathfrak{e}}`, so
`(\mathfrak{B}^⊙ ∩ M(\overline{H})_{he})^⊙` contains `M(H)^e`. -/
theorem remBPL2 {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) :
    QuantumSet.absMatrixPolar hilbertPairing (ohBall (H := H)) ∩q
        hermUnitSlice hilbertPairing e =
      QuantumSet.map toConj (ohBall (H := H)) ∩q hermUnitSlice hilbertPairing e ∧
    QuantumSet.map toConj (ohBall (H := H)) ∩q hermUnitSlice hilbertPairing e =
      QuantumSet.unitSet (toConj e) ∧
    perpMatrixSet e ⊆q QuantumSet.absMatrixPolar hilbertPairing.flip
      (QuantumSet.absMatrixPolar hilbertPairing (ohBall (H := H)) ∩q
        hermUnitSlice hilbertPairing e) := by
  have h1 : QuantumSet.absMatrixPolar hilbertPairing (ohBall (H := H)) ∩q
      hermUnitSlice hilbertPairing e =
      QuantumSet.map toConj (ohBall (H := H)) ∩q hermUnitSlice hilbertPairing e := by
    rw [absMatrixPolar_ohBall]
  have h2 : QuantumSet.map toConj (ohBall (H := H)) ∩q hermUnitSlice hilbertPairing e =
      QuantumSet.unitSet (toConj e) := by
    refine QuantumSet.subset_antisymm ?_ fun n u hu ↦ ?_
    · intro n w ⟨⟨η, hη, hw_eq⟩, hw_slice⟩; rw [mem_ohBall_iff] at hη
      obtain ⟨hη₀_herm, hη₀_perp, hw_decomp⟩ :=
        hermUnitSlice_hilbert_decomp he_star he_norm hw_slice
      let η₀ : Matrix (Fin n) (Fin n) H :=
        w.map ConjHilbert.ofConj - Matrix.diagonal (fun _ : Fin n ↦ e)
      change η₀ᴴ = η₀ at hη₀_herm; change coeffMatrix η₀ e = 0 at hη₀_perp
      change w = η₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e) at hw_decomp
      have hη_eq : η = η₀ + Matrix.diagonal (fun _ : Fin n ↦ e) := by
        ext i j; have hij := congrArg (fun M ↦ (M i j).ofConj) hw_eq.symm
        simp only [η₀, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofConj_toConj] at hij ⊢
        rw [hij]; abel
      have hdiag0 : ∀ i : Fin n, η₀ i i = 0 := fun i ↦ by
        let Eᵢ : Matrix (Fin 1) (Fin n) ℂ := Matrix.single (0 : Fin 1) i (1 : ℂ)
        have hE1 : Matrix.l2OpNorm Eᵢ ≤ 1 := le_of_eq (by rw [Matrix.l2OpNorm_single, norm_one])
        have hcomp : ohMatrixNorm (Matrix.opBimodule Eᵢ η Eᵢᴴ) ≤ 1 :=
          (ohMatrixNorm_opBimodule_le Eᵢ η Eᵢᴴ).trans <|
            (mul_le_mul (mul_le_mul hE1 hη (ohMatrixNorm_nonneg _) zero_le_one)
              (Matrix.l2OpNorm_conjTranspose Eᵢ ▸ hE1)
              (Matrix.l2OpNorm_nonneg _) (mul_nonneg zero_le_one zero_le_one)).trans_eq (by ring)
        rw [show Matrix.opBimodule Eᵢ η Eᵢᴴ = Matrix.of fun (_ _ : Fin 1) ↦ η₀ i i + e by
          ext a b; fin_cases a; fin_cases b
          rw [show Eᵢᴴ = Matrix.single i (0 : Fin 1) (1 : ℂ) by
            simp [Eᵢ, Matrix.conjTranspose_single], Matrix.opBimodule_single_extract]
          simp [hη_eq], ohMatrixNorm_one_one] at hcomp
        have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq he_norm (η₀ i i + e)
        have h0 : ⟪e, η₀ i i⟫_ℂ = 0 := congrArg (fun M ↦ M i i) hη₀_perp
        rw [show projPerp e (η₀ i i + e) = η₀ i i by
            simp [projPerp_apply, inner_add_right, h0, he_norm],
          show ⟪e, η₀ i i + e⟫_ℂ = 1 by simp [inner_add_right, h0, he_norm],
          norm_one, one_pow] at hpyth
        exact norm_le_zero_iff.mp (by
          nlinarith [(sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr hcomp, norm_nonneg (η₀ i i)])
      let M := matrixPairingProd hilbertPairing η₀ (η₀.map toConj)
      have hpair_split : matrixPairingProd hilbertPairing η (η.map toConj) = 1 + M := by
        rw [hη_eq, show (η₀ + Matrix.diagonal fun _ : Fin n ↦ e).map toConj =
            η₀.map toConj + Matrix.diagonal (fun _ : Fin n ↦ toConj e) by
          ext i j; by_cases hij : i = j <;> simp [hij]]
        exact matrixPairingProd_add_diag_unit he_norm hη₀_perp hη₀_perp
      have hnegM_psd : (-M).PosSemidef := by
        have h1M_norm : Matrix.l2OpNorm (1 + M) ≤ 1 := by
          rw [← hpair_split, ← ohMatrixNorm_sq η]
          exact ((sq_le_sq₀ (ohMatrixNorm_nonneg _) zero_le_one).mpr hη).trans_eq (one_pow 2)
        simpa using ((hermitian_l2OpNorm_le_one_iff_posSemidef (Matrix.isHermitian_one.add
          (isDualStarPair_hilbertPairing.matrixPairingProd_isHermitian hη₀_herm
            (by rw [map_toConj_conjTranspose, hη₀_herm])))).mp h1M_norm).2
      have hM_zero : M = 0 := neg_eq_zero.mp <| eq_zero_of_posSemidef_diag_zero hnegM_psd
        fun ⟨i, s⟩ ↦ by simp [M, matrixPairingProd_apply, hdiag0 i, hdiag0 s]
      rw [hw_decomp, eq_zero_of_matrixPairingProd_self_eq_zero hM_zero]; ext i j; simp
    · have hu_eq : u = Matrix.diagonal (fun _ : Fin n ↦ toConj e) := hu
      refine ⟨⟨Matrix.diagonal (fun _ : Fin n ↦ e),
        (mem_ohBall_iff _).mpr (diag_unit_ohMatrixNorm_le_one he_norm n),
        by ext i j; rw [hu_eq]; by_cases hij : i = j <;> simp [hij]⟩,
        conjOhStateSet_subset_hermUnitSlice he_star he_norm n
          ((mem_conjOhStateSet_iff u).mpr
            ⟨0, zero_mem_ohHermPerpBall e n, by ext i j; simp [hu_eq]⟩)⟩
  refine ⟨h1, h2, fun n ζ hζ m w hw ↦ ?_⟩
  rw [h1, h2] at hw; have hw_eq : w = Matrix.diagonal (fun _ : Fin m ↦ toConj e) := hw
  rw [show matrixPairingProd hilbertPairing.flip w ζ = 0 by
    ext ⟨s, i⟩ ⟨t, j⟩
    have hij : ⟪e, ζ i j⟫_ℂ = 0 := congrArg (fun M ↦ M i j) hζ
    rw [hw_eq]; by_cases hst : s = t <;> simp [hst, matrixPairingProd_apply, hij]]; simp

/-- **Uniqueness of self-dual operator Hilbert system quantization** (lines 2448–2488, relating
`\mathfrak{C}_o` to `\mathrm{SOH}(n)` of Ng–Paulsen). -/
theorem ohQuantumCone_unique_of_soh {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {C : QuantumSet H} (hsub : ohStateSet e ⊆q C)
    (hself : quantumPolar hilbertPairing C = QuantumSet.map toConj C) :
    matricialStateSpace hilbertPairing e C = conjOhStateSet e ∧ C = ohQuantumCone e := by
  have hinj : ∀ {A B : QuantumSet H},
      QuantumSet.map toConj A ⊆q QuantumSet.map toConj B → A ⊆q B := fun hAB n x hx ↦ by
    obtain ⟨y, hy, heq⟩ := hAB n ⟨x, hx, rfl⟩
    rwa [show y = x by ext i j; exact congrArg ConjHilbert.ofConj (congrArg (fun M ↦ M i j) heq)]
      at hy
  have hpol_oh : quantumPolar hilbertPairing (ohStateSet e) =
      QuantumSet.map toConj (ohQuantumCone e) :=
    (ohQuantumCone_toConj_eq_quantumPolar_ohStateSet he_star he_norm).symm.trans
      (ohQuantumCone_toConj_eq he_star he_norm)
  have hsub₁ : C ⊆q ohQuantumCone e :=
    hinj (by rw [← hself, ← hpol_oh]; exact quantumPolar_antitone hilbertPairing hsub)
  have hC_eq : C = ohQuantumCone e := QuantumSet.subset_antisymm hsub₁
    (hinj (by rw [← hself, ← (quantumPolar_ohQuantumCone he_star he_norm).1]
              exact quantumPolar_antitone hilbertPairing hsub₁))
  exact ⟨hC_eq ▸ matricialStateSpace_ohQuantumCone he_star he_norm, hC_eq⟩

end RemarksAndSOH

end

end Papers.arxiv_1811_01170
