module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Papers.arxiv_1807_02533.AnchoredRep

/-!
# Stinespring Preliminaries and the Stinespring Functor

Formalizes the Section 5 preliminaries (Lemmas 5.1, 5.4, 5.7) and Steps (i)–(ii) of
Theorem 5.8 in Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"*
(`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)):

- `posFunctionalOfCP` (Lemma 5.1): positive linear functional induced on `CStarMatrix (Fin n)
  (Fin n) A` by a CP map and vectors `v : Fin n → K`.
- `quotLiftLeft_existsUnique`, `quotLift_existsUnique` (Lemma 5.4): universal continuous linear
  factorization through quotient spaces.
- `isPositive_norm_smul_one_sub`, `le_norm_smul_one_of_nonneg` (Lemma 5.7): operator norm bound
  `M ≤ ‖M‖ • 1` for positive operators.
- `stineObj`, `stineHilbertMap`, `stineHilbertMap_isometry`, `stineMap`, `stineFunctor`,
  `pStineFunctor` (Theorem 5.8 steps (i)–(ii)): functoriality of Stinespring's construction on
  `OCP A` and `OpSt A` built on `CompletelyPositiveMap.StinespringSpace`.
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct

section StinespringPreliminaries

/-- Lemma 5.1: given a completely positive map `φ : A →CP (K →L[ℂ] K)` and vectors
`v : Fin n → K`, the matrix functional `M ↦ ∑ i j, ⟪v i, φ (M i j) (v j)⟫_ℂ` is a positive
linear functional on `CStarMatrix (Fin n) (Fin n) A`. -/
noncomputable def posFunctionalOfCP {A K : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K)) {n : ℕ} (v : Fin n → K) :
    CStarMatrix (Fin n) (Fin n) A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    ({ toFun := fun M ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, φ (M i j) (v j)⟫_ℂ
       map_add' := fun M₁ M₂ ↦ by
         simp only [CStarMatrix.add_apply, map_add, add_apply, inner_add_right,
           Finset.sum_add_distrib]
       map_smul' := fun c M ↦ by
         simp only [CStarMatrix.smul_apply, map_smul, smul_apply, inner_smul_right,
           RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum] } :
      CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] ℂ)
    (fun M hM ↦ by
      obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
        (φ.map_cstarMatrix_nonneg' n M hM)
      have hterm : ∀ i j : Fin n, ⟪v i, φ (M i j) (v j)⟫_ℂ =
          ∑ r : Fin n, ⟪R r i (v i), R r j (v j)⟫_ℂ := fun i j ↦ by
        have hMij : φ (M i j) = (star R * R) i j :=
          congrArg (fun N : CStarMatrix (Fin n) (Fin n) (K →L[ℂ] K) ↦ N i j) hR
        rw [hMij]
        simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, sum_apply, inner_sum,
          mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪v i, φ (M i j) (v j)⟫_ℂ) =
          ∑ r : Fin n, ⟪∑ j : Fin n, R r j (v j), ∑ j : Fin n, R r j (v j)⟫_ℂ := by
        simp_rw [hterm]
        refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
          (Finset.sum_congr rfl fun r _ ↦ ?_)
        simp_rw [sum_inner, inner_sum]
      change 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪v i, φ (M i j) (v j)⟫_ℂ
      rw [hsum]
      refine Finset.sum_nonneg fun r _ ↦ ?_
      rw [inner_self_eq_norm_sq_to_K]
      exact pow_nonneg (Complex.zero_le_real.mpr (norm_nonneg (∑ j : Fin n, R r j (v j)))) 2)

@[simp] theorem posFunctionalOfCP_apply {A K : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K)) {n : ℕ} (v : Fin n → K) (M : CStarMatrix (Fin n) (Fin n) A) :
    posFunctionalOfCP φ v M = ∑ i : Fin n, ∑ j : Fin n, ⟪v i, φ (M i j) (v j)⟫_ℂ := rfl

/-- Lemma 5.4 part (a): a continuous linear map vanishing on a submodule `N` factors
uniquely through `X ⧸ N`. -/
theorem quotLiftLeft_existsUnique {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (N : Submodule ℂ X) (f : X →L[ℂ] Y) (hf : ∀ x ∈ N, f x = 0) :
    ∃! g : X ⧸ N →L[ℂ] Y, g.comp N.mkQL = f := by
  refine ⟨N.liftQL f hf, ContinuousLinearMap.ext fun x ↦ ?_, fun g hg ↦ ?_⟩
  · exact N.liftQL_apply f hf (N.mkQL x)
  · refine ContinuousLinearMap.ext fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
    exact (congrArg (fun h : X →L[ℂ] Y ↦ h x) hg).trans (N.liftQL_apply f hf (N.mkQL x)).symm

/-- Lemma 5.4 part (b): a continuous linear map sending `N` into `M` induces a unique
continuous linear map `X ⧸ N →L[ℂ] Y ⧸ M`. -/
theorem quotLift_existsUnique {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    (N : Submodule ℂ X) (M : Submodule ℂ Y) (f : X →L[ℂ] Y) (hf : ∀ x ∈ N, f x ∈ M) :
    ∃! h : X ⧸ N →L[ℂ] Y ⧸ M, h.comp N.mkQL = M.mkQL.comp f :=
  quotLiftLeft_existsUnique N (M.mkQL.comp f) fun x hx ↦ by
    rw [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply]
    exact (Submodule.Quotient.mk_eq_zero M).mpr (hf x hx)

/-- Lemma 5.7 (positive-operator form): if `M` is a positive bounded operator on a
Hilbert space `H`, then `(‖M‖ : ℂ) • 1 - M` is positive. -/
theorem isPositive_norm_smul_one_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (hM : M.IsPositive) :
    ((‖M‖ : ℂ) • (1 : H →L[ℂ] H) - M).IsPositive := by
  have hsymm_one : ((‖M‖ : ℂ) • (1 : H →L[ℂ] H)).IsSymmetric := fun x y ↦ by
    change ⟪((‖M‖ : ℂ) • (1 : H →L[ℂ] H)) x, y⟫_ℂ = ⟪x, ((‖M‖ : ℂ) • (1 : H →L[ℂ] H)) y⟫_ℂ
    rw [smul_apply, one_apply_eq_self, smul_apply, one_apply_eq_self, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  refine ⟨hsymm_one.sub hM.isSymmetric, fun x ↦ ?_⟩
  change 0 ≤ (⟪((‖M‖ : ℂ) • (1 : H →L[ℂ] H) - M) x, x⟫_ℂ).re
  rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from
      (norm_sq_eq_re_inner (𝕜 := ℂ) (x := x)).symm]
  have hle : (⟪M x, x⟫_ℂ).re ≤ ‖M‖ * ‖x‖ ^ 2 := by
    calc (⟪M x, x⟫_ℂ).re ≤ ‖⟪M x, x⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖M x‖ * ‖x‖ := norm_inner_le_norm (M x) x
      _ ≤ (‖M‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (M.le_opNorm x) (norm_nonneg x)
      _ = ‖M‖ * ‖x‖ ^ 2 := by ring
  linarith

/-- Lemma 5.7 (Loewner order form): `0 ≤ M → M ≤ (‖M‖ : ℂ) • 1`. -/
theorem le_norm_smul_one_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : H →L[ℂ] H) (hM : 0 ≤ M) :
    M ≤ (‖M‖ : ℂ) • (1 : H →L[ℂ] H) :=
  ContinuousLinearMap.le_def.mpr
    (isPositive_norm_smul_one_sub M (ContinuousLinearMap.nonneg_iff_isPositive.mp hM))

end StinespringPreliminaries

section StinespringFunctor

universe u v

lemma exists_fin_tmul {A K : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup K] [Module ℂ K] (z : A ⊗[ℂ] K) :
    ∃ (n : ℕ) (a : Fin n → A) (v : Fin n → K), z = ∑ i : Fin n, a i ⊗ₜ[ℂ] v i := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S.card, fun i ↦ (S.equivFin.symm i).1.1, fun i ↦ (S.equivFin.symm i).1.2,
    (Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp S.equivFin.symm _).symm⟩

/-- Object map of $\mathbf{Stine}_{\mathcal{A}}$ (Theorem 5.8 step (i)). -/
noncomputable def stineObj (A : CAlg.{u}) (X : OCP.{u, v} A) : AnRep.{u, v} A where
  base := X.space
  hilbert := X.map.StinespringSpace
  rep := X.map.stinespringRep
  anchor := X.map.stinespringOp

@[simp] theorem stineObj_base {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineObj A X).base = X.space := rfl

@[simp] theorem stineObj_hilbert {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineObj A X).hilbert = X.map.StinespringSpace := rfl

@[simp] theorem stineObj_rep {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineObj A X).rep = X.map.stinespringRep := rfl

@[simp] theorem stineObj_anchor {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineObj A X).anchor = X.map.stinespringOp := rfl

/-- When `X` is an operator state (`φ 1 = 1`), `stineObj A X.1` is preserving
(Theorem 5.8 step (i)). -/
theorem stineObj_isPreserving {A : CAlg.{u}} (X : OpSt.{u, v} A) :
    (stineObj A X.1).IsPreserving :=
  X.1.map.isometry_stinespringOp_iff.mpr X.2

/-- Equation (5.32): `V_φ^* [a ⊗ v]_φ = φ(a) v`. -/
@[simp] theorem stinespringOp_adjoint_apply_toStinespringSpace {A K : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K)) (a : A) (v : K) :
    φ.stinespringOp.adjoint (φ.toStinespringSpace (a ⊗ₜ[ℂ] v)) = φ a v := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← φ.stinespringRep_apply_stinespringOp a v,
    φ.stinespringOp_apply, φ.stinespringRep_apply_stinespringOp,
    φ.inner_toStinespringSpace_tmul, star_one, one_mul]

/-- Sum form of Equation (5.32): `V_φ^* [∑ a_i ⊗ v_i]_φ = ∑ φ(a_i) v_i`. -/
theorem stinespringOp_adjoint_apply_sum_tmul {A K : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K)) {n : ℕ} (a : Fin n → A) (v : Fin n → K) :
    φ.stinespringOp.adjoint (φ.toStinespringSpace (∑ i : Fin n, a i ⊗ₜ[ℂ] v i)) =
      ∑ i : Fin n, φ (a i) (v i) := by
  simp only [map_sum, stinespringOp_adjoint_apply_toStinespringSpace]

/-- Equation (5.25): `‖V_φ w‖^2 ≤ ‖φ(1)‖ * ‖w‖^2`, with equality when `φ` is unital. -/
theorem stinespringOp_norm_sq_le {A K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →CP (K →L[ℂ] K)) (w : K) :
    ‖φ.stinespringOp w‖ ^ 2 ≤ ‖φ 1‖ * ‖w‖ ^ 2 := by
  have h1 : ‖φ.stinespringOp w‖ ≤ ‖φ.stinespringOp‖ * ‖w‖ := φ.stinespringOp.le_opNorm w
  have h2 : ‖φ.stinespringOp w‖ ^ 2 ≤ (‖φ.stinespringOp‖ * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, φ.norm_stinespringOp_sq] at h2
  exact h2

/-- Pre-Hilbert bound Equation (5.27): `‖(id ⊗ T) z‖_{ψ}^2 ≤ ‖T‖^2 * ‖z‖_{φ}^2` proved via the
continuous functional calculus square root of `‖T‖^2 • 1 - T^* T` commuting with `φ(a)`. -/
theorem stinePreHilbert_norm_le {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y)
    (v : X.map.PreStinespringSpace) :
    ‖Y.map.toStinespringSpace
        (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) T.toCLM.toLinearMap
          (X.map.toPreStinespring.symm v))‖ ≤
      ‖T.toCLM‖ * ‖v‖ := by
  let L' : A ⊗[ℂ] X.space →ₗ[ℂ] A ⊗[ℂ] Y.space :=
    TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) T.toCLM.toLinearMap
  change ‖Y.map.toStinespringSpace (L' (X.map.toPreStinespring.symm v))‖ ≤ ‖T.toCLM‖ * ‖v‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  let M : X.space →L[ℂ] X.space := T.toCLM.adjoint.comp T.toCLM
  have hM_pos : 0 ≤ M := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self T.toCLM)
  have hM_le : M ≤ (‖M‖ : ℂ) • (1 : X.space →L[ℂ] X.space) := le_norm_smul_one_of_nonneg M hM_pos
  let D : X.space →L[ℂ] X.space := (‖M‖ : ℂ) • (1 : X.space →L[ℂ] X.space) - M
  have hD_nonneg : 0 ≤ D := sub_nonneg.mpr hM_le
  have hD_spec : ∀ x ∈ spectrum ℝ D, 0 ≤ x := fun _ hx ↦ spectrum_nonneg_of_nonneg hD_nonneg hx
  let Q : X.space →L[ℂ] X.space := cfc Real.sqrt D
  have hQ_sq : Q * Q = D := by
    dsimp only [Q]
    have hsq : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) D = cfc (fun x : ℝ ↦ x) D :=
      cfc_congr fun x hx ↦ Real.mul_self_sqrt (hD_spec x hx)
    rw [← cfc_mul Real.sqrt Real.sqrt D, hsq, cfc_id' ℝ D]
  have hQ_sa : IsSelfAdjoint Q := cfc_predicate Real.sqrt D
  have hQ_adj : Q.adjoint = Q := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hQ_sa.star_eq]
  have hD_comm : ∀ b : A, Commute D (X.map b) := fun b ↦ by
    have hM_comm : Commute M (X.map b) := by
      change M * X.map b = X.map b * M
      change T.toCLM.adjoint.comp (T.toCLM.comp (X.map b)) =
        ((X.map b).comp T.toCLM.adjoint).comp T.toCLM
      rw [T.comm b, ← ContinuousLinearMap.comp_assoc, opstHom_adjoint_comm T b,
        ContinuousLinearMap.comp_assoc]
    have h1_comm : Commute ((‖M‖ : ℂ) • (1 : X.space →L[ℂ] X.space)) (X.map b) := by
      change ((‖M‖ : ℂ) • (1 : X.space →L[ℂ] X.space)) * X.map b =
        X.map b * ((‖M‖ : ℂ) • (1 : X.space →L[ℂ] X.space))
      simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    exact h1_comm.sub_left hM_comm
  have hQ_comm : ∀ b : A, Commute Q (X.map b) := fun b ↦
    Commute.cfc_real (hD_comm b) Real.sqrt
  have hM_norm : ‖M‖ = ‖T.toCLM‖ ^ 2 := by
    rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self T.toCLM]
  obtain ⟨n, a, ξ, hz⟩ := exists_fin_tmul (X.map.toPreStinespring.symm v)
  let zQ : A ⊗[ℂ] X.space := ∑ i : Fin n, a i ⊗ₜ[ℂ] Q (ξ i)
  have hnorm_v : (‖v‖ ^ 2 : ℝ) =
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, X.map (star (a i) * a j) (ξ j)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (x := v)]
    have hvv : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, X.map (star (a i) * a j) (ξ j)⟫_ℂ := by
      change X.map.stinespringForm (X.map.toPreStinespring.symm v)
        (X.map.toPreStinespring.symm v) = _
      rw [hz]
      simp only [map_sum, LinearMap.sum_apply, CompletelyPositiveMap.stinespringForm_tmul]
      exact Finset.sum_comm
    rw [hvv]
    rfl
  have hL'_sum : L' (X.map.toPreStinespring.symm v) = ∑ i : Fin n, a i ⊗ₜ[ℂ] T.toCLM (ξ i) := by
    rw [hz, map_sum]
    simp [L']
  have hnorm_L' : ‖Y.map.toStinespringSpace (L' (X.map.toPreStinespring.symm v))‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (M.comp (X.map (star (a i) * a j))) (ξ j)⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hL'_sum, map_sum, sum_inner]
    have hinner : (∑ i : Fin n, ∑ j : Fin n,
          ⟪Y.map.toStinespringSpace (a i ⊗ₜ[ℂ] T.toCLM (ξ i)),
            Y.map.toStinespringSpace (a j ⊗ₜ[ℂ] T.toCLM (ξ j))⟫_ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (M.comp (X.map (star (a i) * a j))) (ξ j)⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Y.map.inner_toStinespringSpace_tmul]
      change ⟪T.toCLM (ξ i), Y.map (star (a i) * a j) (T.toCLM (ξ j))⟫_ℂ =
        ⟪ξ i, T.toCLM.adjoint (T.toCLM (X.map (star (a i) * a j) (ξ j)))⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.comp_apply (Y.map (star (a i) * a j)),
        ← T.comm (star (a i) * a j), ContinuousLinearMap.comp_apply]
    simp_rw [inner_sum]
    rw [hinner]
    rfl
  have hdiff : ‖T.toCLM‖ ^ 2 * ‖v‖ ^ 2 -
      ‖Y.map.toStinespringSpace (L' (X.map.toPreStinespring.symm v))‖ ^ 2 =
      ‖X.map.toStinespringSpace zQ‖ ^ 2 := by
    have hnorm_zQ : ‖X.map.toStinespringSpace zQ‖ ^ 2 =
        (∑ i : Fin n, ∑ j : Fin n,
          ⟪Q (ξ i), X.map (star (a i) * a j) (Q (ξ j))⟫_ℂ).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hinner : ⟪X.map.toStinespringSpace zQ, X.map.toStinespringSpace zQ⟫_ℂ =
          ∑ i : Fin n, ∑ j : Fin n, ⟪Q (ξ i), X.map (star (a i) * a j) (Q (ξ j))⟫_ℂ := by
        dsimp only [zQ]
        simp_rw [map_sum, sum_inner, inner_sum, X.map.inner_toStinespringSpace_tmul]
      rw [hinner]
      rfl
    have hterm_eq : ∀ i j : Fin n,
        ⟪Q (ξ i), X.map (star (a i) * a j) (Q (ξ j))⟫_ℂ =
          ((‖T.toCLM‖ ^ 2 : ℝ) : ℂ) * ⟪ξ i, X.map (star (a i) * a j) (ξ j)⟫_ℂ -
            ⟪ξ i, (M.comp (X.map (star (a i) * a j))) (ξ j)⟫_ℂ := fun i j ↦ by
      have hQXD : (Q * X.map (star (a i) * a j) * Q) = D * X.map (star (a i) * a j) := by
        rw [(hQ_comm (star (a i) * a j)).eq, mul_assoc, hQ_sq,
          (hD_comm (star (a i) * a j)).symm.eq]
      calc ⟪Q (ξ i), X.map (star (a i) * a j) (Q (ξ j))⟫_ℂ
          = ⟪ξ i, Q.adjoint (X.map (star (a i) * a j) (Q (ξ j)))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right Q (ξ i) _).symm
        _ = ⟪ξ i, (Q * X.map (star (a i) * a j) * Q) (ξ j)⟫_ℂ := by
              rw [hQ_adj]; rfl
        _ = ⟪ξ i, (D * X.map (star (a i) * a j)) (ξ j)⟫_ℂ := by rw [hQXD]
        _ = ⟪ξ i, ((‖M‖ : ℂ) • X.map (star (a i) * a j) -
              M.comp (X.map (star (a i) * a j))) (ξ j)⟫_ℂ := by
              dsimp only [D]
              rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.sub_comp,
                ContinuousLinearMap.smul_comp, ContinuousLinearMap.one_def,
                ContinuousLinearMap.id_comp]
        _ = ((‖T.toCLM‖ ^ 2 : ℝ) : ℂ) * ⟪ξ i, X.map (star (a i) * a j) (ξ j)⟫_ℂ -
              ⟪ξ i, (M.comp (X.map (star (a i) * a j))) (ξ j)⟫_ℂ := by
              rw [sub_apply, smul_apply, inner_sub_right, inner_smul_right, hM_norm]
    rw [hnorm_zQ, hnorm_v, hnorm_L']
    simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith [sq_nonneg ‖X.map.toStinespringSpace zQ‖]

/-- Induced bounded Hilbert-space map $L_T : \mathcal{H}_\varphi \to \mathcal{H}_\psi$ from a
morphism `T : (K, φ) ⟶ (L, ψ)` of OCP maps (Theorem 5.8 step (ii)). -/
noncomputable def stineHilbertMap {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    X.map.StinespringSpace →L[ℂ] Y.map.StinespringSpace :=
  (LinearMap.mkContinuous
    (Y.map.toStinespringSpace.comp
      ((TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) T.toCLM.toLinearMap).comp
        X.map.toPreStinespring.symm.toLinearMap))
    ‖T.toCLM‖ (stinePreHilbert_norm_le T)).fromCompletion

@[simp] theorem stineHilbertMap_toStinespringSpace_tmul {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (a : A) (v : X.space) :
    stineHilbertMap T (X.map.toStinespringSpace (a ⊗ₜ[ℂ] v)) =
      Y.map.toStinespringSpace (a ⊗ₜ[ℂ] T.toCLM v) := by
  change ((LinearMap.mkContinuous _ ‖T.toCLM‖ _).fromCompletion)
    (X.map.toPreStinespring (a ⊗ₜ[ℂ] v) : X.map.StinespringSpace) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

theorem stineHilbertMap_id {A : CAlg.{u}} (X : OCP.{u, v} A) :
    stineHilbertMap (𝟙 X) = ContinuousLinearMap.id ℂ X.map.StinespringSpace := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine X.map.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq (stineHilbertMap (𝟙 X)).continuous continuous_id) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    rw [stineHilbertMap_toStinespringSpace_tmul, ocp_id_toCLM,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem stineHilbertMap_comp {A : CAlg.{u}} {X Y Z : OCP.{u, v} A}
    (T : X ⟶ Y) (S : Y ⟶ Z) :
    stineHilbertMap (T ≫ S) = (stineHilbertMap S).comp (stineHilbertMap T) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine X.map.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq (stineHilbertMap (T ≫ S)).continuous
      ((stineHilbertMap S).comp (stineHilbertMap T)).continuous) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    rw [ContinuousLinearMap.comp_apply, stineHilbertMap_toStinespringSpace_tmul,
      stineHilbertMap_toStinespringSpace_tmul, stineHilbertMap_toStinespringSpace_tmul,
      ocp_comp_toCLM, ContinuousLinearMap.comp_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- When `T` is an isometry, `stineHilbertMap T` is also an isometry (Theorem 5.8
step (ii)). -/
theorem stineHilbertMap_isometry {A : CAlg.{u}} {X Y : OCP.{u, v} A}
    (T : X ⟶ Y) (hT : Isometry T.toCLM) :
    Isometry (stineHilbertMap T) := by
  have hTadj : T.toCLM.adjoint.comp T.toCLM = ContinuousLinearMap.id ℂ X.space := by
    rw [(ContinuousLinearMap.isometry_iff_adjoint_comp_self T.toCLM).mp hT]; rfl
  refine AddMonoidHomClass.isometry_of_norm _ fun w ↦ ?_
  refine X.map.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq ((stineHilbertMap T).continuous.norm) continuous_norm) fun z ↦ ?_
  obtain ⟨n, a, ξ, rfl⟩ := exists_fin_tmul z
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [map_sum, stineHilbertMap_toStinespringSpace_tmul, sum_inner, inner_sum,
    Y.map.inner_toStinespringSpace_tmul, X.map.inner_toStinespringSpace_tmul]
  have hterm : ∀ i j : Fin n, ⟪T.toCLM (ξ i), Y.map (star (a i) * a j) (T.toCLM (ξ j))⟫_ℂ =
      ⟪ξ i, X.map (star (a i) * a j) (ξ j)⟫_ℂ := fun i j ↦ by
    rw [← ContinuousLinearMap.comp_apply (Y.map _), ← T.comm _,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.comp_apply T.toCLM.adjoint, hTadj, ContinuousLinearMap.id_apply]
  simp_rw [hterm]

theorem stineHilbertMap_intertwine {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) (a : A) :
    (stineHilbertMap T).comp (X.map.stinespringRep a) =
      (Y.map.stinespringRep a).comp (stineHilbertMap T) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine X.map.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq ((stineHilbertMap T).comp (X.map.stinespringRep a)).continuous
      ((Y.map.stinespringRep a).comp (stineHilbertMap T)).continuous) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul b v =>
    simp only [ContinuousLinearMap.comp_apply]
    rw [X.map.stinespringRep_apply_toStinespringSpace_tmul,
      stineHilbertMap_toStinespringSpace_tmul, stineHilbertMap_toStinespringSpace_tmul,
      Y.map.stinespringRep_apply_toStinespringSpace_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem stineHilbertMap_anchor_comm {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    (stineHilbertMap T).comp X.map.stinespringOp = Y.map.stinespringOp.comp T.toCLM := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [X.map.stinespringOp_apply, stineHilbertMap_toStinespringSpace_tmul, Y.map.stinespringOp_apply]

theorem stineHilbertMap_anchor_adjoint_comm {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    T.toCLM.comp X.map.stinespringOp.adjoint =
      Y.map.stinespringOp.adjoint.comp (stineHilbertMap T) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  refine X.map.denseRange_toStinespringSpace.induction_on w
    (isClosed_eq (T.toCLM.comp X.map.stinespringOp.adjoint).continuous
      (Y.map.stinespringOp.adjoint.comp (stineHilbertMap T)).continuous) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [ContinuousLinearMap.comp_apply]
    rw [stinespringOp_adjoint_apply_toStinespringSpace, stineHilbertMap_toStinespringSpace_tmul,
      stinespringOp_adjoint_apply_toStinespringSpace]
    exact congrArg (fun f : X.space →L[ℂ] Y.space ↦ f v) (T.comm a)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Morphism map of $\mathbf{Stine}_{\mathcal{A}}$ (Theorem 5.8 step (ii)). -/
noncomputable def stineMap {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    stineObj A X ⟶ stineObj A Y where
  baseHom := T.toCLM
  hilbertHom := stineHilbertMap T
  intertwine := stineHilbertMap_intertwine T
  anchor_comm := stineHilbertMap_anchor_comm T
  anchor_adjoint_comm := stineHilbertMap_anchor_adjoint_comm T

@[simp] theorem stineMap_baseHom {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    (stineMap T).baseHom = T.toCLM := rfl

@[simp] theorem stineMap_hilbertHom {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    (stineMap T).hilbertHom = stineHilbertMap T := rfl

/-- Stinespring functor $\mathbf{Stine}_{\mathcal{A}} : \mathbf{OCP}(\mathcal{A}) \to
\mathbf{AnRep}(\mathcal{A})$ (Theorem 5.8 steps (i)–(ii)). -/
noncomputable def stineFunctor (A : CAlg.{u}) : OCP.{u, v} A ⥤ AnRep.{u, v} A where
  obj := stineObj A
  map := stineMap
  map_id X := AnRepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl) (stineHilbertMap_id X)
  map_comp T S := AnRepHom.ext (ContinuousLinearMap.ext fun _ ↦ rfl) (stineHilbertMap_comp T S)

@[simp] theorem stineFunctor_obj {A : CAlg.{u}} (X : OCP.{u, v} A) :
    (stineFunctor.{u, v} A).obj X = stineObj A X := rfl

@[simp] theorem stineFunctor_map {A : CAlg.{u}} {X Y : OCP.{u, v} A} (T : X ⟶ Y) :
    (stineFunctor.{u, v} A).map T = stineMap T := rfl

/-- Restricted Stinespring functor $\mathbf{Stine}_{\mathcal{A}} : \mathbf{OpSt}(\mathcal{A}) \to
\mathbf{PAnRep}(\mathcal{A})$ (Theorem 5.8 steps (i)–(ii)). -/
noncomputable def pStineFunctor (A : CAlg.{u}) : OpSt.{u, v} A ⥤ PAnRep.{u, v} A where
  obj X := ⟨(stineFunctor A).obj X.1, stineObj_isPreserving X⟩
  map T := ⟨(stineFunctor A).map T.toOCPHom, T.isometry,
    stineHilbertMap_isometry T.toOCPHom T.isometry⟩
  map_id X := PAnRepHom.ext ((stineFunctor A).map_id X.1)
  map_comp T S := PAnRepHom.ext ((stineFunctor A).map_comp T.toOCPHom S.toOCPHom)

@[simp] theorem pStineFunctor_obj {A : CAlg.{u}} (X : OpSt.{u, v} A) :
    (pStineFunctor.{u, v} A).obj X = ⟨stineObj A X.1, stineObj_isPreserving X⟩ := rfl

@[simp] theorem pStineFunctor_map {A : CAlg.{u}} {X Y : OpSt.{u, v} A} (T : X ⟶ Y) :
    (pStineFunctor.{u, v} A).map T = ⟨stineMap T.toOCPHom, T.isometry,
      stineHilbertMap_isometry T.toOCPHom T.isometry⟩ := rfl

end StinespringFunctor

end Papers.arxiv_1807_02533
