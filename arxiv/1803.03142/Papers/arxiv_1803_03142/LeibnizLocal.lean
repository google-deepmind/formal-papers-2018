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

public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_1803_03142.Defs
public import Papers.arxiv_1803_03142.LeibnizLieization
public import Papers.arxiv_1803_03142.Semidirect

import PaperLib.Algebra.Lie.KostantRallis
import PaperLib.Algebra.Lie.LocalMaps
import Mathlib.Algebra.Lie.Abelian
import Papers.arxiv_1803_03142.LeibnizAutomorphisms
import Papers.arxiv_1803_03142.LeibnizBlocks
import Papers.arxiv_1803_03142.LeibnizModules
import Papers.arxiv_1803_03142.LeibnizRigidity
import Papers.arxiv_1803_03142.SpecialLinear

/-!
# Local Automorphisms of Simple Finite-Dimensional Right Leibniz Algebras

Formalization of the main theorem of Section 3 (`leibnizsimple`, Theorem 3.1) of Ayupov and
Kudaybergenov, *Local automorphisms on finite-dimensional Lie and Leibniz algebras*
(`arXiv:1803.03142v2`), proved strictly under standard Lean axioms (using the proved Šemrl
square-zero preserver theorem `LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl` from
`PaperLib`, transitively via `SpecialLinear`, `LeibnizAutomorphisms`, and `LeibnizRigidity`):

- `isLocalAutomorphism_rightLeibnizSemidirect_sl_iff`: every local automorphism of a simple
  finite-dimensional right Leibniz algebra `RightLeibnizSemidirect (sl (Fin n) K) V` over an
  algebraically closed field `K` of characteristic zero is a global automorphism.
- `isLocalAutomorphism_simpleRightLeibniz_of_lieization_sl`: every local automorphism of a
  finite-dimensional simple right Leibniz algebra `A` over `K` whose Lieization is isomorphic to
  `sl (Fin n) K` is a global automorphism.
- `isSimpleRightLeibniz_sl2_adjoint`: non-vacuity witness showing
  `RightLeibnizSemidirect (sl (Fin 2) K) (sl (Fin 2) K)` is a simple right Leibniz algebra.
-/

public section

namespace Papers.arxiv_1803_03142

section LeibnizLocalAutomorphisms

open LieAlgebra.SpecialLinear RightLeibnizSemidirect
open scoped Matrix

private theorem localBlockS_comp_liftGLSemidirect_symm
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (a : Matrix.GeneralLinearGroup (Fin n) K)
    (Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V)
    (z : sl (Fin n) K) :
    (localBlockS ((liftGLSemidirect (V := V) a).symm.toLinearEquiv.toLinearMap.comp Δ) z).1 =
      (a⁻¹).val * (localBlockS Δ z).1 * a.val := by
  let Ψa := liftGLSemidirect (V := V) a
  have h1 : localBlockS (Ψa.symm.toLinearEquiv.toLinearMap.comp Δ) z =
      (blockS hker Ψa).symm (localBlockS Δ z) := by
    rw [localBlockS_apply, LinearMap.comp_apply]
    change (Ψa.symm (Δ (inl K z))).fst = _
    rw [localBlock_apply_inl Δ z, apply_mk_eq_block hker Ψa.symm, blockS_symm hker Ψa]
  rw [h1]
  let w : sl (Fin n) K := localBlockS Δ z
  let u : sl (Fin n) K := (blockS hker Ψa).symm w
  have hu : a.val * u.1 * (a⁻¹).val = w.1 := by
    rw [← liftGLSemidirect_blockS hker a u]
    exact congrArg Subtype.val ((blockS hker Ψa).apply_symm_apply w)
  calc
    u.1 = (a⁻¹).val * (a.val * u.1 * (a⁻¹).val) * a.val := by
      simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (a⁻¹).val * w.1 * a.val := by rw [hu]

private theorem gl_inv_conj_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a : Matrix.GeneralLinearGroup ι R) (X : Matrix ι ι R) :
    (a⁻¹).val * (a.val * X * (a⁻¹).val) * a.val = X := by
  simp only [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

/-- **Theorem 3.1 (`sl (Fin n) K ⋉ V`)**: every local automorphism of a finite-dimensional simple
right Leibniz algebra `RightLeibnizSemidirect (sl (Fin n) K) V` over an algebraically closed
field `K` of characteristic zero is a global automorphism. -/
theorem isLocalAutomorphism_rightLeibnizSemidirect_sl_iff
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hsimp : IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin n) K) V))
    (Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V) :
    RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ ↔
    ∃ Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
      Φ.toLinearEquiv.toLinearMap = Δ := by
  refine ⟨fun hΔ ↦ ?_, ?_⟩
  · have hker := hsimp.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
    have hlocS : LieEquiv.IsLocalAutomorphism (localBlockS Δ) :=
      isLocalAutomorphism_localBlockS hker hΔ
    obtain ⟨a, ha⟩ := (isLocalAutomorphism_sl_iff (localBlockS Δ)).mp hlocS
    let Ψa := liftGLSemidirect (V := V) a
    let Δ' : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
        RightLeibnizSemidirect (sl (Fin n) K) V :=
      Ψa.symm.toLinearEquiv.toLinearMap.comp Δ
    have hΔ' : RightLeibnizAlgebra.IsLocalAutomorphism K
        (RightLeibnizSemidirect (sl (Fin n) K) V) Δ' :=
      hΔ.comp_equiv_left Ψa.symm
    have hcomp : ∀ z : sl (Fin n) K,
        (localBlockS Δ' z).1 = (a⁻¹).val * (localBlockS Δ z).1 * a.val :=
      localBlockS_comp_liftGLSemidirect_symm hker a Δ
    have hfinish : ∀ Φ' : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
        Φ'.toLinearEquiv.toLinearMap = Δ' →
        ∃ Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
            (RightLeibnizSemidirect (sl (Fin n) K) V),
          Φ.toLinearEquiv.toLinearMap = Δ := by
      intro Φ' hΦ'
      refine ⟨Φ'.trans Ψa, LinearMap.ext fun x ↦ ?_⟩
      have hx := LinearMap.congr_fun hΦ' x
      change Φ' x = Ψa.symm (Δ x) at hx
      change Ψa (Φ' x) = Δ x
      rw [hx, RightLeibnizEquiv.apply_symm_apply]
    rcases ha with h1 | h2 | h3 | h4
    · have hS' : localBlockS Δ' = LinearMap.id := by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        rw [hcomp z, h1 z, gl_inv_conj_eq, LinearMap.id_apply]
      obtain ⟨Φ', hΦ'⟩ := lm3 hsimp Δ' hΔ' hS'
      exact hfinish Φ' hΦ'
    · have hS' : localBlockS Δ' = -LinearMap.id := by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        rw [hcomp z, h2 z, Matrix.mul_neg, Matrix.neg_mul, gl_inv_conj_eq,
          LinearMap.neg_apply, LinearMap.id_apply, NegMemClass.coe_neg]
      exact absurd hΔ' (lm2 hsimp hS')
    · have hS' : ∀ z : sl (Fin n) K, (localBlockS Δ' z).1 = z.1ᵀ := by
        intro z
        rw [hcomp z, h3 z, gl_inv_conj_eq]
      exact absurd hΔ' (lm1 hsimp hS')
    · have hS' : localBlockS Δ' = (negTransposeSl (Fin n) K).toLinearEquiv.toLinearMap := by
        apply LinearMap.ext
        intro z
        apply Subtype.ext
        rw [hcomp z, h4 z, Matrix.mul_neg, Matrix.neg_mul, gl_inv_conj_eq]
        change _ = (negTransposeSl (Fin n) K z).1
        rw [coe_negTransposeSl]
      obtain ⟨Φ', hΦ'⟩ := (lm4 hsimp Δ' hΔ' hS').2
      exact hfinish Φ' hΦ'
  · rintro ⟨Φ, rfl⟩
    exact RightLeibnizAlgebra.isLocalAutomorphism_of_equiv Φ

/-- **Theorem 3.1 (`arXiv:1803.03142`, general simple Leibniz algebra with Lieization `sl_n`)**:
every local automorphism of a finite-dimensional simple right Leibniz algebra `A` over an
algebraically closed field `K` of characteristic zero whose Lieization is isomorphic to
`sl (Fin n) K` is a global automorphism. -/
theorem isLocalAutomorphism_simpleRightLeibniz_of_lieization_sl
    {K A : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [RightLeibnizRing A] [RightLeibnizAlgebra K A] [FiniteDimensional K A]
    (hsimp : IsSimpleRightLeibniz K A) {n : ℕ}
    (e : RightLeibnizLieization K A ≃ₗ⁅K⁆ sl (Fin n) K)
    (Δ : A →ₗ[K] A) :
    RightLeibnizAlgebra.IsLocalAutomorphism K A Δ ↔
    ∃ Φ : RightLeibnizEquiv K A A, Φ.toLinearEquiv.toLinearMap = Δ := by
  refine ⟨fun hΔ ↦ ?_, ?_⟩
  · obtain ⟨V, _, _, _, _, _, Ψ, hsimp'⟩ :=
      exists_rightLeibnizSemidirect_equiv_of_lieization_sl hsimp e
    let Δ' : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
        RightLeibnizSemidirect (sl (Fin n) K) V :=
      Ψ.toLinearEquiv.toLinearMap.comp (Δ.comp Ψ.symm.toLinearEquiv.toLinearMap)
    have hΔ' : RightLeibnizAlgebra.IsLocalAutomorphism K
        (RightLeibnizSemidirect (sl (Fin n) K) V) Δ' := by
      rw [RightLeibnizAlgebra.isLocalAutomorphism_iff]
      intro y
      obtain ⟨Φ, hΦ⟩ := hΔ (Ψ.symm y)
      refine ⟨Ψ.symm.trans (Φ.trans Ψ), ?_⟩
      simp [Δ', hΦ]
    obtain ⟨Φ', hΦ'⟩ :=
      (isLocalAutomorphism_rightLeibnizSemidirect_sl_iff hsimp' Δ').mp hΔ'
    refine ⟨Ψ.trans (Φ'.trans Ψ.symm), LinearMap.ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hΦ' (Ψ x)
    change Φ' (Ψ x) = Ψ (Δ (Ψ.symm (Ψ x))) at hx
    change Ψ.symm (Φ' (Ψ x)) = Δ x
    rw [hx, Ψ.symm_apply_apply, Ψ.symm_apply_apply]
  · rintro ⟨Φ, rfl⟩
    exact RightLeibnizAlgebra.isLocalAutomorphism_of_equiv Φ

/-- Non-vacuity witness: `RightLeibnizSemidirect (sl (Fin 2) K) (sl (Fin 2) K)` with the adjoint
`sl (Fin 2) K`-module is a simple right Leibniz algebra over any field `K` of characteristic
zero. -/
theorem isSimpleRightLeibniz_sl2_adjoint {K : Type*} [Field K] [CharZero K] :
    IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin 2) K) (sl (Fin 2) K)) := by
  have hsimpG : LieAlgebra.IsSimple K (sl (Fin 2) K) := sl_isSimple (by decide)
  have hnonab : ¬ IsLieAbelian (sl (Fin 2) K) :=
    LieAlgebra.SpecialLinear.sl_non_abelian (Fin 2) K (by decide)
  have : Nontrivial (sl (Fin 2) K) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hnonab ⟨fun x y ↦ Subsingleton.elim _ 0⟩
  have hirredV : LieModule.IsIrreducible K (sl (Fin 2) K) (sl (Fin 2) K) :=
    LieModule.IsIrreducible.mk fun N hN ↦ (LieAlgebra.IsSimple.eq_bot_or_eq_top N).resolve_left hN
  have hnt : ¬ LieModule.IsTrivial (sl (Fin 2) K) (sl (Fin 2) K) := fun htriv ↦
    hnonab ⟨fun x y ↦ htriv.trivial x y⟩
  exact (isSimpleRightLeibniz_rightLeibnizSemidirect_iff hsimpG hirredV).mpr hnt

/-- Non-vacuity witness: the Lieization of `RightLeibnizSemidirect (sl (Fin 2) K) (sl (Fin 2) K)`
is isomorphic as a Lie algebra to `sl (Fin 2) K`, jointly witnessing `(hsimp, e)` in
`isLocalAutomorphism_simpleRightLeibniz_of_lieization_sl` with
`isSimpleRightLeibniz_sl2_adjoint`. -/
noncomputable def lieization_sl2_adjoint_equiv (K : Type*) [Field K] [CharZero K] :
    RightLeibnizLieization K (RightLeibnizSemidirect (sl (Fin 2) K) (sl (Fin 2) K)) ≃ₗ⁅K⁆
      sl (Fin 2) K :=
  let A := RightLeibnizSemidirect (sl (Fin 2) K) (sl (Fin 2) K)
  let hker_eq : RightLeibnizAlgebra.leibnizKernel K A =
      LinearMap.range (inr K (G := sl (Fin 2) K) (V := sl (Fin 2) K)) :=
    (isSimpleRightLeibniz_sl2_adjoint (K := K)).leibnizKernel_rightLeibnizSemidirect_eq_range_inr
  let hker_le : RightLeibnizAlgebra.leibnizKernel K A ≤
      LinearMap.ker (fstHom K (G := sl (Fin 2) K) (V := sl (Fin 2) K)).toLinearMap := by
    rw [hker_eq, range_inr_eq_ker_fstHom]
  let f : A ⧸ RightLeibnizAlgebra.leibnizKernel K A →ₗ[K] sl (Fin 2) K :=
    (RightLeibnizAlgebra.leibnizKernel K A).liftQ
      (fstHom K (G := sl (Fin 2) K) (V := sl (Fin 2) K)).toLinearMap hker_le
  { toFun := fun q ↦ f q.toQuotient
    invFun := fun g ↦ lieizationMk K A (inl K g)
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := lieizationMk_surjective K A q
      have hf : f (lieizationMk K A x).toQuotient = x.fst := by
        rw [toQuotient_lieizationMk]
        dsimp only [f]
        rw [Submodule.liftQ_apply, RightLeibnizHom.coe_toLinearMap]
        exact fstHom_apply K x
      dsimp only
      rw [lieizationMk_eq_iff, hf, hker_eq, mem_range_inr_iff, sub_fst, inl_fst, sub_self]
    right_inv := fun g ↦ by
      change f (lieizationMk K A (inl K g)).toQuotient = g
      rw [toQuotient_lieizationMk]
      dsimp only [f]
      rw [Submodule.liftQ_apply, RightLeibnizHom.coe_toLinearMap]
      exact fstHom_inl K g
    map_add' := fun q₁ q₂ ↦ by simp [f]
    map_smul' := fun r q ↦ by simp [f]
    map_lie' := fun {q₁ q₂} ↦ by
      obtain ⟨x₁, rfl⟩ := lieizationMk_surjective K A q₁
      obtain ⟨x₂, rfl⟩ := lieizationMk_surjective K A q₂
      rw [← RightLeibnizHom.map_lie]
      change f (lieizationMk K A ⁅x₁, x₂⁆).toQuotient =
        ⁅f (lieizationMk K A x₁).toQuotient, f (lieizationMk K A x₂).toQuotient⁆
      rw [toQuotient_lieizationMk, toQuotient_lieizationMk, toQuotient_lieizationMk]
      change (fstHom K) ⁅x₁, x₂⁆ = ⁅(fstHom K) x₁, (fstHom K) x₂⁆
      exact (fstHom K).map_lie x₁ x₂ }

end LeibnizLocalAutomorphisms

end Papers.arxiv_1803_03142
