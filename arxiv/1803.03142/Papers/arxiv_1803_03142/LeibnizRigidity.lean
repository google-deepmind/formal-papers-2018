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
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_1803_03142.Defs
public import Papers.arxiv_1803_03142.LeibnizAutomorphisms
public import Papers.arxiv_1803_03142.LeibnizModules
public import Papers.arxiv_1803_03142.LeibnizPolynomialRigidity
public import Papers.arxiv_1803_03142.Semidirect

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel

/-!
# Identity and Negative-Transpose Local Automorphism Rigidity for `sl (Fin n) K ⋉ V`

Formalization of Lemma 3.6 (`lm3`) and Lemma 3.7 (`lm4`) of Ayupov and Kudaybergenov,
*Local automorphisms on finite-dimensional Lie and Leibniz algebras* (`arXiv:1803.03142v2`, §3),
showing that every local automorphism of a simple finite-dimensional right Leibniz algebra
`RightLeibnizSemidirect (sl (Fin n) K) V` whose `sl (Fin n) K`-block is either `id` or
`negTransposeSl (Fin n) K` is a global automorphism (proved strictly under standard Lean axioms,
using the proved Šemrl square-zero preserver theorem
`LieAlgebra.SpecialLinear.semrl_squareZero_preserver_sl` from `PaperLib` transitively through
`LeibnizAutomorphisms`):

- `lm3`: if `localBlockS Δ = LinearMap.id`, then `Δ` is a global automorphism.
- `lm4`: if `localBlockS Δ = negTransposeSl (Fin n) K`, then the `sl (Fin n) K`-module `V` is
  self-dual under `negTransposeSl` (`I ≃ I^τ`) and `Δ` is a global automorphism.
-/

public section

namespace Papers.arxiv_1803_03142

section LeibnizRigidity

open LieAlgebra.SpecialLinear RightLeibnizSemidirect

section Step1AndStep2

private theorem step2_lie_localBlockSV
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id) (g : sl (Fin n) K) :
    ⁅g, localBlockSV Δ g⁆ = 0 := by
  obtain ⟨Φ, hΦ⟩ := hΔ (inl K g)
  have h0 : ⁅Δ (inl K g), Δ (inl K g)⁆ = 0 := by
    rw [hΦ, ← RightLeibnizEquiv.map_lie, inl_lie, lie_self, map_zero, map_zero]
  have hsnd := congrArg snd h0
  rw [localBlock_apply_inl, hS, LinearMap.id_apply] at hsnd
  simpa using hsnd

private theorem step2_lie_localBlockV
    {K : Type*} [Field K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id)
    (g : sl (Fin n) K) (w : V) (hgw : ⁅g, w⁆ = 0) :
    ⁅g, localBlockV Δ w⁆ = 0 := by
  let x : RightLeibnizSemidirect (sl (Fin n) K) V := ⟨g, w⟩
  have hxx : ⁅x, x⁆ = 0 := by ext <;> simp [x, hgw]
  obtain ⟨Φ, hΦ⟩ := hΔ x
  have h0 : ⁅Δ x, Δ x⁆ = 0 := by rw [hΦ, ← RightLeibnizEquiv.map_lie, hxx, map_zero]
  have hsnd : (⁅Δ ⟨g, w⟩, Δ ⟨g, w⟩⁆ : RightLeibnizSemidirect (sl (Fin n) K) V).snd =
      (0 : RightLeibnizSemidirect (sl (Fin n) K) V).snd := congrArg snd h0
  rw [localBlock_apply_mk hker hΔ g w, hS, LinearMap.id_apply, bracket_snd, zero_snd,
    neg_eq_zero, lie_add, step2_lie_localBlockSV hΔ hS g, zero_add] at hsnd
  exact hsnd

private theorem step1_highestWeight_eig
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id)
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0) :
    ∃ c : K, c ≠ 0 ∧ localBlockV Δ y = c • y := by
  have hΔh0 : localBlockS Δ (stronglyRegularElement n K) = stronglyRegularElement n K := by
    rw [hS, LinearMap.id_apply]
  obtain ⟨c, y₀, hc, hy₀_diag, hΔy⟩ :=
    localBlockV_highestWeight_add_zeroWeight hker hnt hΔ
      (stronglyRegularElement_isStronglyRegular n K) hΔh0 hy_ne hy_diag hy_up
  have hy₀_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y₀⁆ = 0 := by
    intro i j hij
    have hbr := step2_lie_localBlockV hker hΔ hS (single i j hij.ne (1 : K)) y (hy_up i j hij)
    rw [hΔy, lie_add, lie_smul, hy_up i j hij, smul_zero, zero_add] at hbr
    exact hbr
  have hy₀_zero : y₀ = 0 :=
    eq_zero_of_forall_diagonalCartan_of_forall_upper_lie_eq_zero hnt hy₀_diag hy₀_up
  refine ⟨c, hc, ?_⟩
  rw [hΔy, hy₀_zero, add_zero]

end Step1AndStep2

section Step3TransvectionChain

private inductive TransvChain (K : Type*) (n : ℕ) : Type _
  | nil : TransvChain K n
  | cons {i j : Fin n} (hij : i ≠ j) (t : K) (rest : TransvChain K n) : TransvChain K n

private noncomputable def TransvChain.toEquiv
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V] :
    TransvChain K n →
      RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V)
  | .nil => RightLeibnizEquiv.refl
  | .cons hij t rest => (liftTransvectionSemidirect hij t).trans (rest.toEquiv V)

private theorem blockV_refl_apply
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (v : V) :
    blockV hker (RightLeibnizEquiv.refl (R := K)) v = v := by
  rw [blockV_apply, RightLeibnizEquiv.refl_apply, inr_snd]

private theorem TransvChain.blockSV_toEquiv
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (ch : TransvChain K n) :
    blockSV (ch.toEquiv V) = 0 := by
  induction ch with
  | nil =>
    ext g
    simp [TransvChain.toEquiv, blockSV_apply]
  | cons hij t rest ih =>
    ext g
    rw [TransvChain.toEquiv, blockSV_trans hker, blockSV_liftTransvectionSemidirect, ih]
    simp

private noncomputable def conjAut
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V))
    (Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V) :
    RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V :=
  Ψ.symm.toLinearEquiv.toLinearMap.comp (Δ.comp Ψ.toLinearEquiv.toLinearMap)

private theorem isLocalAutomorphism_conjAut
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V))
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ) :
    RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) (conjAut Ψ Δ) :=
  (hΔ.comp_equiv_right Ψ).comp_equiv_left Ψ.symm

private theorem localBlockS_conjAut
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V))
    (hΨ : blockSV Ψ = 0)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hS : localBlockS Δ = LinearMap.id) :
    localBlockS (conjAut Ψ Δ) = LinearMap.id := by
  apply LinearMap.ext
  intro g
  rw [localBlockS_apply, LinearMap.id_apply, conjAut, LinearMap.comp_apply, LinearMap.comp_apply]
  change (Ψ.symm (Δ (Ψ (inl K g)))).fst = g
  rw [apply_inl_eq_block hker Ψ g, hΨ, LinearMap.zero_apply]
  have hinl : (⟨blockS hker Ψ g, (0 : V)⟩ : RightLeibnizSemidirect (sl (Fin n) K) V) =
      inl K (blockS hker Ψ g) := by
    ext <;> simp
  rw [hinl, localBlock_apply_inl, hS, LinearMap.id_apply, apply_mk_eq_block hker Ψ.symm,
    blockS_symm hker Ψ]
  simp

private theorem localBlockV_conjAut
    {K : Type*} [Field K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (Ψ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V))
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (v : V) :
    localBlockV (conjAut Ψ Δ) v =
      (blockV hker Ψ).symm (localBlockV Δ (blockV hker Ψ v)) := by
  rw [localBlockV_apply, conjAut, LinearMap.comp_apply, LinearMap.comp_apply]
  change (Ψ.symm (Δ (Ψ (inr K v)))).snd = _
  rw [apply_inr_eq_block hker Ψ v, localBlock_apply_inr hker hΔ,
    apply_inr_eq_block hker Ψ.symm, inr_snd, blockV_symm hker Ψ]

private theorem step3_transvChain_eig
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id)
    {μ : diagonalCartan (Fin n) K →ₗ[K] K} {y : V} (hy_ne : y ≠ 0)
    (hy_diag : ∀ h : diagonalCartan (Fin n) K, ⁅(h : sl (Fin n) K), y⁆ = μ h • y)
    (hy_up : ∀ (i j : Fin n) (hij : i < j), ⁅single i j hij.ne (1 : K), y⁆ = 0)
    {c : K} (hc : c ≠ 0) (hΔy : localBlockV Δ y = c • y)
    (ch : TransvChain K n) :
    localBlockV Δ (blockV hker (ch.toEquiv V) y) = c • blockV hker (ch.toEquiv V) y := by
  induction ch with
  | nil =>
    rw [TransvChain.toEquiv, blockV_refl_apply hker y, hΔy]
  | cons hij t rest ih =>
    let Ψ₀ := rest.toEquiv V
    let Δ₀ := conjAut Ψ₀ Δ
    have hΔ₀ : RightLeibnizAlgebra.IsLocalAutomorphism K
        (RightLeibnizSemidirect (sl (Fin n) K) V) Δ₀ :=
      isLocalAutomorphism_conjAut Ψ₀ hΔ
    have hS₀ : localBlockS Δ₀ = LinearMap.id :=
      localBlockS_conjAut hker Ψ₀ (rest.blockSV_toEquiv hker) hS
    have hΔ₀y : localBlockV Δ₀ y = c • y := by
      rw [localBlockV_conjAut hker Ψ₀ hΔ y, ih, map_smul, LinearEquiv.symm_apply_apply]
    let f := LieModule.toEnd K (sl (Fin n) K) V (single _ _ hij (1 : K))
    obtain ⟨N, hN, hfN⟩ := exists_toEnd_single_pow_eq_zero (K := K) (V := V) hij
    let w : ℕ → V := fun k ↦ (k.factorial : K)⁻¹ • ((f ^ k) y)
    have hw0_ne : w 0 ≠ 0 := by
      simpa [w] using hy_ne
    have hL0 : localBlockV Δ₀ (w 0) = c • w 0 := by
      simpa [w] using hΔ₀y
    have hB_eq : ∀ s : K,
        (∑ k ∈ Finset.range N, s ^ k • w k) =
          blockV hker (liftTransvectionSemidirect (V := V) hij s) y := fun s ↦
      (blockV_liftTransvectionSemidirect_eq_sum hker hij hfN s y).symm
    have hB_ne : ∀ s : K, (∑ k ∈ Finset.range N, s ^ k • w k) ≠ 0 := by
      intro s hs
      rw [hB_eq s] at hs
      exact hy_ne ((blockV hker (liftTransvectionSemidirect (V := V) hij s)).injective
        (by simpa using hs))
    have hB_eig : ∀ s : K, ∃ lam : K,
        localBlockV Δ₀ (∑ k ∈ Finset.range N, s ^ k • w k) =
          lam • ∑ k ∈ Finset.range N, s ^ k • w k := by
      intro s
      let Us := liftTransvectionSemidirect (V := V) hij s
      let Δs := conjAut Us Δ₀
      have hΔs : RightLeibnizAlgebra.IsLocalAutomorphism K
          (RightLeibnizSemidirect (sl (Fin n) K) V) Δs :=
        isLocalAutomorphism_conjAut Us hΔ₀
      have hSs : localBlockS Δs = LinearMap.id :=
        localBlockS_conjAut hker Us (blockSV_liftTransvectionSemidirect hij s) hS₀
      obtain ⟨lam, _, hlam⟩ := step1_highestWeight_eig hker hnt hΔs hSs hy_ne hy_diag hy_up
      rw [localBlockV_conjAut hker Us hΔ₀ y] at hlam
      have hlam' := congrArg (blockV hker Us) hlam
      rw [LinearEquiv.apply_symm_apply, map_smul] at hlam'
      refine ⟨lam, ?_⟩
      rw [hB_eq s]
      exact hlam'
    have hw_eig :=
      polynomial_linear_ratio_eq_const (localBlockV Δ₀) N hN w c hw0_ne hc hL0 hB_ne hB_eig
    have hU_eig : localBlockV Δ₀ (blockV hker (liftTransvectionSemidirect (V := V) hij t) y) =
        c • blockV hker (liftTransvectionSemidirect (V := V) hij t) y := by
      rw [← hB_eq t, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_smul, hw_eig k (Finset.mem_range.mp hk), smul_comm]
    have hres := congrArg (blockV hker Ψ₀) hU_eig
    rw [localBlockV_conjAut hker Ψ₀ hΔ] at hres
    rw [LinearEquiv.apply_symm_apply, map_smul] at hres
    change localBlockV Δ (blockV hker Ψ₀ (blockV hker (liftTransvectionSemidirect hij t) y)) =
      c • blockV hker Ψ₀ (blockV hker (liftTransvectionSemidirect hij t) y) at hres
    simpa [TransvChain.toEquiv, Ψ₀, blockV_trans hker] using hres

private theorem step3_localBlockV_eq_smul_id
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id) :
    ∃ c : K, c ≠ 0 ∧ localBlockV Δ = c • LinearMap.id := by
  obtain ⟨μ, y, hy_ne, hy_diag, hy_up⟩ := exists_highestWeightVector (K := K) (n := n) (V := V)
  obtain ⟨c, hc, hΔy⟩ := step1_highestWeight_eig hker hnt hΔ hS hy_ne hy_diag hy_up
  have hchain : ∀ ch : TransvChain K n,
      localBlockV Δ (blockV hker (ch.toEquiv V) y) = c • blockV hker (ch.toEquiv V) y :=
    step3_transvChain_eig hker hnt hΔ hS hy_ne hy_diag hy_up hc hΔy
  let W : Submodule K V :=
    Submodule.span K { v : V | ∃ ch : TransvChain K n, blockV hker (ch.toEquiv V) y = v }
  have hW_single : ∀ (a b : Fin n) (hab : a ≠ b) (v : V),
      v ∈ W → ⁅single a b hab (1 : K), v⁆ ∈ W := by
    intro a b hab v hv
    induction hv using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨ch, rfl⟩ := hmem
      let Ψ := ch.toEquiv V
      let M : Submodule K (sl (Fin n) K) :=
        { carrier := { g : sl (Fin n) K | blockV hker Ψ ⁅g, y⁆ ∈ W }
          zero_mem' := by simp [W.zero_mem]
          add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
            change blockV hker Ψ ⁅x₁ + x₂, y⁆ ∈ W
            rw [add_lie, map_add]
            exact W.add_mem hx₁ hx₂
          smul_mem' := fun r {x} hx ↦ by
            change blockV hker Ψ ⁅r • x, y⁆ ∈ W
            rw [smul_lie, map_smul]
            exact W.smul_mem r hx }
      have hM_single : ∀ {i j : Fin n} (hij : i ≠ j),
          blockV hker Ψ ⁅single i j hij (1 : K), y⁆ ∈ W := by
        intro i j hij
        let f := LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K))
        obtain ⟨N, hN, hfN⟩ := exists_toEnd_single_pow_eq_zero (K := K) (V := V) hij
        rcases eq_or_ne N 1 with rfl | hN1
        · rw [pow_one] at hfN
          have hfy : ⁅single i j hij (1 : K), y⁆ = 0 := by
            dsimp [f] at *
            change LieModule.toEnd K (sl (Fin n) K) V (single i j hij (1 : K)) y = 0
            rw [hfN, LinearMap.zero_apply]
          rw [hfy, map_zero]
          exact W.zero_mem
        · have hN2 : 2 ≤ N := by omega
          let v_coeff : ℕ → V := fun k ↦ blockV hker Ψ ((k.factorial : K)⁻¹ • ((f ^ k) y))
          have hv_mem : ∀ t : K, (∑ k ∈ Finset.range N, t ^ k • v_coeff k) ∈ W := by
            intro t
            let ch' := TransvChain.cons hij t ch
            have hmem' : blockV hker (ch'.toEquiv V) y ∈ W := Submodule.subset_span ⟨ch', rfl⟩
            have heq : blockV hker (ch'.toEquiv V) y =
                ∑ k ∈ Finset.range N, t ^ k • v_coeff k := by
              change blockV hker ((liftTransvectionSemidirect hij t).trans Ψ) y = _
              rw [blockV_trans hker, LinearEquiv.trans_apply,
                blockV_liftTransvectionSemidirect_eq_sum hker hij hfN t y, map_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_smul]
            rwa [← heq]
          let q := W.mkQ
          let b := Module.finBasis K (V ⧸ W)
          let ι := Fin (Module.finrank K (V ⧸ W))
          let φ : ι → V →ₗ[K] K := fun r ↦ (b.coord r).comp q
          let P : ι → Polynomial K := fun r ↦
            ∑ k ∈ Finset.range N, Polynomial.C (φ r (v_coeff k)) * Polynomial.X ^ k
          have hP_zero : ∀ r : ι, P r = 0 := by
            intro r
            apply Polynomial.funext
            intro t
            have hsum_q : q (∑ k ∈ Finset.range N, t ^ k • v_coeff k) = 0 :=
              (Submodule.Quotient.mk_eq_zero W).mpr (hv_mem t)
            have hsum_φ : φ r (∑ k ∈ Finset.range N, t ^ k • v_coeff k) = 0 := by
              change b.coord r (q (∑ k ∈ Finset.range N, t ^ k • v_coeff k)) = 0
              rw [hsum_q, map_zero]
            have hev : (P r).eval t = φ r (∑ k ∈ Finset.range N, t ^ k • v_coeff k) := by
              rw [map_sum]
              simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_pow, Polynomial.eval_X, map_smul, smul_eq_mul]
              exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
            rw [hev, hsum_φ, Polynomial.eval_zero]
          have hcoeff1 : ∀ r : ι, φ r (v_coeff 1) = 0 := by
            intro r
            have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) (hP_zero r)
            change (Polynomial.lcoeff K 1) (P r) = 0 at hc1
            rw [map_sum] at hc1
            simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc1
            have h1N : 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
            simpa [h1N] using hc1
          have hqv1 : q (v_coeff 1) = 0 := by
            apply b.ext_elem
            intro r
            rw [map_zero, Finsupp.zero_apply, ← b.coord_apply r]
            exact hcoeff1 r
          have hv1 : v_coeff 1 ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hqv1
          have hv1_eq : v_coeff 1 = blockV hker Ψ ⁅single i j hij (1 : K), y⁆ := by
            simp [v_coeff, f]
          exact hv1_eq ▸ hv1
      have hM_top : M = ⊤ := by
        rw [eq_top_iff, ← sl_eq_sup_diagonalCartan_single K n]
        refine sup_le (sup_le ?_ ?_) ?_
        · intro h hh
          change blockV hker Ψ ⁅h, y⁆ ∈ W
          rw [hy_diag ⟨h, hh⟩, map_smul]
          exact W.smul_mem _ (Submodule.subset_span ⟨ch, rfl⟩)
        · rw [Submodule.span_le]
          rintro _ ⟨i, j, hij, rfl⟩
          exact hM_single hij.ne
        · rw [Submodule.span_le]
          rintro _ ⟨i, j, hij, rfl⟩
          exact hM_single hij.ne.symm
      let g₀ := (blockS hker Ψ).symm (single a b hab (1 : K))
      have hg₀M : g₀ ∈ M := by rw [hM_top]; trivial
      have hsingle : single a b hab (1 : K) = blockS hker Ψ g₀ :=
        ((blockS hker Ψ).apply_symm_apply _).symm
      rw [hsingle, ← blockV_lie hker Ψ g₀ y]
      exact hg₀M
    | zero =>
      rw [lie_zero]
      exact W.zero_mem
    | add _ _ _ _ ha hb =>
      rw [lie_add]
      exact W.add_mem ha hb
    | smul r _ _ ha =>
      rw [lie_smul]
      exact W.smul_mem r ha
  let LW : LieSubmodule K (sl (Fin n) K) V :=
    { W with
      lie_mem := fun {g v} hv ↦ submodule_invariant_of_forall_single_mem W hW_single g v hv }
  have hyW : y ∈ W := Submodule.subset_span
    ⟨TransvChain.nil, by rw [TransvChain.toEquiv, blockV_refl_apply hker y]⟩
  have hLW_nt : Nontrivial LW := ⟨⟨0, ⟨y, hyW⟩, fun h ↦ hy_ne (Subtype.ext_iff.mp h).symm⟩⟩
  have hLW_top : LW = ⊤ := LieSubmodule.eq_top_of_isIrreducible K (sl (Fin n) K) V LW
  have hW_top : W = ⊤ := congrArg LieSubmodule.toSubmodule hLW_top
  have hW_eq : ∀ v ∈ W, localBlockV Δ v = c • v := by
    intro v hvW
    induction hvW using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨ch, rfl⟩ := hmem
      exact hchain ch
    | zero => rw [map_zero, smul_zero]
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, smul_add]
    | smul r _ _ ha => rw [map_smul, ha, smul_comm]
  refine ⟨c, hc, LinearMap.ext fun v ↦ ?_⟩
  have hvW : v ∈ W := by rw [hW_top]; trivial
  simpa using hW_eq v hvW

end Step3TransvectionChain

section Step4AndMain

private theorem step4_localBlockSV_lie
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hn : 2 ≤ n)
    {Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id)
    (g₁ g₂ : sl (Fin n) K) :
    localBlockSV Δ ⁅g₁, g₂⁆ = ⁅g₁, localBlockSV Δ g₂⁆ := by
  let F := localBlockSV Δ
  by_cases hF0 : F = 0
  · change F ⁅g₁, g₂⁆ = ⁅g₁, F g₂⁆
    rw [hF0]
    simp
  · have hex : ∃ x₀ : sl (Fin n) K, F x₀ ≠ 0 := by
      by_contra! hzero
      exact hF0 (LinearMap.ext hzero)
    obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨Φ, hΦ⟩ := hΔ (inl K x₀)
    let ψ := blockS hker Φ
    let θ : sl (Fin n) K →ₗ[K] V := (blockSV Φ).comp ψ.symm.toLinearEquiv.toLinearMap
    have hθ_lie : ∀ a b : sl (Fin n) K, θ ⁅a, b⁆ = ⁅a, θ b⁆ := by
      intro a b
      change blockSV Φ (ψ.symm ⁅a, b⁆) = ⁅a, blockSV Φ (ψ.symm b)⁆
      rw [ψ.symm.map_lie, blockSV_lie hker Φ, ψ.apply_symm_apply]
    have hθ_ne : θ ≠ 0 := by
      intro h0
      apply hx₀
      have hev := congrArg (fun L : sl (Fin n) K →ₗ[K] V ↦ L (ψ x₀)) h0
      change blockSV Φ (ψ.symm (ψ x₀)) = 0 at hev
      rw [ψ.symm_apply_apply, blockSV_apply, ← hΦ, ← localBlockSV_apply] at hev
      exact hev
    have hθ_bij : Function.Bijective θ := sl_lieModuleHom_bijective_of_ne_zero hn θ hθ_lie hθ_ne
    let eθ : sl (Fin n) K ≃ₗ[K] V := LinearEquiv.ofBijective θ hθ_bij
    let G : sl (Fin n) K →ₗ[K] sl (Fin n) K := eθ.symm.toLinearMap.comp F
    have hG : ∀ g : sl (Fin n) K, ⁅g, G g⁆ = 0 := by
      intro g
      apply hθ_bij.1
      rw [hθ_lie, map_zero]
      have hev : θ (G g) = F g := by
        change eθ (eθ.symm (F g)) = F g
        exact eθ.apply_symm_apply (F g)
      rw [hev]
      exact step2_lie_localBlockSV hΔ hS g
    obtain ⟨ω, hω⟩ := sl_lie_self_eq_zero_linear_eq_smul_id hn G hG
    have hF_eq : ∀ g : sl (Fin n) K, F g = ω • θ g := by
      intro g
      calc
        F g = eθ (eθ.symm (F g)) := (eθ.apply_symm_apply (F g)).symm
        _ = eθ (G g) := rfl
        _ = eθ (ω • g) := by rw [hω, LinearMap.smul_apply, LinearMap.id_apply]
        _ = ω • θ g := eθ.map_smul ω g
    change F ⁅g₁, g₂⁆ = ⁅g₁, F g₂⁆
    rw [hF_eq ⁅g₁, g₂⁆, hF_eq g₂, hθ_lie g₁ g₂, lie_smul]

private theorem lm3_aux
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    [LieModule.IsIrreducible K (sl (Fin n) K) V]
    (hker : RightLeibnizAlgebra.leibnizKernel K (RightLeibnizSemidirect (sl (Fin n) K) V) =
      LinearMap.range (inr K (G := sl (Fin n) K) (V := V)))
    (hnt : ¬ LieModule.IsTrivial (sl (Fin n) K) V)
    (Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V)
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id) :
    ∃ Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
      Φ.toLinearEquiv.toLinearMap = Δ := by
  have hn : 2 ≤ n := two_le_of_not_isTrivial_sl hnt
  obtain ⟨c, hc, hV⟩ := step3_localBlockV_eq_smul_id hker hnt hΔ hS
  have hSV : ∀ g₁ g₂ : sl (Fin n) K, localBlockSV Δ ⁅g₁, g₂⁆ = ⁅g₁, localBlockSV Δ g₂⁆ :=
    step4_localBlockSV_lie hker hn hΔ hS
  let φV : V ≃ₗ[K] V :=
    { toFun := fun v ↦ c • v
      invFun := fun v ↦ c⁻¹ • v
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun r v ↦ by dsimp; rw [smul_comm]
      left_inv := fun v ↦ by dsimp; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun v ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ hc, one_smul] }
  have hφV_lie : ∀ (g : sl (Fin n) K) (v : V),
      φV ⁅g, v⁆ = ⁅(LieEquiv.refl (R := K) : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) g, φV v⁆ := by
    intro g v
    change c • ⁅g, v⁆ = ⁅g, c • v⁆
    rw [lie_smul]
  have hφSV_lie : ∀ g₁ g₂ : sl (Fin n) K,
      localBlockSV Δ ⁅g₁, g₂⁆ =
        ⁅(LieEquiv.refl (R := K) : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K) g₁, localBlockSV Δ g₂⁆ :=
    hSV
  let Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
      (RightLeibnizSemidirect (sl (Fin n) K) V) :=
    rightLeibnizEquivOfBlock (LieEquiv.refl (R := K)) φV (localBlockSV Δ) hφV_lie hφSV_lie
  refine ⟨Φ, LinearMap.ext fun x ↦ ?_⟩
  rcases x with ⟨g, v⟩
  change Φ ⟨g, v⟩ = Δ ⟨g, v⟩
  rw [localBlock_apply_mk hker hΔ g v, hS, LinearMap.id_apply, hV,
    LinearMap.smul_apply, LinearMap.id_apply]
  exact rightLeibnizEquivOfBlock_apply _ φV (localBlockSV Δ) hφV_lie hφSV_lie ⟨g, v⟩

/-- **Lemma 3.6 (AKO Theorem 6.9)**: on a simple finite-dimensional right Leibniz algebra
`RightLeibnizSemidirect (sl (Fin n) K) V`, every local automorphism acting as `id` on the
`sl (Fin n) K` factor is a global automorphism. -/
theorem lm3 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hsimp : IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin n) K) V))
    (Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V)
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = LinearMap.id) :
    ∃ Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
      Φ.toLinearEquiv.toLinearMap = Δ :=
  @lm3_aux K _ _ _ n V _ _ _ _ _ hsimp.isIrreducible_rightLeibnizSemidirect
    hsimp.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
    hsimp.not_isTrivial_rightLeibnizSemidirect Δ hΔ hS

/-- **Lemma 3.7**: on a simple finite-dimensional right Leibniz algebra
`RightLeibnizSemidirect (sl (Fin n) K) V`, every local automorphism acting as `negTransposeSl`
on the `sl (Fin n) K` factor forces `V` to be invariant-equivalent to its `negTransposeSl`-twist
and implies that `Δ` is a global automorphism. -/
theorem lm4 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [LieRingModule (sl (Fin n) K) V] [LieModule K (sl (Fin n) K) V]
    (hsimp : IsSimpleRightLeibniz K (RightLeibnizSemidirect (sl (Fin n) K) V))
    (Δ : RightLeibnizSemidirect (sl (Fin n) K) V →ₗ[K]
      RightLeibnizSemidirect (sl (Fin n) K) V)
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism K
      (RightLeibnizSemidirect (sl (Fin n) K) V) Δ)
    (hS : localBlockS Δ = (negTransposeSl (Fin n) K).toLinearEquiv.toLinearMap) :
    (∃ ψ : V ≃ₗ[K] V, ∀ (g : sl (Fin n) K) (v : V),
      ψ ⁅g, v⁆ = ⁅negTransposeSl (Fin n) K g, ψ v⁆) ∧
    ∃ Φ : RightLeibnizEquiv K (RightLeibnizSemidirect (sl (Fin n) K) V)
        (RightLeibnizSemidirect (sl (Fin n) K) V),
      Φ.toLinearEquiv.toLinearMap = Δ := by
  have hker := hsimp.leibnizKernel_rightLeibnizSemidirect_eq_range_inr
  have hnt := hsimp.not_isTrivial_rightLeibnizSemidirect
  have hn : 2 ≤ n := two_le_of_not_isTrivial_sl hnt
  let h₀ := stronglyRegularElement n K
  obtain ⟨Φh0, hΦh0⟩ := hΔ (inl K h₀)
  have hΦh0_h0 : blockS hker Φh0 h₀ = -h₀ := by
    rw [blockS_apply, ← hΦh0, ← localBlockS_apply, hS]
    apply Subtype.ext
    change (negTransposeSl (Fin n) K h₀).val = (-h₀).val
    rw [coe_negTransposeSl, NegMemClass.coe_neg, stronglyRegularElement_val,
      Matrix.diagonal_transpose]
  obtain ⟨a, _, hconj⟩ := lm0 hn (stronglyRegularElement_isStronglyRegular n K)
    (blockS hker Φh0) hΦh0_h0
  let Ψa := liftGLSemidirect (V := V) a
  let Φ₀ := Φh0.trans Ψa.symm
  have hΦ₀_S : blockS hker Φ₀ = negTransposeSl (Fin n) K := by
    apply LieEquiv.ext
    intro x
    rw [blockS_trans hker, blockS_symm hker, LieEquiv.trans_apply]
    rw [LieEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [hconj x, liftGLSemidirect_blockS hker a (negTransposeSl (Fin n) K x), coe_negTransposeSl,
      Matrix.mul_neg, Matrix.neg_mul]
  refine ⟨⟨blockV hker Φ₀, fun g v ↦ ?_⟩, ?_⟩
  · rw [blockV_lie hker Φ₀ g v, hΦ₀_S]
  · let Δ' := Φ₀.symm.toLinearEquiv.toLinearMap.comp Δ
    have hΔ' : RightLeibnizAlgebra.IsLocalAutomorphism K
        (RightLeibnizSemidirect (sl (Fin n) K) V) Δ' :=
      hΔ.comp_equiv_left Φ₀.symm
    have hS' : localBlockS Δ' = LinearMap.id := by
      apply LinearMap.ext
      intro g
      rw [localBlockS_apply, LinearMap.id_apply, LinearMap.comp_apply]
      change (Φ₀.symm (Δ (inl K g))).fst = g
      rw [localBlock_apply_inl Δ g, apply_mk_eq_block hker Φ₀.symm, blockS_symm hker, hΦ₀_S,
        hS]
      change (negTransposeSl (Fin n) K).symm (negTransposeSl (Fin n) K g) = g
      exact (negTransposeSl (Fin n) K).symm_apply_apply g
    obtain ⟨Φ', hΦ'⟩ := lm3 hsimp Δ' hΔ' hS'
    refine ⟨Φ'.trans Φ₀, LinearMap.ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hΦ' x
    change Φ' x = Φ₀.symm (Δ x) at hx
    change Φ₀ (Φ' x) = Δ x
    rw [hx, RightLeibnizEquiv.apply_symm_apply]

end Step4AndMain

end LeibnizRigidity

end Papers.arxiv_1803_03142
