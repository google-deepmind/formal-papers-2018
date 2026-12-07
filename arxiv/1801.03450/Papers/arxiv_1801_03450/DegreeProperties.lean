module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Niksirat, "A new generalization of
   Browder's degree", arXiv:1801.03450v4, https://arxiv.org/abs/1801.03450. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoints.ProductDegree
public import Papers.arxiv_1801_03450.DegreeDefs
import PaperLib.Dynamics.FixedPoints.Linearization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Stability, Definition, and Degree Properties of the Generalized Browder Degree

This module establishes the finite-dimensional Brouwer degree stabilization along Galerkin
filtrations (`brouwerDegree_galerkinMap_succ_eq`), defines the generalized Browder degree
`sPlusDegree` for mappings $A : Y \to X^*$ of class $(S)_+$, proves the three fundamental
topological degree properties—Kronecker existence (`exists_zero_of_sPlusDegree_ne_zero`), disjoint
domain additivity (`sPlusDegree_union_of_disjoint`), and admissible homotopy invariance
(`IsAdmissibleHomotopy.sPlusDegree_eq`)—and establishes Hilbert normalization
(`sPlusDegree_hilbertDual_eq_one`) and regular-zero degree counting
(`sPlusDegree_eq_sum_sign_det_galerkin`), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1801_03450

open Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### Galerkin Domain Slices and Coordinate Operators -/

section GalerkinDomains

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The coordinate domain $\Omega_n \subset \mathbb{R}^n$ representing $\Omega \cap Y_n$ via the
Galerkin coordinate map `F.coordCLM n : EuclideanSpace ℝ (Fin n) →L[ℝ] Y`. -/
@[expose]
noncomputable def galerkinDomain (F : GalerkinFiltration Y) (Ω : Set Y) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  (F.coordCLM n) ⁻¹' Ω

theorem galerkinDomain_def (F : GalerkinFiltration Y) (Ω : Set Y) (n : ℕ) :
    galerkinDomain F Ω n = (F.coordCLM n) ⁻¹' Ω := rfl

@[simp, grind =]
theorem mem_galerkinDomain_iff (F : GalerkinFiltration Y) (Ω : Set Y) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) :
    c ∈ galerkinDomain F Ω n ↔ F.coordCLM n c ∈ Ω := by
  change F.coordCLM n c ∈ Ω ↔ F.coordCLM n c ∈ Ω
  exact Iff.rfl

theorem isOpen_galerkinDomain (F : GalerkinFiltration Y) {Ω : Set Y} (hΩ : IsOpen Ω) (n : ℕ) :
    IsOpen (galerkinDomain F Ω n) :=
  hΩ.preimage (F.coordCLM n).continuous

theorem isBounded_galerkinDomain (F : GalerkinFiltration Y) {Ω : Set Y}
    (hΩ : Bornology.IsBounded Ω) (n : ℕ) :
    Bornology.IsBounded (galerkinDomain F Ω n) := by
  rw [isBounded_iff_forall_norm_le] at hΩ ⊢
  obtain ⟨R, hR⟩ := hΩ
  let invCLM : F.subspace n →L[ℝ] EuclideanSpace ℝ (Fin n) := (F.coordEquiv n).symm
  refine ⟨‖invCLM‖ * max R 0, fun c hc ↦ ?_⟩
  have hmem : F.coordCLM n c ∈ Ω := (mem_galerkinDomain_iff F Ω n c).mp hc
  have heq : invCLM ⟨F.coordCLM n c, F.coordCLM_mem_subspace n c⟩ = c :=
    F.coordEquiv_symm_coordCLM n c
  calc
    ‖c‖ = ‖invCLM ⟨F.coordCLM n c, F.coordCLM_mem_subspace n c⟩‖ := by rw [heq]
    _ ≤ ‖invCLM‖ * ‖(⟨F.coordCLM n c, F.coordCLM_mem_subspace n c⟩ : F.subspace n)‖ :=
      invCLM.le_opNorm _
    _ = ‖invCLM‖ * ‖F.coordCLM n c‖ := rfl
    _ ≤ ‖invCLM‖ * max R 0 := by
      gcongr
      exact (hR _ hmem).trans (le_max_left _ _)

theorem closure_galerkinDomain_subset (F : GalerkinFiltration Y) (Ω : Set Y) (n : ℕ) :
    F.coordCLM n '' closure (galerkinDomain F Ω n) ⊆ closure Ω ∩ (F.subspace n : Set Y) := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨?_, F.coordCLM_mem_subspace n c⟩
  exact (F.coordCLM n).continuous.closure_preimage_subset Ω hc

theorem frontier_galerkinDomain_subset (F : GalerkinFiltration Y) (Ω : Set Y) (n : ℕ) :
    F.coordCLM n '' frontier (galerkinDomain F Ω n) ⊆ frontier Ω ∩ (F.subspace n : Set Y) := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨⟨?_, ?_⟩, F.coordCLM_mem_subspace n c⟩
  · exact (F.coordCLM n).continuous.closure_preimage_subset Ω hc.1
  · intro hint
    have hsub : (F.coordCLM n) ⁻¹' interior Ω ⊆ interior ((F.coordCLM n) ⁻¹' Ω) :=
      (isOpen_interior.preimage (F.coordCLM n).continuous).subset_interior_iff.mpr
        (preimage_mono interior_subset)
    exact hc.2 (hsub hint)

/-- The Galerkin finite-rank operator $A_n$ expressed in coordinates on $\mathbb{R}^n$:
`galerkinMap i F A n c = finiteRankApprox i F A n (F.coordCLM n c)`. -/
@[expose]
noncomputable def galerkinMap (i : Y →L[ℝ] X) (F : GalerkinFiltration Y) (A : Y → StrongDual ℝ X)
    (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  finiteRankApprox i F A n (F.coordCLM n c)

theorem galerkinMap_def (i : Y →L[ℝ] X) (F : GalerkinFiltration Y) (A : Y → StrongDual ℝ X)
    (n : ℕ) :
    galerkinMap i F A n = fun c ↦ finiteRankApprox i F A n (F.coordCLM n c) := rfl

@[simp, grind =]
theorem galerkinMap_apply (i : Y →L[ℝ] X) (F : GalerkinFiltration Y) (A : Y → StrongDual ℝ X)
    (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) :
    galerkinMap i F A n c = finiteRankApprox i F A n (F.coordCLM n c) := rfl

theorem continuousOn_galerkinMap {i : Y →L[ℝ] X} (F : GalerkinFiltration Y)
    {A : Y → StrongDual ℝ X} {S : Set Y}
    (hA : IsDemiContinuousOn i A S) (n : ℕ) :
    ContinuousOn (galerkinMap i F A n) ((F.coordCLM n) ⁻¹' S) :=
  (continuousOn_finiteRankApprox F hA n).comp
    (F.coordCLM n).continuous.continuousOn (mapsTo_preimage _ _)

theorem continuousOn_galerkinMap_closure {i : Y →L[ℝ] X} (F : GalerkinFiltration Y)
    {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsDemiContinuousOn i A (closure Ω)) (n : ℕ) :
    ContinuousOn (galerkinMap i F A n) (closure (galerkinDomain F Ω n)) :=
  (continuousOn_galerkinMap F hA n).mono
    ((F.coordCLM n).continuous.closure_preimage_subset Ω)

end GalerkinDomains

/-! ### Stabilization of Finite-Rank Brouwer Degrees -/

section DegreeStabilization

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For an admissible map `A` on `Ω`, `finiteRankApprox i F A n` eventually omits `0` on
`frontier Ω ∩ F.subspace n`. -/
theorem eventually_notMem_frontier_finiteRank
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsAdmissibleMap i A Ω) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (0 : EuclideanSpace ℝ (Fin n)) ∉
        finiteRankApprox i F A n '' (frontier Ω ∩ (F.subspace n : Set Y)) := by
  by_contra hall
  push Not at hall
  let step : ℕ → Σ' n : ℕ, {u : Y // u ∈ frontier Ω ∩ (F.subspace n : Set Y) ∧
      finiteRankApprox i F A n u = 0} := fun k ↦
    let n := (hall k).choose
    let hu := (hall k).choose_spec.2
    ⟨n, ⟨hu.choose, hu.choose_spec.1, hu.choose_spec.2⟩⟩
  let idx : ℕ → ℕ := Nat.rec (step 0).1 fun _ acc ↦ (step (acc + 1)).1
  have hidx_mono : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hge : idx k + 1 ≤ (step (idx k + 1)).1 := (hall (idx k + 1)).choose_spec.1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge
  let u : ℕ → Y := Nat.rec (step 0).2.1 fun k _ ↦ (step (idx k + 1)).2.1
  have hu_mem : ∀ k : ℕ, u k ∈ frontier Ω ∩ (F.subspace (idx k) : Set Y) := by
    intro k
    cases k with
    | zero => exact (step 0).2.2.1
    | succ k => exact (step (idx k + 1)).2.2.1
  have hu_zero : ∀ k : ℕ, finiteRankApprox i F A (idx k) (u k) = 0 := by
    intro k
    cases k with
    | zero => exact (step 0).2.2.2
    | succ k => exact (step (idx k + 1)).2.2.2
  obtain ⟨z, hz_fr, hAz⟩ := exists_zero_frontier_of_finiteRank_zeros hrefl hA.isBounded_domain
    hA.isBoundedOn hA.isDemiContinuousOn hA.isSPlusOn hA.satisfiesConditionHOn
    hidx_mono hu_mem hu_zero
  exact hA.zero_notMem_frontier ⟨z, hz_fr, hAz⟩

/-- For an admissible map `A` on `Ω`, `galerkinMap i F A n` eventually omits `0` on
`frontier (galerkinDomain F Ω n)`. -/
theorem eventually_notMem_galerkinMap_frontier
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsAdmissibleMap i A Ω) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (0 : EuclideanSpace ℝ (Fin n)) ∉ galerkinMap i F A n '' frontier (galerkinDomain F Ω n) := by
  obtain ⟨N₀, hN₀⟩ := eventually_notMem_frontier_finiteRank hrefl F hA
  refine ⟨N₀, fun n hn ⟨c, hc, hzero⟩ ↦ hN₀ n hn ?_⟩
  exact ⟨F.coordCLM n c, frontier_galerkinDomain_subset F Ω n ⟨c, hc, rfl⟩, hzero⟩

/-- Auxiliary suspension map $B_{n+1}(u) = (A_n(u), Pr_{n+1}(u))$ in coordinates on
$\mathbb{R}^{n+1}$. -/
@[expose]
noncomputable def auxSuspension (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k : Fin (n + 1) ↦
    if k.1 < n then A (F.coordCLM (n + 1) c) (i (F.basisVec k.1)) else c k

theorem auxSuspension_def (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) :
    auxSuspension i F A n = fun c ↦ WithLp.toLp 2 fun k : Fin (n + 1) ↦
      if k.1 < n then A (F.coordCLM (n + 1) c) (i (F.basisVec k.1)) else c k := rfl

@[simp, grind =]
theorem auxSuspension_apply (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ) (c : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    auxSuspension i F A n c k =
      if k.1 < n then A (F.coordCLM (n + 1) c) (i (F.basisVec k.1)) else c k := rfl

private lemma coordCLM_succ_euclideanProdVec (F : GalerkinFiltration Y) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin 1)) :
    F.coordCLM (n + 1) (Dynamics.euclideanProdVec v t) =
      F.coordCLM n v + t 0 • F.basisVec n := by
  rw [GalerkinFiltration.coordCLM_apply, Fin.sum_univ_castSucc,
    GalerkinFiltration.coordCLM_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : Fin.castSucc j = Fin.castAdd 1 j := rfl
    rw [hj, Dynamics.euclideanProdVec_castAdd, Fin.val_castAdd]
  · have hlast : Fin.last n = Fin.natAdd n 0 := rfl
    rw [hlast, Dynamics.euclideanProdVec_natAdd, Fin.val_natAdd]
    simp

private lemma auxSuspension_euclideanProdVec (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (n : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin 1)) :
    auxSuspension i F A n (Dynamics.euclideanProdVec v t) =
      Dynamics.euclideanProdVec
        (finiteRankApprox i F A n (F.coordCLM n v + t 0 • F.basisVec n)) t := by
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · have hlast : Fin.last n = Fin.natAdd n 0 := rfl
    rw [auxSuspension_apply, Fin.val_last,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl n)), hlast,
      Dynamics.euclideanProdVec_natAdd, Dynamics.euclideanProdVec_natAdd]
  · have hcast : Fin.castSucc j = Fin.castAdd 1 j := rfl
    rw [auxSuspension_apply, Fin.val_castSucc, ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h),
      hcast, Dynamics.euclideanProdVec_castAdd,
      finiteRankApprox_apply, coordCLM_succ_euclideanProdVec]

theorem continuousOn_auxSuspension {i : Y →L[ℝ] X} (F : GalerkinFiltration Y)
    {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsDemiContinuousOn i A (closure Ω)) (n : ℕ) :
    ContinuousOn (auxSuspension i F A n) (closure (galerkinDomain F Ω (n + 1))) := by
  have hcoord : ContinuousOn (F.coordCLM (n + 1)) (closure (galerkinDomain F Ω (n + 1))) :=
    (F.coordCLM (n + 1)).continuous.continuousOn
  have hmaps : MapsTo (F.coordCLM (n + 1)) (closure (galerkinDomain F Ω (n + 1))) (closure Ω) :=
    (F.coordCLM (n + 1)).continuous.closure_preimage_subset Ω
  have hcomp : ContinuousOn (fun c ↦ finiteRankApprox i F A n (F.coordCLM (n + 1) c))
      (closure (galerkinDomain F Ω (n + 1))) :=
    (continuousOn_finiteRankApprox F hA n).comp hcoord hmaps
  have heq : auxSuspension i F A n = fun c ↦
      Dynamics.euclideanProdVec
        (finiteRankApprox i F A n (F.coordCLM (n + 1) c))
        (Dynamics.euclideanProdEquiv n 1 c).2 := by
    ext c k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · have hlast : Fin.last n = Fin.natAdd n 0 := rfl
      rw [auxSuspension_apply, Fin.val_last,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl n)), hlast,
        Dynamics.euclideanProdVec_natAdd, Dynamics.euclideanProdEquiv_snd_apply]
    · have hcast : Fin.castSucc j = Fin.castAdd 1 j := rfl
      rw [auxSuspension_apply, Fin.val_castSucc, ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h),
        hcast, Dynamics.euclideanProdVec_castAdd, finiteRankApprox_apply]
  rw [heq]
  exact (Dynamics.euclideanProdEquiv n 1).symm.continuous.comp_continuousOn
    (hcomp.prodMk (continuous_snd.comp (Dynamics.euclideanProdEquiv n 1).continuous).continuousOn)

/-- Dimension-reduction identity for the auxiliary suspension operator `auxSuspension`: when `0`
is not attained by `finiteRankApprox i F A n` on `frontier Ω ∩ F.subspace n`,
`deg_B(B_{n+1}, Ω_{n+1}, 0) = deg_B(A_n, Ω_n, 0)`. -/
theorem brouwerDegree_auxSuspension_eq
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hAdemi : IsDemiContinuousOn i A (closure Ω)) (n : ℕ)
    (hfr : (0 : EuclideanSpace ℝ (Fin n)) ∉
      finiteRankApprox i F A n '' (frontier Ω ∩ (F.subspace n : Set Y))) :
    Dynamics.brouwerDegree (auxSuspension i F A n) (galerkinDomain F Ω (n + 1)) 0 =
      Dynamics.brouwerDegree (galerkinMap i F A n) (galerkinDomain F Ω n) 0 := by
  let U_n := galerkinDomain F Ω n
  let U_n1 := galerkinDomain F Ω (n + 1)
  have hU_n_open : IsOpen U_n := isOpen_galerkinDomain F hΩ_open n
  have hU_n_bdd : Bornology.IsBounded U_n := isBounded_galerkinDomain F hΩ_bdd n
  have hU_n1_open : IsOpen U_n1 := isOpen_galerkinDomain F hΩ_open (n + 1)
  have hU_n1_bdd : Bornology.IsBounded U_n1 := isBounded_galerkinDomain F hΩ_bdd (n + 1)
  have hfr_n : (0 : EuclideanSpace ℝ (Fin n)) ∉ galerkinMap i F A n '' frontier U_n := by
    rintro ⟨v, hv, hzero⟩
    exact hfr ⟨F.coordCLM n v, frontier_galerkinDomain_subset F Ω n ⟨v, hv, rfl⟩, hzero⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := {v ∈ closure U_n | galerkinMap i F A n v = 0}
  have hK_sub_Un : K ⊆ U_n := by
    rintro v ⟨hv_cl, hv_zero⟩
    by_contra hv_not
    exact hfr_n ⟨v, hU_n_open.frontier_eq ▸ ⟨hv_cl, hv_not⟩, hv_zero⟩
  have hK_compact : IsCompact K := by
    have hcl_comp : IsCompact (closure U_n) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hU_n_bdd.closure
    have hclosed : IsClosed K :=
      (continuousOn_galerkinMap_closure F hAdemi n).preimage_isClosed_of_isClosed
        isClosed_closure isClosed_singleton
    exact hcl_comp.of_isClosed_subset hclosed fun _ hv ↦ hv.1
  let prodToCoord : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin (n + 1)) := fun p ↦ Dynamics.euclideanProdVec p.1 p.2
  have hprod_cont : Continuous prodToCoord :=
    (Dynamics.euclideanProdEquiv n 1).symm.continuous
  have hKV : K ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 1))) ⊆ prodToCoord ⁻¹' U_n1 := by
    rintro ⟨v, t⟩ ⟨hvK, ht0⟩
    rw [mem_singleton_iff] at ht0
    subst ht0
    rw [mem_preimage, mem_galerkinDomain_iff]
    dsimp only [prodToCoord]
    rw [coordCLM_succ_euclideanProdVec]
    simpa [U_n, galerkinDomain] using hK_sub_Un hvK
  obtain ⟨W₀, O, hW₀_open, hO_open, hKW₀, h0O, hW₀O⟩ :=
    generalized_tube_lemma hK_compact isCompact_singleton (hU_n1_open.preimage hprod_cont) hKV
  let W : Set (EuclideanSpace ℝ (Fin n)) := W₀ ∩ U_n
  have hW_open : IsOpen W := hW₀_open.inter hU_n_open
  have hKW : K ⊆ W := fun v hv ↦ ⟨hKW₀ hv, hK_sub_Un hv⟩
  have hWU_n : W ⊆ U_n := inter_subset_right
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hO_open 0 (h0O rfl)
  let V_box : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    Dynamics.euclideanProdSet W (Metric.ball 0 ε)
  have hV_box_open : IsOpen V_box :=
    Dynamics.isOpen_euclideanProdSet hW_open Metric.isOpen_ball
  have hV_box_bdd : Bornology.IsBounded V_box :=
    Dynamics.isBounded_euclideanProdSet (hU_n_bdd.subset hWU_n) Metric.isBounded_ball
  have hV_box_sub : V_box ⊆ U_n1 := by
    intro c hc
    obtain ⟨hcW, hcε⟩ := (Dynamics.mem_euclideanProdSet_iff).mp hc
    have hmem := hW₀O ⟨hcW.1, hε_sub hcε⟩
    rwa [mem_preimage, show prodToCoord (Dynamics.euclideanProdEquiv n 1 c) = c by
      dsimp only [prodToCoord]; exact Dynamics.euclideanProdVec_fst_snd c] at hmem
  have hexc1 : Dynamics.brouwerDegree (auxSuspension i F A n) U_n1 0 =
      Dynamics.brouwerDegree (auxSuspension i F A n) V_box 0 := by
    refine Dynamics.brouwerDegree_excision hU_n1_open hU_n1_bdd
      (continuousOn_auxSuspension F hAdemi n) hV_box_open hV_box_sub ?_
    rintro ⟨c, ⟨hc_cl, hc_not_box⟩, hc_zero⟩
    let p := Dynamics.euclideanProdEquiv n 1 c
    have hc_eq : c = Dynamics.euclideanProdVec p.1 p.2 :=
      (Dynamics.euclideanProdVec_fst_snd c).symm
    have haux_p := auxSuspension_euclideanProdVec i F A n p.1 p.2
    rw [← hc_eq, hc_zero] at haux_p
    have hp_split := congrArg (Dynamics.euclideanProdEquiv n 1) haux_p
    rw [map_zero, Dynamics.euclideanProdEquiv_euclideanProdVec] at hp_split
    have hp2 : p.2 = 0 := by simpa using (congrArg Prod.snd hp_split).symm
    have hp1_zero : galerkinMap i F A n p.1 = 0 := by
      have h1 := congrArg Prod.fst hp_split
      rw [hp2] at h1
      simpa [galerkinMap] using h1.symm
    have hcoord_c : F.coordCLM (n + 1) c = F.coordCLM n p.1 := by
      rw [hc_eq, hp2, coordCLM_succ_euclideanProdVec]
      simp
    have hcoord_cl : F.coordCLM n p.1 ∈ closure Ω := by
      rw [← hcoord_c]
      exact (F.coordCLM (n + 1)).continuous.closure_preimage_subset Ω hc_cl
    have hp1_Un : p.1 ∈ U_n := by
      by_contra hp1_not
      have hfr_pt : F.coordCLM n p.1 ∈ frontier Ω ∩ (F.subspace n : Set Y) :=
        ⟨hΩ_open.frontier_eq ▸ ⟨hcoord_cl, hp1_not⟩, F.coordCLM_mem_subspace n p.1⟩
      exact hfr ⟨F.coordCLM n p.1, hfr_pt, hp1_zero⟩
    have hp1_W : p.1 ∈ W := hKW ⟨subset_closure hp1_Un, hp1_zero⟩
    have hp2_ball : p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
      rw [hp2]
      exact Metric.mem_ball_self hε_pos
    exact hc_not_box ⟨hp1_W, hp2_ball⟩
  let f₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun t v ↦ finiteRankApprox i F A n (F.coordCLM n v + t 0 • F.basisVec n)
  let H : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun s c ↦
    let p := Dynamics.euclideanProdEquiv n 1 c
    Dynamics.euclideanProdVec (f₂ ((1 - s) • p.2) p.1) p.2
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (0 : ℝ) 1 ×ˢ closure V_box) := by
    have hcl_box : closure V_box =
        Dynamics.euclideanProdSet (closure W) (closure (Metric.ball 0 ε)) :=
      Dynamics.closure_euclideanProdSet W (Metric.ball 0 ε)
    rw [hcl_box]
    let g_base : ℝ × EuclideanSpace ℝ (Fin (n + 1)) → Y := fun q ↦
      let p := Dynamics.euclideanProdEquiv n 1 q.2
      F.coordCLM n p.1 + ((1 - q.1) * p.2 0) • F.basisVec n
    have hg_cont : Continuous g_base := by
      have heq : g_base = fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
          F.coordCLM n (Dynamics.euclideanProdEquiv n 1 q.2).1 +
            ((1 - q.1) * (Dynamics.euclideanProdEquiv n 1 q.2).2 0) • F.basisVec n := rfl
      rw [heq]
      fun_prop
    have hg_maps : MapsTo g_base (Icc (0 : ℝ) 1 ×ˢ Dynamics.euclideanProdSet (closure W)
        (closure (Metric.ball 0 ε))) (closure Ω) := by
      rintro ⟨s, c⟩ ⟨hs, hcW, hcε⟩
      let p := Dynamics.euclideanProdEquiv n 1 c
      have hcl_ball : closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε) =
          Metric.closedBall 0 ε := closure_ball 0 hε_pos.ne'
      rw [hcl_ball] at hcε
      have h1s_abs : |1 - s| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have hp2_norm : ‖(1 - s) • p.2‖ ≤ ε := by
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |1 - s| * ‖p.2‖ ≤ 1 * ε := by
            gcongr
            simpa [Metric.mem_closedBall, dist_zero_right] using hcε
          _ = ε := one_mul ε
      let c_s : EuclideanSpace ℝ (Fin (n + 1)) := Dynamics.euclideanProdVec p.1 ((1 - s) • p.2)
      have hcs_cl : c_s ∈ closure U_n1 := by
        refine closure_mono hV_box_sub ?_
        rw [hcl_box, Dynamics.mem_euclideanProdSet_iff,
          Dynamics.euclideanProdEquiv_euclideanProdVec, hcl_ball, Metric.mem_closedBall,
          dist_zero_right]
        exact ⟨hcW, hp2_norm⟩
      have hgb_eq : g_base (s, c) = F.coordCLM (n + 1) c_s := by
        dsimp only [g_base, c_s]
        rw [coordCLM_succ_euclideanProdVec]
        rfl
      rw [hgb_eq]
      exact (F.coordCLM (n + 1)).continuous.closure_preimage_subset Ω hcs_cl
    have hf₂_comp : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
        f₂ ((1 - q.1) • (Dynamics.euclideanProdEquiv n 1 q.2).2)
          (Dynamics.euclideanProdEquiv n 1 q.2).1)
        (Icc (0 : ℝ) 1 ×ˢ Dynamics.euclideanProdSet (closure W) (closure (Metric.ball 0 ε))) :=
      (continuousOn_finiteRankApprox F hAdemi n).comp hg_cont.continuousOn hg_maps
    have heq_H : Function.uncurry H = fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) ↦
        Dynamics.euclideanProdVec
          (f₂ ((1 - q.1) • (Dynamics.euclideanProdEquiv n 1 q.2).2)
            (Dynamics.euclideanProdEquiv n 1 q.2).1)
          (Dynamics.euclideanProdEquiv n 1 q.2).2 := rfl
    rw [heq_H]
    exact (Dynamics.euclideanProdEquiv n 1).symm.continuous.comp_continuousOn
      (hf₂_comp.prodMk (continuous_snd.comp
        ((Dynamics.euclideanProdEquiv n 1).continuous.comp continuous_snd)).continuousOn)
  have hH_fr : ∀ s ∈ Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉ H s '' frontier V_box := by
    rintro s _ ⟨c, hc_fr, hHc⟩
    rw [Dynamics.frontier_euclideanProdSet] at hc_fr
    have hsplit := congrArg (Dynamics.euclideanProdEquiv n 1) hHc
    dsimp only [H] at hsplit
    rw [Dynamics.euclideanProdEquiv_euclideanProdVec, map_zero] at hsplit
    have hp2 : (Dynamics.euclideanProdEquiv n 1 c).2 = 0 := by
      have h2 := congrArg Prod.snd hsplit
      simpa using h2
    rcases hc_fr with ⟨_, hc_fr_ball⟩ | ⟨hc_fr_W, _⟩
    · have h0_not : (Dynamics.euclideanProdEquiv n 1 c).2 ∉ interior (Metric.ball 0 ε) :=
        hc_fr_ball.2
      rw [Metric.isOpen_ball.interior_eq, hp2] at h0_not
      exact h0_not (Metric.mem_ball_self hε_pos)
    · have hp1_zero : galerkinMap i F A n (Dynamics.euclideanProdEquiv n 1 c).1 = 0 := by
        have h1 := congrArg Prod.fst hsplit
        rw [hp2, smul_zero] at h1
        simpa [f₂, galerkinMap] using h1
      have hp1_cl : (Dynamics.euclideanProdEquiv n 1 c).1 ∈ closure U_n :=
        closure_mono hWU_n hc_fr_W.1
      have hp1_W : (Dynamics.euclideanProdEquiv n 1 c).1 ∈ W := hKW ⟨hp1_cl, hp1_zero⟩
      exact hc_fr_W.2 (hW_open.interior_eq.symm ▸ hp1_W)
  have hhom := Dynamics.brouwerDegree_homotopy_invariant hV_box_open hV_box_bdd hH_cont
    (y := fun _ ↦ 0) continuousOn_const hH_fr (right_mem_Icc.mpr zero_le_one)
  have hH0 : H 0 = auxSuspension i F A n := by
    ext c : 1
    dsimp only [H, f₂]
    rw [sub_zero, one_smul, ← auxSuspension_euclideanProdVec,
      Dynamics.euclideanProdVec_fst_snd]
  have hH1 : H 1 = Dynamics.euclideanProdMap (galerkinMap i F A n) id := by
    ext c : 1
    dsimp only [H, f₂]
    rw [sub_self, zero_smul, Dynamics.euclideanProdMap_def]
    congr 1
    ext k
    simp [galerkinMap]
  rw [hH1, hH0] at hhom
  have hadm_W : Dynamics.IsAdmissibleTriple (galerkinMap i F A n) W 0 := by
    rw [Dynamics.isAdmissibleTriple_iff]
    refine ⟨hW_open, hU_n_bdd.subset hWU_n,
      (continuousOn_galerkinMap_closure F hAdemi n).mono (closure_mono hWU_n), ?_⟩
    rintro ⟨v, hv_fr, hv_zero⟩
    have hv_W : v ∈ W := hKW ⟨closure_mono hWU_n hv_fr.1, hv_zero⟩
    exact hv_fr.2 (hW_open.interior_eq.symm ▸ hv_W)
  have hprod_deg :=
    PaperLib.Dynamics.brouwerDegree_euclideanProdMap_id_right (d₂ := 1) hadm_W hε_pos
  have hexc2 : Dynamics.brouwerDegree (galerkinMap i F A n) U_n 0 =
      Dynamics.brouwerDegree (galerkinMap i F A n) W 0 := by
    refine Dynamics.brouwerDegree_excision hU_n_open hU_n_bdd
      (continuousOn_galerkinMap_closure F hAdemi n) hW_open hWU_n ?_
    rintro ⟨v, ⟨hv_cl, hv_not_W⟩, hv_zero⟩
    exact hv_not_W (hKW ⟨hv_cl, hv_zero⟩)
  have h0_prod : (0 : EuclideanSpace ℝ (Fin (n + 1))) =
      Dynamics.euclideanProdVec (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin 1)) := by
    ext k
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) k <;> simp
  have hprod_deg' : Dynamics.brouwerDegree (Dynamics.euclideanProdMap (galerkinMap i F A n) id)
      V_box 0 = Dynamics.brouwerDegree (galerkinMap i F A n) W 0 := by
    dsimp only [V_box]
    rw [h0_prod]
    exact hprod_deg
  rw [hexc1, ← hhom, hprod_deg', hexc2]

/-- **Proposition 2.5** (Eq. (2.9), `main.tex:209–217`): For an admissible map
`A` on `Ω`, the Brouwer degrees of the finite-rank approximations `galerkinMap i F A n` on
`galerkinDomain F Ω n` stabilize for sufficiently large `n`. -/
theorem brouwerDegree_galerkinMap_succ_eq
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsAdmissibleMap i A Ω) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Dynamics.brouwerDegree (galerkinMap i F A (n + 1)) (galerkinDomain F Ω (n + 1)) 0 =
        Dynamics.brouwerDegree (galerkinMap i F A n) (galerkinDomain F Ω n) 0 := by
  obtain ⟨N₁, hN₁⟩ := eventually_notMem_frontier_finiteRank hrefl F hA
  have hex_hom : ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ c ∈ frontier (galerkinDomain F Ω (n + 1)),
        (1 - t) • galerkinMap i F A (n + 1) c + t • auxSuspension i F A n c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    let step : ℕ → Σ' n : ℕ, {p : ℝ × EuclideanSpace ℝ (Fin (n + 1)) //
        p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ frontier (galerkinDomain F Ω (n + 1)) ∧
        (1 - p.1) • galerkinMap i F A (n + 1) p.2 + p.1 • auxSuspension i F A n p.2 = 0} :=
      fun k ↦
        let n := (hcon k).choose
        let ht := (hcon k).choose_spec.2.choose
        let hc := (hcon k).choose_spec.2.choose_spec.2.choose
        ⟨n, ⟨(ht, hc), (hcon k).choose_spec.2.choose_spec.1,
          (hcon k).choose_spec.2.choose_spec.2.choose_spec.1,
          (hcon k).choose_spec.2.choose_spec.2.choose_spec.2⟩⟩
    let m : ℕ → ℕ := Nat.rec (step 0).1 fun _ acc ↦ (step (acc + 1)).1
    have hm_mono : StrictMono m := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have hge : m k + 1 ≤ (step (m k + 1)).1 := (hcon (m k + 1)).choose_spec.1
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge
    let t : ℕ → ℝ := Nat.rec (step 0).2.1.1 fun k _ ↦ (step (m k + 1)).2.1.1
    let c : ∀ k : ℕ, EuclideanSpace ℝ (Fin (m k + 1)) :=
      Nat.rec (step 0).2.1.2 fun k _ ↦ (step (m k + 1)).2.1.2
    have ht_mem : ∀ k : ℕ, t k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
      cases k with
      | zero => exact (step 0).2.2.1
      | succ k => exact (step (m k + 1)).2.2.1
    have hc_fr : ∀ k : ℕ, c k ∈ frontier (galerkinDomain F Ω (m k + 1)) := fun k ↦ by
      cases k with
      | zero => exact (step 0).2.2.2.1
      | succ k => exact (step (m k + 1)).2.2.2.1
    have hhom_eq : ∀ k : ℕ,
        (1 - t k) • galerkinMap i F A (m k + 1) (c k) +
          t k • auxSuspension i F A (m k) (c k) = 0 := fun k ↦ by
      cases k with
      | zero => exact (step 0).2.2.2.2
      | succ k => exact (step (m k + 1)).2.2.2.2
    let z : ℕ → Y := fun k ↦ F.coordCLM (m k + 1) (c k)
    have hz_fr : ∀ k : ℕ, z k ∈ frontier Ω := fun k ↦
      (frontier_galerkinDomain_subset F Ω (m k + 1) ⟨c k, hc_fr k, rfl⟩).1
    have hz_bdd : Bornology.IsBounded (Set.range z) := by
      refine hA.isBounded_domain.closure.subset ?_
      rintro _ ⟨k, rfl⟩
      exact frontier_subset_closure (hz_fr k)
    have hvan_prev : ∀ k : ℕ, VanishesOnSubspace i A (F.subspace (m k)) (z k) := by
      intro k
      rw [vanishesOnSubspace_subspace_iff]
      ext j
      have hj := congrFun (congrArg WithLp.ofLp (hhom_eq k)) (Fin.castSucc j)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, galerkinMap_apply,
        finiteRankApprox_apply, Fin.val_castSucc, auxSuspension_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd j.2 h), PiLp.zero_apply] at hj
      rw [finiteRankApprox_apply, PiLp.zero_apply]
      linear_combination hj
    have hlast_eq : ∀ k : ℕ,
        (1 - t k) * A (z k) (i (F.basisVec (m k))) + t k * c k (Fin.last (m k)) = 0 := by
      intro k
      have hlast := congrFun (congrArg WithLp.ofLp (hhom_eq k)) (Fin.last (m k))
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, galerkinMap_apply,
        finiteRankApprox_apply, Fin.val_last, auxSuspension_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.lt_irrefl _)), PiLp.zero_apply] at hlast
      exact hlast
    have hAz_nonpos : ∀ k : ℕ, A (z k) (i (z k)) ≤ 0 := by
      intro k
      have hz_decomp : z k = _ :=
        (GalerkinFiltration.coordCLM_apply F (m k + 1) (c k)).trans
          (Fin.sum_univ_castSucc fun r : Fin (m k + 1) ↦ (c k).ofLp r • F.basisVec r.1)
      have hAz_prod : A (z k) (i (z k)) =
          c k (Fin.last (m k)) * A (z k) (i (F.basisVec (m k))) := by
        conv_lhs => arg 2; rw [hz_decomp]
        rw [map_add, map_add, map_sum, map_sum, Fin.val_last,
          map_smul, map_smul, smul_eq_mul]
        refine add_eq_right.mpr (Finset.sum_eq_zero fun j _ ↦ ?_)
        rw [map_smul, map_smul, smul_eq_mul]
        have hj_mem : F.basisVec j.castSucc.1 ∈ F.subspace (m k) :=
          F.basisVec_mem_subspace j.2
        rw [hvan_prev k _ hj_mem, mul_zero]
      rw [hAz_prod]
      rcases eq_or_lt_of_le (ht_mem k).2 with ht1 | ht_lt1
      · have hc0 : c k (Fin.last (m k)) = 0 := by
          have hl := hlast_eq k
          rw [ht1] at hl
          linarith
        rw [hc0, zero_mul]
      · have hpos : 0 < 1 - t k := sub_pos.mpr ht_lt1
        have hmul_nonpos : (1 - t k) * (c k (Fin.last (m k)) *
            A (z k) (i (F.basisVec (m k)))) ≤ 0 := by
          have hl := hlast_eq k
          have h1 : (1 - t k) * A (z k) (i (F.basisVec (m k))) =
              -(t k * c k (Fin.last (m k))) := by linarith
          calc
            (1 - t k) * (c k (Fin.last (m k)) * A (z k) (i (F.basisVec (m k)))) =
                c k (Fin.last (m k)) * ((1 - t k) * A (z k) (i (F.basisVec (m k)))) := by ring
            _ = -(t k * (c k (Fin.last (m k))) ^ 2) := by rw [h1]; ring
            _ ≤ 0 := by
              have hsq : 0 ≤ t k * (c k (Fin.last (m k))) ^ 2 :=
                mul_nonneg (ht_mem k).1 (sq_nonneg _)
              linarith
        exact nonpos_of_mul_nonpos_right hmul_nonpos hpos
    obtain ⟨z₀, ψ, hψ, hz_weak⟩ := exists_subseq_weakTendsto_of_isBounded hrefl hz_bdd
    let m' : ℕ → ℕ := m ∘ ψ
    let z' : ℕ → Y := z ∘ ψ
    have hφ_succ : StrictMono fun k ↦ m' k + 1 :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.add_lt_add_right (hm_mono (hψ (Nat.lt_succ_self k))) 1
    obtain ⟨ζ, hζ_mem, hζ_tendsto⟩ := F.exists_tendsto_mem_subspace z₀ hφ_succ 1
    have hζ_mem' : ∀ k : ℕ, ζ k ∈ F.subspace (m' k) := by
      intro k
      simpa only [Nat.add_sub_cancel] using hζ_mem k
    obtain ⟨C, _, hC_bound⟩ := hA.isBoundedOn.exists_norm_le
    obtain ⟨R, hR⟩ := hz_bdd.subset_closedBall 0
    have hpair_limsup : limsup (fun k ↦ A (z' k) (i (z' k - z₀))) atTop ≤ 0 := by
      have hbound_seq : ∀ k : ℕ,
          A (z' k) (i (z' k - z₀)) ≤ C * (‖i‖ * ‖ζ k - z₀‖) := by
        intro k
        have hdecomp : z' k - z₀ = (z' k - ζ k) + (ζ k - z₀) := by abel
        have hvan_ζ : A (z' k) (i (ζ k)) = 0 := hvan_prev (ψ k) _ (hζ_mem' k)
        have hsplit : A (z' k) (i (z' k - z₀)) =
            A (z' k) (i (z' k)) + A (z' k) (i (ζ k - z₀)) := by
          rw [hdecomp, map_add, map_add, map_sub, map_sub, hvan_ζ, sub_zero]
        have hle1 : A (z' k) (i (z' k)) ≤ 0 := hAz_nonpos (ψ k)
        have hle2 : A (z' k) (i (ζ k - z₀)) ≤ C * (‖i‖ * ‖ζ k - z₀‖) :=
          (Real.le_norm_self _).trans <|
            ((A (z' k)).le_opNorm _).trans <| by
              gcongr
              · exact hC_bound _ (frontier_subset_closure (hz_fr (ψ k)))
              · exact i.le_opNorm _
        linarith
      have hlim_rhs : Tendsto (fun k ↦ C * (‖i‖ * ‖ζ k - z₀‖)) atTop (nhds 0) := by
        have hnorm_zero : Tendsto (fun k ↦ ‖ζ k - z₀‖) atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hζ_tendsto)
        simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hnorm_zero))
      calc
        limsup (fun k ↦ A (z' k) (i (z' k - z₀))) atTop ≤
            limsup (fun k ↦ C * (‖i‖ * ‖ζ k - z₀‖)) atTop := by
          refine limsup_le_limsup (Eventually.of_forall hbound_seq) ?_ ?_
          · refine ⟨-(C * (‖i‖ * (max R 0 + ‖z₀‖))) - 1, fun a ha ↦ ?_⟩
            obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (Filter.eventually_map.mp ha)
            have h1 : ‖A (z' k) (i (z' k - z₀))‖ ≤ C * (‖i‖ * ‖z' k - z₀‖) :=
              ((A (z' k)).le_opNorm _).trans (by
                gcongr
                · exact hC_bound _ (frontier_subset_closure (hz_fr (ψ k)))
                · exact i.le_opNorm _)
            have hz'_norm : ‖z' k‖ ≤ R := by
              simpa [z', Metric.mem_closedBall, dist_zero_right] using hR ⟨ψ k, rfl⟩
            have hdiff_norm : ‖z' k - z₀‖ ≤ max R 0 + ‖z₀‖ :=
              (norm_sub_le _ _).trans (add_le_add (hz'_norm.trans (le_max_left _ _)) le_rfl)
            have hle_abs : -(C * (‖i‖ * (max R 0 + ‖z₀‖))) ≤ A (z' k) (i (z' k - z₀)) := by
              have h2 : |A (z' k) (i (z' k - z₀))| ≤ C * (‖i‖ * (max R 0 + ‖z₀‖)) :=
                (Real.norm_eq_abs _).symm.trans_le (h1.trans (by gcongr))
              exact (abs_le.mp h2).1
            have hka : A (z' k) (i (z' k - z₀)) ≤ a := hk k le_rfl
            linarith
          · exact hlim_rhs.isBoundedUnder_le
        _ = 0 := hlim_rhs.limsup_eq
    have hz'_tendsto : Tendsto z' atTop (nhds z₀) :=
      hA.isSPlusOn z' z₀ (fun k ↦ frontier_subset_closure (hz_fr (ψ k))) hz_weak hpair_limsup
    have hz₀_fr : z₀ ∈ frontier Ω :=
      isClosed_frontier.mem_of_tendsto hz'_tendsto (Eventually.of_forall fun k ↦ hz_fr (ψ k))
    have hAz₀ : A z₀ = 0 := by
      refine hA.satisfiesConditionHOn z₀ (frontier_subset_closure hz₀_fr) fun y ↦ ?_
      obtain ⟨ξ, hξ_mem, hξ_tendsto⟩ := F.exists_tendsto_mem_subspace y hφ_succ 1
      have hξ_mem' : ∀ k : ℕ, ξ k ∈ F.subspace (m' k) := by
        intro k
        simpa only [Nat.add_sub_cancel] using hξ_mem k
      have hlim1 : Tendsto (fun k ↦ A (z' k) (i y)) atTop (nhds (A z₀ (i y))) :=
        hA.isDemiContinuousOn.tendsto_apply (fun k ↦ frontier_subset_closure (hz_fr (ψ k)))
          (frontier_subset_closure hz₀_fr) hz'_tendsto y
      have hlim2 : Tendsto (fun k ↦ A (z' k) (i y)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun k ↦ C * (‖i‖ * ‖y - ξ k‖))
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
        · have hvan : A (z' k) (i (ξ k)) = 0 := hvan_prev (ψ k) _ (hξ_mem' k)
          have heq : A (z' k) (i y) = A (z' k) (i (y - ξ k)) := by
            rw [map_sub, map_sub, hvan, sub_zero]
          rw [heq]
          exact ((A (z' k)).le_opNorm _).trans (by
            gcongr
            · exact hC_bound _ (frontier_subset_closure (hz_fr (ψ k)))
            · exact i.le_opNorm _)
        · have hnorm_zero : Tendsto (fun k ↦ ‖y - ξ k‖) atTop (nhds 0) := by
            have hsub : Tendsto (fun k ↦ y - ξ k) atTop (nhds 0) := by
              simpa using (tendsto_const_nhds (x := y)).sub hξ_tendsto
            exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
          simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hnorm_zero))
      exact tendsto_nhds_unique hlim1 hlim2
    exact hA.zero_notMem_frontier ⟨z₀, hz₀_fr, hAz₀⟩
  obtain ⟨N₂, hN₂⟩ := hex_hom
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hseg := Dynamics.brouwerDegree_eq_of_straightLine_notMem_frontier
    (isOpen_galerkinDomain F hA.isOpen_domain (n + 1))
    (isBounded_galerkinDomain F hA.isBounded_domain (n + 1))
    (continuousOn_galerkinMap_closure F hA.isDemiContinuousOn (n + 1))
    (continuousOn_auxSuspension F hA.isDemiContinuousOn n)
    (hN₂ n (le_of_max_le_right hn))
  rw [← hseg, brouwerDegree_auxSuspension_eq F hA.isOpen_domain hA.isBounded_domain
    hA.isDemiContinuousOn n (hN₁ n (le_of_max_le_left hn))]

end DegreeStabilization

/-! ### Definition of the Generalized Browder Degree -/

section DegreeDefinition

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Stabilization predicate asserting that the finite-rank Galerkin Brouwer degrees of `A` on
`Ω` are eventually constant. -/
def HasStableGalerkinDegree (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (Ω : Set Y) : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀,
    Dynamics.brouwerDegree (galerkinMap i F A n) (galerkinDomain F Ω n) 0 =
      Dynamics.brouwerDegree (galerkinMap i F A N₀) (galerkinDomain F Ω N₀) 0

/-- **Definition 2.3** (Eq. (2.8), `main.tex:194–201`):
The generalized Browder degree
$\mathrm{ind}(A, \Omega) = \lim_{n \to \infty} \deg_B(A_n, \Omega_n, 0)$ for an operator
$A : Y \to X^*$ of class $(S)_+$ with respect to a Galerkin filtration $F$. -/
noncomputable def sPlusDegree (i : Y →L[ℝ] X) (F : GalerkinFiltration Y)
    (A : Y → StrongDual ℝ X) (Ω : Set Y) : ℤ := by
  classical
  exact if h : HasStableGalerkinDegree i F A Ω then
    Dynamics.brouwerDegree (galerkinMap i F A h.choose) (galerkinDomain F Ω h.choose) 0
  else 0

theorem sPlusDegree_eq_brouwerDegree_of_forall_eq
    {i : Y →L[ℝ] X} {F : GalerkinFiltration Y} {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (N : ℕ) (d : ℤ)
    (hconst : ∀ n ≥ N,
      Dynamics.brouwerDegree (galerkinMap i F A n) (galerkinDomain F Ω n) 0 = d) :
    sPlusDegree i F A Ω = d := by
  classical
  have hstab : HasStableGalerkinDegree i F A Ω :=
    ⟨N, fun n hn ↦ (hconst n hn).trans (hconst N le_rfl).symm⟩
  rw [sPlusDegree, dite_eq_left hstab]
  let M := max N hstab.choose
  exact (hstab.choose_spec M (le_max_right N _)).symm.trans (hconst M (le_max_left N _))

theorem IsAdmissibleMap.hasStableGalerkinDegree
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsAdmissibleMap i A Ω) :
    HasStableGalerkinDegree i F A Ω := by
  obtain ⟨N₀, hN₀⟩ := brouwerDegree_galerkinMap_succ_eq hrefl F hA
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (hN₀ (N₀ + k) (Nat.le_add_right N₀ k)).trans ih

theorem IsAdmissibleMap.exists_sPlusDegree_eq_brouwerDegree
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsAdmissibleMap i A Ω) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Dynamics.brouwerDegree (galerkinMap i F A n) (galerkinDomain F Ω n) 0 =
        sPlusDegree i F A Ω := by
  obtain ⟨N₀, hN₀⟩ := hA.hasStableGalerkinDegree hrefl F
  refine ⟨N₀, fun n hn ↦ ?_⟩
  rw [sPlusDegree_eq_brouwerDegree_of_forall_eq N₀
    (Dynamics.brouwerDegree (galerkinMap i F A N₀) (galerkinDomain F Ω N₀) 0) hN₀]
  exact hN₀ n hn

end DegreeDefinition

/-! ### Admissible Homotopies and Fundamental Degree Properties -/

section DegreeProperties

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Definition 3.1** (`main.tex:289–313`): An admissible one-parameter homotopy
$h : [0, 1] \times \overline{\Omega} \to X^*$ for the generalized Browder degree at $0 \in X^*$. -/
structure IsAdmissibleHomotopy (i : Y →L[ℝ] X) (h : ℝ → Y → StrongDual ℝ X)
    (Ω : Set Y) : Prop where
  /-- The domain `Ω` is open in `Y`. -/
  isOpen_domain : IsOpen Ω
  /-- The domain `Ω` is bounded in `Y`. -/
  isBounded_domain : Bornology.IsBounded Ω
  /-- `h` maps `[0, 1] × closure Ω` to a bounded subset of `X^*`. -/
  isBounded_homotopy :
    Bornology.IsBounded (Function.uncurry h '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))
  /-- `h` is demi-continuous in `(t, u)` on `[0, 1] × closure Ω` relative to `i`. -/
  isDemiContinuous_homotopy :
    ∀ y : Y, Continuous fun p : (Icc (0 : ℝ) 1 ×ˢ closure Ω) ↦ h p.1.1 p.1.2 (i y)
  /-- `0` does not lie in `h t '' frontier Ω` for any `t ∈ [0, 1]`. -/
  zero_notMem_frontier : ∀ t ∈ Icc (0 : ℝ) 1, (0 : StrongDual ℝ X) ∉ h t '' frontier Ω
  /-- Sequential $(S)_+$ property of `h` along convergent parameter sequences `t_n → t₀`
  in `[0, 1]`. -/
  isSPlus_homotopy :
    ∀ (t : ℕ → ℝ) (t₀ : ℝ) (u : ℕ → Y) (z : Y),
      (∀ n, t n ∈ Icc 0 1) → Tendsto t atTop (nhds t₀) →
      (∀ n, u n ∈ closure Ω) →
      (∀ f : StrongDual ℝ Y, Tendsto (fun n ↦ f (u n)) atTop (nhds (f z))) →
      limsup (fun n ↦ h (t n) (u n) (i (u n - z))) atTop ≤ 0 →
      Tendsto u atTop (nhds z)
  /-- `h t` satisfies condition `(H)` on `closure Ω` for every `t ∈ [0, 1]`. -/
  satisfiesConditionH_homotopy :
    ∀ t ∈ Icc (0 : ℝ) 1, SatisfiesConditionHOn i (h t) (closure Ω)

/-- Every time slice `h t` (`t ∈ [0, 1]`) of an admissible homotopy is an admissible map on `Ω`. -/
theorem IsAdmissibleHomotopy.isAdmissibleMap {i : Y →L[ℝ] X} {h : ℝ → Y → StrongDual ℝ X}
    {Ω : Set Y} (hh : IsAdmissibleHomotopy i h Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleMap i (h t) Ω where
  isOpen_domain := hh.isOpen_domain
  isBounded_domain := hh.isBounded_domain
  isBoundedOn := hh.isBounded_homotopy.subset <| by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(t, u), ⟨ht, hu⟩, rfl⟩
  isDemiContinuousOn y :=
    (hh.isDemiContinuous_homotopy y).comp
      (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val)
        fun u ↦ ⟨ht, u.2⟩)
  isSPlusOn u z hu hweak hlim :=
    hh.isSPlus_homotopy (fun _ ↦ t) t u z (fun _ ↦ ht) tendsto_const_nhds hu hweak hlim
  satisfiesConditionHOn := hh.satisfiesConditionH_homotopy t ht
  zero_notMem_frontier := hh.zero_notMem_frontier t ht

/-- **Theorem 3.2(1)** (`main.tex:315–334`): Kronecker existence of solutions: if
`sPlusDegree i F A Ω ≠ 0` for an admissible map `A` on `Ω`, then there exists `u ∈ Ω` such that
`A u = 0`. -/
theorem exists_zero_of_sPlusDegree_ne_zero
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hA : IsAdmissibleMap i A Ω) (hdeg : sPlusDegree i F A Ω ≠ 0) :
    ∃ u ∈ Ω, A u = 0 := by
  obtain ⟨N₀, hN₀⟩ := hA.exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨N₁, hN₁⟩ := eventually_notMem_galerkinMap_frontier hrefl F hA
  let N := max N₀ N₁
  have hex_coord : ∀ k : ℕ, ∃ c : EuclideanSpace ℝ (Fin (N + k)),
      c ∈ galerkinDomain F Ω (N + k) ∧ galerkinMap i F A (N + k) c = 0 := by
    intro k
    have hdeg_k : Dynamics.brouwerDegree (galerkinMap i F A (N + k))
        (galerkinDomain F Ω (N + k)) 0 ≠ 0 := by
      rw [hN₀ (N + k) ((le_max_left N₀ N₁).trans (Nat.le_add_right N k))]
      exact hdeg
    exact Dynamics.exists_mem_and_eq_of_brouwerDegree_ne_zero
      (isOpen_galerkinDomain F hA.isOpen_domain (N + k))
      (isBounded_galerkinDomain F hA.isBounded_domain (N + k))
      (continuousOn_galerkinMap_closure F hA.isDemiContinuousOn (N + k))
      (hN₁ (N + k) ((le_max_right N₀ N₁).trans (Nat.le_add_right N k)))
      hdeg_k
  choose c hc_dom hc_zero using hex_coord
  let φ : ℕ → ℕ := fun k ↦ N + k
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by dsimp [φ]; omega
  let u : ℕ → Y := fun k ↦ F.coordCLM (φ k) (c k)
  have hu_mem : ∀ k : ℕ, u k ∈ closure Ω ∩ (F.subspace (φ k) : Set Y) := fun k ↦
    ⟨subset_closure ((mem_galerkinDomain_iff F Ω (φ k) (c k)).mp (hc_dom k)),
     F.coordCLM_mem_subspace (φ k) (c k)⟩
  obtain ⟨z, hz_cl, hAz⟩ := exists_zero_of_finiteRank_zeros hrefl hA.isBounded_domain
    hA.isBoundedOn hA.isDemiContinuousOn hA.isSPlusOn hA.satisfiesConditionHOn
    isClosed_closure Subset.rfl hφ hu_mem hc_zero
  refine ⟨z, ?_, hAz⟩
  by_contra hzΩ
  exact hA.zero_notMem_frontier ⟨z, hA.isOpen_domain.frontier_eq ▸ ⟨hz_cl, hzΩ⟩, hAz⟩

private lemma isAdmissibleMap_of_union_left
    {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {Ω₁ Ω₂ : Set Y}
    (hA : IsAdmissibleMap i A (Ω₁ ∪ Ω₂)) (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) :
    IsAdmissibleMap i A Ω₁ := by
  have hcl : closure Ω₁ ⊆ closure (Ω₁ ∪ Ω₂) := closure_mono Set.subset_union_left
  refine
    { isOpen_domain := hΩ₁
      isBounded_domain := hA.isBounded_domain.subset Set.subset_union_left
      isBoundedOn := hA.isBoundedOn.mono hcl
      isDemiContinuousOn := hA.isDemiContinuousOn.mono hcl
      isSPlusOn := hA.isSPlusOn.mono hcl
      satisfiesConditionHOn := hA.satisfiesConditionHOn.mono hcl
      zero_notMem_frontier := ?_ }
  rintro ⟨x, hx_fr, hAx⟩
  refine hA.zero_notMem_frontier ⟨x, ⟨hcl hx_fr.1, ?_⟩, hAx⟩
  rw [(hΩ₁.union hΩ₂).interior_eq]
  rintro (hx₁ | hx₂)
  · exact hx_fr.2 (hΩ₁.interior_eq.symm ▸ hx₁)
  · exact Set.disjoint_left.mp (hdisj.closure_left hΩ₂) hx_fr.1 hx₂

/-- **Theorem 3.2(2)** (`main.tex:315–334`): Disjoint domain
additivity: if `Ω₁, Ω₂` are disjoint open sets and `A` is admissible on `Ω₁ ∪ Ω₂`, then `A` is
admissible on `Ω₁` and `Ω₂` and
`sPlusDegree i F A (Ω₁ ∪ Ω₂) = sPlusDegree i F A Ω₁ + sPlusDegree i F A Ω₂`. -/
theorem sPlusDegree_union_of_disjoint
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {A : Y → StrongDual ℝ X} {Ω₁ Ω₂ : Set Y}
    (hA : IsAdmissibleMap i A (Ω₁ ∪ Ω₂)) (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) :
    IsAdmissibleMap i A Ω₁ ∧ IsAdmissibleMap i A Ω₂ ∧
      sPlusDegree i F A (Ω₁ ∪ Ω₂) = sPlusDegree i F A Ω₁ + sPlusDegree i F A Ω₂ := by
  have hA₁ : IsAdmissibleMap i A Ω₁ := isAdmissibleMap_of_union_left hA hΩ₁ hΩ₂ hdisj
  have hA₂ : IsAdmissibleMap i A Ω₂ :=
    isAdmissibleMap_of_union_left (Set.union_comm Ω₁ Ω₂ ▸ hA) hΩ₂ hΩ₁ hdisj.symm
  refine ⟨hA₁, hA₂, ?_⟩
  obtain ⟨N₀, hN₀⟩ := hA.exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨N₁, hN₁⟩ := hA₁.exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨N₂, hN₂⟩ := hA₂.exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨M₁, hM₁⟩ := eventually_notMem_galerkinMap_frontier hrefl F hA₁
  obtain ⟨M₂, hM₂⟩ := eventually_notMem_galerkinMap_frontier hrefl F hA₂
  let n := max (max N₀ N₁) (max N₂ (max M₁ M₂))
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hm₁ : M₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm₂ : M₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [← hN₀ n hn₀, ← hN₁ n hn₁, ← hN₂ n hn₂]
  have hunion : galerkinDomain F (Ω₁ ∪ Ω₂) n =
      galerkinDomain F Ω₁ n ∪ galerkinDomain F Ω₂ n := Set.preimage_union
  rw [hunion]
  exact Dynamics.brouwerDegree_union_of_disjoint
    (isOpen_galerkinDomain F hΩ₁ n) (isOpen_galerkinDomain F hΩ₂ n)
    (isBounded_galerkinDomain F hA₁.isBounded_domain n)
    (isBounded_galerkinDomain F hA₂.isBounded_domain n)
    (hdisj.preimage (F.coordCLM n))
    (hunion ▸ continuousOn_galerkinMap_closure F hA.isDemiContinuousOn n)
    (hM₁ n hm₁) (hM₂ n hm₂)

private lemma IsAdmissibleHomotopy.eventually_notMem_galerkinMap_frontier
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {h : ℝ → Y → StrongDual ℝ X} {Ω : Set Y}
    (hh : IsAdmissibleHomotopy i h Ω) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      (0 : EuclideanSpace ℝ (Fin n)) ∉
        galerkinMap i F (h τ) n '' frontier (galerkinDomain F Ω n) := by
  by_contra hcon
  push Not at hcon
  let step : ℕ → Σ' n : ℕ, {p : ℝ × EuclideanSpace ℝ (Fin n) //
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ frontier (galerkinDomain F Ω n) ∧
      galerkinMap i F (h p.1) n p.2 = 0} := fun k ↦
    let n := (hcon k).choose
    let hτ := (hcon k).choose_spec.2.choose
    let hc := (hcon k).choose_spec.2.choose_spec.2.choose
    ⟨n, ⟨(hτ, hc), (hcon k).choose_spec.2.choose_spec.1,
      (hcon k).choose_spec.2.choose_spec.2.choose_spec.1,
      (hcon k).choose_spec.2.choose_spec.2.choose_spec.2⟩⟩
  let φ : ℕ → ℕ := Nat.rec (step 0).1 fun _ acc ↦ (step (acc + 1)).1
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hge : φ k + 1 ≤ (step (φ k + 1)).1 := (hcon (φ k + 1)).choose_spec.1
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hge
  let τ : ℕ → ℝ := Nat.rec (step 0).2.1.1 fun k _ ↦ (step (φ k + 1)).2.1.1
  let c : ∀ k : ℕ, EuclideanSpace ℝ (Fin (φ k)) :=
    Nat.rec (step 0).2.1.2 fun k _ ↦ (step (φ k + 1)).2.1.2
  have hτ_mem : ∀ k : ℕ, τ k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    cases k with
    | zero => exact (step 0).2.2.1
    | succ k => exact (step (φ k + 1)).2.2.1
  have hc_fr : ∀ k : ℕ, c k ∈ frontier (galerkinDomain F Ω (φ k)) := fun k ↦ by
    cases k with
    | zero => exact (step 0).2.2.2.1
    | succ k => exact (step (φ k + 1)).2.2.2.1
  have hc_zero : ∀ k : ℕ, galerkinMap i F (h (τ k)) (φ k) (c k) = 0 := fun k ↦ by
    cases k with
    | zero => exact (step 0).2.2.2.2
    | succ k => exact (step (φ k + 1)).2.2.2.2
  obtain ⟨τ₀, hτ₀, ψ₁, hψ₁, hτ_tendsto⟩ := isCompact_Icc.tendsto_subseq hτ_mem
  let u : ℕ → Y := fun k ↦ F.coordCLM (φ (ψ₁ k)) (c (ψ₁ k))
  have hu_fr : ∀ k : ℕ, u k ∈ frontier Ω := fun k ↦
    (frontier_galerkinDomain_subset F Ω (φ (ψ₁ k)) ⟨c (ψ₁ k), hc_fr (ψ₁ k), rfl⟩).1
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    refine hh.isBounded_domain.closure.subset ?_
    rintro _ ⟨k, rfl⟩
    exact frontier_subset_closure (hu_fr k)
  obtain ⟨z, ψ₂, hψ₂, hu_weak⟩ := exists_subseq_weakTendsto_of_isBounded hrefl hu_bdd
  let φ' : ℕ → ℕ := φ ∘ ψ₁ ∘ ψ₂
  let τ' : ℕ → ℝ := τ ∘ ψ₁ ∘ ψ₂
  let u' : ℕ → Y := u ∘ ψ₂
  have hφ' : StrictMono φ' := hφ.comp (hψ₁.comp hψ₂)
  have hτ'_tendsto : Tendsto τ' atTop (nhds τ₀) := hτ_tendsto.comp hψ₂.tendsto_atTop
  have hu'_van : ∀ k : ℕ, VanishesOnSubspace i (h (τ' k)) (F.subspace (φ' k)) (u' k) := fun k ↦
    (vanishesOnSubspace_subspace_iff i F (h (τ' k)) (φ' k) (u' k)).mpr (hc_zero (ψ₁ (ψ₂ k)))
  obtain ⟨R, hR⟩ := hh.isBounded_homotopy.subset_closedBall (0 : StrongDual ℝ X)
  let C : ℝ := max R 0
  have hC_bound : ∀ (s : ℝ) (y : Y), s ∈ Icc (0 : ℝ) 1 → y ∈ closure Ω → ‖h s y‖ ≤ C := by
    intro s y hs hy
    have hmem : ‖h s y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨(s, y), ⟨hs, hy⟩, rfl⟩
    exact hmem.trans (le_max_left _ _)
  obtain ⟨ζ, hζ_mem, hζ_tendsto⟩ := F.exists_tendsto_mem_subspace z hφ' 0
  have hζ_mem' : ∀ k : ℕ, ζ k ∈ F.subspace (φ' k) := fun k ↦ by
    simpa only [Nat.sub_zero] using hζ_mem k
  have hpair_tendsto : Tendsto (fun k ↦ h (τ' k) (u' k) (i (u' k - z))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ C * (‖i‖ * ‖ζ k - z‖))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have hdecomp : u' k - z = (u' k - ζ k) + (ζ k - z) := by abel
      have hvan : h (τ' k) (u' k) (i (u' k - ζ k)) = 0 :=
        hu'_van k _ ((F.subspace (φ' k)).sub_mem
          (F.coordCLM_mem_subspace (φ' k) (c (ψ₁ (ψ₂ k)))) (hζ_mem' k))
      have heq : h (τ' k) (u' k) (i (u' k - z)) = h (τ' k) (u' k) (i (ζ k - z)) := by
        rw [hdecomp, map_add, map_add, hvan, zero_add]
      rw [heq]
      exact ((h (τ' k) (u' k)).le_opNorm _).trans (by
        gcongr
        · exact hC_bound (τ' k) (u' k) (hτ_mem _) (frontier_subset_closure (hu_fr _))
        · exact i.le_opNorm _)
    · have hnorm_zero : Tendsto (fun k ↦ ‖ζ k - z‖) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hζ_tendsto)
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hnorm_zero))
  have hu'_tendsto : Tendsto u' atTop (nhds z) :=
    hh.isSPlus_homotopy τ' τ₀ u' z (fun k ↦ hτ_mem _) hτ'_tendsto
      (fun k ↦ frontier_subset_closure (hu_fr _)) hu_weak hpair_tendsto.limsup_eq.le
  have hz_fr : z ∈ frontier Ω :=
    isClosed_frontier.mem_of_tendsto hu'_tendsto (Eventually.of_forall fun k ↦ hu_fr _)
  have hz_cl : z ∈ closure Ω := frontier_subset_closure hz_fr
  have h_zero : h τ₀ z = 0 := by
    refine hh.satisfiesConditionH_homotopy τ₀ hτ₀ z hz_cl fun y ↦ ?_
    obtain ⟨ξ, hξ_mem, hξ_tendsto⟩ := F.exists_tendsto_mem_subspace y hφ' 0
    have hξ_mem' : ∀ k : ℕ, ξ k ∈ F.subspace (φ' k) := fun k ↦ by
      simpa only [Nat.sub_zero] using hξ_mem k
    let pSeq : ℕ → (Icc (0 : ℝ) 1 ×ˢ closure Ω) := fun k ↦
      ⟨(τ' k, u' k), ⟨hτ_mem _, frontier_subset_closure (hu_fr _)⟩⟩
    let p₀ : (Icc (0 : ℝ) 1 ×ˢ closure Ω) := ⟨(τ₀, z), ⟨hτ₀, hz_cl⟩⟩
    have hpSeq : Tendsto pSeq atTop (nhds p₀) :=
      tendsto_subtype_rng.mpr (hτ'_tendsto.prodMk_nhds hu'_tendsto)
    have hlim1 : Tendsto (fun k ↦ h (τ' k) (u' k) (i y)) atTop (nhds (h τ₀ z (i y))) :=
      ((hh.isDemiContinuous_homotopy y).tendsto p₀).comp hpSeq
    have hlim2 : Tendsto (fun k ↦ h (τ' k) (u' k) (i y)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun k ↦ C * (‖i‖ * ‖y - ξ k‖))
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
      · have hvan : h (τ' k) (u' k) (i (ξ k)) = 0 := hu'_van k _ (hξ_mem' k)
        have heq : h (τ' k) (u' k) (i y) = h (τ' k) (u' k) (i (y - ξ k)) := by
          rw [map_sub, map_sub, hvan, sub_zero]
        rw [heq]
        exact ((h (τ' k) (u' k)).le_opNorm _).trans (by
          gcongr
          · exact hC_bound (τ' k) (u' k) (hτ_mem _) (frontier_subset_closure (hu_fr _))
          · exact i.le_opNorm _)
      · have hnorm_zero : Tendsto (fun k ↦ ‖y - ξ k‖) atTop (nhds 0) := by
          have hsub : Tendsto (fun k ↦ y - ξ k) atTop (nhds 0) := by
            simpa using (tendsto_const_nhds (x := y)).sub hξ_tendsto
          exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
        simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hnorm_zero))
    exact tendsto_nhds_unique hlim1 hlim2
  exact hh.zero_notMem_frontier τ₀ hτ₀ ⟨z, hz_fr, h_zero⟩

private lemma IsAdmissibleHomotopy.continuousOn_galerkinMap
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {h : ℝ → Y → StrongDual ℝ X} {Ω : Set Y}
    (hh : IsAdmissibleHomotopy i h Ω) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ContinuousOn (Function.uncurry fun τ c ↦ galerkinMap i F (h τ) n c)
      (uIcc s t ×ˢ closure (galerkinDomain F Ω n)) := by
  have hfn : (Function.uncurry fun τ c ↦ galerkinMap i F (h τ) n c) =
      (WithLp.toLp 2) ∘ fun (q : ℝ × EuclideanSpace ℝ (Fin n)) (k : Fin n) ↦
        h q.1 (F.coordCLM n q.2) (i (F.basisVec k.1)) := by
    ext ⟨τ, c⟩ k
    rfl
  rw [hfn]
  refine (PiLp.continuous_toLp 2 fun _ : Fin n ↦ ℝ).comp_continuousOn
    (continuousOn_pi.mpr fun k ↦ ?_)
  have hcont_k : ContinuousOn (fun p : ℝ × Y ↦ h p.1 p.2 (i (F.basisVec k.1)))
      (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
    continuousOn_iff_continuous_domRestrict.mpr (hh.isDemiContinuous_homotopy (F.basisVec k.1))
  have hmap_cont : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (q.1, F.coordCLM n q.2)) :=
    continuous_fst.prodMk ((F.coordCLM n).continuous.comp continuous_snd)
  refine hcont_k.comp hmap_cont.continuousOn fun q hq ↦ ?_
  exact ⟨uIcc_subset_Icc hs ht hq.1,
    (F.coordCLM n).continuous.closure_preimage_subset Ω hq.2⟩

/-- **Theorem 3.2(3)** (`main.tex:315–334`): Homotopy invariance: along an
admissible homotopy `h : ℝ → Y → StrongDual ℝ X` on `Ω`,
`sPlusDegree i F (h t) Ω = sPlusDegree i F (h s) Ω` for all `s, t ∈ [0, 1]`. -/
theorem IsAdmissibleHomotopy.sPlusDegree_eq
    [TopologicalSpace.SeparableSpace Y]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {i : Y →L[ℝ] X} (F : GalerkinFiltration Y) {h : ℝ → Y → StrongDual ℝ X} {Ω : Set Y}
    (hh : IsAdmissibleHomotopy i h Ω) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    sPlusDegree i F (h t) Ω = sPlusDegree i F (h s) Ω := by
  obtain ⟨N₀, hN₀⟩ := hh.eventually_notMem_galerkinMap_frontier hrefl F
  obtain ⟨Ns, hNs⟩ := (hh.isAdmissibleMap hs).exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨Nt, hNt⟩ := (hh.isAdmissibleMap ht).exists_sPlusDegree_eq_brouwerDegree hrefl F
  obtain ⟨n, hn₀, hns, hnt⟩ : ∃ n : ℕ, N₀ ≤ n ∧ Ns ≤ n ∧ Nt ≤ n :=
    ⟨max N₀ (max Ns Nt), le_max_left _ _,
     (le_max_left _ _).trans (le_max_right _ _),
     (le_max_right _ _).trans (le_max_right _ _)⟩
  rw [← hNt n hnt, ← hNs n hns]
  exact Dynamics.brouwerDegree_parametric_invariance_const
    (F := fun τ c ↦ galerkinMap i F (h τ) n c) (U := galerkinDomain F Ω n)
    (isOpen_galerkinDomain F hh.isOpen_domain n)
    (isBounded_galerkinDomain F hh.isBounded_domain n)
    (hh.continuousOn_galerkinMap F hs ht n)
    fun α hα ↦ hN₀ n hn₀ α (uIcc_subset_Icc hs ht hα)

end DegreeProperties

/-! ### Hilbert Normalization and Regular-Zero Degree Formula -/

section HilbertAndRegularCorollaries

/-- Normalization on separable Hilbert spaces: if `Y` is a real inner product space, `0 ∈ Ω` is an
open bounded neighborhood of the origin, and `⟨A(u), i(v)⟩ = ⟪u, v⟫` for all `u, v ∈ Y`, then
`sPlusDegree i F A Ω = 1`. -/
theorem sPlusDegree_hilbertDual_eq_one
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : GalerkinFiltration Y) {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : Y) ∈ Ω)
    (hA_inner : ∀ u v : Y, A u (i v) = ⟪u, v⟫_ℝ) :
    sPlusDegree i F A Ω = 1 := by
  refine sPlusDegree_eq_brouwerDegree_of_forall_eq 0 1 fun n _ ↦ ?_
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j : Fin n ↦ ⟪F.basisVec j.1, F.basisVec k.1⟫_ℝ
  have hG_herm : G.IsHermitian := by
    ext k j
    simp [G, real_inner_comm]
  have hG_posDef : G.PosDef := by
    refine ⟨hG_herm, fun x hx ↦ ?_⟩
    let v : Y := x.sum fun j xj ↦ xj • F.basisVec j.1
    have hv_ne : v ≠ 0 := by
      intro hv0
      let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ x j
      have hc0 : F.coordCLM n c = 0 := by
        rw [GalerkinFiltration.coordCLM_apply]
        have hsum_eq : (∑ j : Fin n, c j • F.basisVec j.1) = v := by
          dsimp only [v, c]
          exact (Finsupp.sum_fintype x (fun j xj ↦ xj • F.basisVec j.1)
            (fun _ ↦ zero_smul ℝ _)).symm
        rwa [hsum_eq]
      have hc_eq0 : c = 0 := F.coordCLM_injective n (hc0.trans (map_zero _).symm)
      exact hx (Finsupp.ext fun j ↦ congrFun (congrArg WithLp.ofLp hc_eq0) j)
    have hquad : (x.sum fun k xk ↦ x.sum fun j xj ↦ star xk * G k j * xj) = ‖v‖ ^ 2 := by
      have hinner : ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
      rw [hinner]
      simp only [v, Finsupp.sum_inner, Finsupp.inner_sum, real_inner_smul_left,
        real_inner_smul_right, star_trivial, G, Matrix.of_apply]
      refine Finsupp.sum_congr fun k _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
      rw [real_inner_comm]
      ring
    rw [hquad]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  have hmap_eq : galerkinMap i F A n = Matrix.toEuclideanCLM (𝕜 := ℝ) G := by
    ext c k
    rw [galerkinMap_apply, finiteRankApprox_apply, hA_inner,
      GalerkinFiltration.coordCLM_apply, sum_inner, Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let U_n := galerkinDomain F Ω n
  have hU_open : IsOpen U_n := isOpen_galerkinDomain F hΩ_open n
  have hU_bdd : Bornology.IsBounded U_n := isBounded_galerkinDomain F hΩ_bdd n
  have h0_U : (0 : EuclideanSpace ℝ (Fin n)) ∈ U_n := by
    rw [mem_galerkinDomain_iff, map_zero]
    exact h0
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
  rw [hmap_eq]
  have hexc : Dynamics.brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) G) U_n 0 =
      Dynamics.brouwerDegree (Matrix.toEuclideanCLM (𝕜 := ℝ) G) (Metric.ball 0 r) 0 := by
    refine Dynamics.brouwerDegree_excision hU_open hU_bdd
      (Matrix.toEuclideanCLM (𝕜 := ℝ) G).continuous.continuousOn
      Metric.isOpen_ball hr_sub ?_
    rintro ⟨c, ⟨_, hc_not_ball⟩, hc_zero⟩
    have hc0 : c = 0 := by
      have hinj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) G) := by
        have hdet : LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℝ) G :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = G.det := by
          rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
          exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis G
        have hu : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) G :
            EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :=
          (LinearMap.isUnit_iff_isUnit_det _).mpr
            (isUnit_iff_ne_zero.mpr (hdet.symm ▸ hG_posDef.det_pos.ne'))
        exact LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)
      exact hinj (hc_zero.trans (map_zero _).symm)
    exact hc_not_ball (hc0 ▸ Metric.mem_ball_self hr_pos)
  rw [hexc, PaperLib.Dynamics.brouwerDegree_toEuclideanCLM_ball hG_posDef.det_pos.ne' hr_pos,
    sign_pos hG_posDef.det_pos]
  rfl

private lemma brouwerDegree_shift_cle_ball {n : ℕ}
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    Dynamics.brouwerDegree (fun z ↦ e (z - a)) (Metric.ball a r) 0 =
      (SignType.sign (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det : ℤ) := by
  have heq_sub : (fun z ↦ e (z - a)) = fun z ↦ e z - e a := by
    ext z : 1
    exact map_sub e z a
  rw [heq_sub, Dynamics.brouwerDegree_sub_const Metric.isOpen_ball Metric.isBounded_ball
    e.continuous.continuousOn (fun ⟨z, hz_fr, hze⟩ ↦ by
      have hza : z = a := e.injective hze
      have hnot : z ∉ interior (Metric.ball a r) := hz_fr.2
      rw [Metric.isOpen_ball.interior_eq] at hnot
      exact hnot (hza ▸ Metric.mem_ball_self hr))]
  let R : ℝ := ‖a‖ + r + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [norm_nonneg a]
  have hball_a : Metric.ball a r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - a) a
    dsimp [R]
    linarith
  have hball_0 : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by dsimp [R]; linarith [norm_nonneg a])
  have hexc_a : Dynamics.brouwerDegree e (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) (e a) =
      Dynamics.brouwerDegree e (Metric.ball a r) (e a) := by
    refine Dynamics.brouwerDegree_excision Metric.isOpen_ball Metric.isBounded_ball
      e.continuous.continuousOn Metric.isOpen_ball hball_a ?_
    rintro ⟨z, ⟨_, hz_not⟩, hze⟩
    exact hz_not ((e.injective hze) ▸ Metric.mem_ball_self hr)
  have hexc_0 : Dynamics.brouwerDegree e (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) 0 =
      Dynamics.brouwerDegree e (Metric.ball 0 r) 0 := by
    refine Dynamics.brouwerDegree_excision Metric.isOpen_ball Metric.isBounded_ball
      e.continuous.continuousOn Metric.isOpen_ball hball_0 ?_
    rintro ⟨z, ⟨_, hz_not⟩, hze⟩
    exact hz_not ((e.injective (hze.trans (map_zero e).symm)) ▸ Metric.mem_ball_self hr)
  have hpath : JoinedIn ((e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ''
      frontier (Metric.ball 0 R))ᶜ 0 (e a) := by
    have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := convex_ball 0 R
    have hjoin0 : JoinedIn (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) 0 a :=
      (hconv.isPathConnected ⟨0, Metric.mem_ball_self hR_pos⟩).joinedIn
        0 (Metric.mem_ball_self hR_pos) a (hball_a (Metric.mem_ball_self hr))
    obtain ⟨γ, hγ⟩ := hjoin0
    refine ⟨(γ.map e.continuous).cast (map_zero e).symm rfl, fun t ↦ ?_⟩
    rintro ⟨w, hw_fr, hwe⟩
    have hzw : w = γ t := e.injective hwe
    have hnot : w ∉ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := hw_fr.2
    rw [Metric.isOpen_ball.interior_eq] at hnot
    exact hnot (hzw ▸ hγ t)
  rw [← hexc_a,
    PaperLib.Dynamics.brouwerDegree_eq_of_joinedIn_compl_frontier
      Metric.isOpen_ball Metric.isBounded_ball e.continuous.continuousOn hpath,
    hexc_0, PaperLib.Dynamics.brouwerDegree_continuousLinearEquiv_ball e hr]

/-- Finite-dimensional regular-value zero count: if all zeros of `f` in `closure U` belong to a
finite set `Z ⊆ U` at which `f` has Fréchet derivative with positive determinant, then
`Dynamics.brouwerDegree f U 0 = Z.card`. -/
theorem brouwerDegree_eq_card_of_forall_hasFDerivAt_det_pos {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hf : ContinuousOn f (closure U))
    (Z : Finset (EuclideanSpace ℝ (Fin n)))
    (hZU : (Z : Set (EuclideanSpace ℝ (Fin n))) ⊆ U)
    (hZ_zero : ∀ x ∈ Z, f x = 0)
    (hzeros : ∀ x ∈ closure U, f x = 0 → x ∈ Z)
    (hderiv : ∀ x ∈ Z, ∃ f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt f f' x ∧ 0 < f'.det) :
    Dynamics.brouwerDegree f U 0 = (Z.card : ℤ) := by
  classical
  by_cases hZ : Z.Nonempty
  · choose f' hf'_deriv hf'_det using fun x (hx : x ∈ Z) ↦ hderiv x hx
    have hex_rad : ∀ x (hx : x ∈ Z), ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        Metric.closedBall x r ⊆ U ∧ (∀ z ∈ Metric.closedBall x r \ {x}, f z ≠ 0) ∧
        Dynamics.brouwerDegree f (Metric.ball x r) 0 = 1 := by
      intro x hx
      let e := (f' x hx).toContinuousLinearEquivOfDetNeZero (hf'_det x hx).ne'
      open PaperLib.Dynamics in
      obtain ⟨r₀, hr₀, hlin⟩ :=
        exists_pos_forall_mem_Ioo_brouwerDegree_ball_eq_linear_of_continuousLinearEquiv
          (f' := e) (hU_open.mem_nhds (hZU hx))
          (hf.mono subset_closure) (hZ_zero x hx) (hf'_deriv x hx)
      refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
      obtain ⟨hsub, hiso, hdeg⟩ := hlin r hr
      refine ⟨hsub, hiso, ?_⟩
      have he_det : (e : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det =
          (f' x hx).det := rfl
      rw [hdeg, brouwerDegree_shift_cle_ball e x hr.1, he_det, sign_pos (hf'_det x hx)]
      rfl
    choose r₀ hr₀_pos hr₀_prop using hex_rad
    let r_min : ℝ := Z.attach.inf' (hZ.attach) fun x ↦ r₀ x.1 x.2
    have hr_min_pos : 0 < r_min := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hr₀_pos x.1 x.2
    let pairs : Finset (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      (Z ×ˢ Z).filter fun p ↦ p.1 ≠ p.2
    let δ_sep : ℝ :=
      if hp : pairs.Nonempty then (pairs.image fun p ↦ dist p.1 p.2).min' (hp.image _) else 1
    have hδ_pos : 0 < δ_sep := by
      dsimp only [δ_sep]
      split_ifs with hp
      · rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨p, hp_mem, rfl⟩ := Finset.mem_image.mp hy
        exact dist_pos.mpr (Finset.mem_filter.mp hp_mem).2
      · exact zero_lt_one
    let r : ℝ := min (r_min / 2) (δ_sep / 3)
    have hr_pos : 0 < r := lt_min (half_pos hr_min_pos) (by positivity)
    have hr_lt : ∀ x (hx : x ∈ Z), r ∈ Ioo 0 (r₀ x hx) := by
      intro x hx
      refine ⟨hr_pos, ?_⟩
      have hle : r_min ≤ r₀ x hx := Finset.inf'_le _ (Finset.mem_attach Z ⟨x, hx⟩)
      exact (min_le_left _ _).trans_lt (by linarith)
    have hdisj : (Z : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint fun x ↦ Metric.ball x r := by
      intro x hx y hy hxy
      refine Metric.ball_disjoint_ball ?_
      have hp_mem : (x, y) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
      have hp_ne : pairs.Nonempty := ⟨(x, y), hp_mem⟩
      have hdist_ge : δ_sep ≤ dist x y := by
        dsimp only [δ_sep]
        rw [dite_eq_left hp_ne]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp_mem)
      have hr_le : r ≤ δ_sep / 3 := min_le_right _ _
      linarith
    have hsum := Dynamics.brouwerDegree_eq_sum_of_pairwiseDisjoint Z (fun x ↦ Metric.ball x r)
      hU_open hU_bdd hf
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Metric.ball_subset_closedBall.trans (hr₀_prop x hx r (hr_lt x hx)).1)
      hdisj
      (fun hmem ↦ by
        obtain ⟨x, ⟨hx_cl, hx_not_union⟩, hfx⟩ := hmem
        have hxZ : x ∈ Z := hzeros x hx_cl hfx
        exact hx_not_union (mem_iUnion₂.mpr ⟨x, hxZ, Metric.mem_ball_self hr_pos⟩))
    rw [hsum]
    have hterm : ∑ x ∈ Z, Dynamics.brouwerDegree f (Metric.ball x r) 0 = ∑ _ ∈ Z, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      exact (hr₀_prop x hx r (hr_lt x hx)).2.2
    rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hZ
    subst hZ
    simp only [Finset.card_empty, Nat.cast_zero]
    refine Dynamics.brouwerDegree_eq_zero_of_notMem_image hU_open hU_bdd hf ?_ ?_
    · intro hmem
      obtain ⟨x, hx_fr, hfx⟩ := hmem
      simpa using hzeros x hx_fr.1 hfx
    · intro hmem
      obtain ⟨x, hx_U, hfx⟩ := hmem
      simpa using hzeros x (subset_closure hx_U) hfx

/-- Regular-zero degree formula: if for all sufficiently large `n ≥ N`, the finite-rank Galerkin
approximation `galerkinMap i F A n` on `galerkinDomain F Ω n` has `m` zeros in
`galerkinDomain F Ω n` with positive Jacobian determinant, then `sPlusDegree i F A Ω = m`. -/
theorem sPlusDegree_eq_sum_sign_det_galerkin
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : GalerkinFiltration Y) {i : Y →L[ℝ] X} {A : Y → StrongDual ℝ X} {Ω : Set Y}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hAdemi : IsDemiContinuousOn i A (closure Ω))
    (N m : ℕ)
    (hreg : ∀ n ≥ N, ∃ Z_n : Finset (EuclideanSpace ℝ (Fin n)),
      Z_n.card = m ∧
      (Z_n : Set (EuclideanSpace ℝ (Fin n))) ⊆ galerkinDomain F Ω n ∧
      (∀ c ∈ Z_n, galerkinMap i F A n c = 0) ∧
      (∀ c ∈ closure (galerkinDomain F Ω n), galerkinMap i F A n c = 0 → c ∈ Z_n) ∧
      (∀ c ∈ Z_n, ∃ Df : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (galerkinMap i F A n) Df c ∧ 0 < Df.det)) :
    sPlusDegree i F A Ω = (m : ℤ) := by
  refine sPlusDegree_eq_brouwerDegree_of_forall_eq N (m : ℤ) fun n hn ↦ ?_
  obtain ⟨Z_n, hcard, hsub, hZ_zero, hzeros, hderiv⟩ := hreg n hn
  rw [brouwerDegree_eq_card_of_forall_hasFDerivAt_det_pos
    (isOpen_galerkinDomain F hΩ_open n) (isBounded_galerkinDomain F hΩ_bdd n)
    (continuousOn_galerkinMap_closure F hAdemi n) Z_n hsub hZ_zero hzeros hderiv, hcard]

/-- **Remark 2.4** (`main.tex:202–207`): Necessity of Condition `(H)`.
On $X = Y \times \mathbb{R}$ with embedding $i(y) = (y, 0)$ and $A : Y \to X^*$ given by
$\langle A(x), (y, t) \rangle = \langle x, y \rangle + t$,
the Galerkin degree `sPlusDegree i F A Ω` equals `1` on every open bounded neighborhood `Ω` of
`0 ∈ Y`, yet `A x ≠ 0` in `X^*` for every `x : Y` because Condition `(H)` fails. -/
theorem sPlusDegree_eq_one_and_forall_ne_zero_without_conditionH
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : GalerkinFiltration Y) {Ω : Set Y}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : Y) ∈ Ω) :
    let i : Y →L[ℝ] Y × ℝ := ContinuousLinearMap.inl ℝ Y ℝ
    let A : Y → StrongDual ℝ (Y × ℝ) := fun x ↦
      (innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ Y ℝ) + ContinuousLinearMap.snd ℝ Y ℝ
    sPlusDegree i F A Ω = 1 ∧ (∀ x : Y, A x ≠ 0) ∧ ¬ SatisfiesConditionHOn i A (closure Ω) := by
  intro i A
  refine ⟨?_, ?_, ?_⟩
  · exact sPlusDegree_hilbertDual_eq_one F hΩ_open hΩ_bdd h0 fun u v ↦ by
      simp [i, A, innerSL_apply_apply]
  · intro x hAx
    have h1 := congrArg (fun f : StrongDual ℝ (Y × ℝ) ↦ f (0, 1)) hAx
    simp [A] at h1
  · intro hH
    have h0_cl : (0 : Y) ∈ closure Ω := subset_closure h0
    have hvan : ∀ y : Y, A 0 (i y) = 0 := fun y ↦ by simp [i, A]
    have hA0 : A 0 = 0 := hH 0 h0_cl hvan
    have h1 := congrArg (fun f : StrongDual ℝ (Y × ℝ) ↦ f (0, 1)) hA0
    simp [A] at h1

end HilbertAndRegularCorollaries

end Papers.arxiv_1801_03450
