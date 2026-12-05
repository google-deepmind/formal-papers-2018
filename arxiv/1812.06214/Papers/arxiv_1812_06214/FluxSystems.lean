module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gheorghe Craciun, Jiaxin Jin, Polly Y. Yu,
   "An efficient characterization of complex-balanced, detailed-balanced, and weakly reversible
   systems", arXiv:1812.06214v4, https://arxiv.org/abs/1812.06214. Original paper copyright (c)
   2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_1812_06214.ReactionNetworks

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flux Systems, Complex Balance, Flux Equivalence, Virtual Sources, and Vertex Potentials

This module formalizes reaction flux vectors and flux systems on Euclidean-embedded chemical
reaction networks from Gheorghe Craciun, Jiaxin Jin, and Polly Y. Yu, *An Efficient
Characterization of Complex-Balanced, Detailed-Balanced, and Weakly Reversible Systems*
(`arXiv:1812.06214v4`):

1. **Flux vectors and flux systems**: `FluxSystem n`, `FluxSystem.ofEdgeFluxes`,
   `FluxSystem.edgeFlux`, `FluxSystem.edgeFluxesEquiv`, `FluxSystem.netFluxVector`,
   `FluxSystem.stoichiometricSum` (bridged to `Y ∘ I_G`), `FluxSystem.outFlux`, and
   `FluxSystem.inFlux`.
2. **Steady-state, detailed-balanced, and complex-balanced fluxes**: `FluxSystem.IsSteadyStateFlux`,
   `FluxSystem.IsDetailedBalanced`, `FluxSystem.IsComplexBalanced`, the forward structural
   implications, and the classical converses characterizing reversible and weakly reversible
   reaction networks by existence of detailed-balanced and complex-balanced flux systems.
3. **Flux equivalence**: `FluxSystem.FluxEquiv`, its point-wise and source-complex criteria,
   `FluxSystem.equivalence_fluxEquiv`, and invariance of `stoichiometricSum` and
   `IsSteadyStateFlux`.
4. **Virtual sources and vertex potentials**: `FluxSystem.IsVirtualSource`, normalized convex
   combination expansion, existence of two distinct targets, relative-interior and convex-hull
   target containment, shifted difference-span membership, `FluxSystem.potential`, zero potential
   sum, and `FluxSystem.isComplexBalanced_iff_forall_sourceComplexes_potential_eq_zero`.
5. **Planar benchmark flux systems**: `FluxSystem.planarFigureFluxSystem` (complex-balanced but not
   detailed-balanced) and `FluxSystem.virtualSourcePlanarFluxSystem` realizing `(0, 1)` as a
   planar virtual source while `(2, 0)` is a non-virtual source.

## Main declarations (in `namespace Papers.arxiv_1812_06214`)

- `FluxSystem`, `FluxSystem.ofEdgeFluxes`, `FluxSystem.edgeFlux`, `FluxSystem.edgeFluxesEquiv`,
  `FluxSystem.netFluxVector`, `FluxSystem.stoichiometricSum`,
  `FluxSystem.stoichiometricSum_eq_sum_complexes`,
  `FluxSystem.stoichiometricSum_eq_complexMatrixMap_incidenceMap`, `FluxSystem.outFlux`,
  `FluxSystem.inFlux`, `FluxSystem.sum_outFlux_eq_sum_inFlux`
- `FluxSystem.IsSteadyStateFlux`, `FluxSystem.IsDetailedBalanced`, `FluxSystem.IsComplexBalanced`,
  `FluxSystem.IsDetailedBalanced.isReversible`, `FluxSystem.IsDetailedBalanced.isComplexBalanced`,
  `FluxSystem.IsComplexBalanced.isSteadyStateFlux`,
  `FluxSystem.IsComplexBalanced.isWeaklyReversible`
- `ReactionNetwork.IsReversible.exists_isDetailedBalanced`,
  `ReactionNetwork.isReversible_iff_exists_isDetailedBalanced`,
  `ReactionNetwork.IsWeaklyReversible.exists_isComplexBalanced`,
  `ReactionNetwork.isWeaklyReversible_iff_exists_isComplexBalanced`
- `FluxSystem.FluxEquiv`, `FluxSystem.fluxEquiv_iff_forall`, `FluxSystem.equivalence_fluxEquiv`,
  `FluxSystem.FluxEquiv.stoichiometricSum_eq`, `FluxSystem.FluxEquiv.isSteadyStateFlux_iff`
- `FluxSystem.IsVirtualSource`, `FluxSystem.IsVirtualSource.eq_sum_div_outFlux_smul`,
  `FluxSystem.IsVirtualSource.exists_two_distinct_targets`,
  `FluxSystem.IsVirtualSource.mem_intrinsicInterior_convexHull_targets`,
  `FluxSystem.IsVirtualSource.mem_convexHull_targets`,
  `FluxSystem.IsVirtualSource.sub_mem_span_targets_sub`
- `FluxSystem.potential`, `FluxSystem.potential_eq_zero_of_not_mem_complexes`,
  `FluxSystem.sum_potential_eq_zero`, `FluxSystem.isComplexBalanced_iff_forall_potential_eq_zero`,
  `FluxSystem.isComplexBalanced_iff_forall_sourceComplexes_potential_eq_zero`
- `FluxSystem.planarFigureNetwork`, `FluxSystem.planarFigureFluxSystem`,
  `FluxSystem.virtualSourcePlanarNetwork`, `FluxSystem.virtualSourcePlanarFluxSystem`

## Source correspondence (`arXiv:1812.06214v4`)

- Section 3 (Definition 3.1): `FluxSystem`, `ofEdgeFluxes`, `edgeFlux`, `edgeFluxesEquiv`,
  `netFluxVector`, `stoichiometricSum`, `stoichiometricSum_eq_sum_complexes`,
  `stoichiometricSum_eq_complexMatrixMap_incidenceMap`, `outFlux`, `inFlux`.
- Section 3 (Definition 3.2, Eqs. (8)–(10)): `IsSteadyStateFlux`, `IsDetailedBalanced`,
  `IsComplexBalanced`.
- Section 3 (Example 3.3, Figure 4): `planarFigureNetwork`, `planarFigureFluxSystem`,
  `isComplexBalanced_planarFigureFluxSystem`, `not_isDetailedBalanced_planarFigureFluxSystem`.
- Section 3 (Lemma 3.5) and Section 5.3: `IsDetailedBalanced.isReversible`,
  `IsDetailedBalanced.isComplexBalanced`, `IsComplexBalanced.isSteadyStateFlux`,
  `IsComplexBalanced.isWeaklyReversible`, `ReactionNetwork.IsReversible.exists_isDetailedBalanced`,
  `ReactionNetwork.isReversible_iff_exists_isDetailedBalanced`,
  `ReactionNetwork.IsWeaklyReversible.exists_isComplexBalanced`,
  `ReactionNetwork.isWeaklyReversible_iff_exists_isComplexBalanced`.
- Section 3 (Definition 3.6, Eq. (11), Lemma 3.7): `FluxEquiv`, `fluxEquiv_iff_forall`,
  `fluxEquiv_refl`, `FluxEquiv.symm`, `FluxEquiv.trans`, `equivalence_fluxEquiv`,
  `FluxEquiv.stoichiometricSum_eq`, `FluxEquiv.isSteadyStateFlux_iff`.
- Section 4 (Definition 4.1, Eq. (12), Figure 3): `IsVirtualSource`,
  `IsVirtualSource.eq_sum_div_outFlux_smul`, `IsVirtualSource.exists_two_distinct_targets`,
  `IsVirtualSource.mem_intrinsicInterior_convexHull_targets`,
  `IsVirtualSource.mem_convexHull_targets`, `IsVirtualSource.sub_mem_span_targets_sub`,
  `virtualSourcePlanarNetwork`, `virtualSourcePlanarFluxSystem`.
- Section 4 (Definition 4.2, Eq. (13), and Remark): `potential`,
  `potential_eq_zero_of_not_mem_complexes`, `sum_potential_eq_zero`,
  `isComplexBalanced_iff_forall_potential_eq_zero`,
  `isComplexBalanced_iff_forall_sourceComplexes_potential_eq_zero`.
-/

public section

namespace Papers.arxiv_1812_06214

open Finset Function Relation

/-- A flux system `(G, J)` in `ℝⁿ`, consisting of a Euclidean-embedded reaction network `G` and a
reaction flux function `flux : ℝⁿ → ℝⁿ → ℝ` strictly positive on `G.reactions` and zero outside. -/
@[ext]
structure FluxSystem (n : ℕ) where
  /-- Underlying Euclidean-embedded reaction network `G = (V, E)`. -/
  network : ReactionNetwork n
  /-- Reaction flux `flux y y'`, positive on `network.reactions` and zero outside. -/
  flux : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  /-- Every reaction in `network.reactions` carries a strictly positive flux. -/
  flux_pos : ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ network.reactions → 0 < flux y y'
  /-- Pairs outside `network.reactions` carry zero flux. -/
  flux_eq_zero_of_notMem : ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∉ network.reactions → flux y y' = 0

namespace FluxSystem

section Core
variable {n : ℕ}

/-- Every ordered pair of vectors `(y, y')` in `ℝⁿ` carries nonnegative reaction flux. -/
theorem flux_nonneg (F : FluxSystem n) (y y' : Fin n → ℝ) : 0 ≤ F.flux y y' := by
  by_cases h : (y, y') ∈ F.network.reactions
  · exact (F.flux_pos h).le
  · rw [F.flux_eq_zero_of_notMem h]
/-- Diagonal pairs `(y, y)` carry zero flux since `F.network` has no self-loops. -/
@[simp] theorem flux_self_eq_zero (F : FluxSystem n) (y : Fin n → ℝ) : F.flux y y = 0 :=
  F.flux_eq_zero_of_notMem (F.network.not_mem_reactions_self y)
/-- The flux `F.flux y y'` is strictly positive if and only if `(y, y') ∈ F.network.reactions`. -/
@[simp] theorem flux_pos_iff_mem_reactions {F : FluxSystem n} {y y' : Fin n → ℝ} :
    0 < F.flux y y' ↔ (y, y') ∈ F.network.reactions := by
  refine ⟨fun h ↦ ?_, fun h ↦ F.flux_pos h⟩
  by_contra hnot; exact (F.flux_eq_zero_of_notMem hnot ▸ h).false
/-- The flux `F.flux y y'` is nonzero if and only if `(y, y') ∈ F.network.reactions`. -/
theorem flux_ne_zero_iff_mem_reactions {F : FluxSystem n} {y y' : Fin n → ℝ} :
    F.flux y y' ≠ 0 ↔ (y, y') ∈ F.network.reactions := by
  rw [← flux_pos_iff_mem_reactions]
  exact ⟨fun h ↦ lt_of_le_of_ne (F.flux_nonneg y y') h.symm, ne_of_gt⟩

/-- Constructs a `FluxSystem n` on `G` from `J : G.reactions → {r : ℝ // 0 < r}`, extending by `0`
outside `G.reactions`. -/
@[expose] noncomputable def ofEdgeFluxes (G : ReactionNetwork n)
    (J : G.reactions → {r : ℝ // 0 < r}) : FluxSystem n where
  network := G
  flux y y' := by classical exact if h : (y, y') ∈ G.reactions then (J ⟨(y, y'), h⟩).1 else 0
  flux_pos _ _ h := by classical simp [h, (J ⟨_, h⟩).2]
  flux_eq_zero_of_notMem _ _ h := by classical simp [h]
@[simp] theorem network_ofEdgeFluxes (G : ReactionNetwork n)
    (J : G.reactions → {r : ℝ // 0 < r}) : (ofEdgeFluxes G J).network = G := rfl
/-- Evaluating `(ofEdgeFluxes G J).flux` on `(y, y') ∈ G.reactions` recovers `J`. -/
@[simp] theorem ofEdgeFluxes_flux_of_mem (G : ReactionNetwork n)
    (J : G.reactions → {r : ℝ // 0 < r}) {y y' : Fin n → ℝ} (h : (y, y') ∈ G.reactions) :
    (ofEdgeFluxes G J).flux y y' = (J ⟨(y, y'), h⟩).1 := by
  classical simp [ofEdgeFluxes, h]
/-- Evaluating `(ofEdgeFluxes G J).flux` outside `G.reactions` yields `0`. -/
theorem ofEdgeFluxes_flux_of_notMem (G : ReactionNetwork n)
    (J : G.reactions → {r : ℝ // 0 < r}) {y y' : Fin n → ℝ} (h : (y, y') ∉ G.reactions) :
    (ofEdgeFluxes G J).flux y y' = 0 :=
  (ofEdgeFluxes G J).flux_eq_zero_of_notMem h

/-- The positive edge-flux vector `J ∈ ℝ_{>0}^{E_G}` restricted to `F.network.reactions`. -/
@[expose] def edgeFlux (F : FluxSystem n) (e : F.network.reactions) : {r : ℝ // 0 < r} :=
  ⟨F.flux e.1.1 e.1.2, F.flux_pos e.2⟩
lemma edgeFlux_def (F : FluxSystem n) (e : F.network.reactions) :
    F.edgeFlux e = ⟨F.flux e.1.1 e.1.2, F.flux_pos e.2⟩ := rfl
@[simp, grind =] theorem coe_edgeFlux (F : FluxSystem n) (e : F.network.reactions) :
    (F.edgeFlux e : ℝ) = F.flux e.1.1 e.1.2 := rfl

/-- Equivalence between flux systems on `G` and positive edge-flux vectors on `G.reactions`. -/
@[expose] noncomputable def edgeFluxesEquiv (G : ReactionNetwork n) :
    {F : FluxSystem n // F.network = G} ≃ (G.reactions → {r : ℝ // 0 < r}) where
  toFun F e := ⟨F.1.flux e.1.1 e.1.2, F.1.flux_pos (by simpa only [F.2] using e.2)⟩
  invFun J := ⟨ofEdgeFluxes G J, rfl⟩
  left_inv := by
    rintro ⟨F, rfl⟩; ext : 1; refine FluxSystem.ext rfl ?_; ext y y'; dsimp only
    by_cases h : (y, y') ∈ F.network.reactions
    · exact ofEdgeFluxes_flux_of_mem F.network _ h
    · rw [ofEdgeFluxes_flux_of_notMem F.network _ h, F.flux_eq_zero_of_notMem h]
  right_inv J := by ext e; exact ofEdgeFluxes_flux_of_mem G J e.2
@[simp, grind =] theorem coe_edgeFluxesEquiv_apply (G : ReactionNetwork n)
    (F : {F : FluxSystem n // F.network = G}) (e : G.reactions) :
    (edgeFluxesEquiv G F e : ℝ) = F.1.flux e.1.1 e.1.2 := rfl
@[simp, grind =] theorem coe_edgeFluxesEquiv_symm_apply (G : ReactionNetwork n)
    (J : G.reactions → {r : ℝ // 0 < r}) :
    ((edgeFluxesEquiv G).symm J : FluxSystem n) = ofEdgeFluxes G J := rfl

/-- The net outgoing reaction-vector sum `∑_{y ∈ V_G} J_{y₀ → y} • (y - y₀)` from `y₀ ∈ ℝⁿ`. -/
@[expose] def netFluxVector (F : FluxSystem n) (y₀ : Fin n → ℝ) : Fin n → ℝ :=
  ∑ y ∈ F.network.complexes, F.flux y₀ y • (y - y₀)
lemma netFluxVector_def (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.netFluxVector y₀ = ∑ y ∈ F.network.complexes, F.flux y₀ y • (y - y₀) := rfl
/-- If `y₀` is not a source complex of `F.network`, its net outgoing flux vector is `0`. -/
theorem netFluxVector_eq_zero_of_not_mem_sourceComplexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.sourceComplexes) : F.netFluxVector y₀ = 0 := by
  rw [netFluxVector_def]; refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [F.flux_eq_zero_of_notMem
    (F.network.not_mem_reactions_left_of_not_mem_sourceComplexes hy₀ y), zero_smul]
/-- If `y₀` is not a complex of `F.network`, its net outgoing flux vector is `0`. -/
theorem netFluxVector_eq_zero_of_not_mem_complexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.complexes) : F.netFluxVector y₀ = 0 :=
  F.netFluxVector_eq_zero_of_not_mem_sourceComplexes fun hsrc ↦
    hy₀ (F.network.sourceComplexes_subset_complexes hsrc)
/-- `F.netFluxVector y₀` belongs to `F.network.stoichiometricSubspace`. -/
theorem netFluxVector_mem_stoichiometricSubspace (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.netFluxVector y₀ ∈ F.network.stoichiometricSubspace := by
  rw [netFluxVector_def]; refine Submodule.sum_mem _ fun y _ ↦ ?_
  by_cases h : (y₀, y) ∈ F.network.reactions
  · exact Submodule.smul_mem _ _ (F.network.sub_mem_stoichiometricSubspace_of_mem_reactions h)
  · rw [F.flux_eq_zero_of_notMem h, zero_smul]; exact Submodule.zero_mem _

/-- The total stoichiometric flux sum `∑_{e = (y, y') ∈ E_G} J_{y → y'} • (y' - y) ∈ ℝⁿ`. -/
@[expose] def stoichiometricSum (F : FluxSystem n) : Fin n → ℝ :=
  ∑ e ∈ F.network.reactions, F.flux e.1 e.2 • (e.2 - e.1)
lemma stoichiometricSum_def (F : FluxSystem n) :
    F.stoichiometricSum = ∑ e ∈ F.network.reactions, F.flux e.1 e.2 • (e.2 - e.1) := rfl

/-- `F.stoichiometricSum` equals the sum of `F.netFluxVector y₀` over `F.network.complexes`. -/
theorem stoichiometricSum_eq_sum_complexes (F : FluxSystem n) :
    F.stoichiometricSum = ∑ y₀ ∈ F.network.complexes, F.netFluxVector y₀ := by
  classical
  simp_rw [netFluxVector_def]; rw [← Finset.sum_product', stoichiometricSum_def]
  refine Finset.sum_subset (fun e he ↦ Finset.mem_product.mpr (F.network.reactions_subset he)) ?_
  intro e _ hnot; rw [F.flux_eq_zero_of_notMem hnot, zero_smul]

/-- `F.stoichiometricSum` equals the sum of `F.netFluxVector y₀` over `F.network.sourceComplexes`.
-/
theorem stoichiometricSum_eq_sum_sourceComplexes (F : FluxSystem n) :
    F.stoichiometricSum = ∑ y₀ ∈ F.network.sourceComplexes, F.netFluxVector y₀ := by
  classical
  rw [F.stoichiometricSum_eq_sum_complexes]
  exact (Finset.sum_subset F.network.sourceComplexes_subset_complexes fun _ _ hnot ↦
    F.netFluxVector_eq_zero_of_not_mem_sourceComplexes hnot).symm

/-- Matrix factorization `stoichiometricSum = N J = Y (I_G J)` via
`ReactionNetwork.complexMatrixMap` and `ReactionNetwork.incidenceMap`. -/
theorem stoichiometricSum_eq_complexMatrixMap_incidenceMap (F : FluxSystem n) :
    F.stoichiometricSum =
      F.network.complexMatrixMap (F.network.incidenceMap fun e ↦ F.flux e.1.1 e.1.2) := by
  rw [F.network.complexMatrixMap_incidenceMap, stoichiometricSum_def,
    ← Finset.sum_coe_sort F.network.reactions]

/-- The total stoichiometric flux sum lies in `F.network.stoichiometricSubspace`. -/
theorem stoichiometricSum_mem_stoichiometricSubspace (F : FluxSystem n) :
    F.stoichiometricSum ∈ F.network.stoichiometricSubspace := by
  rw [F.stoichiometricSum_eq_complexMatrixMap_incidenceMap,
    ← F.network.range_complexMatrixMap_comp_incidenceMap]
  exact ⟨fun e ↦ F.flux e.1.1 e.1.2, rfl⟩

/-- Total outgoing scalar flux `∑_{y ∈ V_G} J_{y₀ → y}` from `y₀`. -/
@[expose] def outFlux (F : FluxSystem n) (y₀ : Fin n → ℝ) : ℝ :=
  ∑ y ∈ F.network.complexes, F.flux y₀ y
lemma outFlux_def (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.outFlux y₀ = ∑ y ∈ F.network.complexes, F.flux y₀ y := rfl

/-- Total incoming scalar flux `∑_{y ∈ V_G} J_{y → y₀}` into `y₀`. -/
@[expose] def inFlux (F : FluxSystem n) (y₀ : Fin n → ℝ) : ℝ :=
  ∑ y ∈ F.network.complexes, F.flux y y₀
lemma inFlux_def (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.inFlux y₀ = ∑ y ∈ F.network.complexes, F.flux y y₀ := rfl

/-- Total outgoing flux at any vector `y₀ ∈ ℝⁿ` is nonnegative. -/
theorem outFlux_nonneg (F : FluxSystem n) (y₀ : Fin n → ℝ) : 0 ≤ F.outFlux y₀ :=
  Finset.sum_nonneg fun y _ ↦ F.flux_nonneg y₀ y
/-- Total incoming flux at any vector `y₀ ∈ ℝⁿ` is nonnegative. -/
theorem inFlux_nonneg (F : FluxSystem n) (y₀ : Fin n → ℝ) : 0 ≤ F.inFlux y₀ :=
  Finset.sum_nonneg fun y _ ↦ F.flux_nonneg y y₀

/-- If `y₀` is not a source complex of `F.network`, its outgoing flux vanishes. -/
theorem outFlux_eq_zero_of_not_mem_sourceComplexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.sourceComplexes) : F.outFlux y₀ = 0 := by
  rw [outFlux_def]
  exact Finset.sum_eq_zero fun y _ ↦
    F.flux_eq_zero_of_notMem (F.network.not_mem_reactions_left_of_not_mem_sourceComplexes hy₀ y)
/-- If `y₀` is not a product complex of `F.network`, its incoming flux vanishes. -/
theorem inFlux_eq_zero_of_not_mem_productComplexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.productComplexes) : F.inFlux y₀ = 0 := by
  rw [inFlux_def]
  exact Finset.sum_eq_zero fun y _ ↦
    F.flux_eq_zero_of_notMem fun hy ↦ hy₀ (ReactionNetwork.mem_productComplexes.mpr ⟨y, hy⟩)
/-- If `y₀` is not a complex of `F.network`, its outgoing flux vanishes. -/
theorem outFlux_eq_zero_of_not_mem_complexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.complexes) : F.outFlux y₀ = 0 :=
  F.outFlux_eq_zero_of_not_mem_sourceComplexes fun hsrc ↦
    hy₀ (F.network.sourceComplexes_subset_complexes hsrc)
/-- If `y₀` is not a complex of `F.network`, its incoming flux vanishes. -/
theorem inFlux_eq_zero_of_not_mem_complexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.complexes) : F.inFlux y₀ = 0 :=
  F.inFlux_eq_zero_of_not_mem_productComplexes fun hprod ↦
    hy₀ (F.network.productComplexes_subset_complexes hprod)

/-- Outgoing flux at `y₀` is strictly positive if and only if `y₀ ∈ F.network.sourceComplexes`. -/
theorem outFlux_pos_iff_mem_sourceComplexes {F : FluxSystem n} {y₀ : Fin n → ℝ} :
    0 < F.outFlux y₀ ↔ y₀ ∈ F.network.sourceComplexes := by
  refine ⟨fun hpos ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hnot; exact (F.outFlux_eq_zero_of_not_mem_sourceComplexes hnot ▸ hpos).false
  · obtain ⟨y', hy'⟩ := ReactionNetwork.mem_sourceComplexes.mp hmem; rw [outFlux_def]
    exact lt_of_lt_of_le (F.flux_pos hy')
      (Finset.single_le_sum (fun y _ ↦ F.flux_nonneg y₀ y) (F.network.snd_mem_complexes hy'))

/-- Incoming flux at `y₀` is strictly positive if and only if `y₀ ∈ F.network.productComplexes`. -/
theorem inFlux_pos_iff_mem_productComplexes {F : FluxSystem n} {y₀ : Fin n → ℝ} :
    0 < F.inFlux y₀ ↔ y₀ ∈ F.network.productComplexes := by
  refine ⟨fun hpos ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hnot; exact (F.inFlux_eq_zero_of_not_mem_productComplexes hnot ▸ hpos).false
  · obtain ⟨y, hy⟩ := ReactionNetwork.mem_productComplexes.mp hmem; rw [inFlux_def]
    exact lt_of_lt_of_le (F.flux_pos hy)
      (Finset.single_le_sum (fun z _ ↦ F.flux_nonneg z y₀) (F.network.fst_mem_complexes hy))

/-- Conservation of total reaction flux across `F.network.complexes`. -/
theorem sum_outFlux_eq_sum_inFlux (F : FluxSystem n) :
    ∑ y₀ ∈ F.network.complexes, F.outFlux y₀ = ∑ y₀ ∈ F.network.complexes, F.inFlux y₀ := by
  simp_rw [outFlux_def, inFlux_def]; exact Finset.sum_comm

/-- Expansion of `F.netFluxVector y₀` separating target-weighted sum and `F.outFlux y₀ • y₀`. -/
theorem netFluxVector_eq_sum_sub_outFlux_smul (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.netFluxVector y₀ =
      (∑ y ∈ F.network.complexes, F.flux y₀ y • y) - F.outFlux y₀ • y₀ := by
  rw [netFluxVector_def, outFlux_def, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_sub _ _ _

private lemma stoichiometricSum_eq_sum_inFlux_sub_outFlux_smul (F : FluxSystem n) :
    F.stoichiometricSum =
      ∑ y₀ ∈ F.network.complexes, (F.inFlux y₀ - F.outFlux y₀) • y₀ := by
  rw [F.stoichiometricSum_eq_sum_complexes]
  simp_rw [F.netFluxVector_eq_sum_sub_outFlux_smul]; rw [Finset.sum_sub_distrib]
  have hswap : (∑ y₀ ∈ F.network.complexes, ∑ y ∈ F.network.complexes, F.flux y₀ y • y) =
      ∑ y₀ ∈ F.network.complexes, F.inFlux y₀ • y₀ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    rw [← Finset.sum_smul, inFlux_def]
  rw [hswap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm

end Core

section BalanceConditions
variable {n : ℕ}

/-- A flux system `F` is a steady-state flux if `F.stoichiometricSum = 0`. -/
@[expose] def IsSteadyStateFlux (F : FluxSystem n) : Prop := F.stoichiometricSum = 0
lemma isSteadyStateFlux_def (F : FluxSystem n) :
    F.IsSteadyStateFlux = (F.stoichiometricSum = 0) := rfl
@[simp, grind =] theorem isSteadyStateFlux_iff {F : FluxSystem n} :
    F.IsSteadyStateFlux ↔ F.stoichiometricSum = 0 := .rfl

/-- A flux system `F` is detailed-balanced if `F.flux y y' = F.flux y' y` for every reaction
`(y, y') ∈ F.network.reactions`. -/
@[expose] def IsDetailedBalanced (F : FluxSystem n) : Prop :=
  ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ F.network.reactions → F.flux y y' = F.flux y' y
lemma isDetailedBalanced_def (F : FluxSystem n) :
    F.IsDetailedBalanced =
      ∀ ⦃y y' : Fin n → ℝ⦄, (y, y') ∈ F.network.reactions → F.flux y y' = F.flux y' y := rfl

/-- A flux system is detailed-balanced iff its flux function is symmetric on all pairs in `ℝⁿ`. -/
theorem isDetailedBalanced_iff_forall {F : FluxSystem n} :
    F.IsDetailedBalanced ↔ ∀ y y' : Fin n → ℝ, F.flux y y' = F.flux y' y := by
  refine ⟨fun h y y' ↦ ?_, fun h _ _ _ ↦ h _ _⟩
  by_cases hy : (y, y') ∈ F.network.reactions
  · exact h hy
  · by_cases hy' : (y', y) ∈ F.network.reactions
    · exact (h hy').symm
    · rw [F.flux_eq_zero_of_notMem hy, F.flux_eq_zero_of_notMem hy']

/-- Symmetry of `F.flux` on all vectors in `ℝⁿ` under `F.IsDetailedBalanced`. -/
theorem IsDetailedBalanced.flux_comm {F : FluxSystem n} (h : F.IsDetailedBalanced)
    (y y' : Fin n → ℝ) : F.flux y y' = F.flux y' y :=
  isDetailedBalanced_iff_forall.mp h y y'

/-- A flux system `F` is complex-balanced if `F.outFlux y₀ = F.inFlux y₀` for every
`y₀ ∈ F.network.complexes`. -/
@[expose] def IsComplexBalanced (F : FluxSystem n) : Prop :=
  ∀ y₀ ∈ F.network.complexes, F.outFlux y₀ = F.inFlux y₀
lemma isComplexBalanced_def (F : FluxSystem n) :
    F.IsComplexBalanced = ∀ y₀ ∈ F.network.complexes, F.outFlux y₀ = F.inFlux y₀ := rfl

/-- A flux system is complex-balanced iff `F.outFlux y₀ = F.inFlux y₀` holds for all `y₀ ∈ ℝⁿ`. -/
theorem isComplexBalanced_iff_forall {F : FluxSystem n} :
    F.IsComplexBalanced ↔ ∀ y₀ : Fin n → ℝ, F.outFlux y₀ = F.inFlux y₀ := by
  refine ⟨fun h y₀ ↦ ?_, fun h y₀ _ ↦ h y₀⟩
  by_cases hy₀ : y₀ ∈ F.network.complexes
  · exact h y₀ hy₀
  · rw [F.outFlux_eq_zero_of_not_mem_complexes hy₀, F.inFlux_eq_zero_of_not_mem_complexes hy₀]

/-- If `F` is detailed-balanced, its underlying reaction network is reversible. -/
theorem IsDetailedBalanced.isReversible {F : FluxSystem n} (h : F.IsDetailedBalanced) :
    F.network.IsReversible := by
  rw [ReactionNetwork.isReversible_iff]; intro y y' hy
  rw [← F.flux_pos_iff_mem_reactions, ← h hy]; exact F.flux_pos hy

/-- Every detailed-balanced flux system is complex-balanced. -/
theorem IsDetailedBalanced.isComplexBalanced {F : FluxSystem n} (h : F.IsDetailedBalanced) :
    F.IsComplexBalanced := fun y₀ _ ↦ by
  rw [outFlux_def, inFlux_def]; exact Finset.sum_congr rfl fun y _ ↦ h.flux_comm y₀ y

/-- Every complex-balanced flux system is a steady-state flux. -/
theorem IsComplexBalanced.isSteadyStateFlux {F : FluxSystem n} (h : F.IsComplexBalanced) :
    F.IsSteadyStateFlux := by
  rw [isSteadyStateFlux_iff, F.stoichiometricSum_eq_sum_inFlux_sub_outFlux_smul]
  refine Finset.sum_eq_zero fun y₀ hy₀ ↦ ?_; rw [h y₀ hy₀, sub_self, zero_smul]

/-- If `F` is complex-balanced, its underlying reaction network is weakly reversible. -/
theorem IsComplexBalanced.isWeaklyReversible {F : FluxSystem n} (h : F.IsComplexBalanced) :
    F.network.IsWeaklyReversible := by
  classical
  rw [ReactionNetwork.isWeaklyReversible_iff_forall_reaction_reflTransGen]
  intro y y' hy
  let R := F.network.complexes.filter fun w ↦
    ReflTransGen (fun a b ↦ (a, b) ∈ F.network.reactions) y' w
  have hsub : R ⊆ F.network.complexes := Finset.filter_subset _ _
  have hout_closed : ∀ u ∈ R, ∀ w ∈ F.network.complexes, w ∉ R → F.flux u w = 0 :=
    fun u hu w hw hwnot ↦ F.flux_eq_zero_of_notMem fun huw ↦
      hwnot (Finset.mem_filter.mpr ⟨hw, (Finset.mem_filter.mp hu).2.tail huw⟩)
  have hout_R : ∀ u ∈ R, F.outFlux u = ∑ w ∈ R, F.flux u w := fun u hu ↦ by
    rw [outFlux_def]; exact (Finset.sum_subset hsub (hout_closed u hu)).symm
  let g : (Fin n → ℝ) → ℝ := fun w ↦ ∑ u ∈ R, F.flux w u
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ Finset.sum_nonneg fun u _ ↦ F.flux_nonneg w u
  have hsum_eq : ∑ w ∈ F.network.complexes, g w = ∑ w ∈ R, g w := by
    calc
      ∑ w ∈ F.network.complexes, g w
        = ∑ u ∈ R, F.inFlux u := by simp_rw [g, inFlux_def]; exact Finset.sum_comm
      _ = ∑ u ∈ R, F.outFlux u := Finset.sum_congr rfl fun u hu ↦ (h u (hsub hu)).symm
      _ = ∑ u ∈ R, ∑ w ∈ R, F.flux u w := Finset.sum_congr rfl hout_R
      _ = ∑ w ∈ R, g w := rfl
  have hsdiff_zero : ∑ w ∈ F.network.complexes \ R, g w = 0 := by
    rw [Finset.sum_sdiff_eq_sub hsub, hsum_eq, sub_self]
  by_contra hnot
  have hy_sdiff : y ∈ F.network.complexes \ R := Finset.mem_sdiff.mpr
    ⟨F.network.fst_mem_complexes hy, fun hyR ↦ hnot (Finset.mem_filter.mp hyR).2⟩
  have hgy : g y = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hg_nonneg w).mp hsdiff_zero y hy_sdiff
  have hy'_R : y' ∈ R := Finset.mem_filter.mpr ⟨F.network.snd_mem_complexes hy, .refl⟩
  exact (F.flux_pos hy).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ F.flux_nonneg y u).mp hgy y' hy'_R)

/-- Every detailed-balanced flux system is a steady-state flux. -/
theorem IsDetailedBalanced.isSteadyStateFlux {F : FluxSystem n} (h : F.IsDetailedBalanced) :
    F.IsSteadyStateFlux := h.isComplexBalanced.isSteadyStateFlux
/-- If `F` is detailed-balanced, its underlying reaction network is weakly reversible. -/
theorem IsDetailedBalanced.isWeaklyReversible {F : FluxSystem n} (h : F.IsDetailedBalanced) :
    F.network.IsWeaklyReversible := h.isComplexBalanced.isWeaklyReversible

end BalanceConditions
end FluxSystem

namespace ReactionNetwork
section FluxConverses
variable {n : ℕ}

/-- Every reversible reaction network admits a detailed-balanced flux system (unit flux `1`). -/
theorem IsReversible.exists_isDetailedBalanced {G : ReactionNetwork n} (hG : G.IsReversible) :
    ∃ F : FluxSystem n, F.network = G ∧ F.IsDetailedBalanced := by
  refine ⟨FluxSystem.ofEdgeFluxes G fun _ ↦ ⟨1, zero_lt_one⟩, rfl, fun y y' hy ↦ ?_⟩
  rw [FluxSystem.network_ofEdgeFluxes] at hy
  rw [FluxSystem.ofEdgeFluxes_flux_of_mem G _ hy, FluxSystem.ofEdgeFluxes_flux_of_mem G _ (hG hy)]
/-- A reaction network is reversible if and only if it admits a detailed-balanced flux system. -/
theorem isReversible_iff_exists_isDetailedBalanced {G : ReactionNetwork n} :
    G.IsReversible ↔ ∃ F : FluxSystem n, F.network = G ∧ F.IsDetailedBalanced :=
  ⟨fun hG ↦ hG.exists_isDetailedBalanced, fun ⟨_, hnet, hdb⟩ ↦ hnet ▸ hdb.isReversible⟩

private noncomputable def singleEdgeWeight (a b x y : Fin n → ℝ) : ℝ := by
  classical exact if x = a ∧ y = b then 1 else 0
private lemma singleEdgeWeight_nonneg (a b x y : Fin n → ℝ) :
    0 ≤ singleEdgeWeight a b x y := by
  classical unfold singleEdgeWeight; split_ifs <;> norm_num
private lemma singleEdgeWeight_self (a b : Fin n → ℝ) : singleEdgeWeight a b a b = 1 := by
  classical simp [singleEdgeWeight]
private lemma singleEdgeWeight_eq_zero_of_notMem {G : ReactionNetwork n} {a b x y : Fin n → ℝ}
    (hab : (a, b) ∈ G.reactions) (hxy : (x, y) ∉ G.reactions) :
    singleEdgeWeight a b x y = 0 := by
  classical simp only [singleEdgeWeight, ite_eq_right_iff, and_imp]
  rintro rfl rfl; exact (hxy hab).elim

private lemma singleEdgeWeight_in_sub_out [DecidableEq (Fin n → ℝ)] {G : ReactionNetwork n}
    {a b : Fin n → ℝ} (hab : (a, b) ∈ G.reactions) (z : Fin n → ℝ) :
    (∑ x ∈ G.complexes, singleEdgeWeight a b x z) -
      (∑ x ∈ G.complexes, singleEdgeWeight a b z x) =
      (if z = b then 1 else 0) - (if z = a then 1 else 0) := by
  have hin : (∑ x ∈ G.complexes, singleEdgeWeight a b x z) = if z = b then 1 else 0 := by
    by_cases hzb : z = b
    · subst hzb; rw [Finset.sum_eq_single a]
      · simp [singleEdgeWeight]
      · intro x _ hxa; simp [singleEdgeWeight, hxa]
      · intro ha; exact (ha (G.fst_mem_complexes hab)).elim
    · simp only [hzb, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [singleEdgeWeight, hzb]
  have hout : (∑ x ∈ G.complexes, singleEdgeWeight a b z x) = if z = a then 1 else 0 := by
    by_cases hza : z = a
    · subst hza; rw [Finset.sum_eq_single b]
      · simp [singleEdgeWeight]
      · intro x _ hxb; simp [singleEdgeWeight, hxb]
      · intro hb; exact (hb (G.snd_mem_complexes hab)).elim
    · simp only [hza, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [singleEdgeWeight, hza]
  rw [hin, hout]

private lemma exists_walk_weight_of_reflTransGen [DecidableEq (Fin n → ℝ)] {G : ReactionNetwork n}
    {v u : Fin n → ℝ} (hvu : ReflTransGen (fun a b ↦ (a, b) ∈ G.reactions) v u) :
    ∃ w : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      (∀ x y, 0 ≤ w x y) ∧ (∀ x y, (x, y) ∉ G.reactions → w x y = 0) ∧
      ∀ z, (∑ x ∈ G.complexes, w x z) - (∑ x ∈ G.complexes, w z x) =
        (if z = u then 1 else 0) - (if z = v then 1 else 0) := by
  induction hvu with
  | refl => exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl, fun _ ↦ by simp⟩
  | @tail a c _ hac ih =>
    obtain ⟨w₁, hw₁_nn, hw₁_supp, hw₁_bal⟩ := ih
    refine ⟨fun x y ↦ w₁ x y + singleEdgeWeight a c x y,
      fun x y ↦ add_nonneg (hw₁_nn x y) (singleEdgeWeight_nonneg a c x y),
      fun x y hxy ↦ by
        dsimp only; rw [hw₁_supp x y hxy, singleEdgeWeight_eq_zero_of_notMem hac hxy, add_zero],
      fun z ↦ ?_⟩
    have hlin : (∑ x ∈ G.complexes, (w₁ x z + singleEdgeWeight a c x z)) -
        (∑ x ∈ G.complexes, (w₁ z x + singleEdgeWeight a c z x)) =
        ((∑ x ∈ G.complexes, w₁ x z) - (∑ x ∈ G.complexes, w₁ z x)) +
        ((∑ x ∈ G.complexes, singleEdgeWeight a c x z) -
          (∑ x ∈ G.complexes, singleEdgeWeight a c z x)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
    rw [hlin, hw₁_bal z, singleEdgeWeight_in_sub_out hac z]; ring

private lemma exists_cycle_weight_of_mem_reactions {G : ReactionNetwork n}
    (hG : G.IsWeaklyReversible) (e : G.reactions) :
    ∃ w : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      (∀ x y, 0 ≤ w x y) ∧ (∀ x y, (x, y) ∉ G.reactions → w x y = 0) ∧
      1 ≤ w e.1.1 e.1.2 ∧ ∀ z, ∑ x ∈ G.complexes, w z x = ∑ x ∈ G.complexes, w x z := by
  classical
  obtain ⟨w₁, hw₁_nn, hw₁_supp, hw₁_bal⟩ := exists_walk_weight_of_reflTransGen
    (isWeaklyReversible_iff_forall_reaction_reflTransGen.mp hG e.2)
  refine ⟨fun x y ↦ w₁ x y + singleEdgeWeight e.1.1 e.1.2 x y,
    fun x y ↦ add_nonneg (hw₁_nn x y) (singleEdgeWeight_nonneg _ _ x y),
    fun x y hxy ↦ by
      dsimp only; rw [hw₁_supp x y hxy, singleEdgeWeight_eq_zero_of_notMem e.2 hxy, add_zero],
    by linarith [hw₁_nn e.1.1 e.1.2, singleEdgeWeight_self e.1.1 e.1.2], fun z ↦ ?_⟩
  have hdiff : (∑ x ∈ G.complexes, (w₁ x z + singleEdgeWeight e.1.1 e.1.2 x z)) -
      (∑ x ∈ G.complexes, (w₁ z x + singleEdgeWeight e.1.1 e.1.2 z x)) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hw₁_bal z, singleEdgeWeight_in_sub_out e.2 z]
  linarith

/-- Every weakly reversible reaction network admits a complex-balanced flux system (constructed by
summing unit-weight directed reaction cycles across all edges of `G`). -/
theorem IsWeaklyReversible.exists_isComplexBalanced {G : ReactionNetwork n}
    (hG : G.IsWeaklyReversible) :
    ∃ F : FluxSystem n, F.network = G ∧ F.IsComplexBalanced := by
  classical
  choose w hw_nn hw_supp hw_one hw_bal using exists_cycle_weight_of_mem_reactions hG
  let F : FluxSystem n :=
    { network := G
      flux := fun x y ↦ ∑ e : G.reactions, w e x y
      flux_pos := fun x y hxy ↦ by
        let e₀ : G.reactions := ⟨(x, y), hxy⟩
        have hle : w e₀ x y ≤ ∑ e : G.reactions, w e x y :=
          Finset.single_le_sum (fun e _ ↦ hw_nn e x y) (Finset.mem_univ e₀)
        linarith [hw_one e₀]
      flux_eq_zero_of_notMem := fun x y hxy ↦ Finset.sum_eq_zero fun e _ ↦ hw_supp e x y hxy }
  refine ⟨F, rfl, fun y₀ _ ↦ ?_⟩
  rw [FluxSystem.outFlux_def, FluxSystem.inFlux_def]; dsimp only [F]; rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun e _ ↦ hw_bal e y₀).trans Finset.sum_comm

/-- A reaction network is weakly reversible iff it admits a complex-balanced flux system. -/
theorem isWeaklyReversible_iff_exists_isComplexBalanced {G : ReactionNetwork n} :
    G.IsWeaklyReversible ↔ ∃ F : FluxSystem n, F.network = G ∧ F.IsComplexBalanced :=
  ⟨fun hG ↦ hG.exists_isComplexBalanced, fun ⟨_, hnet, hcb⟩ ↦ hnet ▸ hcb.isWeaklyReversible⟩

end FluxConverses

end ReactionNetwork

namespace FluxSystem

section FluxEquivalence
variable {n : ℕ}

/-- Two flux systems `F` and `F'` in `ℝⁿ` are flux equivalent if they have identical net outgoing
flux vectors at every complex in `F.network.complexes ∪ F'.network.complexes`. -/
@[expose] def FluxEquiv (F F' : FluxSystem n) : Prop :=
  ∀ y₀ : Fin n → ℝ,
    y₀ ∈ F.network.complexes ∨ y₀ ∈ F'.network.complexes →
      F.netFluxVector y₀ = F'.netFluxVector y₀
lemma fluxEquiv_def (F F' : FluxSystem n) :
    F.FluxEquiv F' =
      ∀ y₀ : Fin n → ℝ,
        y₀ ∈ F.network.complexes ∨ y₀ ∈ F'.network.complexes →
          F.netFluxVector y₀ = F'.netFluxVector y₀ := rfl

/-- Two flux systems are flux equivalent iff their net outgoing flux vectors agree everywhere on
`ℝⁿ`. -/
theorem fluxEquiv_iff_forall {F F' : FluxSystem n} :
    F.FluxEquiv F' ↔ ∀ y₀ : Fin n → ℝ, F.netFluxVector y₀ = F'.netFluxVector y₀ := by
  refine ⟨fun h y₀ ↦ ?_, fun h y₀ _ ↦ h y₀⟩
  by_cases hy : y₀ ∈ F.network.complexes
  · exact h y₀ (.inl hy)
  · by_cases hy' : y₀ ∈ F'.network.complexes
    · exact h y₀ (.inr hy')
    · rw [F.netFluxVector_eq_zero_of_not_mem_complexes hy,
        F'.netFluxVector_eq_zero_of_not_mem_complexes hy']

/-- Two flux systems are flux equivalent iff their net outgoing flux vectors agree on
`F.network.sourceComplexes ∪ F'.network.sourceComplexes`. -/
theorem fluxEquiv_iff_forall_sourceComplexes {F F' : FluxSystem n} :
    F.FluxEquiv F' ↔
      ∀ y₀ : Fin n → ℝ,
        y₀ ∈ F.network.sourceComplexes ∨ y₀ ∈ F'.network.sourceComplexes →
          F.netFluxVector y₀ = F'.netFluxVector y₀ := by
  rw [fluxEquiv_iff_forall]; refine ⟨fun h y₀ _ ↦ h y₀, fun h y₀ ↦ ?_⟩
  by_cases hy : y₀ ∈ F.network.sourceComplexes
  · exact h y₀ (.inl hy)
  · by_cases hy' : y₀ ∈ F'.network.sourceComplexes
    · exact h y₀ (.inr hy')
    · rw [F.netFluxVector_eq_zero_of_not_mem_sourceComplexes hy,
        F'.netFluxVector_eq_zero_of_not_mem_sourceComplexes hy']

/-- Flux equivalence is reflexive. -/
@[refl] theorem fluxEquiv_refl (F : FluxSystem n) : F.FluxEquiv F := fun _ _ ↦ rfl
/-- Flux equivalence is symmetric. -/
@[symm] theorem FluxEquiv.symm {F F' : FluxSystem n} (h : F.FluxEquiv F') : F'.FluxEquiv F :=
  fluxEquiv_iff_forall.mpr fun y₀ ↦ (fluxEquiv_iff_forall.mp h y₀).symm
/-- Flux equivalence is transitive. -/
@[trans] theorem FluxEquiv.trans {F₁ F₂ F₃ : FluxSystem n}
    (h₁₂ : F₁.FluxEquiv F₂) (h₂₃ : F₂.FluxEquiv F₃) : F₁.FluxEquiv F₃ :=
  fluxEquiv_iff_forall.mpr fun y₀ ↦
    (fluxEquiv_iff_forall.mp h₁₂ y₀).trans (fluxEquiv_iff_forall.mp h₂₃ y₀)
/-- `FluxSystem.FluxEquiv` is an equivalence relation on `FluxSystem n`. -/
theorem equivalence_fluxEquiv : Equivalence (FluxEquiv (n := n)) :=
  ⟨fluxEquiv_refl, FluxEquiv.symm, FluxEquiv.trans⟩

/-- Flux-equivalent flux systems have identical total stoichiometric flux sums. -/
theorem FluxEquiv.stoichiometricSum_eq {F F' : FluxSystem n} (h : F.FluxEquiv F') :
    F.stoichiometricSum = F'.stoichiometricSum := by
  classical
  let U := F.network.complexes ∪ F'.network.complexes
  have hF : F.stoichiometricSum = ∑ y₀ ∈ U, F.netFluxVector y₀ := by
    rw [F.stoichiometricSum_eq_sum_complexes]
    exact Finset.sum_subset Finset.subset_union_left fun _ _ hnot ↦
      F.netFluxVector_eq_zero_of_not_mem_complexes hnot
  have hF' : F'.stoichiometricSum = ∑ y₀ ∈ U, F'.netFluxVector y₀ := by
    rw [F'.stoichiometricSum_eq_sum_complexes]
    exact Finset.sum_subset Finset.subset_union_right fun _ _ hnot ↦
      F'.netFluxVector_eq_zero_of_not_mem_complexes hnot
  rw [hF, hF']; exact Finset.sum_congr rfl fun y₀ _ ↦ fluxEquiv_iff_forall.mp h y₀

/-- Flux equivalence preserves the steady-state flux condition. -/
theorem FluxEquiv.isSteadyStateFlux_iff {F F' : FluxSystem n} (h : F.FluxEquiv F') :
    F.IsSteadyStateFlux ↔ F'.IsSteadyStateFlux := by
  rw [FluxSystem.isSteadyStateFlux_iff, FluxSystem.isSteadyStateFlux_iff, h.stoichiometricSum_eq]

end FluxEquivalence

section VirtualSourcesAndPotentials
variable {n : ℕ}

/-- A complex `y₀` is a virtual source of `F` if `y₀ ∈ F.network.sourceComplexes` and
`F.netFluxVector y₀ = 0`. -/
@[expose] def IsVirtualSource (F : FluxSystem n) (y₀ : Fin n → ℝ) : Prop :=
  y₀ ∈ F.network.sourceComplexes ∧ F.netFluxVector y₀ = 0
lemma isVirtualSource_def (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.IsVirtualSource y₀ = (y₀ ∈ F.network.sourceComplexes ∧ F.netFluxVector y₀ = 0) := rfl
@[simp, grind =] theorem isVirtualSource_iff {F : FluxSystem n} {y₀ : Fin n → ℝ} :
    F.IsVirtualSource y₀ ↔ y₀ ∈ F.network.sourceComplexes ∧ F.netFluxVector y₀ = 0 := .rfl
/-- Every virtual source of `F` is a source complex of `F.network`. -/
theorem IsVirtualSource.mem_sourceComplexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) : y₀ ∈ F.network.sourceComplexes := h.1
/-- Every virtual source of `F` has zero net outgoing flux vector. -/
theorem IsVirtualSource.netFluxVector_eq_zero {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) : F.netFluxVector y₀ = 0 := h.2
/-- Every virtual source of `F` belongs to `F.network.complexes`. -/
theorem IsVirtualSource.mem_complexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) : y₀ ∈ F.network.complexes :=
  F.network.sourceComplexes_subset_complexes h.1
/-- Every virtual source of `F` has strictly positive total outgoing flux. -/
theorem IsVirtualSource.outFlux_pos {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) : 0 < F.outFlux y₀ :=
  F.outFlux_pos_iff_mem_sourceComplexes.mpr h.1

/-- Every virtual source `y₀` equals `∑_{y ∈ V_G} (F.flux y₀ y / F.outFlux y₀) • y`. -/
theorem IsVirtualSource.eq_sum_div_outFlux_smul {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) :
    y₀ = ∑ y ∈ F.network.complexes, (F.flux y₀ y / F.outFlux y₀) • y := by
  have hsum : ∑ y ∈ F.network.complexes, F.flux y₀ y • y = F.outFlux y₀ • y₀ :=
    sub_eq_zero.mp (F.netFluxVector_eq_sum_sub_outFlux_smul y₀ ▸ h.2)
  have hne : F.outFlux y₀ ≠ 0 := h.outFlux_pos.ne'
  calc
    y₀ = (F.outFlux y₀)⁻¹ • (F.outFlux y₀ • y₀) := by rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (F.outFlux y₀)⁻¹ • ∑ y ∈ F.network.complexes, F.flux y₀ y • y := by rw [← hsum]
    _ = ∑ y ∈ F.network.complexes, (F.flux y₀ y / F.outFlux y₀) • y := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← mul_smul, div_eq_mul_inv, mul_comm]

/-- Every virtual source `y₀` has at least two distinct target complexes `y₁ ≠ y₂`. -/
theorem IsVirtualSource.exists_two_distinct_targets {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) :
    ∃ y₁ y₂ : Fin n → ℝ,
      (y₀, y₁) ∈ F.network.reactions ∧ (y₀, y₂) ∈ F.network.reactions ∧ y₁ ≠ y₂ := by
  obtain ⟨y₁, hy₁⟩ := ReactionNetwork.mem_sourceComplexes.mp h.1
  by_contra hnot
  have huniq : ∀ y ∈ F.network.complexes, y ≠ y₁ → F.flux y₀ y = 0 := fun y _ hne ↦
    F.flux_eq_zero_of_notMem fun hy ↦ hnot ⟨y₁, y, hy₁, hy, hne.symm⟩
  have hsingle : F.netFluxVector y₀ = F.flux y₀ y₁ • (y₁ - y₀) := by
    rw [netFluxVector_def]
    refine Finset.sum_eq_single y₁ (fun y hy hne ↦ ?_) (fun hnotmem ↦ ?_)
    · rw [huniq y hy hne, zero_smul]
    · exact (hnotmem (F.network.snd_mem_complexes hy₁)).elim
  rcases smul_eq_zero.mp (hsingle ▸ h.2) with hflux | hvec
  · exact (F.flux_pos hy₁).ne' hflux
  · exact F.network.ne_of_mem_reactions hy₁ (sub_eq_zero.mp hvec).symm

/-- Every virtual source `y₀` lies in the relative interior (`intrinsicInterior ℝ`) of the convex
hull of its target complexes `{y ∈ ℝⁿ | (y₀, y) ∈ F.network.reactions}`. -/
theorem IsVirtualSource.mem_intrinsicInterior_convexHull_targets {F : FluxSystem n}
    {y₀ : Fin n → ℝ} (h : F.IsVirtualSource y₀) :
    y₀ ∈ intrinsicInterior ℝ (convexHull ℝ {y : Fin n → ℝ | (y₀, y) ∈ F.network.reactions}) := by
  classical
  let T : Finset (Fin n → ℝ) := F.network.complexes.filter fun y ↦ (y₀, y) ∈ F.network.reactions
  have hT_set : (T : Set (Fin n → ℝ)) = {y : Fin n → ℝ | (y₀, y) ∈ F.network.reactions} := by
    ext y; simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, T]
    exact ⟨fun hy ↦ hy.2, fun hy ↦ ⟨F.network.snd_mem_complexes hy, hy⟩⟩
  rw [← hT_set]
  obtain ⟨y₁, hy₁⟩ := ReactionNetwork.mem_sourceComplexes.mp h.1
  have hy₁_T : y₁ ∈ T := Finset.mem_filter.mpr ⟨F.network.snd_mem_complexes hy₁, hy₁⟩
  have hT_ne : T.Nonempty := ⟨y₁, hy₁_T⟩
  have hC_ne : (convexHull ℝ (T : Set (Fin n → ℝ))).Nonempty :=
    ⟨y₁, subset_convexHull ℝ _ (Finset.mem_coe.mpr hy₁_T)⟩
  obtain ⟨p, hp⟩ := hC_ne.intrinsicInterior (convex_convexHull ℝ (T : Set (Fin n → ℝ)))
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := Finset.mem_convexHull'.mp (intrinsicInterior_subset hp)
  let w : (Fin n → ℝ) → ℝ := fun y ↦ F.flux y₀ y / F.outFlux y₀
  have hw_pos : ∀ y ∈ T, 0 < w y := fun y hy ↦
    div_pos (F.flux_pos (Finset.mem_filter.mp hy).2) h.outFlux_pos
  have hw_sum : ∑ y ∈ T, w y = 1 := by
    have hsub_sum : ∑ y ∈ T, F.flux y₀ y = F.outFlux y₀ := by
      rw [outFlux_def]; refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
      exact F.flux_eq_zero_of_notMem fun hy' ↦ hnot (Finset.mem_filter.mpr ⟨hy, hy'⟩)
    simp_rw [w, div_eq_mul_inv, ← Finset.sum_mul, hsub_sum, mul_inv_cancel₀ h.outFlux_pos.ne']
  have hw_eq : ∑ y ∈ T, w y • y = y₀ := by
    rw [h.eq_sum_div_outFlux_smul]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
    have hz : F.flux y₀ y = 0 :=
      F.flux_eq_zero_of_notMem fun hy' ↦ hnot (Finset.mem_filter.mpr ⟨hy, hy'⟩)
    simp [w, hz]
  let ε : ℝ := min (1 / 2) (T.inf' hT_ne w)
  have hε_pos : 0 < ε := lt_min (by norm_num) ((Finset.lt_inf'_iff hT_ne).mpr hw_pos)
  have h1ε_pos : 0 < 1 - ε := by have := min_le_left (1 / 2) (T.inf' hT_ne w); linarith
  let β : (Fin n → ℝ) → ℝ := fun y ↦ (w y - ε * α y) / (1 - ε)
  have hβ_nn : ∀ y ∈ T, 0 ≤ β y := fun y hy ↦ by
    have hα_le : α y ≤ 1 := hα_sum ▸ Finset.single_le_sum (fun z hz ↦ hα_nn z hz) hy
    have hε_le_w : ε ≤ w y := (min_le_right _ _).trans (T.inf'_le w hy)
    exact div_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right hε_pos.le hα_le).trans hε_le_w))
      h1ε_pos.le
  have hβ_sum : ∑ y ∈ T, β y = 1 := by
    simp_rw [β, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hw_sum, hα_sum, mul_one]
    exact mul_inv_cancel₀ h1ε_pos.ne'
  let q : Fin n → ℝ := ∑ y ∈ T, β y • y
  have hq_mem : q ∈ convexHull ℝ (T : Set (Fin n → ℝ)) :=
    Finset.mem_convexHull'.mpr ⟨β, hβ_nn, hβ_sum, rfl⟩
  have hseg : y₀ ∈ openSegment ℝ p q := by
    refine ⟨ε, 1 - ε, hε_pos, h1ε_pos, add_sub_cancel ε 1, ?_⟩
    rw [← hα_eq, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← hw_eq]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]; congr 1
    dsimp only [β]; rw [mul_div_cancel₀ _ h1ε_pos.ne']; ring
  exact
    (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hp (subset_intrinsicClosure hq_mem) hseg

/-- Every virtual source `y₀` lies in `convexHull ℝ {y ∈ ℝⁿ | (y₀, y) ∈ F.network.reactions}`. -/
theorem IsVirtualSource.mem_convexHull_targets {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) :
    y₀ ∈ convexHull ℝ {y : Fin n → ℝ | (y₀, y) ∈ F.network.reactions} :=
  intrinsicInterior_subset h.mem_intrinsicInterior_convexHull_targets

/-- For any virtual source `y₀` and `z ∈ ℝⁿ`, `y₀ - z` lies in the real span of
`{y - z | (y₀, y) ∈ F.network.reactions}`. -/
theorem IsVirtualSource.sub_mem_span_targets_sub {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (h : F.IsVirtualSource y₀) (z : Fin n → ℝ) :
    y₀ - z ∈ Submodule.span ℝ {v : Fin n → ℝ | ∃ y, (y₀, y) ∈ F.network.reactions ∧ y - z = v} := by
  have hsum_one : ∑ y ∈ F.network.complexes, F.flux y₀ y / F.outFlux y₀ = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← outFlux_def]
    exact mul_inv_cancel₀ h.outFlux_pos.ne'
  have hexp : y₀ - z = ∑ y ∈ F.network.complexes, (F.flux y₀ y / F.outFlux y₀) • (y - z) := by
    nth_rw 1 [h.eq_sum_div_outFlux_smul]; nth_rw 1 [← one_smul ℝ z, ← hsum_one, Finset.sum_smul]
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
  rw [hexp]; refine Submodule.sum_mem _ fun y _ ↦ ?_
  by_cases hy : (y₀, y) ∈ F.network.reactions
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  · rw [F.flux_eq_zero_of_notMem hy, zero_div, zero_smul]; exact Submodule.zero_mem _

/-- The scalar vertex potential `P_{(G, J)}(y₀) = inFlux(y₀) - outFlux(y₀)` at `y₀ ∈ ℝⁿ`. -/
@[expose] def potential (F : FluxSystem n) (y₀ : Fin n → ℝ) : ℝ := F.inFlux y₀ - F.outFlux y₀
lemma potential_def (F : FluxSystem n) (y₀ : Fin n → ℝ) :
    F.potential y₀ = F.inFlux y₀ - F.outFlux y₀ := rfl
/-- Outside `F.network.complexes`, the vertex potential `F.potential y₀` vanishes. -/
theorem potential_eq_zero_of_not_mem_complexes {F : FluxSystem n} {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∉ F.network.complexes) : F.potential y₀ = 0 := by
  rw [potential_def, F.inFlux_eq_zero_of_not_mem_complexes hy₀,
    F.outFlux_eq_zero_of_not_mem_complexes hy₀, sub_self]
/-- The sum of vertex potentials over all complexes in `F.network` is zero. -/
theorem sum_potential_eq_zero (F : FluxSystem n) :
    ∑ y₀ ∈ F.network.complexes, F.potential y₀ = 0 := by
  simp_rw [potential_def]; rw [Finset.sum_sub_distrib, F.sum_outFlux_eq_sum_inFlux, sub_self]
/-- The total stoichiometric flux sum equals `∑_{y₀ ∈ V_G} F.potential y₀ • y₀`. -/
theorem stoichiometricSum_eq_sum_potential_smul (F : FluxSystem n) :
    F.stoichiometricSum = ∑ y₀ ∈ F.network.complexes, F.potential y₀ • y₀ :=
  F.stoichiometricSum_eq_sum_inFlux_sub_outFlux_smul
/-- `F` is complex-balanced iff `F.potential y₀ = 0` for all `y₀ ∈ F.network.complexes`. -/
theorem isComplexBalanced_iff_forall_complexes_potential_eq_zero {F : FluxSystem n} :
    F.IsComplexBalanced ↔ ∀ y₀ ∈ F.network.complexes, F.potential y₀ = 0 := by
  rw [isComplexBalanced_def]; refine forall₂_congr fun y₀ _ ↦ ?_
  rw [potential_def, sub_eq_zero, eq_comm]
/-- `F` is complex-balanced iff `F.potential y₀ = 0` everywhere on `ℝⁿ`. -/
theorem isComplexBalanced_iff_forall_potential_eq_zero {F : FluxSystem n} :
    F.IsComplexBalanced ↔ ∀ y₀ : Fin n → ℝ, F.potential y₀ = 0 := by
  rw [isComplexBalanced_iff_forall]; refine forall_congr' fun y₀ ↦ ?_
  rw [potential_def, sub_eq_zero, eq_comm]

/-- Source-complex balance criterion: `F` is complex-balanced iff `F.potential y = 0` for every
source complex `y ∈ F.network.sourceComplexes`. -/
theorem isComplexBalanced_iff_forall_sourceComplexes_potential_eq_zero {F : FluxSystem n} :
    F.IsComplexBalanced ↔ ∀ y ∈ F.network.sourceComplexes, F.potential y = 0 := by
  classical
  rw [isComplexBalanced_iff_forall_complexes_potential_eq_zero]
  refine ⟨fun h y hy ↦ h y (F.network.sourceComplexes_subset_complexes hy), fun h y hy ↦ ?_⟩
  by_cases hsrc : y ∈ F.network.sourceComplexes
  · exact h y hsrc
  · have hsub := F.network.sourceComplexes_subset_complexes
    have hsdiff : ∑ z ∈ F.network.complexes \ F.network.sourceComplexes, F.potential z = 0 := by
      rw [Finset.sum_sdiff_eq_sub hsub, F.sum_potential_eq_zero, Finset.sum_eq_zero h, sub_self]
    have hnn : ∀ z ∈ F.network.complexes \ F.network.sourceComplexes, 0 ≤ F.potential z := by
      intro z hz
      rw [potential_def, F.outFlux_eq_zero_of_not_mem_sourceComplexes (Finset.mem_sdiff.mp hz).2,
        sub_zero]
      exact F.inFlux_nonneg z
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsdiff y (Finset.mem_sdiff.mpr ⟨hy, hsrc⟩)

end VirtualSourcesAndPotentials

section Examples

/-- The 4-complex, 6-reaction planar reaction network on `0 = (0, 0)`, `Y = (0, 1)`,
`X + Y = (1, 1)`, and `2X = (2, 0)` with reactions `0 ↔ Y`, `Y → X + Y → 0`, and `X + Y ↔ 2X`. -/
@[expose] noncomputable def planarFigureNetwork : ReactionNetwork 2 := by
  classical exact
    { complexes := {![0, 0], ![0, 1], ![1, 1], ![2, 0]}
      reactions := {(![0, 0], ![0, 1]), (![0, 1], ![0, 0]), (![0, 1], ![1, 1]),
        (![1, 1], ![0, 0]), (![1, 1], ![2, 0]), (![2, 0], ![1, 1])}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
          norm_num at h }

/-- The complex-balanced planar flux system on `planarFigureNetwork` with edge fluxes `3, 1, 2, 2,
5, 5`. -/
@[expose] noncomputable def planarFigureFluxSystem : FluxSystem 2 := by
  classical exact
    { network := planarFigureNetwork
      flux := fun y y' ↦
        if y = ![0, 0] ∧ y' = ![0, 1] then 3
        else if y = ![0, 1] ∧ y' = ![0, 0] then 1
        else if y = ![0, 1] ∧ y' = ![1, 1] then 2
        else if y = ![1, 1] ∧ y' = ![0, 0] then 2
        else if y = ![1, 1] ∧ y' = ![2, 0] then 5
        else if y = ![2, 0] ∧ y' = ![1, 1] then 5
        else 0
      flux_pos := fun _ _ h ↦ by
        unfold planarFigureNetwork at h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
        rcases h with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          norm_num
      flux_eq_zero_of_notMem := fun _ _ h ↦ by
        unfold planarFigureNetwork at h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at h
        rcases h with ⟨h1, h2, h3, h4, h5, h6⟩; simp [h1, h2, h3, h4, h5, h6] }

/-- The planar benchmark `planarFigureFluxSystem` is complex-balanced. -/
theorem isComplexBalanced_planarFigureFluxSystem : planarFigureFluxSystem.IsComplexBalanced := by
  classical
  intro y₀ hy₀
  have hset : planarFigureFluxSystem.network.complexes = {![0, 0], ![0, 1], ![1, 1], ![2, 0]} := rfl
  rw [outFlux_def, inFlux_def, hset]
  rw [hset, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy₀
  rcases hy₀ with rfl | rfl | rfl | rfl <;>
    · repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
      rw [Finset.sum_singleton]; norm_num [planarFigureFluxSystem]

/-- The planar benchmark `planarFigureFluxSystem` is not detailed-balanced. -/
theorem not_isDetailedBalanced_planarFigureFluxSystem :
    ¬ planarFigureFluxSystem.IsDetailedBalanced := by
  intro h
  have hmem : ((![0, 0] : Fin 2 → ℝ), ![0, 1]) ∈ planarFigureFluxSystem.network.reactions := by
    classical simp [planarFigureFluxSystem, planarFigureNetwork]
  have heq := h hmem; classical norm_num [planarFigureFluxSystem] at heq

/-- The 5-complex, 3-reaction planar network on `2X = (2, 0)`, `X + Y = (1, 1)`, `0 = (0, 0)`,
`Y = (0, 1)`, and `2Y = (0, 2)` with reactions `2X → X + Y` and `0 ← Y → 2Y`. -/
@[expose] noncomputable def virtualSourcePlanarNetwork : ReactionNetwork 2 := by
  classical exact
    { complexes := {![2, 0], ![1, 1], ![0, 0], ![0, 1], ![0, 2]}
      reactions := {(![2, 0], ![1, 1]), (![0, 1], ![0, 0]), (![0, 1], ![0, 2])}
      reactions_subset := fun _ he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> simp
      loopless := fun _ hy ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hy
        rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> norm_num at h }

/-- Unit-flux system on `virtualSourcePlanarNetwork` realizing `Y = (0, 1)` as a virtual source. -/
@[expose] noncomputable def virtualSourcePlanarFluxSystem : FluxSystem 2 :=
  ofEdgeFluxes virtualSourcePlanarNetwork fun _ ↦ ⟨1, zero_lt_one⟩

/-- In `virtualSourcePlanarFluxSystem`, the complex `Y = (0, 1)` is a virtual source. -/
theorem isVirtualSource_virtualSourcePlanarFluxSystem :
    virtualSourcePlanarFluxSystem.IsVirtualSource ![0, 1] := by
  classical
  have hmem : ((![0, 1] : Fin 2 → ℝ), ![0, 0]) ∈
      virtualSourcePlanarFluxSystem.network.reactions := by
    simp [virtualSourcePlanarFluxSystem, virtualSourcePlanarNetwork]
  refine ⟨ReactionNetwork.mem_sourceComplexes.mpr ⟨![0, 0], hmem⟩, ?_⟩
  have hset : virtualSourcePlanarFluxSystem.network.complexes =
      {![2, 0], ![1, 1], ![0, 0], ![0, 1], ![0, 2]} := rfl
  ext i; rw [netFluxVector_def, hset]
  simp_rw [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply]
  repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])]
  rw [Finset.sum_singleton]
  fin_cases i <;> norm_num [virtualSourcePlanarFluxSystem, ofEdgeFluxes, virtualSourcePlanarNetwork]

/-- In `virtualSourcePlanarFluxSystem`, the source complex `2X = (2, 0)` is not a virtual source. -/
theorem not_isVirtualSource_twoX_virtualSourcePlanarFluxSystem :
    ¬ virtualSourcePlanarFluxSystem.IsVirtualSource ![2, 0] := by
  classical
  intro h
  have h0 : virtualSourcePlanarFluxSystem.netFluxVector ![2, 0] 0 = 0 := congrFun h.2 0
  have hset : virtualSourcePlanarFluxSystem.network.complexes =
      {![2, 0], ![1, 1], ![0, 0], ![0, 1], ![0, 2]} := rfl
  rw [netFluxVector_def, hset] at h0
  simp_rw [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0
  repeat rw [Finset.sum_insert (by norm_num [Finset.mem_insert, Finset.mem_singleton])] at h0
  rw [Finset.sum_singleton] at h0
  norm_num [virtualSourcePlanarFluxSystem, ofEdgeFluxes, virtualSourcePlanarNetwork] at h0

end Examples

end FluxSystem

end Papers.arxiv_1812_06214
