module

/- Source paper attribution (adapted work):
Title: Spectral bounds for non-uniform hypergraphs using weighted clique expansion
Authors: Ashwin Guha, Ambedkar Dukkipati
Source: https://arxiv.org/abs/1808.04553 (arXiv:1808.04553v1, 2018-08-14)
Copyright: Copyright © 2018 Ashwin Guha and Ambedkar Dukkipati
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty: Provided without warranties (see CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Papers.arxiv_1808_04553.Defs

/-!
# Weighted Clique Laplacian Spectrum and Spectral Connectivity Equivalence

This module formalizes the sorted Laplacian spectrum (`cliqueLapEigenvalues`,
`cliqueLapMaxEigenvalue`, `cliqueLapSecondEigenvalue`), nonnegativity, zero ground-state
eigenvalue, Rayleigh upper bound, and spectral connectivity equivalence (`λ_2 > 0 ↔ H.IsConnected`)
from Section 1 of Guha and Dukkipati (`arXiv:1808.04553v1`).

## Main declarations

- **Laplacian spectrum**: `cliqueLapEigenvalues`, `cliqueLapEigenvalues_def`,
  `cliqueLapMaxEigenvalue`, `cliqueLapMaxEigenvalue_def`, `cliqueLapSecondEigenvalue`,
  `cliqueLapSecondEigenvalue_def`, `cliqueLapMaxEigenvalue_eq_largestEigenvalue`,
  `cliqueLapSecondEigenvalue_eq_secondSmallestEigenvalue`, `cliqueLapEigenvalues_mono`,
  `cliqueLapEigenvalues_nonneg`, `cliqueLapEigenvalues_zero`, `cliqueLapMaxEigenvalue_nonneg`,
  `cliqueLapSecondEigenvalue_nonneg`, `cliqueLapSecondEigenvalue_le_cliqueLapMaxEigenvalue`,
  `le_cliqueLapMaxEigenvalue_of_eigenvector`, `dotProduct_cliqueLapMatrix_mulVec_le_maxEigenvalue`.
- **Connectivity equivalences**: `isConnected_iff_primalGraph_connected`,
  `isConnected_iff_isStronglyConnected_cliqueAdjMatrix`,
  `finrank_ker_cliqueLapMatrix_eq_one_iff`, `cliqueLapSecondEigenvalue_pos_iff_isConnected`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 1 (line 95):
  `cliqueLapEigenvalues`, `cliqueLapEigenvalues_nonneg`, `cliqueLapEigenvalues_zero`,
  `cliqueLapSecondEigenvalue_pos_iff_isConnected`.

## Implementation notes

- **Connectivity domain guards**: the spectral connectivity equivalences require `V(H) = Set.univ`
  (so no vertices outside `V(H)` appear as isolated rows of the Laplacian), `Nonempty V` for
  `isConnected_iff_isStronglyConnected_cliqueAdjMatrix`, and `2 ≤ Fintype.card V` for
  `cliqueLapSecondEigenvalue_pos_iff_isConnected` (since a `1`-vertex hypergraph is connected but
  has no second eigenvalue).
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

/-! ### 1. Laplacian Spectrum -/

section CliqueLapEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ascending eigenvalues `λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}` of `cliqueLapMatrix H ℝ`, indexed
by `Fin (Fintype.card V)`. -/
noncomputable def cliqueLapEigenvalues (H : Hypergraph V) : Fin (Fintype.card V) → ℝ :=
  (isHermitian_cliqueLapMatrix H ℝ).eigenvaluesInc

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueLapEigenvalues`. -/
lemma cliqueLapEigenvalues_def (H : Hypergraph V) :
    cliqueLapEigenvalues H = (isHermitian_cliqueLapMatrix H ℝ).eigenvaluesInc := rfl

/-- The largest eigenvalue of `cliqueLapMatrix H ℝ` (`0` when `V` is empty). -/
noncomputable def cliqueLapMaxEigenvalue (H : Hypergraph V) : ℝ :=
  if h : 0 < Fintype.card V then
    cliqueLapEigenvalues H ⟨Fintype.card V - 1, Nat.sub_lt h zero_lt_one⟩
  else 0

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueLapMaxEigenvalue`. -/
lemma cliqueLapMaxEigenvalue_def (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H =
      if h : 0 < Fintype.card V then
        cliqueLapEigenvalues H ⟨Fintype.card V - 1, Nat.sub_lt h zero_lt_one⟩
      else 0 := rfl

/-- The second smallest eigenvalue of `cliqueLapMatrix H ℝ` (`0` when `Fintype.card V < 2`). -/
noncomputable def cliqueLapSecondEigenvalue (H : Hypergraph V) : ℝ :=
  if h : 2 ≤ Fintype.card V then cliqueLapEigenvalues H ⟨1, by omega⟩ else 0

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueLapSecondEigenvalue`. -/
lemma cliqueLapSecondEigenvalue_def (H : Hypergraph V) :
    cliqueLapSecondEigenvalue H =
      if h : 2 ≤ Fintype.card V then cliqueLapEigenvalues H ⟨1, by omega⟩ else 0 := rfl

/-- On a nonempty vertex type, `cliqueLapMaxEigenvalue H` equals `Matrix.largestEigenvalue` of
`cliqueLapMatrix H ℝ`. -/
theorem cliqueLapMaxEigenvalue_eq_largestEigenvalue [Nonempty V] (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H = Matrix.largestEigenvalue (isHermitian_cliqueLapMatrix H ℝ) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [cliqueLapMaxEigenvalue_def, dite_eq_left hpos, cliqueLapEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.largestEigenvalue_def]
  congr 1; ext; simp; omega

/-- When `2 ≤ Fintype.card V`, `cliqueLapSecondEigenvalue H` equals
`Matrix.secondSmallestEigenvalue` of `cliqueLapMatrix H ℝ`. -/
theorem cliqueLapSecondEigenvalue_eq_secondSmallestEigenvalue (H : Hypergraph V)
    (hcard : 2 ≤ Fintype.card V) :
    cliqueLapSecondEigenvalue H =
      Matrix.secondSmallestEigenvalue (isHermitian_cliqueLapMatrix H ℝ) hcard := by
  rw [cliqueLapSecondEigenvalue_def, dite_eq_left hcard, cliqueLapEigenvalues_def,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.secondSmallestEigenvalue_def]
  congr 1

/-- The ascending Laplacian eigenvalues `cliqueLapEigenvalues H` are monotone. -/
theorem cliqueLapEigenvalues_mono (H : Hypergraph V) : Monotone (cliqueLapEigenvalues H) :=
  (isHermitian_cliqueLapMatrix H ℝ).eigenvaluesInc_mono

/-- Every Laplacian eigenvalue of `cliqueLapMatrix H ℝ` is nonnegative. -/
theorem cliqueLapEigenvalues_nonneg (H : Hypergraph V) (i : Fin (Fintype.card V)) :
    0 ≤ cliqueLapEigenvalues H i :=
  (posSemidef_cliqueLapMatrix H).eigenvaluesInc_nonneg i

/-- On a nonempty finite vertex type, the smallest eigenvalue of `cliqueLapMatrix H ℝ` is `0`. -/
theorem cliqueLapEigenvalues_zero [Nonempty V] (H : Hypergraph V) :
    cliqueLapEigenvalues H ⟨0, Fintype.card_pos⟩ = 0 := by
  let hL := isHermitian_cliqueLapMatrix H ℝ
  have h0_mem : (0 : ℝ) ∈ Set.range hL.eigenvalues := by
    rw [← hL.spectrum_real_eq_range_eigenvalues, ← Matrix.spectrum_toLin']
    apply Module.End.HasEigenvalue.mem_spectrum
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := 1) ⟨?_, by simp⟩
    rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply, zero_smul]
    exact cliqueLapMatrix_mulVec_one H ℝ
  obtain ⟨v, hv⟩ := h0_mem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hle : cliqueLapEigenvalues H ⟨0, Fintype.card_pos⟩ ≤ hL.eigenvalues₀ j := by
    rw [cliqueLapEigenvalues_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact hL.eigenvalues₀_antitone (by simp only [Fin.le_def, Fin.val_rev]; omega)
  have hj : hL.eigenvalues₀ j = 0 := by simpa [j, Matrix.IsHermitian.eigenvalues] using hv
  exact le_antisymm (hle.trans_eq hj) (cliqueLapEigenvalues_nonneg H ⟨0, Fintype.card_pos⟩)

/-- `cliqueLapMaxEigenvalue H` is always nonnegative. -/
theorem cliqueLapMaxEigenvalue_nonneg (H : Hypergraph V) : 0 ≤ cliqueLapMaxEigenvalue H := by
  rw [cliqueLapMaxEigenvalue_def]
  split_ifs
  · exact cliqueLapEigenvalues_nonneg H _
  · exact le_rfl

/-- `cliqueLapSecondEigenvalue H` is always nonnegative. -/
theorem cliqueLapSecondEigenvalue_nonneg (H : Hypergraph V) :
    0 ≤ cliqueLapSecondEigenvalue H := by
  rw [cliqueLapSecondEigenvalue_def]
  split_ifs
  · exact cliqueLapEigenvalues_nonneg H _
  · exact le_rfl

/-- `cliqueLapSecondEigenvalue H ≤ cliqueLapMaxEigenvalue H` holds unconditionally. -/
theorem cliqueLapSecondEigenvalue_le_cliqueLapMaxEigenvalue (H : Hypergraph V) :
    cliqueLapSecondEigenvalue H ≤ cliqueLapMaxEigenvalue H := by
  by_cases hcard : 2 ≤ Fintype.card V
  · have hpos : 0 < Fintype.card V := by omega
    rw [cliqueLapSecondEigenvalue_def, dite_eq_left hcard,
      cliqueLapMaxEigenvalue_def, dite_eq_left hpos]
    exact cliqueLapEigenvalues_mono H (by simp only [Fin.le_def]; omega)
  · rw [cliqueLapSecondEigenvalue_def, dite_eq_right hcard]
    exact cliqueLapMaxEigenvalue_nonneg H

/-- Any eigenvalue `μ` of `cliqueLapMatrix H ℝ` with a nonzero eigenvector satisfies
`μ ≤ cliqueLapMaxEigenvalue H`. -/
theorem le_cliqueLapMaxEigenvalue_of_eigenvector (H : Hypergraph V) {u : V → ℝ} {μ : ℝ}
    (hu : u ≠ 0) (heig : cliqueLapMatrix H ℝ *ᵥ u = μ • u) :
    μ ≤ cliqueLapMaxEigenvalue H := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu
  have hne : Nonempty V := ⟨v₀⟩
  have hu_dot : u ⬝ᵥ u ≠ 0 := by
    intro h0
    have hpos : 0 < ∑ v : V, u v ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
    simp only [dotProduct] at h0
    simp only [sq] at hpos
    linarith
  have hray : Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) u = μ := by
    rw [Matrix.rayleighQuotient_def, heig, dotProduct_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hu_dot]
  have hle := (isHermitian_cliqueLapMatrix H ℝ).rayleighQuotient_le_eigenvaluesInc_last hu
  rw [hray] at hle
  rwa [cliqueLapMaxEigenvalue_def, dite_eq_left Fintype.card_pos]

/-- Rayleigh upper bound for `cliqueLapMatrix H ℝ`:
`x ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ x) ≤ cliqueLapMaxEigenvalue H * (x ⬝ᵥ x)`. -/
theorem dotProduct_cliqueLapMatrix_mulVec_le_maxEigenvalue (H : Hypergraph V) (x : V → ℝ) :
    x ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ x) ≤ cliqueLapMaxEigenvalue H * (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨v₀, _⟩ := Function.ne_iff.mp hx
    have hne : Nonempty V := ⟨v₀⟩
    have hle := (isHermitian_cliqueLapMatrix H ℝ).rayleighQuotient_le_eigenvaluesInc_last hx
    rw [Matrix.rayleighQuotient_le_iff hx] at hle
    rwa [cliqueLapMaxEigenvalue_def, dite_eq_left Fintype.card_pos]

end CliqueLapEigenvalues

/-! ### 2. Connectivity Equivalences -/

section ConnectivityEquivalence

variable {V : Type*}

/-- When `V(H) = Set.univ`, hypergraph connectedness of `H` is equivalent to connectedness of its
primal graph `H.primalGraph`. -/
theorem isConnected_iff_primalGraph_connected {H : Hypergraph V} (hV : V(H) = Set.univ) :
    H.IsConnected ↔ H.primalGraph.Connected := by
  rw [isConnected_def, SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hne, hreach⟩
    rw [hV] at hne
    obtain ⟨v₀, -⟩ := hne
    refine ⟨fun u v ↦ ?_, ⟨v₀⟩⟩
    obtain ⟨_, _, hr⟩ := H.vertReachable_iff_primalGraph_induce_reachable.mp
      (hreach (by simp [hV]) (by simp [hV]))
    exact hr.map (SimpleGraph.Embedding.induce V(H)).toHom
  · rintro ⟨hpre, hneV⟩
    refine ⟨by rw [hV]; exact Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
    rw [H.vertReachable_iff_primalGraph_induce_reachable]
    refine ⟨by simp [hV], by simp [hV], ?_⟩
    obtain ⟨w⟩ := hpre u v
    let f : H.primalGraph →g H.primalGraph.induce V(H) :=
      { toFun := fun x ↦ ⟨x, by simp [hV]⟩
        map_rel' := fun h ↦ SimpleGraph.induce_adj.mpr h }
    exact ⟨w.map f⟩

private lemma supportDigraph_toSimpleGraphInclusive_cliqueAdjMatrix [Fintype V]
    (H : Hypergraph V) :
    (cliqueAdjMatrix H ℝ).supportDigraph.toSimpleGraphInclusive = H.primalGraph := by
  ext i j
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
    Matrix.supportDigraph_adj, cliqueAdjMatrix_pos_iff_primalGraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun hji ↦ hji.symm), fun h ↦ ⟨h.ne, Or.inl h⟩⟩

/-- When `V(H) = Set.univ` on a nonempty finite vertex type, hypergraph connectedness is
equivalent to strong connectivity of `cliqueAdjMatrix H ℝ`. -/
theorem isConnected_iff_isStronglyConnected_cliqueAdjMatrix [Fintype V] [Nonempty V]
    {H : Hypergraph V} (hV : V(H) = Set.univ) :
    H.IsConnected ↔ (cliqueAdjMatrix H ℝ).IsStronglyConnected := by
  rw [isConnected_iff_primalGraph_connected hV, SimpleGraph.connected_iff,
    (isSymm_cliqueAdjMatrix H ℝ).isStronglyConnected_iff_preconnected,
    supportDigraph_toSimpleGraphInclusive_cliqueAdjMatrix]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ‹Nonempty V›⟩⟩

private lemma two_le_finrank_ker_of_not_isConnected [Fintype V] [DecidableEq V] [Nonempty V]
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hnc : ¬ H.IsConnected) :
    2 ≤ Module.finrank ℝ (LinearMap.ker (cliqueLapMatrix H ℝ).toLin') := by
  classical
  rw [isConnected_iff_primalGraph_connected hV] at hnc
  have hnotpre : ¬ H.primalGraph.Preconnected := fun hp ↦ hnc ⟨hp⟩
  obtain ⟨u, v, huv⟩ : ∃ u v : V, ¬ H.primalGraph.Reachable u v := by
    by_contra! hall; exact hnotpre hall
  let S : Finset V := Finset.univ.filter fun w ↦ H.primalGraph.Reachable u w
  have huS : u ∈ S := by simp [S]
  have hvS : v ∉ S := by simp [S, huv]
  let x₁ : V → ℝ := fun w ↦ if w ∈ S then 1 else 0
  let x₂ : V → ℝ := fun w ↦ if w ∈ S then 0 else 1
  have hker_of : ∀ (x : V → ℝ), (∀ i j : V, (i ∈ S ↔ j ∈ S) → x i = x j) →
      cliqueLapMatrix H ℝ *ᵥ x = 0 := fun x hx ↦ by
    ext i
    rw [cliqueLapMatrix_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hA : cliqueAdjMatrix H ℝ i j = 0
    · simp [hA]
    · have hadj : H.primalGraph.Adj i j := by
        rw [← cliqueAdjMatrix_pos_iff_primalGraph_adj]
        exact lt_of_le_of_ne (cliqueAdjMatrix_nonneg H i j) (Ne.symm hA)
      have hiff : i ∈ S ↔ j ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
      rw [hx i j hiff, sub_self, mul_zero]
  have hx₁_ker : x₁ ∈ LinearMap.ker (cliqueLapMatrix H ℝ).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hker_of x₁ fun i j h ↦ by simp [x₁, h]
  have hx₂_ker : x₂ ∈ LinearMap.ker (cliqueLapMatrix H ℝ).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact hker_of x₂ fun i j h ↦ by simp [x₂, h]
  let k₁ : LinearMap.ker (cliqueLapMatrix H ℝ).toLin' := ⟨x₁, hx₁_ker⟩
  let k₂ : LinearMap.ker (cliqueLapMatrix H ℝ).toLin' := ⟨x₂, hx₂_ker⟩
  have hli : LinearIndependent ℝ ![k₁, k₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : ∑ j, c j • ![x₁, x₂] j = 0 := by
      have hmap := congrArg (LinearMap.ker (cliqueLapMatrix H ℝ).toLin').subtype hc
      rw [map_sum, map_zero, Fin.sum_univ_two] at hmap
      rw [Fin.sum_univ_two]
      simpa [k₁, k₂] using hmap
    rw [Fin.sum_univ_two] at h0
    have h0u := congrFun h0 u
    have h0v := congrFun h0 v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, x₁, x₂, huS, hvS, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h0u h0v
    fin_cases i
    · exact h0u
    · exact h0v
  simpa using hli.fintype_card_le_finrank

/-- When `V(H) = Set.univ` on a finite vertex type, the nullity of `cliqueLapMatrix H ℝ` equals
`1` if and only if `H` is connected. -/
theorem finrank_ker_cliqueLapMatrix_eq_one_iff [Fintype V] [DecidableEq V] {H : Hypergraph V}
    (hV : V(H) = Set.univ) :
    Module.finrank ℝ (LinearMap.ker (cliqueLapMatrix H ℝ).toLin') = 1 ↔ H.IsConnected := by
  by_cases hne : Nonempty V
  · constructor
    · intro hdim
      by_contra hnc
      have h2 := two_le_finrank_ker_of_not_isConnected hV hnc
      omega
    · intro hconn
      rw [isConnected_iff_isStronglyConnected_cliqueAdjMatrix hV] at hconn
      rw [cliqueLapMatrix_def]
      exact Matrix.finrank_ker_toLin'_outLaplacian_eq_one (cliqueAdjMatrix_nonneg H) hconn
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have h0 : Module.finrank ℝ (LinearMap.ker (cliqueLapMatrix H ℝ).toLin') = 0 :=
      Module.finrank_zero_of_subsingleton
    have hnc : ¬ H.IsConnected := fun h ↦ by
      obtain ⟨v, _⟩ := h.1
      exact IsEmpty.false v
    simp [h0, hnc]

/-- Spectral connectivity equivalence: when `V(H) = Set.univ` and `2 ≤ Fintype.card V`, the second
smallest Laplacian eigenvalue `cliqueLapSecondEigenvalue H` is strictly positive if and only if `H`
is connected. -/
theorem cliqueLapSecondEigenvalue_pos_iff_isConnected [Fintype V] [DecidableEq V]
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hcard : 2 ≤ Fintype.card V) :
    0 < cliqueLapSecondEigenvalue H ↔ H.IsConnected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · intro hpos
    by_contra hnc
    have h2 := two_le_finrank_ker_of_not_isConnected hV hnc
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h2
    let K := LinearMap.ker (cliqueLapMatrix H ℝ).toLin'
    have hv' := hv.map' K.subtype (Submodule.ker_subtype _)
    let F : Submodule ℝ (V → ℝ) := Submodule.span ℝ (Set.range (K.subtype ∘ v))
    have hFK : F ≤ K := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).2)
    have hFdim : Module.finrank ℝ F = 2 := by rw [finrank_span_eq_card hv', Fintype.card_fin]
    have hsup0 : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (cliqueLapMatrix H ℝ)) F =
        0 := by
      have hneF : ∃ x ∈ F, x ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot fun h0 ↦ by rw [h0, finrank_bot] at hFdim; omega
      obtain ⟨x₀, hx₀F, hx₀0⟩ := hneF
      have hset : {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧
          Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) x = r} = {0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨x, hxF, _, hr⟩ ↦ ?_, fun hr ↦ ⟨x₀, hx₀F, hx₀0, ?_⟩⟩
        · have hxK : cliqueLapMatrix H ℝ *ᵥ x = 0 := by
            simpa [K, LinearMap.mem_ker, Matrix.toLin'_apply] using hFK hxF
          rw [← hr, Matrix.rayleighQuotient_def, hxK, dotProduct_zero, zero_div]
        · have hxK : cliqueLapMatrix H ℝ *ᵥ x₀ = 0 := by
            simpa [K, LinearMap.mem_ker, Matrix.toLin'_apply] using hFK hx₀F
          rw [hr, Matrix.rayleighQuotient_def, hxK, dotProduct_zero, zero_div]
      rw [Matrix.subspaceSupNonZero_def, hset, csSup_singleton]
    have hlam2 : cliqueLapSecondEigenvalue H =
        Matrix.minMaxFunctional (Matrix.rayleighQuotient (cliqueLapMatrix H ℝ)) 2 := by
      rw [cliqueLapSecondEigenvalue_def, dite_eq_left hcard, cliqueLapEigenvalues_def,
        (isHermitian_cliqueLapMatrix H ℝ).eigenvaluesInc_eq_minMaxFunctional ⟨1, by omega⟩]
    have hbdd : BddBelow {r : ℝ | ∃ G : Submodule ℝ (V → ℝ), Module.finrank ℝ G = 2 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (cliqueLapMatrix H ℝ)) G = r} := by
      refine ⟨0, fun _ ⟨G, hG, hr⟩ ↦ ?_⟩
      obtain ⟨x, hxG, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p := G) (fun h0 ↦ by rw [h0, finrank_bot] at hG; omega)
      have hxnn : 0 ≤ Matrix.rayleighQuotient (cliqueLapMatrix H ℝ) x := by
        rw [Matrix.rayleighQuotient_def]
        exact div_nonneg (by simpa [star_trivial] using
          (posSemidef_cliqueLapMatrix H).dotProduct_mulVec_nonneg x)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      have hM := (isHermitian_cliqueLapMatrix H ℝ).bddAbove_rayleighQuotient G
      rw [← hr, Matrix.subspaceSupNonZero_def]
      exact hxnn.trans (le_csSup hM ⟨x, hxG, hx0, rfl⟩)
    have hle : cliqueLapSecondEigenvalue H ≤ 0 := by
      rw [hlam2, ← hsup0, Matrix.minMaxFunctional_def]
      exact csInf_le hbdd ⟨F, hFdim, rfl⟩
    linarith
  · intro hconn
    rw [cliqueLapSecondEigenvalue_eq_secondSmallestEigenvalue H hcard]
    have hsc := (isConnected_iff_isStronglyConnected_cliqueAdjMatrix hV).mp hconn
    exact Matrix.secondSmallestEigenvalue_pos (posSemidef_cliqueLapMatrix H)
      (cliqueLapMatrix_mulVec_one H ℝ)
      (fun x hx ↦ (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq
        (cliqueAdjMatrix_nonneg H) hsc).mp hx)
      hcard

end ConnectivityEquivalence

end Papers.arxiv_1808_04553
