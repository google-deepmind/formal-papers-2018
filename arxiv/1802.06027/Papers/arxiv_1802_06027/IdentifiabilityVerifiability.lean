module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1802_06027.TreeReconstruction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Topology Identifiability and Verifiability via Grid Probing

This module formalizes the probing designs, topology identifiability theorems, topology
verification problem, and verifiability characterizations (`arXiv:1802.06027v3`, Sections III-A,
III-B, IV-A, and IV-B):

1. **Probing incidence, designs, and rank cancellation (Eq. (5), Eq. (6), Eq. (14))**:
   `probingIncidence`, `diagProbingMatrix`, `asyncProbingMatrix`, full row-rank proofs,
   `mul_eq_mul_of_rank_eq_card`, and `linear_perturbation_mulVec_eq`.
2. **Identifiability analysis (Section III-B)**:
   - Proposition 1 (Eq. (16), Eq. (17)): `probing_minimizer_levelSet_eq`.
   - Theorem 1: `probing_identifiable_of_rootedLeaves_subset`.
3. **Topology verification and verifiability (Section IV-A, IV-B)**:
   - Radial subgraph and feasibility equivalence (Eq. (30), Eq. (30b)–Eq. (30d)):
     `energizedSubgraph`, `IsFeasibleLineStatus`, `infraResistance`,
     `energizedSubgraph_natCard_edgeSet`, `paramLaplacian_eq_reducedWeightedLaplacianOption`, and
     `isFeasibleLineStatus_iff_isTree`.
   - Corollary 2: `verifiable_of_rootedLeaves_subset`.
   - Theorem 2 (Eq. (31) under Assumption 1):
     `isMin_verification_iff_ancestorFinset_and_levelSet_eq`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1802_06027`:

- `probingIncidence`, `diagProbingMatrix`, `diagProbingMatrix_rank_eq`, `asyncProbingMatrix`,
  `asyncProbingMatrix_mul_transpose`, `asyncProbingMatrix_rank_eq`,
  `mul_eq_mul_of_rank_eq_card`, `linear_perturbation_mulVec_eq`.
- `probing_minimizer_levelSet_eq`, `probing_identifiable_of_rootedLeaves_subset`.
- `energizedSubgraph`, `IsFeasibleLineStatus`, `infraResistance`, `infraResistance_apply`,
  `infraResistance_pos`, `energizedSubgraph_natCard_edgeSet`,
  `paramLaplacian_eq_reducedWeightedLaplacianOption`, `isFeasibleLineStatus_iff_isTree`,
  `verifiable_of_rootedLeaves_subset`, `isMin_verification_iff_ancestorFinset_and_levelSet_eq`.

## Source correspondence

- `Final_main.tex` (`arXiv:1802.06027v3`):
  - Section III (Eq. (5), Eq. (6), Eq. (14)) and Section III-B (Proposition 1, Theorem 1):
    probing models, Proposition 1, and Theorem 1.
  - Section IV (Eq. (30), Eq. (30b)–Eq. (30d), Corollary 2, Assumption 1, Theorem 2):
    verification equivalence, Corollary 2, and Theorem 2.

## Formalization notes

In `arXiv:1802.06027v3` (`Final_main.tex`, proof of Theorem 1), edge resistances are written as
`r_ℓ(G) = [R]_{\alpha_m^k m} - [R]_{\alpha_m^{k+1} m}` for `k ∈ {0, ..., d_m^k}` (inverted sign
following Lemma 2(iii), unindexed `k = 0` entry `[R]_{\alpha_m^0 m}`, and upper index `d_m^k`).
Splitting `k = 0` (`[R]_{m, α_m^1}`) and `1 ≤ k < d_m` (`[R]_{m, α_m^{k+1}} - [R]_{m, α_m^k}`)
makes the proof hold verbatim.
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open Matrix SimpleGraph ElectricalNetwork

/-! ### Probing Matrices, Rank Cancellation, and Perturbation Equations -/

/-- Full row-rank left cancellation: if `Δ : Matrix C T ℝ` has rank equal to `Fintype.card C`,
then `X * Δ = Y * Δ` implies `X = Y`. -/
theorem mul_eq_mul_of_rank_eq_card {N C T : Type*} [Fintype C] [Fintype T]
    {X Y : Matrix N C ℝ} {Δ : Matrix C T ℝ} (hrank : Δ.rank = Fintype.card C)
    (h : X * Δ = Y * Δ) : X = Y := by
  classical
  have hfin : Module.finrank ℝ (LinearMap.range Δ.mulVecLin) = Module.finrank ℝ (C → ℝ) := by
    rw [← Matrix.rank, hrank, Module.finrank_pi]
  have htop : LinearMap.range Δ.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  ext i m
  have hm : (Pi.single m (1 : ℝ) : C → ℝ) ∈ LinearMap.range Δ.mulVecLin := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨t, ht⟩ := hm
  rw [Matrix.mulVecLin_apply] at ht
  have hmul : (X * Δ) *ᵥ t = (Y * Δ) *ᵥ t := by rw [h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ht] at hmul
  have hi := congrFun hmul i
  simpa [mulVec_single] using hi

section ProbingDesigns

variable {N : Type*} [DecidableEq N]

/-- Bus probing selection matrix `I_C ∈ ℝ^{N × C}` placing canonical basis columns at `C`. -/
def probingIncidence (C : Finset N) : Matrix N C ℝ :=
  assignmentMatrix (Subtype.val : C → N)

theorem probingIncidence_def (C : Finset N) :
    probingIncidence C = assignmentMatrix (Subtype.val : C → N) := rfl

@[simp, grind =]
theorem probingIncidence_apply (C : Finset N) (i : N) (m : C) :
    probingIncidence C i m = if m.1 = i then (1 : ℝ) else 0 := rfl

/-- Selecting columns via `probingIncidence C`: `(R * probingIncidence C) i m = R i m.1`. -/
@[simp, grind =]
theorem mul_probingIncidence_apply [Fintype N] (R : Matrix N N ℝ) (C : Finset N)
    (i : N) (m : C) :
    (R * probingIncidence C) i m = R i m.1 := by
  simp only [probingIncidence, Matrix.mul_apply, assignmentMatrix_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Action of `probingIncidence C` on a perturbation vector `δ : C → ℝ`. -/
theorem probingIncidence_mulVec_apply (C : Finset N) (δ : C → ℝ) (i : N) :
    (probingIncidence C *ᵥ δ) i = if h : i ∈ C then δ ⟨i, h⟩ else 0 := by
  classical
  simp only [mulVec, dotProduct, probingIncidence_apply]
  by_cases hi : i ∈ C
  · rw [dite_eq_left_of_eq_true (eq_true hi)]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : C)
      (fun m _ hne ↦ by
        have hval : m.1 ≠ i := fun h ↦ hne (Subtype.ext h)
        simp [hval])
      (fun h ↦ absurd (Finset.mem_univ (⟨i, hi⟩ : C)) h)]
    simp
  · rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hval : m.1 ≠ i := fun h ↦ hi (h ▸ m.2)
    simp [hval]

end ProbingDesigns

section ProbingRank

variable {N : Type*}

/-- Simultaneous/sequential single-action diagonal probing matrix `Δ₁ = diag(δ)`. -/
def diagProbingMatrix [DecidableEq N] {C : Finset N} (δ : C → ℝ) : Matrix C C ℝ :=
  diagonal δ

theorem diagProbingMatrix_def [DecidableEq N] {C : Finset N} (δ : C → ℝ) :
    diagProbingMatrix δ = diagonal δ := rfl

/-- When every inverter perturbation `δ m` is nonzero, `diagProbingMatrix δ` has full row rank
`Fintype.card C`. -/
theorem diagProbingMatrix_rank_eq [DecidableEq N] {C : Finset N} {δ : C → ℝ}
    (hδ : ∀ m : C, δ m ≠ 0) : (diagProbingMatrix δ).rank = Fintype.card C := by
  rw [diagProbingMatrix_def, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeUnivEquiv hδ)

/-- Asynchronous two-step probing matrix `Δ₂ = diag(δ) ⊗ [+1, -1]` of dimension `C × (C × Fin 2)`.
-/
def asyncProbingMatrix {C : Finset N} [DecidableEq N] (δ : C → ℝ) :
    Matrix C (C × Fin 2) ℝ :=
  Matrix.of fun m p ↦ if m = p.1 then (if p.2 = 0 then δ m else -δ m) else 0

theorem asyncProbingMatrix_def {C : Finset N} [DecidableEq N] (δ : C → ℝ) :
    asyncProbingMatrix δ =
      Matrix.of fun m p ↦ if m = p.1 then (if p.2 = 0 then δ m else -δ m) else 0 := rfl

/-- Gram identity `Δ₂ * Δ₂ᵀ = diag(2 δ_m²)`. -/
theorem asyncProbingMatrix_mul_transpose {C : Finset N} [DecidableEq N] (δ : C → ℝ) :
    asyncProbingMatrix δ * (asyncProbingMatrix δ)ᵀ = diagonal (fun m ↦ 2 * (δ m) ^ 2) := by
  ext m n
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [transpose_apply, asyncProbingMatrix_def, of_apply, Fin.sum_univ_two]
  by_cases hmn : m = n
  · subst hmn
    rw [diagonal_apply_eq]
    rw [Finset.sum_eq_single m
      (fun u _ hu ↦ by simp [hu.symm])
      (fun h ↦ absurd (Finset.mem_univ m) h)]
    simp; ring
  · rw [diagonal_apply_ne _ hmn]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hmu : m = u
    · subst hmu; simp [Ne.symm hmn]
    · simp [hmu]

/-- When every inverter perturbation `δ m` is nonzero, `asyncProbingMatrix δ` has full row rank
`Fintype.card C`. -/
theorem asyncProbingMatrix_rank_eq [DecidableEq N] {C : Finset N} {δ : C → ℝ}
    (hδ : ∀ m : C, δ m ≠ 0) : (asyncProbingMatrix δ).rank = Fintype.card C := by
  apply le_antisymm (Matrix.rank_le_card_height _)
  have hgram : (asyncProbingMatrix δ * (asyncProbingMatrix δ)ᵀ).rank = Fintype.card C := by
    rw [asyncProbingMatrix_mul_transpose, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun m ↦ by positivity [hδ m])
  rw [← hgram]
  exact Matrix.rank_mul_le_left _ _

end ProbingRank

/-- Premultiplying the LDF probing perturbation equation by `Θ_o = R_o⁻¹` under constant `x/r`
ratio `e = R_o (p_L + γ q_L)` yields `Θ_o v = I_C δ + (p_L + γ q_L)`. -/
theorem linear_perturbation_mulVec_eq {N : Type*} [Fintype N] [DecidableEq N]
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (C : Finset N) (δ : C → ℝ) (γ : ℝ)
    (v e pL qL : N → ℝ)
    (hv : v = treeResistanceMatrixOption hG w *ᵥ (probingIncidence C *ᵥ δ) + e)
    (he : e = treeResistanceMatrixOption hG w *ᵥ (pL + γ • qL)) :
    reducedWeightedLaplacianOption G w *ᵥ v =
      probingIncidence C *ᵥ δ + (pL + γ • qL) := by
  have hw_nz : ∀ e ∈ G.edgeSet, w e ≠ 0 := fun e' he' ↦ (hw e' he').ne'
  have hΘR : reducedWeightedLaplacianOption G w * treeResistanceMatrixOption hG w = 1 := by
    rw [treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption hG hw_nz]
    exact mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (posDef_reducedWeightedLaplacianOption hG hw).det_pos.ne')
  rw [hv, he, mulVec_add, mulVec_mulVec, hΘR, one_mulVec, mulVec_mulVec, hΘR, one_mulVec]

/-! ### Section III-B: Proposition 1 and Theorem 1 -/

section Identifiability

variable {N T : Type*} [Fintype N] [DecidableEq N] [Fintype T]

private lemma resistance_col_eq_of_minimizer
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1)
    (hcompat : ∀ u v : Option N, Γ u v = 0 → ¬ G.Adj u v)
    (C : Finset N) {W : Matrix N N ℝ} (hW : W.PosDef)
    {Δ : Matrix C T ℝ} (hrank : Δ.rank = Fintype.card C) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ ∩
      treeReducedLaplacianConstraintSet)
    (hmin : ∀ Θ' ∈ admissibleReducedLaplacianSet Γ ∩
        treeReducedLaplacianConstraintSet,
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ * ((reducedWeightedLaplacianOption G w)⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ) ≤
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ' * ((reducedWeightedLaplacianOption G w)⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ)) :
    let G' := reconstructedGraph Θ
    let w' := reconstructedResistance Θ
    ∃ (hG' : G'.IsTree),
      (∀ e ∈ G'.edgeSet, 0 < w' e) ∧
      ∀ m ∈ C, ∀ n : N,
        treeResistanceMatrixOption hG' w' m n = treeResistanceMatrixOption hG w m n := by
  have hw_nz : ∀ e ∈ G.edgeSet, w e ≠ 0 := fun e he ↦ (hw e he).ne'
  set Θ₀ := reducedWeightedLaplacianOption G w
  set B := probingIncidence C * Δ
  set V := Θ₀⁻¹ * probingIncidence C * Δ
  have hΘ₀_mem : Θ₀ ∈ admissibleReducedLaplacianSet Γ ∩
      treeReducedLaplacianConstraintSet :=
    reducedWeightedLaplacianOption_mem_admissible_inter_tree hG hw hcompat
  have hΘ₀_pd : Θ₀.PosDef := hΘ₀_mem.2.2
  have hΘ₀_unit : IsUnit Θ₀.det := isUnit_iff_ne_zero.mpr hΘ₀_pd.det_pos.ne'
  have hfit0 : Θ₀ * V - B = 0 := by
    rw [show V = Θ₀⁻¹ * (probingIncidence C * Δ) from
        by simp only [V, Matrix.mul_assoc],
      ← Matrix.mul_assoc Θ₀ Θ₀⁻¹, mul_nonsing_inv Θ₀ hΘ₀_unit, Matrix.one_mul, sub_self]
  have hle0 : (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) ≤ 0 := by
    have h := hmin Θ₀ hΘ₀_mem
    rwa [hfit0, weightedFrobSq_zero, mul_zero] at h
  have hge0 : 0 ≤ (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) :=
    mul_nonneg (by norm_num) (weightedFrobSq_nonneg hW.posSemidef _)
  have hfrob0 : weightedFrobSq W (Θ * V - B) = 0 := by linarith
  have hres0 : Θ * V - B = 0 := (weightedFrobSq_eq_zero_iff hW _).mp hfrob0
  have hmul : (Θ * Θ₀⁻¹ * probingIncidence C) * Δ =
      probingIncidence C * Δ := by
    have h := sub_eq_zero.mp hres0
    simpa only [V, B, Matrix.mul_assoc] using h
  have hcancel : Θ * Θ₀⁻¹ * probingIncidence C =
      probingIncidence C :=
    mul_eq_mul_of_rank_eq_card hrank hmul
  have hΘ_unit : IsUnit Θ.det := isUnit_iff_ne_zero.mpr hΘ.2.2.det_pos.ne'
  have hinv_eq : Θ⁻¹ * probingIncidence C =
      Θ₀⁻¹ * probingIncidence C := by
    calc Θ⁻¹ * probingIncidence C
        = Θ⁻¹ * (Θ * Θ₀⁻¹ * probingIncidence C) := by rw [hcancel]
      _ = (Θ⁻¹ * Θ) * (Θ₀⁻¹ * probingIncidence C) := by
            simp only [Matrix.mul_assoc]
      _ = Θ₀⁻¹ * probingIncidence C := by
            rw [nonsing_inv_mul Θ hΘ_unit, Matrix.one_mul]
  obtain ⟨hG', hmat', hwt'⟩ := isTree_reconstructedGraph_of_mem_admissible_inter_tree hΓ hΘ
  have hwt'_nz : ∀ e ∈ (reconstructedGraph Θ).edgeSet,
      reconstructedResistance Θ e ≠ 0 := fun e he ↦ (hwt' e he).ne'
  refine ⟨hG', hwt', fun m hm n ↦ ?_⟩
  have hR' : treeResistanceMatrixOption hG' (reconstructedResistance Θ) = Θ⁻¹ := by
    rw [treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption hG' hwt'_nz, hmat']
  have hR₀ : treeResistanceMatrixOption hG w = Θ₀⁻¹ :=
    treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption hG hw_nz
  have hent := congrFun (congrFun hinv_eq n) ⟨m, hm⟩
  rw [mul_probingIncidence_apply,
    mul_probingIncidence_apply, ← hR', ← hR₀] at hent
  have hsymm' := treeResistanceMatrix_isSymm hG' (reconstructedResistance Θ) none
  have hsymm₀ := treeResistanceMatrix_isSymm hG w none
  have he1 : treeResistanceMatrixOption hG' (reconstructedResistance Θ) m n =
      treeResistanceMatrixOption hG' (reconstructedResistance Θ) n m := by
    simpa [treeResistanceMatrixOption_def, transpose_apply] using
      congrFun (congrFun hsymm' (optionNoneEquiv N n))
        (optionNoneEquiv N m)
  have he2 : treeResistanceMatrixOption hG w m n = treeResistanceMatrixOption hG w n m := by
    simpa [treeResistanceMatrixOption_def, transpose_apply] using
      congrFun (congrFun hsymm₀ (optionNoneEquiv N n))
        (optionNoneEquiv N m)
  rw [he1, he2, hent]

/-- Partial topology recovery from noiseless probing: any minimizer `Θ ∈ mcM(Γ) ∩ mcT` of the
weighted data-fit objective under full row-rank noiseless probing `(Ṽ, Δ)` yields a reconstructed
tree `G'` sharing the exact depth and all level sets of every probing bus `m ∈ C`. -/
theorem probing_minimizer_levelSet_eq
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1)
    (hcompat : ∀ u v : Option N, Γ u v = 0 → ¬ G.Adj u v)
    (C : Finset N) {W : Matrix N N ℝ} (hW : W.PosDef)
    {Δ : Matrix C T ℝ} (hrank : Δ.rank = Fintype.card C) {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ ∩
      treeReducedLaplacianConstraintSet)
    (hmin : ∀ Θ' ∈ admissibleReducedLaplacianSet Γ ∩
        treeReducedLaplacianConstraintSet,
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ * ((reducedWeightedLaplacianOption G w)⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ) ≤
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ' * ((reducedWeightedLaplacianOption G w)⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ)) :
    let G' := reconstructedGraph Θ
    let w' := reconstructedResistance Θ
    ∃ (hG' : G'.IsTree),
      (∀ e ∈ G'.edgeSet, 0 < w' e) ∧
      ∀ m ∈ C,
        G.vertexLength none (some m) = G'.vertexLength none (some m) ∧
        ∀ k : ℕ, levelSet hG none (some m) k = levelSet hG' none (some m) k := by
  obtain ⟨hG', hwt', hcol⟩ := resistance_col_eq_of_minimizer hG hw hΓ hcompat C hW hrank hΘ hmin
  exact ⟨hG', hwt', fun m hm ↦
    eq_levelSet_of_treeResistanceMatrixOption_eq_col hG hG' hw hwt' m
      (fun n ↦ (hcol m hm n).symm)⟩

/-- Full identifiability under leaf probing: if all rooted leaf buses of `(G, none)` are probed
(`hG.rootedLeaves none ⊆ some '' C`) and voltage deviations are collected at all buses under full
row-rank noiseless probing (`Δ.rank = C.card`), then `Θ_o = reducedWeightedLaplacianOption G w`
is uniquely recovered together with `G` and all edge resistances `w`. -/
theorem probing_identifiable_of_rootedLeaves_subset
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {Γ : Matrix (Option N) (Option N) ℝ}
    (hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1)
    (hcompat : ∀ u v : Option N, Γ u v = 0 → ¬ G.Adj u v)
    (C : Finset N) (hleaf : rootedLeaves hG none ⊆ Option.some '' (C : Set N))
    {W : Matrix N N ℝ} (hW : W.PosDef) {Δ : Matrix C T ℝ} (hrank : Δ.rank = Fintype.card C)
    {Θ : Matrix N N ℝ}
    (hΘ : Θ ∈ admissibleReducedLaplacianSet Γ ∩
      treeReducedLaplacianConstraintSet)
    (hmin : ∀ Θ' ∈ admissibleReducedLaplacianSet Γ ∩
        treeReducedLaplacianConstraintSet,
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ * ((reducedWeightedLaplacianOption G w)⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ) ≤
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ' * ((reducedWeightedLaplacianOption G w)⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ)) :
    Θ = reducedWeightedLaplacianOption G w ∧
      reconstructedGraph Θ = G ∧
      ∀ e ∈ G.edgeSet, reconstructedResistance Θ e = w e := by
  classical
  obtain ⟨hG', hwt', hcol⟩ := resistance_col_eq_of_minimizer hG hw hΓ hcompat C hW hrank hΘ hmin
  have hLS : ∀ u ∈ rootedLeaves hG none,
      G.vertexLength none u = (reconstructedGraph Θ).vertexLength none u ∧
      ∀ k ≤ G.vertexLength none u,
        levelSet hG none u k = levelSet hG' none u k := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := hleaf hu
    have heq := eq_levelSet_of_treeResistanceMatrixOption_eq_col hG hG' hw hwt' m
      (fun n ↦ (hcol m hm n).symm)
    exact ⟨heq.1, fun k _ ↦ heq.2 k⟩
  have hGG' : G = reconstructedGraph Θ := eq_of_rootedLeaves_levelSet_eq hG hG' none hLS
  have hw_eq : ∀ e ∈ G.edgeSet, reconstructedResistance Θ e = w e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := he
      have hchild : ∀ x y : Option N, hG.IsChild none x y →
          reconstructedResistance Θ s(x, y) = w s(x, y) := by
        intro x y hxy
        obtain ⟨u, huy, hu_leaf⟩ := exists_rootedLeaf_descendant hG none y
        obtain ⟨m, hmC, rfl⟩ := hleaf hu_leaf
        let k : ℕ := G.vertexLength none x
        have hky : G.vertexLength none y = k + 1 := hxy.vertexLength_eq
        have hkm : k + 1 ≤ G.vertexLength none (some m) :=
          hky ▸ hG.vertexLength_le_of_isAncestor huy
        have hx_anc : ancestorAt hG none (some m) k = x :=
          ancestorAt_eq_of_isAncestor_of_vertexLength hG
            (hG.isAncestor_trans hxy.isAncestor huy) rfl
        have hy_anc : ancestorAt hG none (some m) (k + 1) = y :=
          ancestorAt_eq_of_isAncestor_of_vertexLength hG huy hky
        have hy_ne : y ≠ none := hxy.ne_root
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hy_ne
        have hs_mem : (some s : Option N) ∈ levelSet hG none (some m) (k + 1) := by
          rw [← hs, ← hy_anc]
          exact ancestorAt_mem_levelSet hG hkm
        have hs_mem' : (some s : Option N) ∈ levelSet hG' none (some m) (k + 1) := by
          simpa [hGG'] using hs_mem
        have hG'_anc1 : ancestorAt hG' none (some m) (k + 1) = y := by
          simpa [hGG'] using hy_anc
        have hG'_anc0 : ancestorAt hG' none (some m) k = x := by
          simpa [hGG'] using hx_anc
        rcases eq_or_ne k 0 with hk0 | hk0
        · have hx0 : x = none := by
            rw [← hx_anc, hk0, ancestorAt_zero hG]
          have hlen_pos : 0 < G.vertexLength none (some m) := by omega
          have hlen'_pos : 0 < (reconstructedGraph Θ).vertexLength none (some m) := by
            rwa [← hGG']
          have h1 := treeResistanceMatrixOption_mem_levelSet_one hG w hlen_pos
            (by simpa [hk0] using hs_mem)
          have h2' : treeResistanceMatrixOption hG' (reconstructedResistance Θ) m s =
              reconstructedResistance Θ s(none, y) := by
            rw [treeResistanceMatrixOption_mem_levelSet_one hG' (reconstructedResistance Θ)
              hlen'_pos (by simpa [hk0] using hs_mem')]
            congr 1; rw [show (1 : ℕ) = k + 1 by omega, hG'_anc1]
          have h1' : treeResistanceMatrixOption hG w m s = w s(none, y) := by
            rw [h1]
            congr 1; rw [show (1 : ℕ) = k + 1 by omega, hy_anc]
          rw [hx0, ← h2', ← h1', hcol m hmC s]
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          have hk_le : k ≤ G.vertexLength none (some m) := by omega
          have hx_ne : x ≠ none := by rw [← hx_anc]; exact ancestorAt_ne_root_of_pos hG hk_pos hk_le
          obtain ⟨n₀, hn₀⟩ := Option.ne_none_iff_exists'.mp hx_ne
          have hn_mem : (some n₀ : Option N) ∈ levelSet hG none (some m) k := by
            rw [← hn₀, ← hx_anc]; exact ancestorAt_mem_levelSet hG hk_le
          have hn_mem' : (some n₀ : Option N) ∈ levelSet hG' none (some m) k := by
            simpa [hGG'] using hn_mem
          have hk_lt' : k < (reconstructedGraph Θ).vertexLength none (some m) := by
            rw [← hGG']; omega
          have h1 := treeResistanceMatrixOption_mem_levelSet_succ hG w (by omega) hn_mem hs_mem
          have h2 := treeResistanceMatrixOption_mem_levelSet_succ hG'
            (reconstructedResistance Θ) hk_lt' hn_mem' hs_mem'
          rw [hx_anc, hy_anc] at h1
          rw [hG'_anc0, hG'_anc1] at h2
          rw [hcol m hmC s, hcol m hmC n₀] at h2
          linarith
      rcases (hG.adj_iff_isChild_or_isChild (o := none)).mp hadj with hc | hc
      · exact hchild a b hc
      · rw [Sym2.eq_swap]; exact hchild b a hc
  have hΘ_eq : Θ = reducedWeightedLaplacianOption G w := by
    have hmat' : reducedWeightedLaplacianOption (reconstructedGraph Θ)
        (reconstructedResistance Θ) = Θ :=
      (reducedWeightedLaplacianOption_reconstructedGraph hΓ hΘ.1).1
    rw [← hmat', ← hGG']
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [reducedWeightedLaplacianOption_apply_self, reducedWeightedLaplacianOption_apply_self]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hadj : G.Adj (some i) z
      · simp [hadj, hw_eq s(some i, z) (G.mem_edgeSet.mpr hadj)]
      · simp [hadj]
    · rw [reducedWeightedLaplacianOption_apply_of_ne _ _ hij,
        reducedWeightedLaplacianOption_apply_of_ne _ _ hij]
      by_cases hadj : G.Adj (some i) (some j)
      · simp [hadj, hw_eq s(some i, some j) (G.mem_edgeSet.mpr hadj)]
      · simp [hadj]
  exact ⟨hΘ_eq, hGG'.symm, hw_eq⟩

end Identifiability

/-! ### Section IV: Topology Verification, Corollary 2, Theorem 2, and Example 1 -/

section Verification

variable {N L : Type*}

/-- Subgraph of energized distribution lines determined by binary status vector `b : L → ℝ`. -/
def energizedSubgraph (fromNode toNode : L → Option N) (b : L → ℝ) :
    SimpleGraph (Option N) where
  Adj u v := u ≠ v ∧ ∃ ℓ : L, b ℓ = 1 ∧ s(u, v) = s(fromNode ℓ, toNode ℓ)
  symm := ⟨fun _ _ ⟨hne, ℓ, hb, h⟩ ↦ ⟨hne.symm, ℓ, hb, Sym2.eq_swap.trans h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem energizedSubgraph_adj_iff (fromNode toNode : L → Option N) (b : L → ℝ)
    (u v : Option N) :
    (energizedSubgraph fromNode toNode b).Adj u v ↔
      u ≠ v ∧ ∃ ℓ : L, b ℓ = 1 ∧ s(u, v) = s(fromNode ℓ, toNode ℓ) := Iff.rfl

/-- Feasibility predicate for topology verification: binary line statuses `b ∈ {0, 1}^{L}`,
cardinality `∑ b_ℓ = card N`, and positive definiteness `Θ(b) ≻ 0`. -/
def IsFeasibleLineStatus [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
    (fromNode toNode : L → Option N) (r b : L → ℝ) : Prop :=
  (∀ ℓ : L, b ℓ = 0 ∨ b ℓ = 1) ∧
    (∑ ℓ : L, b ℓ = (Fintype.card N : ℝ)) ∧
    (paramLaplacian (reducedIncidenceOption fromNode toNode) r b).PosDef

theorem isFeasibleLineStatus_def [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
    (fromNode toNode : L → Option N) (r b : L → ℝ) :
    IsFeasibleLineStatus fromNode toNode r b ↔
      (∀ ℓ : L, b ℓ = 0 ∨ b ℓ = 1) ∧
        (∑ ℓ : L, b ℓ = (Fintype.card N : ℝ)) ∧
        (paramLaplacian (reducedIncidenceOption fromNode toNode) r b).PosDef := Iff.rfl

/-- Infrastructure resistance function `Sym2 (Option N) → ℝ` assigning `r ℓ` to each existing
line `s(fromNode ℓ, toNode ℓ)` and `1` off the line set. -/
noncomputable def infraResistance {N L : Type*} (fromNode toNode : L → Option N)
    (r : L → ℝ) : Sym2 (Option N) → ℝ := by
  classical
  exact fun e ↦ if he : ∃ ℓ : L, s(fromNode ℓ, toNode ℓ) = e then r he.choose else 1

/-- Evaluation of `infraResistance` on an injective infrastructure edge. -/
theorem infraResistance_apply {N L : Type*} {fromNode toNode : L → Option N}
    (hinj : Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ))) (r : L → ℝ) (ℓ : L) :
    infraResistance fromNode toNode r s(fromNode ℓ, toNode ℓ) = r ℓ := by
  classical
  have he : ∃ ℓ' : L, s(fromNode ℓ', toNode ℓ') = s(fromNode ℓ, toNode ℓ) := ⟨ℓ, rfl⟩
  dsimp only [infraResistance]
  rw [dite_eq_left_of_eq_true (eq_true he)]
  exact congrArg r (hinj he.choose_spec)

/-- Positivity of `infraResistance` whenever all line resistances `r ℓ` are positive. -/
theorem infraResistance_pos {N L : Type*} {fromNode toNode : L → Option N}
    (r : L → ℝ) (hr : ∀ ℓ : L, 0 < r ℓ) (e : Sym2 (Option N)) :
    0 < infraResistance fromNode toNode r e := by
  classical
  dsimp only [infraResistance]
  split_ifs with he
  · exact hr he.choose
  · exact one_pos

/-- Edge-count identity for `energizedSubgraph`: when `b : L → ℝ` is `{0, 1}`-valued on a
loopless injective line set, the number of energized edges equals `∑ ℓ, b ℓ`. -/
theorem energizedSubgraph_natCard_edgeSet [Finite N] [Fintype L]
    {fromNode toNode : L → Option N} (hloop : ∀ ℓ : L, fromNode ℓ ≠ toNode ℓ)
    (hinj : Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)))
    {b : L → ℝ} (hb : ∀ ℓ : L, b ℓ = 0 ∨ b ℓ = 1) :
    (Nat.card (energizedSubgraph fromNode toNode b).edgeSet : ℝ) = ∑ ℓ : L, b ℓ := by
  classical
  have : Fintype N := Fintype.ofFinite N
  let G := energizedSubgraph fromNode toNode b
  have hex : ∀ e ∈ G.edgeFinset, ∃ ℓ : L, b ℓ = 1 ∧ e = s(fromNode ℓ, toNode ℓ) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact (G.mem_edgeFinset.mp he).2
  have hcard : G.edgeFinset.card = (Finset.univ.filter fun ℓ : L ↦ b ℓ = 1).card := by
    refine Finset.card_bij (fun e he ↦ (hex e he).choose) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hex e he).choose_spec.1⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 := (hex e₁ he₁).choose_spec.2
      have h2 := (hex e₂ he₂).choose_spec.2
      rw [h1, h2, hEq]
    · intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ
      have hadj : G.Adj (fromNode ℓ) (toNode ℓ) := ⟨hloop ℓ, ℓ, hℓ.2, rfl⟩
      refine ⟨s(fromNode ℓ, toNode ℓ), G.mem_edgeFinset.mpr hadj, ?_⟩
      exact hinj (hex _ (G.mem_edgeFinset.mpr hadj)).choose_spec.2.symm
  rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card, hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rcases hb ℓ with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Exact equality between `paramLaplacian (reducedIncidenceOption fromNode toNode) r b` and
`reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b) (infraResistance ...)`. -/
theorem paramLaplacian_eq_reducedWeightedLaplacianOption [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {fromNode toNode : L → Option N}
    (hloop : ∀ ℓ : L, fromNode ℓ ≠ toNode ℓ)
    (hinj : Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)))
    (r : L → ℝ) {b : L → ℝ} (hb : ∀ ℓ : L, b ℓ = 0 ∨ b ℓ = 1) :
    paramLaplacian (reducedIncidenceOption fromNode toNode) r b =
      reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b)
        (infraResistance fromNode toNode r) := by
  classical
  let G := energizedSubgraph fromNode toNode b
  let L_b := {ℓ : L // b ℓ = 1}
  let fromN_b : L_b → Option N := fun ℓ ↦ fromNode ℓ.1
  let toN_b : L_b → Option N := fun ℓ ↦ toNode ℓ.1
  have hor : IsEdgeOrientation G fromN_b toN_b := by
    refine ⟨fun ℓ ↦ ⟨hloop ℓ.1, ℓ.1, ℓ.2, rfl⟩,
      fun ℓ₁ ℓ₂ h ↦ Subtype.ext (hinj h),
      fun e he ↦ ?_⟩
    rcases e with ⟨u, v⟩
    have hadj : G.Adj u v := he
    obtain ⟨_, ℓ, hℓ, hmk⟩ := hadj
    exact ⟨⟨ℓ, hℓ⟩, hmk.symm⟩
  have hfac := paramLaplacian_reducedIncidenceOption_eq_reducedWeightedLaplacianOption
    hor (infraResistance fromNode toNode r)
  rw [← hfac]
  rw [paramLaplacian_eq_sum_vecMulVec, paramLaplacian_eq_sum_vecMulVec]
  have hzero : ∀ ℓ : L, b ℓ ≠ 1 →
      (b ℓ / r ℓ) • Matrix.vecMulVec (reducedIncidenceOption fromNode toNode ℓ)
        (reducedIncidenceOption fromNode toNode ℓ) = 0 := fun ℓ hne ↦ by
    have h0 : b ℓ = 0 := (hb ℓ).resolve_right hne
    simp [h0]
  rw [← Finset.sum_filter_of_ne (p := fun ℓ : L ↦ b ℓ = 1)
    (fun ℓ _ hnz ↦ by_contra fun hne ↦ hnz (hzero ℓ hne))]
  rw [Finset.sum_subtype (Finset.univ.filter fun ℓ : L ↦ b ℓ = 1)
    (p := fun ℓ : L ↦ b ℓ = 1) (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hr_eq : (1 : L_b → ℝ) ℓ / infraResistance fromNode toNode r s(fromN_b ℓ, toN_b ℓ) =
      b ℓ.1 / r ℓ.1 := by
    rw [Pi.one_apply, infraResistance_apply hinj r ℓ.1, ℓ.2]
  have hrow : reducedIncidenceOption fromN_b toN_b ℓ =
      reducedIncidenceOption fromNode toNode ℓ.1 := rfl
  rw [hr_eq, hrow]

/-- Equivalence between algebraic line-status feasibility `IsFeasibleLineStatus fromNode toNode r b`
and binary radial spanning trees `(energizedSubgraph fromNode toNode b).IsTree`. -/
theorem isFeasibleLineStatus_iff_isTree [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
    {fromNode toNode : L → Option N} (hloop : ∀ ℓ : L, fromNode ℓ ≠ toNode ℓ)
    (hinj : Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)))
    {r : L → ℝ} (hr : ∀ ℓ : L, 0 < r ℓ) (b : L → ℝ) :
    IsFeasibleLineStatus fromNode toNode r b ↔
      (∀ ℓ : L, b ℓ = 0 ∨ b ℓ = 1) ∧ (energizedSubgraph fromNode toNode b).IsTree := by
  classical
  constructor
  · rintro ⟨hb, hsum, hpd⟩
    refine ⟨hb, ?_⟩
    rw [paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb] at hpd
    have hconn := connected_of_reducedWeightedLaplacianOption_posDef
      (energizedSubgraph fromNode toNode b) hpd
    have hcard_r := energizedSubgraph_natCard_edgeSet hloop hinj hb
    rw [hsum] at hcard_r
    have hcard_n : Nat.card (energizedSubgraph fromNode toNode b).edgeSet = Fintype.card N :=
      Nat.cast_injective hcard_r
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    rw [hcard_n, Nat.card_eq_fintype_card, Fintype.card_option]
  · rintro ⟨hb, htree⟩
    refine ⟨hb, ?_, ?_⟩
    · rw [← energizedSubgraph_natCard_edgeSet hloop hinj hb,
        Nat.card_eq_fintype_card, ← (energizedSubgraph fromNode toNode b).edgeFinset_card]
      have hc := htree.card_edgeFinset
      rw [Fintype.card_option] at hc
      exact_mod_cast (show (energizedSubgraph fromNode toNode b).edgeFinset.card =
        Fintype.card N by omega)
    · rw [paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb]
      exact posDef_reducedWeightedLaplacianOption htree
        (fun e _ ↦ infraResistance_pos r hr e)

/-- Unique topology verification under leaf probing: when the true radial line configuration `b₀`
is probed at all of its rooted leaf buses (`hb₀_tree.rootedLeaves none ⊆ some '' C`) under full
row-rank noiseless probing (`Δ.rank = C.card`), `b₀` is the unique feasible minimizer of the
weighted data-fit objective. -/
theorem verifiable_of_rootedLeaves_subset [Fintype N] [DecidableEq N]
    [Fintype L] [DecidableEq L] {T : Type*} [Fintype T]
    {fromNode toNode : L → Option N} (hloop : ∀ ℓ : L, fromNode ℓ ≠ toNode ℓ)
    (hinj : Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)))
    {r : L → ℝ} (hr : ∀ ℓ : L, 0 < r ℓ) {b₀ : L → ℝ} (hb₀_bin : ∀ ℓ : L, b₀ ℓ = 0 ∨ b₀ ℓ = 1)
    (hb₀_tree : (energizedSubgraph fromNode toNode b₀).IsTree)
    (C : Finset N) (hleaf : rootedLeaves hb₀_tree none ⊆ Option.some '' (C : Set N))
    {W : Matrix N N ℝ} (hW : W.PosDef) {Δ : Matrix C T ℝ} (hrank : Δ.rank = Fintype.card C)
    {b : L → ℝ} (hb_feas : IsFeasibleLineStatus fromNode toNode r b)
    (hb_min : ∀ b' : L → ℝ, IsFeasibleLineStatus fromNode toNode r b' →
      weightedFrobSq W
        (paramLaplacian (reducedIncidenceOption fromNode toNode) r b *
            ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
              probingIncidence C * Δ) -
          probingIncidence C * Δ) ≤
      weightedFrobSq W
        (paramLaplacian (reducedIncidenceOption fromNode toNode) r b' *
            ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
              probingIncidence C * Δ) -
          probingIncidence C * Δ)) :
    b = b₀ := by
  let Γ : Matrix (Option N) (Option N) ℝ := Matrix.of fun _ _ ↦ 1
  have hΓ : ∀ u v : Option N, Γ u v = 0 ∨ Γ u v = 1 := fun _ _ ↦ Or.inr rfl
  have hcompat₀ : ∀ u v : Option N,
      Γ u v = 0 → ¬ (energizedSubgraph fromNode toNode b₀).Adj u v := fun _ _ h0 ↦ by
    simp [Γ] at h0
  have hb₀_feas : IsFeasibleLineStatus fromNode toNode r b₀ :=
    (isFeasibleLineStatus_iff_isTree hloop hinj hr b₀).mpr ⟨hb₀_bin, hb₀_tree⟩
  obtain ⟨hb_bin, hb_tree⟩ := (isFeasibleLineStatus_iff_isTree hloop hinj hr b).mp hb_feas
  have hcompat : ∀ u v : Option N,
      Γ u v = 0 → ¬ (energizedSubgraph fromNode toNode b).Adj u v := fun _ _ h0 ↦ by
    simp [Γ] at h0
  have hw_pos : ∀ e ∈ (energizedSubgraph fromNode toNode b₀).edgeSet,
      0 < infraResistance fromNode toNode r e := fun e _ ↦ infraResistance_pos r hr e
  have hwb_pos : ∀ e ∈ (energizedSubgraph fromNode toNode b).edgeSet,
      0 < infraResistance fromNode toNode r e := fun e _ ↦ infraResistance_pos r hr e
  have hΘ₀_eq : paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀ =
      reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b₀)
        (infraResistance fromNode toNode r) :=
    paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb₀_bin
  have hΘ_eq : paramLaplacian (reducedIncidenceOption fromNode toNode) r b =
      reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b)
        (infraResistance fromNode toNode r) :=
    paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb_bin
  have hΘ_mem : paramLaplacian (reducedIncidenceOption fromNode toNode) r b ∈
      admissibleReducedLaplacianSet Γ ∩ treeReducedLaplacianConstraintSet := by
    rw [hΘ_eq]
    exact reducedWeightedLaplacianOption_mem_admissible_inter_tree hb_tree hwb_pos hcompat
  have hΘ₀_unit :
      IsUnit (paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀).det :=
    isUnit_iff_ne_zero.mpr hb₀_feas.2.2.det_pos.ne'
  have hfit₀ : paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀ *
      ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
        probingIncidence C * Δ) - probingIncidence C * Δ = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hΘ₀_unit, Matrix.one_mul, sub_self]
  have hle₀ : weightedFrobSq W
      (paramLaplacian (reducedIncidenceOption fromNode toNode) r b *
          ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
            probingIncidence C * Δ) -
        probingIncidence C * Δ) ≤ 0 := by
    have h := hb_min b₀ hb₀_feas
    rwa [hfit₀, weightedFrobSq_zero] at h
  have hge₀ : 0 ≤ weightedFrobSq W
      (paramLaplacian (reducedIncidenceOption fromNode toNode) r b *
          ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
            probingIncidence C * Δ) -
        probingIncidence C * Δ) :=
    weightedFrobSq_nonneg hW.posSemidef _
  have hfrob0 : weightedFrobSq W
      (paramLaplacian (reducedIncidenceOption fromNode toNode) r b *
          ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
            probingIncidence C * Δ) -
        probingIncidence C * Δ) = 0 := by linarith
  have hmin_id : ∀ Θ' ∈ admissibleReducedLaplacianSet Γ ∩
      treeReducedLaplacianConstraintSet,
      (1 / 2 : ℝ) * weightedFrobSq W
        (paramLaplacian (reducedIncidenceOption fromNode toNode) r b *
            ((reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b₀)
                (infraResistance fromNode toNode r))⁻¹ *
              probingIncidence C * Δ) -
          probingIncidence C * Δ) ≤
      (1 / 2 : ℝ) * weightedFrobSq W
        (Θ' * ((reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b₀)
              (infraResistance fromNode toNode r))⁻¹ *
            probingIncidence C * Δ) -
          probingIncidence C * Δ) := fun Θ' _ ↦ by
    rw [← hΘ₀_eq, hfrob0, mul_zero]
    exact mul_nonneg (by norm_num) (weightedFrobSq_nonneg hW.posSemidef _)
  have hΘ_re := probing_identifiable_of_rootedLeaves_subset hb₀_tree
    hw_pos hΓ hcompat₀ C hleaf hW hrank hΘ_mem hmin_id
  have hΘ_eq_Θ₀ : paramLaplacian (reducedIncidenceOption fromNode toNode) r b =
      paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀ := by
    rw [hΘ₀_eq]; exact hΘ_re.1
  have hGb_eq_Gb₀ : energizedSubgraph fromNode toNode b =
      energizedSubgraph fromNode toNode b₀ := by
    have h1 := (eq_reconstructedGraph_of_reducedWeightedLaplacianOption_eq
      (fun e he ↦ (hwb_pos e he).ne') hΘ_eq.symm).1
    have h2 := (eq_reconstructedGraph_of_reducedWeightedLaplacianOption_eq
      (fun e he ↦ (hw_pos e he).ne') (hΘ₀_eq.symm.trans hΘ_eq_Θ₀.symm)).1
    exact h1.trans h2.symm
  ext ℓ
  have hadj_iff : b ℓ = 1 ↔ b₀ ℓ = 1 := by
    have hadj : (energizedSubgraph fromNode toNode b).Adj (fromNode ℓ) (toNode ℓ) ↔
        (energizedSubgraph fromNode toNode b₀).Adj (fromNode ℓ) (toNode ℓ) := by
      rw [hGb_eq_Gb₀]
    constructor
    · intro h1
      have hL : (energizedSubgraph fromNode toNode b).Adj (fromNode ℓ) (toNode ℓ) :=
        ⟨hloop ℓ, ℓ, h1, rfl⟩
      obtain ⟨_, ℓ', hℓ', hs⟩ := hadj.mp hL
      rwa [hinj hs.symm] at hℓ'
    · intro h1
      have hR : (energizedSubgraph fromNode toNode b₀).Adj (fromNode ℓ) (toNode ℓ) :=
        ⟨hloop ℓ, ℓ, h1, rfl⟩
      obtain ⟨_, ℓ', hℓ', hs⟩ := hadj.mpr hR
      rwa [hinj hs.symm] at hℓ'
  rcases hb_bin ℓ with h0 | h1 <;> rcases hb₀_bin ℓ with h0' | h1'
  · rw [h0, h0']
  · exact absurd (hadj_iff.mpr h1') (by rw [h0]; norm_num)
  · exact absurd (hadj_iff.mp h1) (by rw [h0']; norm_num)
  · rw [h1, h1']

/-- Exact characterization of topology-verification minimizers under distinct line resistances
(`Function.Injective r`) and full row-rank noiseless probing `(Ṽ, Δ)`: a line-status vector `b`
is a feasible minimizer of the weighted data-fit objective iff it is `{0, 1}`-valued, induces a
radial spanning tree, and agrees with `b₀` on all ancestor finsets `A_m(b) = A_m(b₀)` and level
sets `N_m^k(b) = N_m^k(b₀)` (`0 ≤ k ≤ d_m(b₀)`) for every probing bus `m ∈ C`. -/
theorem isMin_verification_iff_ancestorFinset_and_levelSet_eq
    [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L] {T : Type*} [Fintype T]
    {fromNode toNode : L → Option N} (hloop : ∀ ℓ : L, fromNode ℓ ≠ toNode ℓ)
    (hinj : Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)))
    {r : L → ℝ} (hr : ∀ ℓ : L, 0 < r ℓ) (hr_inj : Function.Injective r)
    {b₀ : L → ℝ} (hb₀_bin : ∀ ℓ : L, b₀ ℓ = 0 ∨ b₀ ℓ = 1)
    (hb₀_tree : (energizedSubgraph fromNode toNode b₀).IsTree)
    (C : Finset N) {W : Matrix N N ℝ} (hW : W.PosDef)
    {Δ : Matrix C T ℝ} (hrank : Δ.rank = Fintype.card C) (b : L → ℝ) :
    (IsFeasibleLineStatus fromNode toNode r b ∧
      ∀ b' : L → ℝ, IsFeasibleLineStatus fromNode toNode r b' →
        weightedFrobSq W
          (paramLaplacian (reducedIncidenceOption fromNode toNode) r b *
              ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
                probingIncidence C * Δ) -
            probingIncidence C * Δ) ≤
        weightedFrobSq W
          (paramLaplacian (reducedIncidenceOption fromNode toNode) r b' *
              ((paramLaplacian (reducedIncidenceOption fromNode toNode) r b₀)⁻¹ *
                probingIncidence C * Δ) -
            probingIncidence C * Δ)) ↔
      (∀ ℓ : L, b ℓ = 0 ∨ b ℓ = 1) ∧
      ∃ (hb_tree : (energizedSubgraph fromNode toNode b).IsTree),
        ∀ m ∈ C,
          hb_tree.ancestorFinset none (some m) = hb₀_tree.ancestorFinset none (some m) ∧
          ∀ k ≤ (energizedSubgraph fromNode toNode b₀).vertexLength none (some m),
            levelSet hb_tree none (some m) k = levelSet hb₀_tree none (some m) k := by
  classical
  let A := reducedIncidenceOption fromNode toNode
  let Θ₀ := paramLaplacian A r b₀
  let G₀ := energizedSubgraph fromNode toNode b₀
  let w := infraResistance fromNode toNode r
  have hw : ∀ e : Sym2 (Option N), 0 < w e := infraResistance_pos r hr
  have hw₀ : ∀ e ∈ G₀.edgeSet, 0 < w e := fun e _ ↦ hw e
  have hw₀_nz : ∀ e ∈ G₀.edgeSet, w e ≠ 0 := fun e he ↦ (hw₀ e he).ne'
  have hb₀_feas : IsFeasibleLineStatus fromNode toNode r b₀ :=
    (isFeasibleLineStatus_iff_isTree hloop hinj hr b₀).mpr ⟨hb₀_bin, hb₀_tree⟩
  have hΘ₀_eq : Θ₀ = reducedWeightedLaplacianOption G₀ w :=
    paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb₀_bin
  have hΘ₀_unit : IsUnit Θ₀.det := isUnit_iff_ne_zero.mpr hb₀_feas.2.2.det_pos.ne'
  have hR₀ : treeResistanceMatrixOption hb₀_tree w = Θ₀⁻¹ := by
    rw [hΘ₀_eq]
    exact treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption hb₀_tree hw₀_nz
  have hfit₀ : Θ₀ * (Θ₀⁻¹ * probingIncidence C * Δ) - probingIncidence C * Δ = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv Θ₀ hΘ₀_unit, Matrix.one_mul,
      sub_self]
  constructor
  · rintro ⟨hb_feas, hb_min⟩
    obtain ⟨hb_bin, hb_tree⟩ := (isFeasibleLineStatus_iff_isTree hloop hinj hr b).mp hb_feas
    have hw_b : ∀ e ∈ (energizedSubgraph fromNode toNode b).edgeSet, 0 < w e := fun e _ ↦ hw e
    have hw_b_nz : ∀ e ∈ (energizedSubgraph fromNode toNode b).edgeSet, w e ≠ 0 :=
      fun e he ↦ (hw_b e he).ne'
    have hΘ_eq : paramLaplacian A r b =
        reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b) w :=
      paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb_bin
    have hΘ_unit : IsUnit (paramLaplacian A r b).det :=
      isUnit_iff_ne_zero.mpr hb_feas.2.2.det_pos.ne'
    have hRb : treeResistanceMatrixOption hb_tree w = (paramLaplacian A r b)⁻¹ := by
      rw [hΘ_eq]
      exact treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption hb_tree hw_b_nz
    have hle0 : weightedFrobSq W
        (paramLaplacian A r b * (Θ₀⁻¹ * probingIncidence C * Δ) -
          probingIncidence C * Δ) ≤ 0 := by
      have h := hb_min b₀ hb₀_feas
      rwa [hfit₀, weightedFrobSq_zero] at h
    have hge0 : 0 ≤ weightedFrobSq W
        (paramLaplacian A r b * (Θ₀⁻¹ * probingIncidence C * Δ) -
          probingIncidence C * Δ) := weightedFrobSq_nonneg hW.posSemidef _
    have hfrob0 : weightedFrobSq W
        (paramLaplacian A r b * (Θ₀⁻¹ * probingIncidence C * Δ) -
          probingIncidence C * Δ) = 0 := by linarith
    have hres0 := (weightedFrobSq_eq_zero_iff hW _).mp hfrob0
    have hmul : (paramLaplacian A r b * Θ₀⁻¹ * probingIncidence C) * Δ =
        probingIncidence C * Δ := by
      simpa only [Matrix.mul_assoc] using sub_eq_zero.mp hres0
    have hcancel := mul_eq_mul_of_rank_eq_card hrank hmul
    have hinv_eq : (paramLaplacian A r b)⁻¹ * probingIncidence C =
        Θ₀⁻¹ * probingIncidence C := by
      calc (paramLaplacian A r b)⁻¹ * probingIncidence C
          = (paramLaplacian A r b)⁻¹ *
              (paramLaplacian A r b * Θ₀⁻¹ * probingIncidence C) := by rw [hcancel]
        _ = ((paramLaplacian A r b)⁻¹ * paramLaplacian A r b) *
              (Θ₀⁻¹ * probingIncidence C) := by simp only [Matrix.mul_assoc]
        _ = Θ₀⁻¹ * probingIncidence C := by
              rw [nonsing_inv_mul _ hΘ_unit, Matrix.one_mul]
    have hcol : ∀ m ∈ C, ∀ n : N,
        treeResistanceMatrixOption hb_tree w m n =
          treeResistanceMatrixOption hb₀_tree w m n := fun m hm n ↦ by
      have hent := congrFun (congrFun hinv_eq n) ⟨m, hm⟩
      rw [mul_probingIncidence_apply, mul_probingIncidence_apply, ← hRb, ← hR₀] at hent
      have hsymm_b := treeResistanceMatrix_isSymm hb_tree w none
      have hsymm_0 := treeResistanceMatrix_isSymm hb₀_tree w none
      have he1 : treeResistanceMatrixOption hb_tree w m n =
          treeResistanceMatrixOption hb_tree w n m := by
        simpa [treeResistanceMatrixOption_def, transpose_apply] using
          congrFun (congrFun hsymm_b (optionNoneEquiv N n)) (optionNoneEquiv N m)
      have he2 : treeResistanceMatrixOption hb₀_tree w m n =
          treeResistanceMatrixOption hb₀_tree w n m := by
        simpa [treeResistanceMatrixOption_def, transpose_apply] using
          congrFun (congrFun hsymm_0 (optionNoneEquiv N n)) (optionNoneEquiv N m)
      rw [he1, he2, hent]
    refine ⟨hb_bin, hb_tree, fun m hm ↦ ?_⟩
    obtain ⟨hd, hlev⟩ := eq_levelSet_of_treeResistanceMatrixOption_eq_col hb_tree
      hb₀_tree hw_b hw₀ m (hcol m hm)
    have hanc : ∀ k ≤ G₀.vertexLength none (some m),
        ancestorAt hb_tree none (some m) k = ancestorAt hb₀_tree none (some m) k := by
      intro k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        subst hj
        have hj_lt : j < G₀.vertexLength none (some m) := by omega
        have hj_lt_b : j < (energizedSubgraph fromNode toNode b).vertexLength none (some m) := by
          rwa [hd]
        have hs_ne : ancestorAt hb₀_tree none (some m) (j + 1) ≠ none :=
          ancestorAt_ne_root_of_pos hb₀_tree (Nat.succ_pos j) hk
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hs_ne
        have hs_mem0 : (some s : Option N) ∈ levelSet hb₀_tree none (some m) (j + 1) := by
          rw [← hs]; exact ancestorAt_mem_levelSet hb₀_tree hk
        have hs_memb : (some s : Option N) ∈ levelSet hb_tree none (some m) (j + 1) := by
          rwa [hlev (j + 1)]
        have hadj0 : G₀.Adj (ancestorAt hb₀_tree none (some m) j)
            (ancestorAt hb₀_tree none (some m) (j + 1)) :=
          adj_ancestorAt_succ hb₀_tree hj_lt
        have hadjb : (energizedSubgraph fromNode toNode b).Adj
            (ancestorAt hb_tree none (some m) j)
            (ancestorAt hb_tree none (some m) (j + 1)) :=
          adj_ancestorAt_succ hb_tree hj_lt_b
        obtain ⟨_, ℓ₀, _, hℓ₀⟩ := hadj0
        obtain ⟨_, ℓb, _, hℓb⟩ := hadjb
        have hr_eq : r ℓb = r ℓ₀ := by
          rcases eq_or_ne j 0 with rfl | hj0
          · have h1 := treeResistanceMatrixOption_mem_levelSet_one hb₀_tree w (by omega) hs_mem0
            have h2 := treeResistanceMatrixOption_mem_levelSet_one hb_tree w (by omega) hs_memb
            have hw0' : w s(none, ancestorAt hb₀_tree none (some m) 1) = r ℓ₀ := by
              nth_rw 1 [← ancestorAt_zero hb₀_tree none (some m)]
              rw [hℓ₀]
              exact infraResistance_apply hinj r ℓ₀
            have hwb' : w s(none, ancestorAt hb_tree none (some m) 1) = r ℓb := by
              nth_rw 1 [← ancestorAt_zero hb_tree none (some m)]
              rw [hℓb]
              exact infraResistance_apply hinj r ℓb
            rw [← hwb', ← hw0', ← h1, ← h2, hcol m hm s]
          · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
            have hn_ne : ancestorAt hb₀_tree none (some m) j ≠ none :=
              ancestorAt_ne_root_of_pos hb₀_tree hj_pos hj_lt.le
            obtain ⟨n₀, hn₀⟩ := Option.ne_none_iff_exists'.mp hn_ne
            have hn_mem0 : (some n₀ : Option N) ∈ levelSet hb₀_tree none (some m) j := by
              rw [← hn₀]; exact ancestorAt_mem_levelSet hb₀_tree hj_lt.le
            have hn_memb : (some n₀ : Option N) ∈ levelSet hb_tree none (some m) j := by
              rwa [hlev j]
            have h1 := treeResistanceMatrixOption_mem_levelSet_succ hb₀_tree w hj_lt hn_mem0 hs_mem0
            have h2 := treeResistanceMatrixOption_mem_levelSet_succ hb_tree w hj_lt_b
              hn_memb hs_memb
            have hw0' : w s(ancestorAt hb₀_tree none (some m) j,
                ancestorAt hb₀_tree none (some m) (j + 1)) = r ℓ₀ := by
              rw [hℓ₀]; exact infraResistance_apply hinj r ℓ₀
            have hwb' : w s(ancestorAt hb_tree none (some m) j,
                ancestorAt hb_tree none (some m) (j + 1)) = r ℓb := by
              rw [hℓb]; exact infraResistance_apply hinj r ℓb
            rw [hw0'] at h1
            rw [hwb'] at h2
            rw [hcol m hm s, hcol m hm n₀] at h2
            linarith
        have hℓ_eq : ℓb = ℓ₀ := hr_inj hr_eq
        have he_eq : s(ancestorAt hb_tree none (some m) j,
              ancestorAt hb_tree none (some m) (j + 1)) =
            s(ancestorAt hb₀_tree none (some m) j,
              ancestorAt hb₀_tree none (some m) (j + 1)) := by
          rw [hℓb, hℓ₀, hℓ_eq]
        have hmem_succ : ancestorAt hb_tree none (some m) (j + 1) ∈
            levelSet hb₀_tree none (some m) (j + 1) := by
          rw [← hlev (j + 1)]; exact ancestorAt_mem_levelSet hb_tree (by omega)
        have hmem_pair : ancestorAt hb_tree none (some m) (j + 1) ∈
            s(ancestorAt hb₀_tree none (some m) j,
              ancestorAt hb₀_tree none (some m) (j + 1)) := by
          rw [← he_eq]; exact Sym2.mem_mk_right _ _
        simp only [Sym2.mem_iff] at hmem_pair
        rcases hmem_pair with hj_eq | hsucc_eq
        · exfalso
          have hj_mem : ancestorAt hb₀_tree none (some m) j ∈
              levelSet hb₀_tree none (some m) j :=
            ancestorAt_mem_levelSet hb₀_tree hj_lt.le
          rw [← hj_eq] at hj_mem
          exact Set.disjoint_left.mp
            (disjoint_levelSet hb₀_tree none (some m) (Nat.ne_of_lt (Nat.lt_succ_self j)))
            hj_mem hmem_succ
        · exact hsucc_eq
    have hfinset : hb_tree.ancestorFinset none (some m) =
        hb₀_tree.ancestorFinset none (some m) := by
      rw [ancestorFinset_eq_image_ancestorAt hb_tree,
        ancestorFinset_eq_image_ancestorAt hb₀_tree, hd]
      ext u
      simp only [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, (hanc k (hd ▸ hk)).symm⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, hanc k (hd ▸ hk)⟩
    exact ⟨hfinset, fun k _ ↦ hlev k⟩
  · rintro ⟨hb_bin, hb_tree, hprobe⟩
    have hb_feas : IsFeasibleLineStatus fromNode toNode r b :=
      (isFeasibleLineStatus_iff_isTree hloop hinj hr b).mpr ⟨hb_bin, hb_tree⟩
    have hw_b : ∀ e ∈ (energizedSubgraph fromNode toNode b).edgeSet, 0 < w e := fun e _ ↦ hw e
    have hw_b_nz : ∀ e ∈ (energizedSubgraph fromNode toNode b).edgeSet, w e ≠ 0 :=
      fun e he ↦ (hw_b e he).ne'
    have hΘ_eq : paramLaplacian A r b =
        reducedWeightedLaplacianOption (energizedSubgraph fromNode toNode b) w :=
      paramLaplacian_eq_reducedWeightedLaplacianOption hloop hinj r hb_bin
    have hRb : treeResistanceMatrixOption hb_tree w = (paramLaplacian A r b)⁻¹ := by
      rw [hΘ_eq]
      exact treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption hb_tree hw_b_nz
    have hR_col : ∀ m ∈ C, ∀ n : N,
        treeResistanceMatrixOption hb_tree w m n =
          treeResistanceMatrixOption hb₀_tree w m n := fun m hm n ↦ by
      obtain ⟨hA_eq, hN_eq⟩ := hprobe m hm
      have hcard_eq : (hb_tree.ancestorFinset none (some m)).card =
          (hb₀_tree.ancestorFinset none (some m)).card := by rw [hA_eq]
      rw [hb_tree.card_ancestorFinset, hb₀_tree.card_ancestorFinset] at hcard_eq
      change (energizedSubgraph fromNode toNode b).vertexLength none (some m) + 1 =
        G₀.vertexLength none (some m) + 1 at hcard_eq
      have hd : (energizedSubgraph fromNode toNode b).vertexLength none (some m) =
          G₀.vertexLength none (some m) := by omega
      have hanc : ∀ k ≤ G₀.vertexLength none (some m),
          ancestorAt hb_tree none (some m) k = ancestorAt hb₀_tree none (some m) k := by
        intro k hk
        have hs1 : {u | hb_tree.IsAncestor none u (some m)} ∩ levelSet hb_tree none (some m) k =
            {ancestorAt hb_tree none (some m) k} :=
          ancestorSet_inter_levelSet_eq_singleton hb_tree (hd ▸ hk)
        have hs2 : {u | hb₀_tree.IsAncestor none u (some m)} ∩
            levelSet hb₀_tree none (some m) k =
            {ancestorAt hb₀_tree none (some m) k} :=
          ancestorSet_inter_levelSet_eq_singleton hb₀_tree hk
        have hsetA : {u | hb_tree.IsAncestor none u (some m)} =
            {u | hb₀_tree.IsAncestor none u (some m)} := by
          ext u
          simp only [Set.mem_ofPred_eq, ← IsTree.mem_ancestorFinset_iff, hA_eq]
        rw [hsetA, hN_eq k hk, hs2] at hs1
        exact (Set.singleton_eq_singleton_iff.mp hs1).symm
      have hsum_eq : ∀ k ≤ G₀.vertexLength none (some m),
          levelResistanceSum hb_tree w none (some m) k =
            levelResistanceSum hb₀_tree w none (some m) k := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hk_lt_b0 :
              k < (energizedSubgraph fromNode toNode b₀).vertexLength none (some m) := by
            change k < G₀.vertexLength none (some m); omega
          have hk_lt_b :
              k < (energizedSubgraph fromNode toNode b).vertexLength none (some m) := by
            rw [hd]; exact hk_lt_b0
          rw [levelResistanceSum_succ hb_tree w hk_lt_b,
            levelResistanceSum_succ hb₀_tree w hk_lt_b0, ih (by omega),
            hanc k (by omega), hanc (k + 1) hk]
      obtain ⟨k, hnk, -⟩ := existsUnique_mem_levelSet hb₀_tree none (some m) (some n)
      have hk_le : k ≤ G₀.vertexLength none (some m) := mem_levelSet_imp_le hb₀_tree hnk
      have hnk_b : (some n : Option N) ∈ levelSet hb_tree none (some m) k := by
        rwa [hN_eq k hk_le]
      simp only [treeResistanceMatrixOption_apply]
      rw [treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hb_tree
          (m := optionNoneEquiv N m) (n := optionNoneEquiv N n) w hnk_b,
        treeResistanceMatrix_eq_levelResistanceSum_of_mem_levelSet hb₀_tree
          (m := optionNoneEquiv N m) (n := optionNoneEquiv N n) w hnk]
      simp only [optionNoneEquiv_apply, hsum_eq k hk_le]
    have hinv_eq : (paramLaplacian A r b)⁻¹ * probingIncidence C =
        Θ₀⁻¹ * probingIncidence C := by
      ext n m
      rw [mul_probingIncidence_apply, mul_probingIncidence_apply, ← hRb, ← hR₀]
      have hsymm_b := treeResistanceMatrix_isSymm hb_tree w none
      have hsymm_0 := treeResistanceMatrix_isSymm hb₀_tree w none
      have he1 : treeResistanceMatrixOption hb_tree w n m.1 =
          treeResistanceMatrixOption hb_tree w m.1 n := by
        simpa [treeResistanceMatrixOption_def, transpose_apply] using
          congrFun (congrFun hsymm_b (optionNoneEquiv N m.1)) (optionNoneEquiv N n)
      have he2 : treeResistanceMatrixOption hb₀_tree w n m.1 =
          treeResistanceMatrixOption hb₀_tree w m.1 n := by
        simpa [treeResistanceMatrixOption_def, transpose_apply] using
          congrFun (congrFun hsymm_0 (optionNoneEquiv N m.1)) (optionNoneEquiv N n)
      rw [he1, he2, hR_col m.1 m.2 n]
    have hΘ_unit : IsUnit (paramLaplacian A r b).det :=
      isUnit_iff_ne_zero.mpr hb_feas.2.2.det_pos.ne'
    have hfit : paramLaplacian A r b * (Θ₀⁻¹ * probingIncidence C * Δ) -
        probingIncidence C * Δ = 0 := by
      calc paramLaplacian A r b * (Θ₀⁻¹ * probingIncidence C * Δ) - probingIncidence C * Δ
          = (paramLaplacian A r b * (Θ₀⁻¹ * probingIncidence C)) * Δ -
              probingIncidence C * Δ := by simp only [Matrix.mul_assoc]
        _ = (paramLaplacian A r b * ((paramLaplacian A r b)⁻¹ *
              probingIncidence C)) * Δ - probingIncidence C * Δ := by rw [← hinv_eq]
        _ = ((paramLaplacian A r b * (paramLaplacian A r b)⁻¹) *
              probingIncidence C) * Δ - probingIncidence C * Δ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [mul_nonsing_inv _ hΘ_unit, Matrix.one_mul, sub_self]
    refine ⟨hb_feas, fun b' _ ↦ ?_⟩
    rw [hfit, weightedFrobSq_zero]
    exact weightedFrobSq_nonneg hW.posSemidef _

end Verification

end Papers.arxiv_1802_06027
