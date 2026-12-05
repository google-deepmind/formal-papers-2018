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

public import Papers.arxiv_1808_04553.SpectralConnectivity

/-!
# Degree Upper Bounds for the Largest Weighted Clique Laplacian Eigenvalue

This module formalizes Propositions 2.4 and 2.5 from Section 2 of Guha and Dukkipati
(`arXiv:1808.04553v1`), bounding `λ_n = cliqueLapMaxEigenvalue H` by `2 * max_i δ_i` and by
`max_{i ~ j} (δ_i + δ_j)`.

## Main declarations

- **Unit top eigenvector**: `exists_unit_eigenvector_cliqueLapMaxEigenvalue`.
- **Uniform & non-uniform degree bounds (`Propositions 2.4–2.5`)**:
  `cliqueLapMaxEigenvalue_le_two_mul_maxCliqueLapDeg`, `cliqueLapMaxEigenvalue_le_two_mul_max'`,
  `exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_add`,
  `cliqueLapMaxEigenvalue_le_max_adj_cliqueLapDeg_add`,
  `max_adj_cliqueLapDeg_add_le_two_mul_maxCliqueLapDeg`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2 (lines 166–196):
  - Proposition 2.4 (lines 166–177): `cliqueLapMaxEigenvalue_le_two_mul_maxCliqueLapDeg`,
    `cliqueLapMaxEigenvalue_le_two_mul_max'`.
  - Proposition 2.5 (lines 179–196):
    `cliqueLapMaxEigenvalue_le_max_adj_cliqueLapDeg_add`,
    `exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_add`,
    `max_adj_cliqueLapDeg_add_le_two_mul_maxCliqueLapDeg`.

## Implementation notes

- **Proposition 2.5 proof diagonal-scaling hypothesis**: the proof in `fs_conf_05.tex` conjugates
  by `Δ = diag(δ_1, ..., δ_n)`, implicitly assuming `δ_i > 0` for all `i`. The statement remains
  true unconditionally (including with isolated vertices or no edges) by maximizing `|x_i| / δ_i`
  over vertices with `δ_i > 0`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

private lemma bddAbove_pair_image {α : Type*} [Finite α] (P : α → α → Prop) (g : α → α → ℝ) :
    BddAbove {r : ℝ | ∃ i j : α, P i j ∧ r = g i j} := by
  refine BddAbove.mono (t := (fun p : α × α ↦ g p.1 p.2) '' Set.univ) ?_
    (Set.finite_univ.image _).bddAbove
  rintro r ⟨i, j, -, rfl⟩
  exact ⟨(i, j), Set.mem_univ _, rfl⟩

section DegreeBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On a nonempty finite vertex type, there exists a unit eigenvector `x` of `cliqueLapMatrix H ℝ`
with eigenvalue `cliqueLapMaxEigenvalue H`. -/
theorem exists_unit_eigenvector_cliqueLapMaxEigenvalue [Nonempty V] (H : Hypergraph V) :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧
      cliqueLapMatrix H ℝ *ᵥ x = cliqueLapMaxEigenvalue H • x := by
  let hH := isHermitian_cliqueLapMatrix H ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, Fintype.card_pos⟩
  let x : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hx1 : x ⬝ᵥ x = 1 := by
    have hnorm : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 i₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [dotProduct, sq, x, Real.norm_eq_abs, sq_abs] using hnorm
  have heig : cliqueLapMatrix H ℝ *ᵥ x = cliqueLapMaxEigenvalue H • x := by
    rw [hH.mulVec_eigenvectorBasis i₀]
    congr 1
    rw [cliqueLapMaxEigenvalue_def, dite_eq_left Fintype.card_pos, cliqueLapEigenvalues_def]
    have hrev : (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ :
        Fin (Fintype.card V)) = (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev := by
      ext; simp
    rw [hrev, hH.eigenvaluesInc_rev_eq_eigenvalues₀]
    simp [Matrix.IsHermitian.eigenvalues, i₀, e]
  exact ⟨x, hx1, heig⟩

/-- Every finite hypergraph satisfies `λ_n ≤ 2 * max_i δ_i`. -/
theorem cliqueLapMaxEigenvalue_le_two_mul_maxCliqueLapDeg (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H ≤ 2 * sSup (cliqueLapDeg H ℝ '' Set.univ) := by
  by_cases hne : Nonempty V
  · obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_cliqueLapMaxEigenvalue H
    have hquad : x ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ x) = cliqueLapMaxEigenvalue H := by
      rw [heig, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    have hle := Matrix.dotProduct_outLaplacian_mulVec_le_two_mul_outWeight
      (cliqueAdjMatrix_nonneg H) (isSymm_cliqueAdjMatrix H ℝ).isWeightBalanced x
    rw [← cliqueLapMatrix_def, hquad] at hle
    have hbdd : BddAbove (cliqueLapDeg H ℝ '' Set.univ) := (Set.finite_univ.image _).bddAbove
    have hsum : ∑ i : V, (cliqueAdjMatrix H ℝ).outWeight i * x i ^ 2 ≤
        sSup (cliqueLapDeg H ℝ '' Set.univ) * (x ⬝ᵥ x) := by
      calc ∑ i : V, (cliqueAdjMatrix H ℝ).outWeight i * x i ^ 2
          = ∑ i : V, cliqueLapDeg H ℝ i * x i ^ 2 := by simp_rw [outWeight_cliqueAdjMatrix H]
        _ ≤ ∑ i : V, sSup (cliqueLapDeg H ℝ '' Set.univ) * x i ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ i))) (sq_nonneg _)
        _ = sSup (cliqueLapDeg H ℝ '' Set.univ) * (x ⬝ᵥ x) := by
            rw [← Finset.mul_sum]; simp [dotProduct, sq]
    rw [hx1, mul_one] at hsum
    linarith
  · have : IsEmpty V := not_nonempty_iff.mp hne
    rw [cliqueLapMaxEigenvalue_def, dite_eq_right (by simp [Fintype.card_eq_zero])]
    simp [Set.range_eq_empty]

/-- Finite `Finset.univ.image` form of `cliqueLapMaxEigenvalue_le_two_mul_maxCliqueLapDeg` on a
nonempty finite vertex type. -/
theorem cliqueLapMaxEigenvalue_le_two_mul_max' [Nonempty V] (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H ≤
      2 * (Finset.univ.image (cliqueLapDeg H ℝ)).max' (Finset.univ_nonempty.image _) := by
  have hne : (Finset.univ.image (cliqueLapDeg H ℝ)).Nonempty := Finset.univ_nonempty.image _
  have hs : sSup (cliqueLapDeg H ℝ '' Set.univ) =
      (Finset.univ.image (cliqueLapDeg H ℝ)).max' hne := by
    rw [← Finset.coe_univ, ← Finset.coe_image]
    exact hne.csSup_eq_max'
  have hle := cliqueLapMaxEigenvalue_le_two_mul_maxCliqueLapDeg H
  rwa [hs] at hle

private lemma exists_adj_cliqueLapMaxEigenvalue_le_cliqueLapDeg_add {H : Hypergraph V}
    (hpos : 0 < cliqueLapMaxEigenvalue H) :
    ∃ i j : V, H.primalGraph.Adj i j ∧
      cliqueLapMaxEigenvalue H ≤ cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    rw [cliqueLapMaxEigenvalue_def, dite_eq_right (by simp [Fintype.card_eq_zero])] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_cliqueLapMaxEigenvalue H
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hzero_of_deg0 : ∀ k : V, cliqueLapDeg H ℝ k = 0 → x k = 0 := fun k hk ↦ by
    have hA0 : ∀ l : V, cliqueAdjMatrix H ℝ k l = 0 := fun l ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ cliqueAdjMatrix_nonneg H k m).mp
        (by rwa [← cliqueLapDeg_def H ℝ k]) l (Finset.mem_univ l)
    have hrow : (cliqueLapMatrix H ℝ *ᵥ x) k = 0 := by
      rw [cliqueLapMatrix_mulVec_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [hA0 l, zero_mul]
    exact (mul_eq_zero.mp (by simpa [heig] using hrow.symm)).resolve_left hpos.ne'
  let S : Finset V := Finset.univ.filter fun k : V ↦ 0 < cliqueLapDeg H ℝ k
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hx0
  have hk₀S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀,
    lt_of_le_of_ne (cliqueLapDeg_nonneg H k₀)
      (Ne.symm fun h0 ↦ hk₀ (hzero_of_deg0 k₀ h0))⟩
  obtain ⟨i, hiS, himax⟩ :=
    Finset.exists_max_image S (fun k ↦ |x k| / cliqueLapDeg H ℝ k) ⟨k₀, hk₀S⟩
  have hi_deg : 0 < cliqueLapDeg H ℝ i := (Finset.mem_filter.mp hiS).2
  set M : ℝ := |x i| / cliqueLapDeg H ℝ i
  have hM_pos : 0 < M :=
    (div_pos (abs_pos.mpr hk₀) (Finset.mem_filter.mp hk₀S).2).trans_le (himax k₀ hk₀S)
  have hxi_eq : |x i| = M * cliqueLapDeg H ℝ i := by dsimp [M]; field_simp [hi_deg.ne']
  have hxi_pos : 0 < |x i| := hxi_eq ▸ mul_pos hM_pos hi_deg
  have hbound : ∀ k : V, |x k| ≤ M * cliqueLapDeg H ℝ k := fun k ↦ by
    by_cases hkS : k ∈ S
    · exact (div_le_iff₀ (Finset.mem_filter.mp hkS).2).mp (himax k hkS)
    · have hk0 : cliqueLapDeg H ℝ k = 0 := le_antisymm
        (by simpa [S, Finset.mem_filter] using hkS) (cliqueLapDeg_nonneg H k)
      rw [hzero_of_deg0 k hk0, hk0, abs_zero, mul_zero]
  let N_i : Finset V := Finset.univ.filter fun l : V ↦ H.primalGraph.Adj i l
  have hNi_ne : N_i.Nonempty := by
    obtain ⟨l, _, hl⟩ :=
      (Finset.sum_pos_iff_of_nonneg fun m _ ↦ cliqueAdjMatrix_nonneg H i m).mp
        (by rwa [← cliqueLapDeg_def H ℝ i])
    exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l,
      (cliqueAdjMatrix_pos_iff_primalGraph_adj H i l).mp hl⟩⟩
  obtain ⟨j, hjN, hjmax⟩ := Finset.exists_max_image N_i (cliqueLapDeg H ℝ) hNi_ne
  have hrow_eq : cliqueLapMaxEigenvalue H * x i =
      cliqueLapDeg H ℝ i * x i - ∑ l : V, cliqueAdjMatrix H ℝ i l * x l := by
    have h1 : (cliqueLapMatrix H ℝ *ᵥ x) i = cliqueLapMaxEigenvalue H * x i := by simp [heig]
    rw [← h1, cliqueLapMatrix_mulVec_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← cliqueLapDeg_def H ℝ i]
  have habs_le : cliqueLapMaxEigenvalue H * |x i| ≤
      cliqueLapDeg H ℝ i * |x i| + ∑ l : V, cliqueAdjMatrix H ℝ i l * |x l| := by
    calc cliqueLapMaxEigenvalue H * |x i|
        = |cliqueLapDeg H ℝ i * x i - ∑ l : V, cliqueAdjMatrix H ℝ i l * x l| := by
          rw [← hrow_eq, abs_mul, abs_of_pos hpos]
      _ ≤ |cliqueLapDeg H ℝ i * x i| + |∑ l : V, cliqueAdjMatrix H ℝ i l * x l| :=
          abs_sub _ _
      _ ≤ cliqueLapDeg H ℝ i * |x i| + ∑ l : V, |cliqueAdjMatrix H ℝ i l * x l| := by
          rw [abs_mul, abs_of_pos hi_deg]; gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ = cliqueLapDeg H ℝ i * |x i| + ∑ l : V, cliqueAdjMatrix H ℝ i l * |x l| := by
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
            rw [abs_mul, abs_of_nonneg (cliqueAdjMatrix_nonneg H i l)]
  have hsum_le : ∑ l : V, cliqueAdjMatrix H ℝ i l * |x l| ≤ cliqueLapDeg H ℝ j * |x i| := by
    calc ∑ l : V, cliqueAdjMatrix H ℝ i l * |x l|
        ≤ ∑ l : V, cliqueAdjMatrix H ℝ i l * (M * cliqueLapDeg H ℝ j) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          by_cases hlN : l ∈ N_i
          · exact mul_le_mul_of_nonneg_left
              ((hbound l).trans (mul_le_mul_of_nonneg_left (hjmax l hlN) hM_pos.le))
              (cliqueAdjMatrix_nonneg H i l)
          · have hA0 : cliqueAdjMatrix H ℝ i l = 0 := by
              have hnot : ¬ 0 < cliqueAdjMatrix H ℝ i l := by
                rw [cliqueAdjMatrix_pos_iff_primalGraph_adj]
                simpa [N_i, Finset.mem_filter] using hlN
              exact le_antisymm (le_of_not_gt hnot) (cliqueAdjMatrix_nonneg H i l)
            rw [hA0, zero_mul, zero_mul]
      _ = cliqueLapDeg H ℝ j * |x i| := by
          rw [← Finset.sum_mul, ← cliqueLapDeg_def H ℝ i, hxi_eq]; ring
  exact ⟨i, j, (Finset.mem_filter.mp hjN).2,
    le_of_mul_le_mul_right (by linarith) hxi_pos⟩

/-- When `H.primalGraph` has at least one edge, some adjacent pair `(i, j)` satisfies
`cliqueLapMaxEigenvalue H ≤ cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j`. -/
theorem exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_add {H : Hypergraph V}
    (hadj : ∃ i j : V, H.primalGraph.Adj i j) :
    ∃ i j : V, H.primalGraph.Adj i j ∧
      cliqueLapMaxEigenvalue H ≤ cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j := by
  rcases eq_or_lt_of_le (cliqueLapMaxEigenvalue_nonneg H) with h0 | hpos
  · obtain ⟨i, j, hij⟩ := hadj
    exact ⟨i, j, hij, h0.symm.trans_le
      (add_nonneg (cliqueLapDeg_nonneg H i) (cliqueLapDeg_nonneg H j))⟩
  · exact exists_adj_cliqueLapMaxEigenvalue_le_cliqueLapDeg_add hpos

/-- Unconditional maximum adjacent Laplacian degree-sum bound for `cliqueLapMaxEigenvalue H`. -/
theorem cliqueLapMaxEigenvalue_le_max_adj_cliqueLapDeg_add (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H ≤ sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j} := by
  set S := {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
    r = cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j}
  have hbdd : BddAbove S := bddAbove_pair_image _ _
  rcases eq_or_lt_of_le (cliqueLapMaxEigenvalue_nonneg H) with h0 | hpos
  · rw [← h0]
    rcases S.eq_empty_or_nonempty with hemp | ⟨r, hr⟩
    · simp [hemp]
    · obtain ⟨i, j, hij, rfl⟩ := hr
      exact (add_nonneg (cliqueLapDeg_nonneg H i) (cliqueLapDeg_nonneg H j)).trans
        (le_csSup hbdd ⟨i, j, hij, rfl⟩)
  · obtain ⟨i, j, hij, hle⟩ := exists_adj_cliqueLapMaxEigenvalue_le_cliqueLapDeg_add hpos
    exact hle.trans (le_csSup hbdd ⟨i, j, hij, rfl⟩)

end DegreeBounds

section DegreeBoundsComparison

variable {V : Type*} [Fintype V]

/-- The maximum adjacent Laplacian degree-sum bound improves `2 * max_i δ_i`. -/
theorem max_adj_cliqueLapDeg_add_le_two_mul_maxCliqueLapDeg (H : Hypergraph V) :
    sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j} ≤
      2 * sSup (cliqueLapDeg H ℝ '' Set.univ) := by
  set S := {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
    r = cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j}
  have hbdd : BddAbove (cliqueLapDeg H ℝ '' Set.univ) := (Set.finite_univ.image _).bddAbove
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      linarith [(cliqueLapDeg_nonneg H (R := ℝ) v₀).trans
        (le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ v₀)))]
    · have : IsEmpty V := not_nonempty_iff.mp hV
      simp [Set.range_eq_empty]
  · refine csSup_le hne ?_
    rintro _ ⟨i, j, -, rfl⟩
    linarith [le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ i)),
      le_csSup hbdd (Set.mem_image_of_mem _ (Set.mem_univ j))]

end DegreeBoundsComparison

end Papers.arxiv_1808_04553
