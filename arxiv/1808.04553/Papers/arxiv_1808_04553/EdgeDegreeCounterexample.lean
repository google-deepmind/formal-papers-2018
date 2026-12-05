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

public import Papers.arxiv_1808_04553.ZhuBounds
public import Papers.arxiv_1808_04553.ZhuCounterexamples

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Hyperedge Degree-Sum Counterexample (`Example 2.9`)

This module formalizes lines 245–253 (including Example 2.9) from Section 2 of Guha and Dukkipati
(`arXiv:1808.04553v1`). For simple graphs, `λ_n ≤ max_{i ~ j} (d_i + d_j)`, whereas the naive
hyperedge degree-sum analogue `λ_n ≤ max_{e ∈ E} ∑_{i ∈ e} d_i` fails on the connected `3`-uniform
hypergraph `exampleTwoNine = {{0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {2, 3, 4}}` (`8 < 6 + √5 = λ_n`).
The same hypergraph also provides an additional connected `3`-uniform counterexample to the
unadjusted Zhu-degree bound (`claimedZhuBound ≤ 4 < 8 < λ_n`).

## Main declarations

- **Simple-graph adjacent degree-sum bound**: `simpleGraph_maxLapEigenvalue_le_max_adj_degree_add`.
- **Hyperedge degree-sum counterexample (`Example 2.9`)**: `exampleTwoNine`,
  `exampleTwoNine_isUniform`, `exampleTwoNine_isConnected`, `exampleTwoNine_edge_degree_sum_eq`,
  `exampleTwoNine_max_edge_degree_sum`,
  `exampleTwoNine_max_edge_degree_sum_lt_cliqueLapMaxEigenvalue`,
  `exampleTwoNine_cliqueLapMatrix_charpoly`, `exampleTwoNine_cliqueLapMaxEigenvalue_eq`,
  `exampleTwoNine_eight_lt_cliqueLapMaxEigenvalue`, `exampleTwoNine_cliqueLapMaxEigenvalue_approx`,
  `not_claimedZhuBound_exampleTwoNine`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2 (lines 245–253):
  - Line 247: `simpleGraph_maxLapEigenvalue_le_max_adj_degree_add`.
  - Lines 248–253 (Example 2.9): `exampleTwoNine`, `exampleTwoNine_isUniform`,
    `exampleTwoNine_isConnected`, `exampleTwoNine_edge_degree_sum_eq`,
    `exampleTwoNine_max_edge_degree_sum`, `exampleTwoNine_cliqueLapMatrix_charpoly`,
    `exampleTwoNine_cliqueLapMaxEigenvalue_eq`, `exampleTwoNine_eight_lt_cliqueLapMaxEigenvalue`,
    `exampleTwoNine_cliqueLapMaxEigenvalue_approx`,
    `exampleTwoNine_max_edge_degree_sum_lt_cliqueLapMaxEigenvalue`.
  - Line 203 & Theorem 2.8 additional disproof: `not_claimedZhuBound_exampleTwoNine`.

## Formalization notes

- **Line 203 and Theorem 2.8**: `not_claimedZhuBound_exampleTwoNine` shows that the connected
  `3`-uniform hypergraph `exampleTwoNine` from Example 2.9 also violates the unadjusted Zhu bound
  (`claimedZhuBound exampleTwoNine ≤ 4 < 6 + √5 = cliqueLapMaxEigenvalue exampleTwoNine`; see
  `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

/-! ### 1. Simple-Graph Adjacent Degree-Sum Bound -/

section SimpleGraphDegreeSum

variable {V : Type*} [Fintype V]

/-- For any finite simple graph `G`, `G.maxLapEigenvalue ≤ max_{i ~ j} (d_i + d_j)`. -/
theorem simpleGraph_maxLapEigenvalue_le_max_adj_degree_add (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxLapEigenvalue ≤
      sSup {r : ℝ | ∃ i j : V, G.Adj i j ∧ r = (G.degree i : ℝ) + (G.degree j : ℝ)} := by
  classical
  exact (simpleGraph_maxLapEigenvalue_le_zhu_degree G).trans
    (simpleGraph_zhu_degree_le_max_adj_degree_add G)

end SimpleGraphDegreeSum

/-! ### 2. Hyperedge Degree-Sum Counterexample -/

section EdgeDegreeCounterexample

private lemma degree_eq_card_filter_of_edgeFinset_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {S : Finset (Finset V)} (hS : H.edgeFinset = S) (v : V) :
    H.degree v = (S.filter fun e ↦ v ∈ e).card := by
  rw [← H.card_incEdgeFinset v]
  congr 1; ext e
  rw [mem_incEdgeFinset, ← mem_edgeFinset, hS, Finset.mem_filter]

private lemma primalGraph_adj_iff_of_edgeFinset_eq {V : Type*} [Fintype V] {H : Hypergraph V}
    {S : Finset (Finset V)} (hS : H.edgeFinset = S) (i j : V) :
    H.primalGraph.Adj i j ↔ i ≠ j ∧ ∃ e ∈ S, i ∈ e ∧ j ∈ e := by
  classical
  rw [← cliqueAdjMatrix_pos_iff_primalGraph_adj H, cliqueAdjMatrix_apply_eq_cliqueAdjCount,
    cliqueAdjCount_eq_of_edgeFinset_eq hS]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Finset.card_pos, Finset.Nonempty]

/-- The `3`-uniform hypergraph `{{0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {2, 3, 4}}` on `Fin 5`. -/
def exampleTwoNine : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {2, 3, 4}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma exampleTwoNine_edgeFinset :
    exampleTwoNine.edgeFinset =
      {({0, 1, 2} : Finset (Fin 5)), {0, 1, 3}, {1, 2, 4}, {2, 3, 4}} := by
  ext s
  simp only [mem_edgeFinset, exampleTwoNine, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton]
  have h1 : (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) = {0, 1, 2} := by simp
  have h2 : (({0, 1, 3} : Finset (Fin 5)) : Set (Fin 5)) = {0, 1, 3} := by simp
  have h3 : (({1, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) = {1, 2, 4} := by simp
  have h4 : (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) = {2, 3, 4} := by simp
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (Finset.coe_injective (h.trans h1.symm))
    · exact Or.inr (Or.inl (Finset.coe_injective (h.trans h2.symm)))
    · exact Or.inr (Or.inr (Or.inl (Finset.coe_injective (h.trans h3.symm))))
    · exact Or.inr (Or.inr (Or.inr (Finset.coe_injective (h.trans h4.symm))))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [Or.inl h1, Or.inr (Or.inl h2), Or.inr (Or.inr (Or.inl h3)),
      Or.inr (Or.inr (Or.inr h4))]

private lemma exampleTwoNine_primalGraph_adj (i j : Fin 5) :
    exampleTwoNine.primalGraph.Adj i j ↔
      i ≠ j ∧ ∃ e ∈ ({({0, 1, 2} : Finset (Fin 5)), {0, 1, 3}, {1, 2, 4}, {2, 3, 4}} :
        Finset (Finset (Fin 5))), i ∈ e ∧ j ∈ e :=
  primalGraph_adj_iff_of_edgeFinset_eq exampleTwoNine_edgeFinset i j

private lemma ncard_triple_fin_five {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set (Fin 5)).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

/-- `exampleTwoNine` is `3`-uniform. -/
theorem exampleTwoNine_isUniform : exampleTwoNine.IsUniform 3 := by
  rintro e (rfl | rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, ncard_triple_fin_five (by decide)
    (by decide) (by decide)⟩

/-- `exampleTwoNine` is connected. -/
theorem exampleTwoNine_isConnected : exampleTwoNine.IsConnected := by
  refine (isConnected_iff_primalGraph_connected (H := exampleTwoNine) rfl).mpr ?_
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun v ↦ ?_⟩
  fin_cases v
  · exact SimpleGraph.Adj.reachable ((exampleTwoNine_primalGraph_adj 1 0).mpr (by decide))
  · exact SimpleGraph.Reachable.refl 1
  · exact SimpleGraph.Adj.reachable ((exampleTwoNine_primalGraph_adj 1 2).mpr (by decide))
  · exact SimpleGraph.Adj.reachable ((exampleTwoNine_primalGraph_adj 1 3).mpr (by decide))
  · exact SimpleGraph.Adj.reachable ((exampleTwoNine_primalGraph_adj 1 4).mpr (by decide))

private lemma exampleTwoNine_degree (v : Fin 5) :
    exampleTwoNine.degree v = if v = 1 ∨ v = 2 then 3 else 2 := by
  rw [degree_eq_card_filter_of_edgeFinset_eq exampleTwoNine_edgeFinset]
  fin_cases v <;> decide

/-- The degree sum on hyperedge `{1, 2, 4}` (corresponding to `{2, 3, 5}` in `1`-indexed notation)
equals `8`. -/
theorem exampleTwoNine_edge_degree_sum_eq :
    exampleTwoNine.degree 1 + exampleTwoNine.degree 2 + exampleTwoNine.degree 4 = 8 := by
  simp_rw [exampleTwoNine_degree]
  decide

/-- The maximum hyperedge degree sum in `exampleTwoNine` equals `8`. -/
theorem exampleTwoNine_max_edge_degree_sum :
    sSup {r : ℕ | ∃ e ∈ exampleTwoNine.edgeFinset, r = ∑ i ∈ e, exampleTwoNine.degree i} = 8 := by
  have h8 : 8 ∈ {r : ℕ | ∃ e ∈ exampleTwoNine.edgeFinset,
      r = ∑ i ∈ e, exampleTwoNine.degree i} :=
    ⟨{1, 2, 4}, by rw [exampleTwoNine_edgeFinset]; simp, by simp_rw [exampleTwoNine_degree]; decide⟩
  have hle : ∀ e ∈ exampleTwoNine.edgeFinset, ∑ i ∈ e, exampleTwoNine.degree i ≤ 8 := by
    intro e he; rw [exampleTwoNine_edgeFinset] at he; simp_rw [exampleTwoNine_degree]
    revert e he; decide
  exact le_antisymm (csSup_le ⟨8, h8⟩ fun r ⟨e, he, hr⟩ ↦ hr ▸ hle e he)
    (le_csSup ⟨8, fun r ⟨e, he, hr⟩ ↦ hr ▸ hle e he⟩ h8)

private def exampleTwoNineLapInt : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![![4, -2, -1, -1, 0], ![-2, 6, -2, -1, -1], ![-1, -2, 6, -1, -2],
    ![-1, -1, -1, 4, -1], ![0, -1, -2, -1, 4]]

private lemma exampleTwoNine_cliqueLapMatrix_eq :
    cliqueLapMatrix exampleTwoNine ℝ = exampleTwoNineLapInt.map (Int.castRingHom ℝ) := by
  let A_nat : Matrix (Fin 5) (Fin 5) ℕ :=
    Matrix.of ![![0, 2, 1, 1, 0], ![2, 0, 2, 1, 1], ![1, 2, 0, 1, 2],
      ![1, 1, 1, 0, 1], ![0, 1, 2, 1, 0]]
  have hA : ∀ i j : Fin 5, cliqueAdjCount exampleTwoNine i j = A_nat i j := fun i j ↦ by
    rw [cliqueAdjCount_eq_of_edgeFinset_eq exampleTwoNine_edgeFinset]
    fin_cases i <;> fin_cases j <;> decide
  ext i j
  rw [cliqueLapMatrix_apply, cliqueLapDeg_def]
  simp_rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, hA]
  by_cases hij : i = j
  · subst hij
    have hnat : (∑ l : Fin 5, A_nat i l) = (exampleTwoNineLapInt i i).toNat := by
      fin_cases i <;> decide
    have hcast := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hcast
    simp only [↓reduceIte, Matrix.map_apply, eq_intCast, hcast]
    fin_cases i <;> norm_num [exampleTwoNineLapInt]
  · simp only [hij, ↓reduceIte, Matrix.map_apply, eq_intCast]
    have hneg : -(A_nat i j : ℤ) = exampleTwoNineLapInt i j := by
      fin_cases i <;> fin_cases j <;> simp_all [A_nat, exampleTwoNineLapInt]
    exact_mod_cast hneg

/-- Exact characteristic polynomial of `cliqueLapMatrix exampleTwoNine ℝ`:
`X * (X - 5) * (X - 7) * (X ^ 2 - 12 * X + 31)`. -/
theorem exampleTwoNine_cliqueLapMatrix_charpoly :
    (cliqueLapMatrix exampleTwoNine ℝ).charpoly =
      Polynomial.X * (Polynomial.X - 5) * (Polynomial.X - 7) *
        (Polynomial.X ^ 2 - 12 * Polynomial.X + 31) := by
  rw [exampleTwoNine_cliqueLapMatrix_eq]
  let P_int : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.of ![![1, 1, 1, 1, 0], ![1, 1, -1, 0, 1], ![1, 1, -1, 0, -1],
      ![1, -4, 0, 0, 0], ![1, 1, 1, -1, 0]]
  let Q20_int : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.of ![![4, 4, 4, 4, 4], ![1, 1, 1, -4, 1], ![5, -5, -5, 0, 5],
      ![10, 0, 0, 0, -10], ![0, 10, -10, 0, 0]]
  let B_int : Matrix (Fin 5) (Fin 5) ℤ :=
    Matrix.of ![![0, 0, 0, 0, 0], ![0, 5, 0, 0, 0], ![0, 0, 7, 0, 0],
      ![0, 0, 0, 4, -1], ![0, 0, 0, -1, 8]]
  have hPQ_int : ∀ i j : Fin 5, (P_int * Q20_int) i j = if i = j then 20 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hQLP_int : ∀ i j : Fin 5,
      (Q20_int * (exampleTwoNineLapInt * P_int)) i j = 20 * B_int i j := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let L : Matrix (Fin 5) (Fin 5) ℝ := exampleTwoNineLapInt.map f
  let P : Matrix (Fin 5) (Fin 5) ℝ := P_int.map f
  let Q : Matrix (Fin 5) (Fin 5) ℝ := (20 : ℝ)⁻¹ • (Q20_int.map f)
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 5, 7]
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, -1], ![-1, 8]]
  let B : Matrix (Fin 5) (Fin 5) ℝ :=
    (Matrix.fromBlocks D 0 0 B₂).reindex (@finSumFinEquiv 3 2) (@finSumFinEquiv 3 2)
  have hPQ : P * Q = 1 := by
    ext i j
    have h := congrArg (Int.cast (R := ℝ)) (hPQ_int i j)
    simp only [Matrix.mul_apply, Matrix.map_apply, P, Q, f, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, eq_intCast] at h ⊢
    push_cast at h
    have hpull : ∑ x : Fin 5, (P_int i x : ℝ) * ((20 : ℝ)⁻¹ * (Q20_int x j : ℝ)) =
        (20 : ℝ)⁻¹ * ∑ x : Fin 5, (P_int i x : ℝ) * (Q20_int x j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, h]; split_ifs <;> norm_num
  have hB_eq : B_int.map f = B := by
    let D_int : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![0, 5, 7]
    let B₂_int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![4, -1], ![-1, 8]]
    have hB_int : B_int =
        (Matrix.fromBlocks D_int 0 0 B₂_int).reindex
          (@finSumFinEquiv 3 2) (@finSumFinEquiv 3 2) := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hB_int]
    ext i j
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, B]
    rcases (@finSumFinEquiv 3 2).symm i with i1 | i2 <;>
      rcases (@finSumFinEquiv 3 2).symm j with j1 | j2
    · fin_cases i1 <;> fin_cases j1 <;> simp [D_int, D, f]
    · simp [f]
    · simp [f]
    · fin_cases i2 <;> fin_cases j2 <;> simp [B₂_int, B₂, f]
  have hQLP : Q * (L * P) = B := by
    ext i j
    have h := congrArg (Int.cast (R := ℝ)) (hQLP_int i j)
    rw [← hB_eq]
    simp only [Matrix.mul_apply, Matrix.map_apply, Q, L, P, f, Matrix.smul_apply, smul_eq_mul,
      eq_intCast] at h ⊢
    push_cast at h
    have hpull : ∑ x : Fin 5, (20 : ℝ)⁻¹ * (Q20_int i x : ℝ) *
          ∑ y : Fin 5, (exampleTwoNineLapInt x y : ℝ) * (P_int y j : ℝ) =
        (20 : ℝ)⁻¹ * ∑ x : Fin 5, (Q20_int i x : ℝ) *
          ∑ y : Fin 5, (exampleTwoNineLapInt x y : ℝ) * (P_int y j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull, h]
    ring
  have hchar : L.charpoly = B.charpoly := by
    calc L.charpoly = (1 * L).charpoly := by rw [one_mul]
      _ = ((P * Q) * L).charpoly := by rw [hPQ]
      _ = (P * (Q * L)).charpoly := by rw [Matrix.mul_assoc]
      _ = ((Q * L) * P).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (Q * (L * P)).charpoly := by rw [Matrix.mul_assoc]
      _ = B.charpoly := by rw [hQLP]
  have hB : B.charpoly = D.charpoly * B₂.charpoly := by
    change ((Matrix.fromBlocks D 0 0 B₂).reindex
      (@finSumFinEquiv 3 2) (@finSumFinEquiv 3 2)).charpoly = _
    rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]
  have hD : D.charpoly = Polynomial.X * (Polynomial.X - 5) * (Polynomial.X - 7) := by
    dsimp [D]
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three,
      show (![0, 5, 7] : Fin 3 → ℝ) 0 = 0 from rfl,
      show (![0, 5, 7] : Fin 3 → ℝ) 1 = 5 from rfl,
      show (![0, 5, 7] : Fin 3 → ℝ) 2 = 7 from rfl]
    simp only [Polynomial.C_0, map_ofNat, sub_zero]
  have hB₂ : B₂.charpoly = Polynomial.X ^ 2 - 12 * Polynomial.X + 31 := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [B₂, map_ofNat]
    ring
  exact hchar.trans (by rw [hB, hD, hB₂])

/-- Exact maximum clique Laplacian eigenvalue of `exampleTwoNine`: `6 + √5`. -/
theorem exampleTwoNine_cliqueLapMaxEigenvalue_eq :
    cliqueLapMaxEigenvalue exampleTwoNine = 6 + Real.sqrt 5 := by
  have hge : 6 + Real.sqrt 5 ≤ cliqueLapMaxEigenvalue exampleTwoNine := by
    let u : Fin 5 → ℝ := ![1, -(2 + Real.sqrt 5), 2 + Real.sqrt 5, 0, -1]
    refine le_cliqueLapMaxEigenvalue_of_eigenvector exampleTwoNine (u := u)
      (fun h0 ↦ by have := congrFun h0 0; norm_num [u] at this) ?_
    rw [exampleTwoNine_cliqueLapMatrix_eq]
    ext i
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    fin_cases i <;>
      simp [exampleTwoNineLapInt, u, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> nlinarith
  have hle : cliqueLapMaxEigenvalue exampleTwoNine ≤ 6 + Real.sqrt 5 := by
    obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_cliqueLapMaxEigenvalue exampleTwoNine
    have hspec : cliqueLapMaxEigenvalue exampleTwoNine ∈
        spectrum ℝ (cliqueLapMatrix exampleTwoNine ℝ) := by
      rw [← Matrix.spectrum_toLin']
      exact (Module.End.hasEigenvalue_of_hasEigenvector (x := x)
        ⟨by rw [Module.End.mem_genEigenspace_one, Matrix.toLin'_apply]; exact heig,
          fun h0 ↦ by simp [h0] at hx1⟩).mem_spectrum
    have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hspec
    rw [exampleTwoNine_cliqueLapMatrix_charpoly] at hroot
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, mul_eq_zero] at hroot
    have h2 : 2 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    rcases hroot with ((h0 | h5) | h7) | hquad
    · linarith
    · linarith
    · linarith
    · set μ := cliqueLapMaxEigenvalue exampleTwoNine
      have hfac : (μ - (6 + Real.sqrt 5)) * (μ - (6 - Real.sqrt 5)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2' <;> linarith [Real.sqrt_nonneg 5]
  exact le_antisymm hle hge

/-- `8 < cliqueLapMaxEigenvalue exampleTwoNine`. -/
theorem exampleTwoNine_eight_lt_cliqueLapMaxEigenvalue :
    8 < cliqueLapMaxEigenvalue exampleTwoNine := by
  rw [exampleTwoNine_cliqueLapMaxEigenvalue_eq]
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 5)]

/-- The maximum hyperedge degree sum of `exampleTwoNine` is strictly smaller than its largest
weighted clique Laplacian eigenvalue (`8 < 6 + √5`). -/
theorem exampleTwoNine_max_edge_degree_sum_lt_cliqueLapMaxEigenvalue :
    ((sSup {r : ℕ | ∃ e ∈ exampleTwoNine.edgeFinset,
      r = ∑ i ∈ e, exampleTwoNine.degree i} : ℕ) : ℝ) <
      cliqueLapMaxEigenvalue exampleTwoNine := by
  rw [exampleTwoNine_max_edge_degree_sum, Nat.cast_ofNat]
  exact exampleTwoNine_eight_lt_cliqueLapMaxEigenvalue

/-- Decimal interval enclosing `cliqueLapMaxEigenvalue exampleTwoNine`: `8.23 < λ_n < 8.24`. -/
theorem exampleTwoNine_cliqueLapMaxEigenvalue_approx :
    (8.23 : ℝ) < cliqueLapMaxEigenvalue exampleTwoNine ∧
      cliqueLapMaxEigenvalue exampleTwoNine < 8.24 := by
  rw [exampleTwoNine_cliqueLapMaxEigenvalue_eq]
  have hlo : (2.23 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 5 < 2.24 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- `exampleTwoNine` (`3`-uniform, connected) also refutes `claimedZhuBound` (`4 < 8 < λ_n`). -/
theorem not_claimedZhuBound_exampleTwoNine :
    V(exampleTwoNine) = Set.univ ∧ exampleTwoNine.IsConnected ∧ exampleTwoNine.IsUniform 3 ∧
      claimedZhuBound exampleTwoNine < cliqueLapMaxEigenvalue exampleTwoNine := by
  have hadj01 : exampleTwoNine.primalGraph.Adj 0 1 :=
    (exampleTwoNine_primalGraph_adj 0 1).mpr (by decide)
  have hle : claimedZhuBound exampleTwoNine ≤ 4 := by
    refine claimedZhuBound_le_of_forall hadj01 fun i j hij ↦ ?_
    rw [isUniform_minRank_eq exampleTwoNine_isUniform ⟨{0, 1, 2}, Or.inl rfl⟩,
      exampleTwoNine_isUniform.maxRank_eq ⟨{0, 1, 2}, Or.inl rfl⟩,
      show (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 1) = 1 by norm_num, one_mul]
    refine claimedZhuPairBound_le_nat exampleTwoNine_primalGraph_adj
      ((exampleTwoNine_primalGraph_adj i j).mp hij) 4 ?_
    simp_rw [exampleTwoNine_degree]
    fin_cases i <;> fin_cases j <;> decide
  exact ⟨rfl, exampleTwoNine_isConnected, exampleTwoNine_isUniform,
    hle.trans_lt (lt_trans (by norm_num) exampleTwoNine_eight_lt_cliqueLapMaxEigenvalue)⟩

end EdgeDegreeCounterexample

end Papers.arxiv_1808_04553
