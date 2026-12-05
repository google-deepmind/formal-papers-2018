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

public import Papers.arxiv_1808_04553.ConnectivityBounds
public import Papers.arxiv_1808_04553.SimpleGraphBridge

import Mathlib.Tactic.FinCases

/-!
# Connectivity Examples, Max-Cut Counterexamples, and Boundary Non-Uniqueness

This module formalizes Example 3.5 (`exampleConnH`, `exampleConnHp`) from Section 3 (lines
313–333), counterexamples to the printed `k_max - 1` denominator in Theorem 3.3
(`not_maxCut_le_maxRank_exampleConnHp`, `not_maxCut_le_maxRank_fin_four`), and the Section 4
(line 341) boundary non-uniqueness witness (`singleEdgeFour_edgeBoundary_ne_top`) of Guha and
Dukkipati (`arXiv:1808.04553v1`).

## Main declarations

- **Uniform connectivity example (`Example 3.5`, `H`)**: `exampleConnH`, `exampleConnH_isUniform`,
  `exampleConnH_ranks`, `exampleConnH_isConnected`, `exampleConnH_cliqueLapEigenvalues`,
  `exampleConnH_eigenvalues_summary`, `exampleConnH_maxCut`, `exampleConnH_boundaries`.
- **Non-uniform connectivity example (`Example 3.5`, `H'`)**: `exampleConnHp`,
  `exampleConnHp_ranks`, `exampleConnHp_isConnected`, `exampleConnHp_cliqueLapEigenvalues`,
  `exampleConnHp_eigenvalues_summary`, `exampleConnHp_boundaries`.
- **Max-cut `k_max - 1` counterexamples (`Theorem 3.3`)**: `not_maxCut_le_maxRank_exampleConnHp`,
  `not_maxCut_le_maxRank_fin_four`.
- **Boundary non-uniqueness (`Section 4`, line 341)**: `singleEdgeFour_edgeBoundary_ne_top`.

## Implementation notes

- In Example 3.5 (line 321), the displayed ceiling arithmetic for `B = {1, 2, 3}` in `exampleConnH`
  writes `8 * 6` in the denominator where Lemma 3.1 gives `k_max^2 * n = 9 * 6`; both evaluate to
  `⌈72 / 54⌉ = 2 = ⌈72 / 48⌉`, and `exampleConnH_boundaries` verifies both expressions.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`):
  - Section 3, Theorem 3.3 counterexamples (line 296): `not_maxCut_le_maxRank_exampleConnHp`,
    `not_maxCut_le_maxRank_fin_four`.
  - Section 3, Example 3.5 (lines 313–333): `exampleConnH`, `exampleConnH_cliqueLapEigenvalues`,
    `exampleConnH_maxCut`, `exampleConnH_boundaries`, `exampleConnHp`,
    `exampleConnHp_cliqueLapEigenvalues`, `exampleConnHp_boundaries`.
  - Section 4 (line 341): `singleEdgeFour_edgeBoundary_ne_top`.

## Formalization notes

- **Printed rank parameter in Theorem 3.3 (line 296)**: `not_maxCut_le_maxRank_exampleConnHp`
  (`7 / 2 < 4`) and `not_maxCut_le_maxRank_fin_four` (`2 < 3`) show that replacing `minRank - 1`
  by `maxRank - 1` in the max-cut upper bound fails on connected non-uniform hypergraphs with
  `2 ≤ minRank` (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

section ConnectivityExamples

private lemma eigenvaluesInc_eq_of_orthogonal_eigenvectors {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u : Fin n → (Fin n → ℝ)) (lam : Fin n → ℝ) (hlam : Monotone lam)
    (hu0 : ∀ k, u k ≠ 0) (hu_orth : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0)
    (heig : ∀ k, A *ᵥ u k = lam k • u k) :
    hA.eigenvaluesInc = fun i ↦ lam (Fin.cast (Fintype.card_fin n) i) := by
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot : u i ⬝ᵥ (∑ j : Fin n, c j • u j) = 0 := by rw [hc, dotProduct_zero]
    have hsum : u i ⬝ᵥ (∑ j : Fin n, c j • u j) = ∑ j : Fin n, c j * (u i ⬝ᵥ u j) := by
      simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [show ∀ x : Fin n, u i x * (c j * u j x) = c j * (u i x * u j x) from fun _ ↦ by ring]
    rw [hsum, Finset.sum_eq_single i (fun j _ hji ↦ by rw [hu_orth i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hdot
    have hpos : (0 : ℝ) < u i ⬝ᵥ u i := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp (hu0 i)
      exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
        ⟨v, Finset.mem_univ v, mul_self_pos.mpr hv⟩
    exact (mul_eq_zero.mp hdot).resolve_right hpos.ne'
  let B : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ k, B k = u k := fun k ↦ by dsimp [B]; rw [Module.Basis.coe_mk]
  let T : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' A
  have hT_std : LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) T = A := by
    ext i j; simp [T, Matrix.toLin'_apply]
  have hT_B : LinearMap.toMatrix B B T = Matrix.diagonal lam := by
    ext i j
    rw [LinearMap.toMatrix_apply, show T (B j) = lam j • B j from by
      rw [hBk j]; simpa [T, Matrix.toLin'_apply] using heig j,
      map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : A.charpoly = ∏ k : Fin n, (Polynomial.X - Polynomial.C (lam k)) := by
    rw [← hT_std, LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_toMatrix T B, hT_B,
      Matrix.charpoly_diagonal]
  let mu : Fin (Fintype.card (Fin n)) → ℝ := fun r ↦ lam (Fin.cast (Fintype.card_fin n) r.rev)
  have hmu_anti : Antitone mu := fun r₁ r₂ hr ↦
    hlam (by simpa only [Fin.le_def, Fin.val_cast] using Fin.rev_le_rev.mpr hr)
  have hchar' : A.charpoly =
      ∏ k : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (mu k)) := by
    rw [hchar]
    exact (Fintype.prod_equiv (Fin.revPerm.trans (finCongr (Fintype.card_fin n))) _ _
      fun _ ↦ rfl).symm
  have hroots : A.charpoly.roots = Multiset.map mu Finset.univ.val := by
    rw [hchar', Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn mu := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hmu_anti.sortedGE_ofFn
  have heig0 : hA.eigenvalues₀ = mu :=
    List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
  ext i; rw [Matrix.IsHermitian.eigenvaluesInc_def, heig0]; simp [mu, Fin.rev_rev]

private def cliqueLapIntOfEdges {n : ℕ} (ed : Finset (Finset (Fin n))) (i j : Fin n) : ℤ :=
  if i = j then
    ∑ k : Fin n, if i = k then 0 else ((ed.filter fun e ↦ i ∈ e ∧ k ∈ e).card : ℤ)
  else
    -((ed.filter fun e ↦ i ∈ e ∧ j ∈ e).card : ℤ)

private lemma cliqueLapMatrix_apply_eq_int {n : ℕ} {H : Hypergraph (Fin n)}
    {ed : Finset (Finset (Fin n))} (hed : H.edgeFinset = ed) (i j : Fin n) :
    cliqueLapMatrix H ℝ i j = (cliqueLapIntOfEdges ed i j : ℝ) := by
  rw [cliqueLapMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, cliqueLapIntOfEdges, cliqueLapDeg_def,
      cliqueAdjMatrix_apply_eq_cliqueAdjCount, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, cliqueAdjCount_of_ne_decidable H hik, hed]
  · simp only [hij, ↓reduceIte, cliqueLapIntOfEdges,
      cliqueAdjMatrix_apply_eq_cliqueAdjCount, cliqueAdjCount_of_ne_decidable H hij, hed,
      Int.cast_neg, Int.cast_natCast]

private lemma cliqueLapEigenvalues_eq_of_int {n : ℕ} {H : Hypergraph (Fin n)}
    {ed : Finset (Finset (Fin n))} (hed : H.edgeFinset = ed)
    (u : Fin n → (Fin n → ℤ)) (lam : Fin n → ℤ) (hlam : Monotone lam)
    (hu0 : ∀ k, ∃ x, u k x ≠ 0) (hu_orth : ∀ i j, i ≠ j → ∑ x : Fin n, u i x * u j x = 0)
    (heig : ∀ k i : Fin n, ∑ j : Fin n, cliqueLapIntOfEdges ed i j * u k j = lam k * u k i) :
    cliqueLapEigenvalues H = fun i ↦ (lam (Fin.cast (Fintype.card_fin n) i) : ℝ) := by
  let uR : Fin n → (Fin n → ℝ) := fun k x ↦ (u k x : ℝ)
  let lamR : Fin n → ℝ := fun k ↦ (lam k : ℝ)
  have hlamR : Monotone lamR := fun i j hij ↦ Int.cast_le.mpr (hlam hij)
  have hu0R : ∀ k, uR k ≠ 0 := fun k h ↦ by
    obtain ⟨x, hx⟩ := hu0 k
    exact hx ((Int.cast_eq_zero).mp (congr_fun h x))
  have hu_orthR : ∀ i j, i ≠ j → uR i ⬝ᵥ uR j = 0 := fun i j hij ↦ by
    have h := congrArg (Int.cast (R := ℝ)) (hu_orth i j hij)
    simpa [dotProduct, uR] using h
  have heigR : ∀ k, cliqueLapMatrix H ℝ *ᵥ uR k = lamR k • uR k := fun k ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, uR, lamR,
      cliqueLapMatrix_apply_eq_int hed]
    exact_mod_cast heig k i
  rw [cliqueLapEigenvalues_def]
  exact eigenvaluesInc_eq_of_orthogonal_eigenvectors (isHermitian_cliqueLapMatrix H ℝ) uR lamR
    hlamR hu0R hu_orthR heigR

private lemma edgeFinset_eq_of_four {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {a b c d : Finset V}
    (hE : E(H) = {(a : Set V), (b : Set V), (c : Set V), (d : Set V)}) :
    H.edgeFinset = {a, b, c, d} := by
  ext s
  simp only [mem_edgeFinset, hE, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton, Finset.coe_inj]

private lemma edgeFinset_eq_of_three {V : Type*} [Fintype V] [DecidableEq V]
    {H : Hypergraph V} {a b c : Finset V}
    (hE : E(H) = {(a : Set V), (b : Set V), (c : Set V)}) :
    H.edgeFinset = {a, b, c} := by
  ext s
  simp only [mem_edgeFinset, hE, Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton, Finset.coe_inj]

private lemma minRank_eq_of_edgeFinset {V : Type*} [Fintype V] {H : Hypergraph V}
    {ed : Finset (Finset V)} (hed : H.edgeFinset = ed) {lo : ℕ} {e_lo : Finset V}
    (he_lo : e_lo ∈ ed) (hcard_lo : e_lo.card = lo) (hle : ∀ e ∈ ed, lo ≤ e.card) :
    minRank H = lo := by
  have he_loE : (e_lo : Set V) ∈ E(H) := mem_edgeFinset.mp (hed ▸ he_lo)
  have h1 : minRank H ≤ lo := by
    have := minRank_le_of_mem he_loE
    rwa [Set.ncard_coe_finset, hcard_lo] at this
  have h2 : lo ≤ minRank H := by
    rw [minRank_def]
    refine le_csInf ⟨_, Set.mem_image_of_mem Set.ncard he_loE⟩ ?_
    rintro _ ⟨e, heE, rfl⟩
    have hef : e.Finite := H.finite_of_mem_edgeSet (Set.toFinite V(H)) heE
    have he_ed : hef.toFinset ∈ ed := by
      rw [← hed, mem_edgeFinset]
      simpa using heE
    simpa [Set.ncard_eq_toFinset_card e hef] using hle _ he_ed
  exact le_antisymm h1 h2

private lemma maxRank_eq_of_edgeFinset {V : Type*} [Fintype V] {H : Hypergraph V}
    {ed : Finset (Finset V)} (hed : H.edgeFinset = ed) {hi : ℕ} {e_hi : Finset V}
    (he_hi : e_hi ∈ ed) (hcard_hi : e_hi.card = hi) (hle : ∀ e ∈ ed, e.card ≤ hi) :
    H.maxRank = hi := by
  have hEfin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have he_hiE : (e_hi : Set V) ∈ E(H) := mem_edgeFinset.mp (hed ▸ he_hi)
  have h1 : hi ≤ H.maxRank := by
    have := H.le_maxRank_of_mem hEfin he_hiE
    rwa [Set.ncard_coe_finset, hcard_hi] at this
  have h2 : H.maxRank ≤ hi := by
    rw [maxRank_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem Set.ncard he_hiE⟩ ?_
    rintro _ ⟨e, heE, rfl⟩
    have hef : e.Finite := H.finite_of_mem_edgeSet (Set.toFinite V(H)) heE
    have he_ed : hef.toFinset ∈ ed := by
      rw [← hed, mem_edgeFinset]
      simpa using heE
    simpa [Set.ncard_eq_toFinset_card e hef] using hle _ he_ed
  exact le_antisymm h2 h1

private lemma primalGraph_reachable_of_edge {V : Type*} [Fintype V] {H : Hypergraph V}
    {e : Finset V} (he : e ∈ H.edgeFinset) {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    H.primalGraph.Reachable u v := by
  by_cases huv : u = v
  · subst huv; rfl
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    exact Relation.ReflTransGen.single
      (by rw [primalGraph_adj]; exact ⟨huv, e, mem_edgeFinset.mp he, hu, hv⟩)

/-- The `3`-uniform hypergraph `{{0, 1, 2}, {1, 2, 3}, {3, 4, 5}, {0, 4, 5}}` on `Fin 6`. -/
def exampleConnH : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {1, 2, 3}, {3, 4, 5}, {0, 4, 5}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma exampleConnH_edgeFinset :
    exampleConnH.edgeFinset = {{0, 1, 2}, {1, 2, 3}, {3, 4, 5}, {0, 4, 5}} :=
  edgeFinset_eq_of_four (by simp [exampleConnH])

/-- `exampleConnH` is `3`-uniform. -/
theorem exampleConnH_isUniform : exampleConnH.IsUniform 3 := by
  intro e he
  have hef : e.Finite := Set.toFinite e
  have he_ed : hef.toFinset ∈ exampleConnH.edgeFinset := by
    rw [mem_edgeFinset]; simpa using he
  rw [exampleConnH_edgeFinset] at he_ed
  have hcard : hef.toFinset.card = 3 := by
    rcases (by simpa using he_ed :
      hef.toFinset = {0, 1, 2} ∨ hef.toFinset = {1, 2, 3} ∨
      hef.toFinset = {3, 4, 5} ∨ hef.toFinset = {0, 4, 5}) with h | h | h | h <;>
    · rw [h]; decide
  exact ⟨hef, by simpa [Set.ncard_eq_toFinset_card e hef] using hcard⟩

/-- `exampleConnH` has `minRank = 3` and `maxRank = 3`. -/
theorem exampleConnH_ranks : minRank exampleConnH = 3 ∧ exampleConnH.maxRank = 3 := by
  have hne : E(exampleConnH).Nonempty := ⟨{0, 1, 2}, by simp [exampleConnH]⟩
  exact ⟨isUniform_minRank_eq exampleConnH_isUniform hne,
    exampleConnH_isUniform.maxRank_eq hne⟩

/-- `exampleConnH` is connected. -/
theorem exampleConnH_isConnected : exampleConnH.IsConnected := by
  rw [isConnected_iff_primalGraph_connected (H := exampleConnH) rfl, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have he1 : ({0, 1, 2} : Finset (Fin 6)) ∈ exampleConnH.edgeFinset := by
    rw [exampleConnH_edgeFinset]; decide
  have he2 : ({1, 2, 3} : Finset (Fin 6)) ∈ exampleConnH.edgeFinset := by
    rw [exampleConnH_edgeFinset]; decide
  have he4 : ({0, 4, 5} : Finset (Fin 6)) ∈ exampleConnH.edgeFinset := by
    rw [exampleConnH_edgeFinset]; decide
  have hr0 : ∀ w : Fin 6, exampleConnH.primalGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact primalGraph_reachable_of_edge he1 (by decide) (by decide)
    · exact primalGraph_reachable_of_edge he1 (by decide) (by decide)
    · exact (primalGraph_reachable_of_edge he1 (v := 1) (by decide) (by decide)).trans
        (primalGraph_reachable_of_edge he2 (u := 1) (by decide) (by decide))
    · exact primalGraph_reachable_of_edge he4 (by decide) (by decide)
    · exact primalGraph_reachable_of_edge he4 (by decide) (by decide)
  exact (hr0 u).symm.trans (hr0 v)

/-- The weighted clique Laplacian eigenvalues of `exampleConnH` are `![0, 2, 4, 6, 6, 6]`. -/
theorem exampleConnH_cliqueLapEigenvalues :
    cliqueLapEigenvalues exampleConnH = ![0, 2, 4, 6, 6, 6] := by
  let u : Fin 6 → (Fin 6 → ℤ) :=
    ![ ![1, 1, 1, 1, 1, 1],
       ![0, 1, 1, 0, -1, -1],
       ![1, 0, 0, -1, 0, 0],
       ![0, 1, -1, 0, 0, 0],
       ![0, 0, 0, 0, 1, -1],
       ![2, -1, -1, 2, -1, -1] ]
  let lam : Fin 6 → ℤ := ![0, 2, 4, 6, 6, 6]
  have heq := cliqueLapEigenvalues_eq_of_int exampleConnH_edgeFinset u lam
    (by decide) (by decide) (by decide) (by decide)
  ext i; rw [heq]; fin_cases i <;> dsimp [lam] <;> norm_num <;> rfl

/-- The second smallest and largest Laplacian eigenvalues of `exampleConnH` are `2` and `6`. -/
theorem exampleConnH_eigenvalues_summary :
    cliqueLapSecondEigenvalue exampleConnH = 2 ∧ cliqueLapMaxEigenvalue exampleConnH = 6 := by
  rw [cliqueLapSecondEigenvalue_def, dite_eq_left (by decide),
    cliqueLapMaxEigenvalue_def, dite_eq_left (by decide), exampleConnH_cliqueLapEigenvalues]
  exact ⟨rfl, rfl⟩

/-- The max-cut of `exampleConnH` equals `4`. -/
theorem exampleConnH_maxCut : maxCut exampleConnH = 4 := by
  have hbA : (edgeBoundary exampleConnH {0, 3}).card = 4 := by
    rw [card_edgeBoundary_decidable, exampleConnH_edgeFinset]; decide
  refine le_antisymm ?_ (hbA ▸ edgeBoundary_card_le_maxCut exampleConnH {0, 3})
  obtain ⟨S, hS⟩ := exists_edgeBoundary_card_eq_maxCut exampleConnH
  rw [← hS]
  exact (Finset.card_le_card (edgeBoundary_subset_edgeFinset exampleConnH S)).trans_eq
    (by rw [exampleConnH_edgeFinset]; decide)

/-- For `exampleConnH`, `{0, 3}` has boundary size `4` and attains equality in the upper bound,
while `{0, 1, 2}` has boundary size `2` and matches both `⌈4 * 2 * 3 * 3 / (9 * 6)⌉` and
`⌈4 * 2 * 3 * 3 / (8 * 6)⌉`. -/
theorem exampleConnH_boundaries :
    (edgeBoundary exampleConnH {0, 3}).card = 4 ∧
    ((edgeBoundary exampleConnH {0, 3}).card : ℝ) =
      cliqueLapMaxEigenvalue exampleConnH * (({0, 3} : Finset (Fin 6)).card : ℝ) *
        ((Fintype.card (Fin 6) - ({0, 3} : Finset (Fin 6)).card : ℕ) : ℝ) /
        ((Fintype.card (Fin 6) : ℝ) * ((minRank exampleConnH : ℝ) - 1)) ∧
    (edgeBoundary exampleConnH {0, 1, 2}).card = 2 ∧
    (edgeBoundary exampleConnH {0, 1, 2}).card =
      Nat.ceil (4 * cliqueLapSecondEigenvalue exampleConnH *
        (({0, 1, 2} : Finset (Fin 6)).card : ℝ) *
        ((Fintype.card (Fin 6) - ({0, 1, 2} : Finset (Fin 6)).card : ℕ) : ℝ) /
        ((Fintype.card (Fin 6) : ℝ) * (exampleConnH.maxRank : ℝ) ^ 2)) ∧
    Nat.ceil ((4 : ℝ) * 2 * 3 * 3 / (8 * 6)) = 2 := by
  have hbA : (edgeBoundary exampleConnH {0, 3}).card = 4 := by
    rw [card_edgeBoundary_decidable, exampleConnH_edgeFinset]; decide
  have hbB : (edgeBoundary exampleConnH {0, 1, 2}).card = 2 := by
    rw [card_edgeBoundary_decidable, exampleConnH_edgeFinset]; decide
  have hceil1 : Nat.ceil ((4 : ℝ) * 2 * 3 * 3 / (6 * (3 : ℝ) ^ 2)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hceil2 : Nat.ceil ((4 : ℝ) * 2 * 3 * 3 / (8 * 6)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  refine ⟨hbA, ?_, hbB, ?_, hceil2⟩
  · rw [hbA, exampleConnH_eigenvalues_summary.2, exampleConnH_ranks.1]; norm_num
  · rw [hbB, exampleConnH_eigenvalues_summary.1, exampleConnH_ranks.2]
    simpa [Fintype.card_fin] using hceil1.symm

/-- The non-uniform hypergraph `{{0, 1, 2}, {3, 4, 5}, {2, 3}, {0, 1, 4, 5}}` on `Fin 6`. -/
def exampleConnHp : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {3, 4, 5}, {2, 3}, {0, 1, 4, 5}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma exampleConnHp_edgeFinset :
    exampleConnHp.edgeFinset = {{0, 1, 2}, {3, 4, 5}, {2, 3}, {0, 1, 4, 5}} :=
  edgeFinset_eq_of_four (by simp [exampleConnHp])

/-- `exampleConnHp` has `minRank = 2` and `maxRank = 4`. -/
theorem exampleConnHp_ranks : minRank exampleConnHp = 2 ∧ exampleConnHp.maxRank = 4 :=
  ⟨minRank_eq_of_edgeFinset exampleConnHp_edgeFinset (e_lo := {2, 3}) (by decide) (by decide)
    (by decide),
   maxRank_eq_of_edgeFinset exampleConnHp_edgeFinset (e_hi := {0, 1, 4, 5}) (by decide) (by decide)
    (by decide)⟩

/-- `exampleConnHp` is connected. -/
theorem exampleConnHp_isConnected : exampleConnHp.IsConnected := by
  rw [isConnected_iff_primalGraph_connected (H := exampleConnHp) rfl, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have he1 : ({0, 1, 2} : Finset (Fin 6)) ∈ exampleConnHp.edgeFinset := by
    rw [exampleConnHp_edgeFinset]; decide
  have he3 : ({2, 3} : Finset (Fin 6)) ∈ exampleConnHp.edgeFinset := by
    rw [exampleConnHp_edgeFinset]; decide
  have he4 : ({0, 1, 4, 5} : Finset (Fin 6)) ∈ exampleConnHp.edgeFinset := by
    rw [exampleConnHp_edgeFinset]; decide
  have hr0 : ∀ w : Fin 6, exampleConnHp.primalGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact primalGraph_reachable_of_edge he1 (by decide) (by decide)
    · exact primalGraph_reachable_of_edge he1 (by decide) (by decide)
    · exact (primalGraph_reachable_of_edge he1 (v := 2) (by decide) (by decide)).trans
        (primalGraph_reachable_of_edge he3 (u := 2) (by decide) (by decide))
    · exact primalGraph_reachable_of_edge he4 (by decide) (by decide)
    · exact primalGraph_reachable_of_edge he4 (by decide) (by decide)
  exact (hr0 u).symm.trans (hr0 v)

/-- The weighted clique Laplacian eigenvalues of `exampleConnHp` are `![0, 3, 3, 6, 7, 7]`. -/
theorem exampleConnHp_cliqueLapEigenvalues :
    cliqueLapEigenvalues exampleConnHp = ![0, 3, 3, 6, 7, 7] := by
  let u : Fin 6 → (Fin 6 → ℤ) :=
    ![ ![1, 1, 1, 1, 1, 1],
       ![1, 1, 2, -2, -1, -1],
       ![1, 1, -2, -2, 1, 1],
       ![1, 1, -1, 1, -1, -1],
       ![1, -1, 0, 0, 0, 0],
       ![0, 0, 0, 0, 1, -1] ]
  let lam : Fin 6 → ℤ := ![0, 3, 3, 6, 7, 7]
  have heq := cliqueLapEigenvalues_eq_of_int exampleConnHp_edgeFinset u lam
    (by decide) (by decide) (by decide) (by decide)
  ext i; rw [heq]; fin_cases i <;> dsimp [lam] <;> norm_num <;> rfl

/-- The second smallest and largest Laplacian eigenvalues of `exampleConnHp` are `3` and `7`. -/
theorem exampleConnHp_eigenvalues_summary :
    cliqueLapSecondEigenvalue exampleConnHp = 3 ∧ cliqueLapMaxEigenvalue exampleConnHp = 7 := by
  rw [cliqueLapSecondEigenvalue_def, dite_eq_left (by decide),
    cliqueLapMaxEigenvalue_def, dite_eq_left (by decide), exampleConnHp_cliqueLapEigenvalues]
  exact ⟨rfl, rfl⟩

private lemma exampleConnHp_two_le_card_edgeBoundary {S : Finset (Fin 6)}
    (hS1 : 0 < S.card) (hS2 : S.card < Fintype.card (Fin 6)) :
    2 ≤ (edgeBoundary exampleConnHp S).card := by
  let p : Fin 6 → Bool := fun i ↦ decide (i ∈ S)
  have ht : p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4 ∨ p 5 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hS1
    fin_cases a <;> dsimp at ha <;> simp [p, ha]
  have hf : !(p 0 && p 1 && p 2 && p 3 && p 4 && p 5) := by
    have hne : ∃ j : Fin 6, j ∉ S := by
      by_contra! hall
      have hle := Finset.card_le_card (fun x _ ↦ hall x : Finset.univ ⊆ S)
      rw [Finset.card_univ, Fintype.card_fin] at hle; rw [Fintype.card_fin] at hS2; omega
    obtain ⟨j, hj⟩ := hne
    fin_cases j <;> dsimp at hj <;> simp [p, hj]
  have hbool : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
      (b₀ ∨ b₁ ∨ b₂ ∨ b₃ ∨ b₄ ∨ b₅) → !(b₀ && b₁ && b₂ && b₃ && b₄ && b₅) →
      2 ≤ (if ((b₀ || b₁ || b₂) && (!b₀ || !b₁ || !b₂)) = true then (1 : ℕ) else 0) +
          ((if ((b₃ || b₄ || b₅) && (!b₃ || !b₄ || !b₅)) = true then 1 else 0) +
          ((if ((b₂ || b₃) && (!b₂ || !b₃)) = true then 1 else 0) +
          (if ((b₀ || b₁ || b₄ || b₅) && (!b₀ || !b₁ || !b₄ || !b₅)) = true then 1 else 0))) := by
    decide
  rw [card_edgeBoundary_decidable, exampleConnHp_edgeFinset, Finset.card_filter,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have he1 : ((∃ u ∈ ({0, 1, 2} : Finset (Fin 6)), u ∈ S) ∧
      (∃ v ∈ ({0, 1, 2} : Finset (Fin 6)), v ∉ S)) ↔
      ((p 0 || p 1 || p 2) && (!p 0 || !p 1 || !p 2)) = true := by
    simp only [p, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, or_assoc]
  have he2 : ((∃ u ∈ ({3, 4, 5} : Finset (Fin 6)), u ∈ S) ∧
      (∃ v ∈ ({3, 4, 5} : Finset (Fin 6)), v ∉ S)) ↔
      ((p 3 || p 4 || p 5) && (!p 3 || !p 4 || !p 5)) = true := by
    simp only [p, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, or_assoc]
  have he3 : ((∃ u ∈ ({2, 3} : Finset (Fin 6)), u ∈ S) ∧
      (∃ v ∈ ({2, 3} : Finset (Fin 6)), v ∉ S)) ↔
      ((p 2 || p 3) && (!p 2 || !p 3)) = true := by
    simp only [p, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
  have he4 : ((∃ u ∈ ({0, 1, 4, 5} : Finset (Fin 6)), u ∈ S) ∧
      (∃ v ∈ ({0, 1, 4, 5} : Finset (Fin 6)), v ∉ S)) ↔
      ((p 0 || p 1 || p 4 || p 5) && (!p 0 || !p 1 || !p 4 || !p 5)) = true := by
    simp only [p, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, or_assoc]
  simp only [he1, he2, he3, he4]
  exact hbool (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) ht hf

/-- Max-cut and minimum nonempty proper edge boundary properties of `exampleConnHp`, including
strict slackness against the rank bounds and refutation of `minRank ^ 2` in the boundary lower
bound. -/
theorem exampleConnHp_boundaries :
    (edgeBoundary exampleConnHp {0, 1, 3}).card = 4 ∧
    maxCut exampleConnHp = 4 ∧
    (edgeBoundary exampleConnHp {0, 1, 3}).card <
      Nat.floor (cliqueLapMaxEigenvalue exampleConnHp *
        (({0, 1, 3} : Finset (Fin 6)).card : ℝ) *
        ((Fintype.card (Fin 6) - ({0, 1, 3} : Finset (Fin 6)).card : ℕ) : ℝ) /
        ((Fintype.card (Fin 6) : ℝ) * ((minRank exampleConnHp : ℝ) - 1))) ∧
    (edgeBoundary exampleConnHp {2}).card = 2 ∧
    (∀ S : Finset (Fin 6), 0 < S.card → S.card < Fintype.card (Fin 6) →
      (edgeBoundary exampleConnHp {2}).card ≤ (edgeBoundary exampleConnHp S).card) ∧
    Nat.ceil (4 * cliqueLapSecondEigenvalue exampleConnHp *
      (({2} : Finset (Fin 6)).card : ℝ) *
      ((Fintype.card (Fin 6) - ({2} : Finset (Fin 6)).card : ℕ) : ℝ) /
      ((Fintype.card (Fin 6) : ℝ) * (exampleConnHp.maxRank : ℝ) ^ 2)) <
      (edgeBoundary exampleConnHp {2}).card ∧
    ((edgeBoundary exampleConnHp {2}).card : ℝ) <
      4 * cliqueLapSecondEigenvalue exampleConnHp * (({2} : Finset (Fin 6)).card : ℝ) *
        ((Fintype.card (Fin 6) - ({2} : Finset (Fin 6)).card : ℕ) : ℝ) /
        ((Fintype.card (Fin 6) : ℝ) * (minRank exampleConnHp : ℝ) ^ 2) := by
  have hbA : (edgeBoundary exampleConnHp {0, 1, 3}).card = 4 := by
    rw [card_edgeBoundary_decidable, exampleConnHp_edgeFinset]; decide
  have hbB : (edgeBoundary exampleConnHp {2}).card = 2 := by
    rw [card_edgeBoundary_decidable, exampleConnHp_edgeFinset]; decide
  have hmc : maxCut exampleConnHp = 4 := by
    refine le_antisymm ?_ (hbA ▸ edgeBoundary_card_le_maxCut exampleConnHp {0, 1, 3})
    obtain ⟨S, hS⟩ := exists_edgeBoundary_card_eq_maxCut exampleConnHp
    rw [← hS]
    exact (Finset.card_le_card (edgeBoundary_subset_edgeFinset exampleConnHp S)).trans_eq
      (by rw [exampleConnHp_edgeFinset]; decide)
  have hc3 : ({0, 1, 3} : Finset (Fin 6)).card = 3 := by decide
  have hc1 : ({2} : Finset (Fin 6)).card = 1 := by decide
  refine ⟨hbA, hmc, ?_, hbB, fun S hS1 hS2 ↦ hbB ▸ exampleConnHp_two_le_card_edgeBoundary hS1 hS2,
    ?_, ?_⟩
  · rw [hbA, exampleConnHp_eigenvalues_summary.2, exampleConnHp_ranks.1, hc3, Fintype.card_fin]
    norm_num
    exact Nat.lt_of_lt_of_le (by decide : 4 < 10) (Nat.le_floor (by norm_num))
  · rw [hbB, exampleConnHp_eigenvalues_summary.1, exampleConnHp_ranks.2, hc1, Fintype.card_fin]
    norm_num
  · rw [hbB, exampleConnHp_eigenvalues_summary.1, exampleConnHp_ranks.1]; norm_num

/-- Counterexample on `exampleConnHp`: replacing `minRank - 1` by `maxRank - 1` in the max-cut
upper bound fails (`7 / 2 < 4`). -/
theorem not_maxCut_le_maxRank_exampleConnHp :
    V(exampleConnHp) = Set.univ ∧ exampleConnHp.IsConnected ∧ 2 ≤ minRank exampleConnHp ∧
      (Fintype.card (Fin 6) : ℝ) * cliqueLapMaxEigenvalue exampleConnHp /
        (4 * ((exampleConnHp.maxRank : ℝ) - 1)) < (maxCut exampleConnHp : ℝ) := by
  refine ⟨rfl, exampleConnHp_isConnected, by rw [exampleConnHp_ranks.1], ?_⟩
  rw [exampleConnHp_eigenvalues_summary.2, exampleConnHp_ranks.2, exampleConnHp_boundaries.2.1]
  norm_num

/-- Counterexample on `Fin 4` to replacing `minRank - 1` by `maxRank - 1` in the max-cut upper
bound, witnessed by `{{0, 1}, {2, 3}, {0, 1, 2, 3}}` (`2 < 3`). -/
theorem not_maxCut_le_maxRank_fin_four :
    ∃ H : Hypergraph (Fin 4),
      V(H) = Set.univ ∧ H.IsConnected ∧ 2 ≤ minRank H ∧
        (Fintype.card (Fin 4) : ℝ) * cliqueLapMaxEigenvalue H /
          (4 * ((H.maxRank : ℝ) - 1)) < (maxCut H : ℝ) := by
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {2, 3}, {0, 1, 2, 3}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hed : H.edgeFinset = {{0, 1}, {2, 3}, {0, 1, 2, 3}} :=
    edgeFinset_eq_of_three (by simp [H])
  have hmin : minRank H = 2 :=
    minRank_eq_of_edgeFinset hed (e_lo := {0, 1}) (by decide) (by decide) (by decide)
  have hmax : H.maxRank = 4 :=
    maxRank_eq_of_edgeFinset hed (e_hi := {0, 1, 2, 3}) (by decide) (by decide) (by decide)
  have hconn : H.IsConnected := by
    rw [isConnected_iff_primalGraph_connected (H := H) rfl, SimpleGraph.connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
    have he4 : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ H.edgeFinset := by rw [hed]; decide
    have hr0 : ∀ w : Fin 4, H.primalGraph.Reachable 0 w := fun w ↦ by
      fin_cases w <;> exact primalGraph_reachable_of_edge he4 (by decide) (by decide)
    exact (hr0 u).symm.trans (hr0 v)
  let u : Fin 4 → (Fin 4 → ℤ) :=
    ![ ![1, 1, 1, 1],
       ![1, 1, -1, -1],
       ![1, -1, 0, 0],
       ![0, 0, 1, -1] ]
  let lam : Fin 4 → ℤ := ![0, 4, 6, 6]
  have heig :=
    cliqueLapEigenvalues_eq_of_int hed u lam (by decide) (by decide) (by decide) (by decide)
  have hlmax : cliqueLapMaxEigenvalue H = 6 := by
    rw [cliqueLapMaxEigenvalue_def, dite_eq_left (by decide), heig]
    dsimp [lam]; norm_num
  have hmc : maxCut H = 3 := by
    have hb : (edgeBoundary H {0, 2}).card = 3 := by
      rw [card_edgeBoundary_decidable, hed]; decide
    refine le_antisymm ?_ (hb ▸ edgeBoundary_card_le_maxCut H {0, 2})
    obtain ⟨S, hS⟩ := exists_edgeBoundary_card_eq_maxCut H
    rw [← hS]
    calc (edgeBoundary H S).card
        ≤ H.edgeFinset.card := Finset.card_le_card (edgeBoundary_subset_edgeFinset H S)
      _ = 3 := by rw [hed]; decide
  refine ⟨H, rfl, hconn, by omega, ?_⟩
  rw [hlmax, hmax, hmc]
  norm_num

/-- Boundary non-uniqueness witness: although `singleEdgeFour` and
`(⊤ : SimpleGraph (Fin 4)).toHypergraph` have the same weighted clique Laplacian matrix,
they have different edge boundaries on `{0, 1}` (`1 ≠ 4`). -/
theorem singleEdgeFour_edgeBoundary_ne_top :
    (edgeBoundary singleEdgeFour {0, 1}).card = 1 ∧
      (edgeBoundary (⊤ : SimpleGraph (Fin 4)).toHypergraph {0, 1}).card = 4 ∧
      (edgeBoundary singleEdgeFour {0, 1}).card ≠
        (edgeBoundary (⊤ : SimpleGraph (Fin 4)).toHypergraph {0, 1}).card := by
  have h1_edge : singleEdgeFour.edgeFinset = {Finset.univ} := by
    have hcard1 : singleEdgeFour.edgeFinset.card = 1 := by
      rw [card_edgeFinset, singleEdgeFour_invariants.2.2]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard1
    have he_mem : e ∈ singleEdgeFour.edgeFinset := by rw [he]; exact Finset.mem_singleton_self e
    have he4 : e.card = 4 := singleEdgeFour_isUniform.card_eq_of_mem_edgeFinset he_mem
    have he_univ : e = Finset.univ :=
      Finset.eq_univ_of_card e (by simpa [Fintype.card_fin] using he4)
    rwa [he_univ] at he
  have h1 : (edgeBoundary singleEdgeFour {0, 1}).card = 1 := by
    rw [card_edgeBoundary_decidable, h1_edge]
    decide
  have htop_edge :
      (⊤ : SimpleGraph (Fin 4)).toHypergraph.edgeFinset = Finset.univ.powersetCard 2 := by
    ext s
    simp only [mem_edgeFinset, SimpleGraph.toHypergraph_edgeSet, Set.mem_ofPred_eq,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨u, v, huv, hs⟩
      have hcard : ({u, v} : Set (Fin 4)).ncard = 2 := Set.ncard_pair huv.ne
      rw [← hs, Set.ncard_coe_finset] at hcard
      exact hcard
    · intro hcard
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      exact ⟨u, v, huv, by simp⟩
  have h2 : (edgeBoundary (⊤ : SimpleGraph (Fin 4)).toHypergraph {0, 1}).card = 4 := by
    rw [card_edgeBoundary_decidable, htop_edge]
    decide
  exact ⟨h1, h2, by omega⟩

end ConnectivityExamples

end Papers.arxiv_1808_04553
