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

public import PaperLib.Algebra.Lie.Generation
public import Papers.arxiv_1808_04553.SpectralConnectivity

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Spectrum of Complete `k`-Uniform Hypergraphs

This module formalizes Proposition 2.1 from Section 2 of Guha and Dukkipati (`arXiv:1808.04553v1`),
defining complete `k`-uniform hypergraphs (`completeUniform`) and computing their weighted clique
Laplacian matrices, characteristic polynomials, root multisets, sorted Laplacian eigenvalues, and
explicit eigenvectors.

## Main declarations

- **Sorted eigenvalue recovery**: `cliqueLapEigenvalues_eq_of_roots_eq`.
- **Complete `k`-uniform hypergraphs (`Proposition 2.1`)**: `completeUniform`,
  `completeUniform_def`, `completeUniform_vertexSet`, `completeUniform_edgeSet`,
  `mem_completeUniform_edgeSet_iff`, `completeUniform_isUniform`,
  `completeUniform_eq_tauCeti_complete`, `completeUniform_edgeFinset`, `completeUniform_size`,
  `completeUniform_degree`, `completeUniform_cliqueAdjCount`, `completeUniform_cliqueAdjMatrix`,
  `completeUniform_cliqueLapDeg`, `completeUniform_cliqueLapMatrix`,
  `completeUniform_cliqueLapMatrix_charpoly`, `completeUniform_cliqueLapMatrix_roots`,
  `completeUniform_cliqueLapEigenvalues`, `completeUniform_eigvec_zero`,
  `completeUniform_eigvec_pos`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2 (lines 109–121, Proposition 2.1):
  `completeUniform`, `completeUniform_cliqueLapMatrix`, `completeUniform_cliqueLapMatrix_charpoly`,
  `completeUniform_cliqueLapMatrix_roots`, `completeUniform_cliqueLapEigenvalues`,
  `completeUniform_eigvec_zero`, `completeUniform_eigvec_pos`.

## Implementation notes

- **Uniformity rank guard (`2 ≤ k`)**: `completeUniform_cliqueAdjCount`,
  `completeUniform_cliqueLapMatrix`, and their spectral consequences require `2 ≤ k`, because for
  `k < 2` no hyperedge contains two distinct vertices (so `cliqueAdjCount` is `0`, whereas natural
  subtraction `k - 2` saturates to `0` and `(n - 2).choose 0 = 1`).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_1808_04553

open Hypergraph

/-! ### 1. Sorted Eigenvalue Recovery from Characteristic Polynomial Roots -/

section Helpers

private lemma eigenvaluesInc_eq_of_roots_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (g : Fin (Fintype.card ι) → ℝ)
    (hg : Monotone g) (hroots : A.charpoly.roots = Multiset.map g Finset.univ.val) :
    hA.eigenvaluesInc = g := by
  let f : Fin (Fintype.card ι) → ℝ := fun i ↦ g i.rev
  have hf : Antitone f := fun _ _ hij ↦ hg (Fin.rev_le_rev.mpr hij)
  have hval := congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := Fintype.card ι)))
  rw [Finset.map_val] at hval
  change Multiset.map Fin.rev Finset.univ.val = Finset.univ.val at hval
  have hmap : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val := by
    calc Multiset.map f Finset.univ.val
        = Multiset.map g (Multiset.map Fin.rev Finset.univ.val) :=
          (Multiset.map_map g Fin.rev Finset.univ.val).symm
      _ = Multiset.map g Finset.univ.val := by rw [hval]
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, ← hmap, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hf.sortedGE_ofFn)] at hsort
  ext i
  rw [Matrix.IsHermitian.eigenvaluesInc_def, List.ofFn_inj.mp hsort.symm]
  simp [f]

/-- If the characteristic polynomial roots of `cliqueLapMatrix H ℝ` equal the image of a monotone
function `g : Fin (Fintype.card V) → ℝ`, then `cliqueLapEigenvalues H = g`. -/
theorem cliqueLapEigenvalues_eq_of_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : Hypergraph V) (g : Fin (Fintype.card V) → ℝ) (hg : Monotone g)
    (hroots : (cliqueLapMatrix H ℝ).charpoly.roots = Multiset.map g Finset.univ.val) :
    cliqueLapEigenvalues H = g := by
  rw [cliqueLapEigenvalues_def]
  exact eigenvaluesInc_eq_of_roots_charpoly_eq (isHermitian_cliqueLapMatrix H ℝ) g hg hroots

private lemma multiset_map_fin_congr {m n : ℕ} (h : m = n) (f : Fin m → ℝ) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun i : Fin n ↦ f ⟨i.1, h ▸ i.2⟩) Finset.univ.val := by subst h; rfl

private lemma multiset_map_fin_add {a b : ℕ} (f : Fin (a + b) → ℝ) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun i : Fin a ↦ f ⟨i.1, by omega⟩) Finset.univ.val +
        Multiset.map (fun i : Fin b ↦ f ⟨a + i.1, by omega⟩) Finset.univ.val := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Fin.univ_val_map]
  change (↑(List.ofFn f) : Multiset ℝ) = ↑((List.ofFn fun i : Fin a ↦ f ⟨i.1, by omega⟩) ++
    (List.ofFn fun i : Fin b ↦ f ⟨a + i.1, by omega⟩))
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
  rw [List.length_ofFn] at hi1
  by_cases h : i < a
  · rw [List.getElem_ofFn, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
  · rw [List.getElem_ofFn, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
    congr 1; exact Fin.ext (by simp; omega)

private lemma multiset_map_fin_one (f : Fin 1 → ℝ) : Multiset.map f Finset.univ.val = {f 0} := by
  rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero]; rfl

private lemma multiset_map_fin_const (k : ℕ) (c : ℝ) :
    Multiset.map (fun _ : Fin k ↦ c) Finset.univ.val = Multiset.replicate k c := by
  rw [Multiset.map_const', ← Finset.card_def, Finset.card_univ, Fintype.card_fin]

end Helpers

/-! ### 2. Complete `k`-Uniform Hypergraphs (`Proposition 2.1`) -/

section CompleteUniform

/-- The complete `k`-uniform hypergraph on `V`, whose vertex set is `Set.univ` and whose
hyperedges are all finite `k`-element subsets of `V`. -/
def completeUniform (V : Type*) (k : ℕ) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | e.Finite ∧ e.ncard = k}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Papers.arxiv_1808_04553.completeUniform`. -/
lemma completeUniform_def (V : Type*) (k : ℕ) :
    completeUniform V k =
      { vertexSet := Set.univ
        edgeSet := {e : Set V | e.Finite ∧ e.ncard = k}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem completeUniform_vertexSet (V : Type*) (k : ℕ) :
    V(completeUniform V k) = Set.univ := rfl

/-- The hyperedge set of `completeUniform V k` consists of all finite `k`-element subsets of `V`.
-/
theorem completeUniform_edgeSet (V : Type*) (k : ℕ) :
    E(completeUniform V k) = {e : Set V | e.Finite ∧ e.ncard = k} := rfl

@[simp, grind =] theorem mem_completeUniform_edgeSet_iff (V : Type*) (k : ℕ) (e : Set V) :
    e ∈ E(completeUniform V k) ↔ e.Finite ∧ e.ncard = k := Iff.rfl

/-- `completeUniform V k` is `k`-uniform. -/
theorem completeUniform_isUniform (V : Type*) (k : ℕ) : (completeUniform V k).IsUniform k :=
  fun _ he ↦ he

/-- On a finite vertex type `V`, `completeUniform V k` coincides with the `Hypergraph` bridge of
`TauCeti.UniformHypergraph.complete k V`. -/
theorem completeUniform_eq_tauCeti_complete (V : Type*) [Fintype V] (k : ℕ) :
    completeUniform V k = (TauCeti.UniformHypergraph.complete k V).toHypergraph := by
  ext e
  · simp [TauCeti.UniformHypergraph.toHypergraph_vertexSet]
  · rw [mem_completeUniform_edgeSet_iff, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
    refine ⟨fun ⟨hf, hc⟩ ↦ ⟨hf.toFinset, ?_, Set.Finite.coe_toFinset hf⟩, fun ⟨f, hf, hfe⟩ ↦ ?_⟩
    · rw [TauCeti.UniformHypergraph.mem_edges_complete, ← Set.ncard_coe_finset,
        Set.Finite.coe_toFinset hf, hc]
    · rw [TauCeti.UniformHypergraph.mem_edges_complete] at hf
      subst hfe; exact ⟨f.finite_toSet, by rw [Set.ncard_coe_finset, hf]⟩

/-- On a finite vertex type `V`, the edge finset of `completeUniform V k` is
`Finset.univ.powersetCard k`. -/
theorem completeUniform_edgeFinset (V : Type*) [Fintype V] (k : ℕ) :
    (completeUniform V k).edgeFinset = Finset.univ.powersetCard k := by
  ext s; rw [mem_edgeFinset, mem_completeUniform_edgeSet_iff, Finset.mem_powersetCard]
  simp [Set.ncard_coe_finset]

/-- The number of hyperedges of `completeUniform V k` on a finite vertex type `V` is
`(Fintype.card V).choose k`. -/
theorem completeUniform_size (V : Type*) [Fintype V] (k : ℕ) :
    (completeUniform V k).size = (Fintype.card V).choose k := by
  rw [completeUniform_eq_tauCeti_complete, TauCeti.UniformHypergraph.toHypergraph_size,
    TauCeti.UniformHypergraph.card_edges_complete]

/-- For `1 ≤ k`, every vertex of `completeUniform V k` has degree
`(Fintype.card V - 1).choose (k - 1)`. -/
theorem completeUniform_degree (V : Type*) [Fintype V] {k : ℕ} (hk : 1 ≤ k) (v : V) :
    (completeUniform V k).degree v = (Fintype.card V - 1).choose (k - 1) := by
  classical
  rw [← card_incEdgeFinset, ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ v),
    ← Finset.card_powersetCard]
  refine Finset.card_bij (fun s _ ↦ s.erase v) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
    (fun t ht ↦ ?_)
  · rw [mem_incEdgeFinset, mem_completeUniform_edgeSet_iff] at hs
    rw [Finset.mem_powersetCard, Finset.subset_erase]
    exact ⟨⟨Finset.subset_univ _, Finset.notMem_erase v s⟩,
      by rw [Finset.card_erase_of_mem hs.2, ← Set.ncard_coe_finset, hs.1.2]⟩
  · rw [mem_incEdgeFinset] at hs₁ hs₂
    rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, h]
  · rw [Finset.mem_powersetCard] at ht
    have hv : v ∉ t := fun hm ↦ (Finset.mem_erase.mp (ht.1 hm)).1 rfl
    refine ⟨insert v t, mem_incEdgeFinset.mpr ⟨⟨(insert v t).finite_toSet, ?_⟩,
      Finset.mem_insert_self v t⟩, Finset.erase_insert hv⟩
    rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem hv, ht.2]; omega

/-- For `2 ≤ k`, the weighted clique adjacency count of `completeUniform V k` is
`(Fintype.card V - 2).choose (k - 2)` off the diagonal and `0` on the diagonal. -/
theorem completeUniform_cliqueAdjCount (V : Type*) [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : 2 ≤ k) (i j : V) :
    cliqueAdjCount (completeUniform V k) i j =
      if i = j then 0 else (Fintype.card V - 2).choose (k - 2) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    rw [cliqueAdjCount_of_ne_decidable _ hij, completeUniform_edgeFinset]
    have hcard : #(Finset.univ \ ({i, j} : Finset V)) = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hij]
    rw [← hcard, ← Finset.card_powersetCard]
    refine Finset.card_bij (fun s _ ↦ s \ {i, j}) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      have hsub : ({i, j} : Finset V) ⊆ s := Finset.insert_subset_iff.mpr ⟨hs.2.1, by simp [hs.2.2]⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ s) Finset.Subset.rfl,
        by rw [Finset.card_sdiff_of_subset hsub, hs.1, Finset.card_pair hij]⟩
    · simp only [Finset.mem_filter] at hs₁ hs₂
      have h1 : ({i, j} : Finset V) ⊆ s₁ :=
        Finset.insert_subset_iff.mpr ⟨hs₁.2.1, by simp [hs₁.2.2]⟩
      have h2 : ({i, j} : Finset V) ⊆ s₂ :=
        Finset.insert_subset_iff.mpr ⟨hs₂.2.1, by simp [hs₂.2.2]⟩
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
    · rw [Finset.mem_powersetCard] at ht
      have hi : i ∉ t := fun hm ↦ by have := Finset.mem_sdiff.mp (ht.1 hm); simp at this
      have hj : j ∉ t := fun hm ↦ by have := Finset.mem_sdiff.mp (ht.1 hm); simp at this
      refine ⟨insert i (insert j t), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert, true_or, or_true, and_true]
        rw [Finset.card_insert_of_notMem (by simp [hij, hi]), Finset.card_insert_of_notMem hj, ht.2]
        omega
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, _⟩ ↦ by rcases hx with rfl | rfl | hx <;> tauto,
          fun hx ↦ ⟨Or.inr (Or.inr hx), by rintro (rfl | rfl) <;> [exact hi hx; exact hj hx]⟩⟩

/-- For `2 ≤ k`, the weighted clique adjacency matrix of `completeUniform V k` over any ring `R`
is `((Fintype.card V - 2).choose (k - 2) : R) • Matrix.onesSubOne V R`. -/
theorem completeUniform_cliqueAdjMatrix {V : Type*} [Fintype V] [DecidableEq V] (R : Type*)
    [Ring R] {k : ℕ} (hk : 2 ≤ k) :
    cliqueAdjMatrix (completeUniform V k) R =
      (((Fintype.card V - 2).choose (k - 2) : ℕ) : R) • Matrix.onesSubOne V R := by
  ext i j; rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, completeUniform_cliqueAdjCount V hk i j,
    Matrix.smul_apply, smul_eq_mul, Matrix.onesSubOne_apply]; split_ifs <;> simp

/-- For `2 ≤ k`, every vertex of `completeUniform V k` has Laplacian degree
`((Fintype.card V - 1 : ℕ) : R) * ((Fintype.card V - 2).choose (k - 2) : R)`. -/
theorem completeUniform_cliqueLapDeg {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k)
    (R : Type*) [Ring R] (i : V) :
    cliqueLapDeg (completeUniform V k) R i =
      ((Fintype.card V - 1 : ℕ) : R) * (((Fintype.card V - 2).choose (k - 2) : ℕ) : R) := by
  classical
  have h1 : 1 ≤ k := by omega
  rw [isUniform_cliqueLapDeg_eq (completeUniform_isUniform V k) i, completeUniform_degree V h1 i]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i⟩)) with h1V | h2V
  · simp [← h1V, Nat.choose_eq_zero_of_lt (by omega : 0 < k - 1)]
  · have hchoose : (k - 1) * (Fintype.card V - 1).choose (k - 1) =
        (Fintype.card V - 1) * (Fintype.card V - 2).choose (k - 2) := by
      have h := Nat.add_one_mul_choose_eq (Fintype.card V - 2) (k - 2)
      rw [show Fintype.card V - 2 + 1 = Fintype.card V - 1 by omega,
        show k - 2 + 1 = k - 1 by omega] at h
      calc (k - 1) * (Fintype.card V - 1).choose (k - 1)
          = (Fintype.card V - 1).choose (k - 1) * (k - 1) := mul_comm _ _
        _ = (Fintype.card V - 1) * (Fintype.card V - 2).choose (k - 2) := h.symm
    have hcast := congrArg (Nat.cast (R := R)) hchoose
    have hmul : (((k - 1 : ℕ) : R) * ((Fintype.card V - 1).choose (k - 1) : R)) =
        ((Fintype.card V - 1 : ℕ) : R) * (((Fintype.card V - 2).choose (k - 2) : ℕ) : R) := by
      simpa only [Nat.cast_mul] using hcast
    rwa [show ((k : R) - 1) = ((k - 1 : ℕ) : R) by rw [Nat.cast_sub h1, Nat.cast_one]]

/-- For `2 ≤ k`, the weighted clique Laplacian matrix of `completeUniform V k` has diagonal
entries `(n - 1) * choose (n - 2) (k - 2)` and off-diagonal entries `- choose (n - 2) (k - 2)`.
-/
theorem completeUniform_cliqueLapMatrix {V : Type*} [Fintype V] [DecidableEq V] (R : Type*)
    [Ring R] {k : ℕ} (hk : 2 ≤ k) (i j : V) :
    cliqueLapMatrix (completeUniform V k) R i j = if i = j then
      ((Fintype.card V - 1 : ℕ) : R) * (((Fintype.card V - 2).choose (k - 2) : ℕ) : R)
    else -(((Fintype.card V - 2).choose (k - 2) : ℕ) : R) := by
  rw [cliqueLapMatrix_apply]; split_ifs with hij
  · exact completeUniform_cliqueLapDeg hk R i
  · rw [completeUniform_cliqueAdjMatrix R hk, Matrix.smul_apply, smul_eq_mul,
      Matrix.onesSubOne_apply_of_ne hij, mul_one]

/-- For a nonempty finite vertex type `V` of cardinality `n` and `2 ≤ k`, the Laplacian
characteristic polynomial of `completeUniform V k` is
`X * (X - C (n * (n - 2).choose (k - 2))) ^ (n - 1)`. -/
theorem completeUniform_cliqueLapMatrix_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {k : ℕ} (hk : 2 ≤ k) :
    (cliqueLapMatrix (completeUniform V k) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((Fintype.card V : ℝ) *
        ((Fintype.card V - 2).choose (k - 2) : ℝ))) ^ (Fintype.card V - 1) := by
  set n : ℕ := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos
  set c : ℝ := ((n - 2).choose (k - 2) : ℝ)
  set μ : ℝ := (n : ℝ) * c
  have hcm : (cliqueLapMatrix (completeUniform V k) ℝ).charmatrix =
      Matrix.diagonal (fun _ : V ↦ Polynomial.X - Polynomial.C μ) +
        Matrix.vecMulVec (fun _ : V ↦ Polynomial.C c) (fun _ : V ↦ (1 : ℝ[X])) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, completeUniform_cliqueLapMatrix ℝ hk i i,
        Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, mul_one]
      simp only [↓reduceIte, Nat.cast_sub hn, Nat.cast_one, map_mul, map_sub, map_one, map_natCast,
        n, c, μ]
      ring
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, completeUniform_cliqueLapMatrix ℝ hk i j,
        Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply, mul_one, zero_add]
      simp only [hij, ↓reduceIte, map_neg, neg_neg, n, c]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_add_vecMulVec_prod_erase]
  simp only [Finset.prod_const, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ _),
    mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [show (Polynomial.X - Polynomial.C μ) ^ n =
      (Polynomial.X - Polynomial.C μ) * (Polynomial.X - Polynomial.C μ) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn], ← mul_assoc,
    show (n : ℝ[X]) * Polynomial.C c = Polynomial.C μ by simp [μ, map_mul]]
  ring

/-- For a nonempty finite vertex type `V` of cardinality `n` and `2 ≤ k`, the Laplacian
eigenvalues of `completeUniform V k` are `0` (multiplicity `1`) and `n * (n - 2).choose (k - 2)`
(multiplicity `n - 1`). -/
theorem completeUniform_cliqueLapMatrix_roots {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {k : ℕ} (hk : 2 ≤ k) :
    (cliqueLapMatrix (completeUniform V k) ℝ).charpoly.roots =
      {0} + Multiset.replicate (Fintype.card V - 1)
        ((Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ)) := by
  let μ : ℝ := (Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ)
  have hpow : ((Polynomial.X - Polynomial.C μ) ^ (Fintype.card V - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C μ).pow _).ne_zero
  rw [completeUniform_cliqueLapMatrix_charpoly hk,
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hpow),
    Polynomial.roots_X, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- For a nonempty finite vertex type `V` of cardinality `n` and `2 ≤ k`, `cliqueLapEigenvalues`
equals `0` at index `0` and `n * (n - 2).choose (k - 2)` at all indices `1 ≤ i.1`. -/
theorem completeUniform_cliqueLapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {k : ℕ} (hk : 2 ≤ k) (i : Fin (Fintype.card V)) :
    cliqueLapEigenvalues (completeUniform V k) i =
      if i.1 = 0 then 0 else (Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ) := by
  let μ : ℝ := (Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ)
  let g : Fin (Fintype.card V) → ℝ := fun j ↦ if j.1 = 0 then 0 else μ
  have hg : Monotone g := fun a b hab ↦ by
    have hμ : 0 ≤ μ := by positivity
    dsimp only [g]; split_ifs <;> first | exact le_rfl | exact hμ | omega
  have hroots : (cliqueLapMatrix (completeUniform V k) ℝ).charpoly.roots =
      Multiset.map g Finset.univ.val := by
    have hn : 1 ≤ Fintype.card V := Fintype.card_pos
    rw [completeUniform_cliqueLapMatrix_roots hk,
      multiset_map_fin_congr (show Fintype.card V = 1 + (Fintype.card V - 1) by omega) g,
      multiset_map_fin_add, multiset_map_fin_one]
    have htail : Multiset.map (fun j : Fin (Fintype.card V - 1) ↦ g ⟨1 + j.1, by omega⟩)
        Finset.univ.val = Multiset.replicate (Fintype.card V - 1) μ := by
      rw [← multiset_map_fin_const (Fintype.card V - 1) μ]
      exact Multiset.map_congr rfl fun j _ ↦ by simp [g]
    rw [show g ⟨(0 : Fin 1).1, by omega⟩ = 0 by simp [g], htail]
  exact congrFun (cliqueLapEigenvalues_eq_of_roots_eq (completeUniform V k) g hg hroots) i

/-- On a nonempty finite vertex type `V`, the all-ones vector `(1 : V → ℝ)` is a nonzero
eigenvector of `cliqueLapMatrix (completeUniform V k) ℝ` with eigenvalue `0`. -/
theorem completeUniform_eigvec_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (k : ℕ) : (1 : V → ℝ) ≠ 0 ∧
      cliqueLapMatrix (completeUniform V k) ℝ *ᵥ (1 : V → ℝ) = (0 : ℝ) • (1 : V → ℝ) :=
  ⟨fun h ↦ by obtain ⟨v₀⟩ := ‹Nonempty V›; simpa using congrFun h v₀,
    by rw [zero_smul]; exact cliqueLapMatrix_mulVec_one (completeUniform V k) ℝ⟩

/-- For distinct vertices `i₀ ≠ j` and `2 ≤ k`, `Pi.single i₀ 1 - Pi.single j 1` is a nonzero
eigenvector of `cliqueLapMatrix (completeUniform V k) ℝ` with eigenvalue
`n * (n - 2).choose (k - 2)`. -/
theorem completeUniform_eigvec_pos {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    {i₀ j : V} (hij : i₀ ≠ j) :
    (Pi.single i₀ (1 : ℝ) - Pi.single j 1 : V → ℝ) ≠ 0 ∧
      cliqueLapMatrix (completeUniform V k) ℝ *ᵥ
        (Pi.single i₀ (1 : ℝ) - Pi.single j 1 : V → ℝ) =
        ((Fintype.card V : ℝ) * ((Fintype.card V - 2).choose (k - 2) : ℝ)) •
          (Pi.single i₀ (1 : ℝ) - Pi.single j 1) := by
  refine ⟨fun h ↦ by have h0 := congrFun h i₀; simp [hij.symm] at h0, ?_⟩
  ext v
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one, Pi.sub_apply,
    Matrix.col_apply, Matrix.col_apply, completeUniform_cliqueLapMatrix ℝ hk v i₀,
    completeUniform_cliqueLapMatrix ℝ hk v j, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  by_cases hvi : v = i₀ <;> by_cases hvj : v = j <;>
    simp [hvi, hvj, hij, hij.symm, Nat.cast_sub hn, Nat.cast_one] <;> ring

end CompleteUniform

end Papers.arxiv_1808_04553
