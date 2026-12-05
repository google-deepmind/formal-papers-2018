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

public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_1808_04553.CompleteUniformSpectrum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Spectrum and Eigenvectors of Star `k`-Uniform Hypergraphs

This module formalizes Proposition 2.3 from Section 2 of Guha and Dukkipati (`arXiv:1808.04553v1`),
defining star `k`-uniform hypergraphs with `r` spokes (`starHypergraph r k`) and computing their
weighted clique Laplacian matrices, characteristic polynomials, root multisets, sorted Laplacian
eigenvalues, and explicit eigenvector families.

## Main declarations

- **Star `k`-uniform hypergraphs (`Proposition 2.3`)**: `starHypergraph`, `starHypergraph_def`,
  `starHypergraph_vertexSet`, `starHypergraph_edgeSet`, `mem_starHypergraph_edgeSet_iff`,
  `starHypergraph_isUniform`, `starHypergraph_edgeFinset`, `starHypergraph_size`,
  `starHypergraph_card_vertices`, `starHypergraph_isConnected`, `starHypergraph_degree`,
  `starHypergraph_cliqueAdjCount`, `starHypergraph_cliqueAdjMatrix`, `starHypergraph_cliqueLapDeg`,
  `starHypergraph_cliqueLapMatrix`, `starHypergraph_cliqueLapMatrix_charpoly`,
  `starHypergraph_cliqueLapMatrix_roots`, `starHypergraph_cliqueLapEigenvalues`,
  `starHypergraph_eigvec_zero`, `starHypergraph_eigvec_order`, `starHypergraph_eigvec_one`,
  `starHypergraph_eigvec_k`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2 (lines 145–159, Proposition 2.3):
  `starHypergraph`, `starHypergraph_card_vertices`, `starHypergraph_cliqueLapMatrix_charpoly`,
  `starHypergraph_cliqueLapMatrix_roots`, `starHypergraph_cliqueLapEigenvalues`,
  `starHypergraph_eigvec_zero`, `starHypergraph_eigvec_order`, `starHypergraph_eigvec_one`,
  `starHypergraph_eigvec_k`.

## Implementation notes

- **Uniformity rank and spoke guards (`2 ≤ k`, `1 ≤ r`)**: `starHypergraph r k` collapses all
  `r` spokes to `{none}` when `k < 2`, so uniformity of rank `k`, `size = r`, and the Proposition
  2.3 spectrum require `2 ≤ k` and `1 ≤ r`.
- **Degenerate eigenspace dimensions**: in Proposition 2.3, the `1`-eigenvectors exist when
  `2 ≤ r` (`r - 1 > 0`) and the `k`-eigenvectors exist when `3 ≤ k` (`(k - 2) * r > 0`).
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_1808_04553

open Hypergraph

section StarHypergraph

private lemma star_multiset_map_fin_congr {m n : ℕ} (h : m = n) (f : Fin m → ℝ) :
    Multiset.map f Finset.univ.val =
      Multiset.map (fun i : Fin n ↦ f ⟨i.1, h ▸ i.2⟩) Finset.univ.val := by subst h; rfl

private lemma star_multiset_map_fin_add {a b : ℕ} (f : Fin (a + b) → ℝ) :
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

private lemma star_multiset_map_fin_one (f : Fin 1 → ℝ) :
    Multiset.map f Finset.univ.val = {f 0} := by
  rw [Fin.univ_val_map, List.ofFn_succ, List.ofFn_zero]; rfl

private lemma star_multiset_map_fin_const (k : ℕ) (c : ℝ) :
    Multiset.map (fun _ : Fin k ↦ c) Finset.univ.val = Multiset.replicate k c := by
  rw [Multiset.map_const', ← Finset.card_def, Finset.card_univ, Fintype.card_fin]

/-- The star `k`-uniform hypergraph with `r` spokes on `Option (Fin r × Fin (k - 1))`:
`none` is the central vertex shared by all `r` spokes, and spoke `s : Fin r` consists of `none`
together with `{some (s, j) | j : Fin (k - 1)}`. -/
def starHypergraph (r k : ℕ) : Hypergraph (Option (Fin r × Fin (k - 1))) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ s : Fin r, e = insert none (Set.range fun j : Fin (k - 1) ↦ some (s, j))}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Papers.arxiv_1808_04553.starHypergraph`. -/
lemma starHypergraph_def (r k : ℕ) :
    starHypergraph r k =
      { vertexSet := Set.univ
        edgeSet :=
          {e | ∃ s : Fin r, e = insert none (Set.range fun j : Fin (k - 1) ↦ some (s, j))}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem starHypergraph_vertexSet (r k : ℕ) : V(starHypergraph r k) = Set.univ := rfl

/-- The hyperedge set of `starHypergraph r k` consists of the `r` spoke sets. -/
theorem starHypergraph_edgeSet (r k : ℕ) :
    E(starHypergraph r k) =
      {e | ∃ s : Fin r, e = insert none (Set.range fun j : Fin (k - 1) ↦ some (s, j))} := rfl

@[simp, grind =] theorem mem_starHypergraph_edgeSet_iff (r k : ℕ)
    (e : Set (Option (Fin r × Fin (k - 1)))) :
    e ∈ E(starHypergraph r k) ↔
      ∃ s : Fin r, e = insert none (Set.range fun j : Fin (k - 1) ↦ some (s, j)) := Iff.rfl

private def starEdge (r k : ℕ) (s : Fin r) : Finset (Option (Fin r × Fin (k - 1))) :=
  insert none (Finset.univ.image fun j : Fin (k - 1) ↦ some (s, j))

private lemma mem_starEdge_iff (r k : ℕ) (s : Fin r) (x : Option (Fin r × Fin (k - 1))) :
    x ∈ starEdge r k s ↔ x = none ∨ ∃ j : Fin (k - 1), x = some (s, j) := by
  simp only [starEdge, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact or_congr_right (exists_congr fun _ ↦ eq_comm)

private lemma spoke_of_some_mem_starEdge {r k : ℕ} {s s' : Fin r} {j' : Fin (k - 1)}
    (h : some (s', j') ∈ starEdge r k s) : s = s' := by
  rw [mem_starEdge_iff] at h; rcases h with hnone | ⟨_, hsome⟩
  · simp at hnone
  · exact (Prod.mk.inj (Option.some.inj hsome)).1.symm

private lemma starEdge_injective {r k : ℕ} (hk : 2 ≤ k) : Function.Injective (starEdge r k) :=
  fun s₁ s₂ h ↦ (spoke_of_some_mem_starEdge
    (h ▸ (mem_starEdge_iff r k s₁ _).mpr (Or.inr ⟨⟨0, by omega⟩, rfl⟩))).symm

/-- For `2 ≤ k`, `starHypergraph r k` is `k`-uniform. -/
theorem starHypergraph_isUniform (r : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (starHypergraph r k).IsUniform k := by
  rintro e ⟨s, rfl⟩
  have hinj : Function.Injective (fun j : Fin (k - 1) ↦ some (s, j)) :=
    fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2
  have hnot : (none : Option (Fin r × Fin (k - 1))) ∉
      Set.range (fun j : Fin (k - 1) ↦ some (s, j)) := by rintro ⟨_, h⟩; simp at h
  exact ⟨(Set.finite_range _).insert none, by
    rw [Set.ncard_insert_of_notMem hnot (Set.finite_range _),
      Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]; omega⟩

/-- The edge finset of `starHypergraph r k` is the image of `Fin r` under `starEdge r k`. -/
theorem starHypergraph_edgeFinset (r k : ℕ) :
    (starHypergraph r k).edgeFinset =
      Finset.univ.image (fun s : Fin r ↦
        insert (none : Option (Fin r × Fin (k - 1)))
          (Finset.univ.image fun j : Fin (k - 1) ↦ some (s, j))) := by
  ext e; simp only [mem_edgeFinset, mem_starHypergraph_edgeSet_iff, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact exists_congr fun s ↦ by
    rw [← Finset.coe_inj, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      eq_comm]

/-- For `2 ≤ k`, `starHypergraph r k` has `r` hyperedges. -/
theorem starHypergraph_size (r : ℕ) {k : ℕ} (hk : 2 ≤ k) : (starHypergraph r k).size = r := by
  rw [← card_edgeFinset, starHypergraph_edgeFinset]
  change #(Finset.univ.image (starEdge r k)) = r
  rw [Finset.card_image_of_injective _ (starEdge_injective hk), Finset.card_univ, Fintype.card_fin]

/-- The vertex count of `starHypergraph r k` is `(k - 1) * r + 1`. -/
theorem starHypergraph_card_vertices (r k : ℕ) :
    Fintype.card (Option (Fin r × Fin (k - 1))) = (k - 1) * r + 1 := by
  simp [Fintype.card_option, Fintype.card_prod, Nat.mul_comm]

/-- `starHypergraph r k` is connected for all `r` and `k`. -/
theorem starHypergraph_isConnected (r k : ℕ) : (starHypergraph r k).IsConnected := by
  have hreach : ∀ x : Option (Fin r × Fin (k - 1)), (starHypergraph r k).VertReachable none x := by
    rintro (_ | ⟨s, j⟩)
    · exact VertReachable.refl (Set.mem_univ _)
    · exact VertReachable.of_mem_edgeSet ((mem_starHypergraph_edgeSet_iff r k _).mpr ⟨s, rfl⟩)
        (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_range_self j))
  exact ⟨⟨none, Set.mem_univ _⟩, fun u _ v _ ↦ (hreach u).symm.trans (hreach v)⟩

/-- For `2 ≤ k`, the center `none` has degree `r` and every spoke leaf `some (s, j)` has
degree `1` in `starHypergraph r k`. -/
theorem starHypergraph_degree {r k : ℕ} (hk : 2 ≤ k) (x : Option (Fin r × Fin (k - 1))) :
    (starHypergraph r k).degree x = match x with | none => r | some _ => 1 := by
  rw [← card_incEdgeFinset]; rcases x with _ | ⟨s, j⟩
  · have hinc : (starHypergraph r k).incEdgeFinset none = (starHypergraph r k).edgeFinset := by
      ext e; rw [mem_incEdgeFinset, ← mem_edgeFinset]
      refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
      rw [starHypergraph_edgeFinset] at he
      rcases Finset.mem_image.mp he with ⟨s, -, rfl⟩; exact Finset.mem_insert_self _ _
    rw [hinc, card_edgeFinset, starHypergraph_size r hk]
  · have hinc : (starHypergraph r k).incEdgeFinset (some (s, j)) = {starEdge r k s} := by
      ext e
      rw [mem_incEdgeFinset, ← mem_edgeFinset, starHypergraph_edgeFinset, Finset.mem_singleton]
      change (e ∈ Finset.univ.image (starEdge r k) ∧ some (s, j) ∈ e) ↔ e = starEdge r k s
      refine ⟨fun ⟨he, hmem⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases Finset.mem_image.mp he with ⟨s', -, rfl⟩
        obtain rfl := spoke_of_some_mem_starEdge hmem; rfl
      · subst h; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ s),
          (mem_starEdge_iff r k s _).mpr (Or.inr ⟨j, rfl⟩)⟩
    rw [hinc, Finset.card_singleton]

private lemma card_filter_starEdge_singleton {r k : ℕ} {u v : Option (Fin r × Fin (k - 1))}
    (s : Fin r) (hus : u ∈ starEdge r k s) (hvs : v ∈ starEdge r k s)
    (huniq : ∀ s', u ∈ starEdge r k s' → v ∈ starEdge r k s' → s' = s) :
    #(Finset.filter (fun e ↦ u ∈ e ∧ v ∈ e) (Finset.univ.image (starEdge r k))) = 1 := by
  have hfilt : Finset.filter (fun e ↦ u ∈ e ∧ v ∈ e) (Finset.univ.image (starEdge r k)) =
      {starEdge r k s} := by
    ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨⟨s', hs'⟩, hu, hv⟩ ↦ by subst hs'; rw [huniq s' hu hv],
      fun h ↦ by subst h; exact ⟨⟨s, rfl⟩, hus, hvs⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- The weighted clique adjacency count of `starHypergraph r k` is `1` between distinct vertices
of the same spoke (including the center `none`) and `0` otherwise. -/
theorem starHypergraph_cliqueAdjCount (r k : ℕ) (u v : Option (Fin r × Fin (k - 1))) :
    cliqueAdjCount (starHypergraph r k) u v =
      if u = v then 0
      else match u, v with
        | none, some _ => 1
        | some _, none => 1
        | some (s₁, _), some (s₂, _) => if s₁ = s₂ then 1 else 0
        | none, none => 0 := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [cliqueAdjCount_of_ne_decidable _ huv, starHypergraph_edgeFinset,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    change #(Finset.filter (fun e ↦ u ∈ e ∧ v ∈ e) (Finset.univ.image (starEdge r k))) = _
    rcases u with _ | ⟨s₁, j₁⟩ <;> rcases v with _ | ⟨s₂, j₂⟩
    · exact absurd rfl huv
    · exact card_filter_starEdge_singleton s₂ ((mem_starEdge_iff r k s₂ _).mpr (Or.inl rfl))
        ((mem_starEdge_iff r k s₂ _).mpr (Or.inr ⟨j₂, rfl⟩)) fun s' _ ↦ spoke_of_some_mem_starEdge
    · exact card_filter_starEdge_singleton s₁ ((mem_starEdge_iff r k s₁ _).mpr (Or.inr ⟨j₁, rfl⟩))
        ((mem_starEdge_iff r k s₁ _).mpr (Or.inl rfl)) fun s' hu _ ↦ spoke_of_some_mem_starEdge hu
    · by_cases hs : s₁ = s₂
      · subst hs; simp only [↓reduceIte]
        exact card_filter_starEdge_singleton s₁
          ((mem_starEdge_iff r k s₁ _).mpr (Or.inr ⟨j₁, rfl⟩))
          ((mem_starEdge_iff r k s₁ _).mpr (Or.inr ⟨j₂, rfl⟩))
          fun s' hu _ ↦ spoke_of_some_mem_starEdge hu
      · simp only [hs, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro e he; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨s, rfl⟩, hu, hv⟩
        exact hs ((spoke_of_some_mem_starEdge hu).symm.trans (spoke_of_some_mem_starEdge hv))

/-- The weighted clique adjacency matrix of `starHypergraph r k` over any additive monoid with
one `R`. -/
theorem starHypergraph_cliqueAdjMatrix (R : Type*) [AddMonoidWithOne R] (r k : ℕ)
    (u v : Option (Fin r × Fin (k - 1))) :
    cliqueAdjMatrix (starHypergraph r k) R u v =
      if u = v then 0
      else match u, v with
        | none, some _ => 1
        | some _, none => 1
        | some (s₁, _), some (s₂, _) => if s₁ = s₂ then 1 else 0
        | none, none => 0 := by
  rw [cliqueAdjMatrix_apply_eq_cliqueAdjCount, starHypergraph_cliqueAdjCount r k u v]
  split_ifs
  · simp
  · rcases u with _ | ⟨s₁, _⟩ <;> rcases v with _ | ⟨s₂, _⟩ <;> simp

/-- For `2 ≤ k`, the Laplacian degree of `none` is `(k - 1) * r` and of `some _` is `k - 1`
in `starHypergraph r k` over any ring `R`. -/
theorem starHypergraph_cliqueLapDeg (R : Type*) [Ring R] {r k : ℕ} (hk : 2 ≤ k)
    (x : Option (Fin r × Fin (k - 1))) :
    cliqueLapDeg (starHypergraph r k) R x =
      match x with
      | none => (((k - 1) * r : ℕ) : R)
      | some _ => ((k - 1 : ℕ) : R) := by
  rw [isUniform_cliqueLapDeg_eq (starHypergraph_isUniform r hk) x, starHypergraph_degree hk x,
    show (k : R) - 1 = ((k - 1 : ℕ) : R) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
  rcases x with _ | _ <;> simp [Nat.cast_mul]

/-- For `2 ≤ k`, the weighted clique Laplacian matrix of `starHypergraph r k` over any ring `R`.
-/
theorem starHypergraph_cliqueLapMatrix (R : Type*) [Ring R] {r k : ℕ} (hk : 2 ≤ k)
    (u v : Option (Fin r × Fin (k - 1))) :
    cliqueLapMatrix (starHypergraph r k) R u v =
      if u = v then
        match u with | none => (((k - 1) * r : ℕ) : R) | some _ => ((k - 1 : ℕ) : R)
      else match u, v with
        | none, some _ => -1
        | some _, none => -1
        | some (s₁, _), some (s₂, _) => if s₁ = s₂ then -1 else 0
        | none, none => 0 := by
  rw [cliqueLapMatrix_apply]; split_ifs with huv
  · exact starHypergraph_cliqueLapDeg R hk u
  · rw [starHypergraph_cliqueAdjMatrix R r k u v, ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    rcases u with _ | ⟨s₁, _⟩ <;> rcases v with _ | ⟨s₂, _⟩ <;> simp; split_ifs <;> simp

private def starOptionEquiv (r k : ℕ) :
    Unit ⊕ (Fin (k - 1) × Fin r) ≃ Option (Fin r × Fin (k - 1)) where
  toFun | Sum.inl () => none | Sum.inr (j, s) => some (s, j)
  invFun | none => Sum.inl () | some (s, j) => Sum.inr (j, s)
  left_inv | Sum.inl () => rfl | Sum.inr (_, _) => rfl
  right_inv | none => rfl | some (_, _) => rfl

private noncomputable def starBlockMatrix (k : ℕ) : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ[X] :=
  Matrix.diagonal (fun _ ↦ Polynomial.X - Polynomial.C (k : ℝ)) +
    Matrix.vecMulVec (fun _ ↦ (1 : ℝ[X])) (fun _ ↦ (1 : ℝ[X]))

private lemma starBlockMatrix_det {k : ℕ} (hk : 2 ≤ k) :
    (starBlockMatrix k).det =
      (Polynomial.X - Polynomial.C (k : ℝ)) ^ (k - 2) * (Polynomial.X - 1) := by
  rw [starBlockMatrix, Matrix.det_diagonal_add_vecMulVec_prod_erase]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [show (Polynomial.X - Polynomial.C (k : ℝ)) ^ (k - 1) =
      (Polynomial.X - Polynomial.C (k : ℝ)) * (Polynomial.X - Polynomial.C (k : ℝ)) ^ (k - 2) by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega],
    show k - 1 - 1 = k - 2 from rfl, show ((k - 1 : ℕ) : ℝ[X]) = Polynomial.C (k : ℝ) - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, map_natCast]]; ring

private lemma starBlockMatrix_rowSum {k : ℕ} (hk : 2 ≤ k) (j : Fin (k - 1)) :
    ∑ j' : Fin (k - 1), starBlockMatrix k j j' = Polynomial.X - 1 := by
  have hdiag : ∑ j' : Fin (k - 1),
      (Matrix.diagonal (fun _ : Fin (k - 1) ↦ Polynomial.X - Polynomial.C (k : ℝ))) j j' =
      Polynomial.X - Polynomial.C (k : ℝ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp only [starBlockMatrix, Matrix.add_apply, Matrix.vecMulVec_apply, mul_one,
    Finset.sum_add_distrib]
  rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, map_natCast]; ring

/-- For `1 ≤ r` and `2 ≤ k`, the Laplacian characteristic polynomial of `starHypergraph r k` is
`X * (X - C ((k - 1) * r + 1)) * (X - 1) ^ (r - 1) * (X - C k) ^ ((k - 2) * r)`. -/
theorem starHypergraph_cliqueLapMatrix_charpoly {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (cliqueLapMatrix (starHypergraph r k) ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (((k - 1) * r + 1 : ℕ) : ℝ)) *
        (Polynomial.X - 1) ^ (r - 1) * (Polynomial.X - Polynomial.C (k : ℝ)) ^ ((k - 2) * r) := by
  let D : Matrix (Fin (k - 1) × Fin r) (Fin (k - 1) × Fin r) ℝ[X] :=
    Matrix.blockDiagonal (fun _ : Fin r ↦ starBlockMatrix k)
  let e := starOptionEquiv r k
  let M : Matrix (Unit ⊕ (Fin (k - 1) × Fin r)) (Unit ⊕ (Fin (k - 1) × Fin r)) ℝ :=
    (cliqueLapMatrix (starHypergraph r k) ℝ).reindex e.symm e.symm
  have hM : ∀ u v, M u v = cliqueLapMatrix (starHypergraph r k) ℝ (e u) (e v) := fun _ _ ↦ rfl
  have hcm : M.charmatrix = Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦ Polynomial.X - Polynomial.C (((k - 1) * r : ℕ) : ℝ))
      (Matrix.replicateRow Unit (fun _ ↦ (1 : ℝ[X])))
      (Matrix.replicateCol Unit (fun _ ↦ (1 : ℝ[X]))) D := by
    refine Matrix.ext fun u v ↦ ?_; rcases u with ⟨⟩ | ⟨j₁, s₁⟩ <;> rcases v with ⟨⟩ | ⟨j₂, s₂⟩
    · rw [Matrix.charmatrix_apply_eq, hM, starHypergraph_cliqueLapMatrix ℝ hk]
      simp [e, starOptionEquiv]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp), hM, starHypergraph_cliqueLapMatrix ℝ hk]
      simp [e, starOptionEquiv]
    · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp), hM, starHypergraph_cliqueLapMatrix ℝ hk]
      simp [e, starOptionEquiv]
    · by_cases hjs : (j₁, s₁) = (j₂, s₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjs
        rw [Matrix.charmatrix_apply_eq, hM, starHypergraph_cliqueLapMatrix ℝ hk]
        simp [e, starOptionEquiv, D, starBlockMatrix, Matrix.vecMulVec_apply,
          Nat.cast_sub (by omega : 1 ≤ k)]; ring
      · rw [Matrix.charmatrix_apply_ne _ _ _ (by simp [hjs]), hM,
          starHypergraph_cliqueLapMatrix ℝ hk]
        have hne : e (Sum.inr (j₁, s₁)) ≠ e (Sum.inr (j₂, s₂)) := fun h ↦
          hjs (Prod.ext (Prod.mk.inj (Option.some.inj h)).2 (Prod.mk.inj (Option.some.inj h)).1)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        simp only [e, starOptionEquiv, Matrix.fromBlocks_apply₂₂, D, Matrix.blockDiagonal_apply,
          starBlockMatrix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, mul_one]
        by_cases hs : s₁ = s₂
        · subst hs; simp [show j₁ ≠ j₂ from fun h ↦ hjs (congrArg (·, s₁) h)]
        · simp [hs]
  have hD_det : D.det =
      (Polynomial.X - Polynomial.C (k : ℝ)) ^ ((k - 2) * r) * (Polynomial.X - 1) ^ r := by
    rw [show D = Matrix.blockDiagonal (fun _ : Fin r ↦ starBlockMatrix k) from rfl,
      Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      starBlockMatrix_det hk, mul_pow, ← pow_mul]
  have hD_mulVec : D *ᵥ (fun _ ↦ (1 : ℝ[X])) = (Polynomial.X - 1 : ℝ[X]) • (fun _ ↦ 1) := by
    refine funext fun ⟨j, s⟩ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Pi.smul_apply, smul_eq_mul, mul_one,
      Finset.sum_eq_single s]
    · simpa [D, Matrix.blockDiagonal_apply] using starBlockMatrix_rowSum hk j
    · exact fun s' _ hs' ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp [D, Matrix.blockDiagonal_apply, Ne.symm hs']
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hadj : D.adjugate *ᵥ (fun _ ↦ (1 : ℝ[X])) =
      ((Polynomial.X - Polynomial.C (k : ℝ)) ^ ((k - 2) * r) * (Polynomial.X - 1) ^ (r - 1)) •
        (fun _ ↦ (1 : ℝ[X])) := by
    have hmul : (Polynomial.X - 1 : ℝ[X]) • (D.adjugate *ᵥ (fun _ ↦ (1 : ℝ[X]))) =
        D.det • (fun _ ↦ (1 : ℝ[X])) := by
      calc (Polynomial.X - 1 : ℝ[X]) • (D.adjugate *ᵥ (fun _ ↦ (1 : ℝ[X])))
          = D.adjugate *ᵥ ((Polynomial.X - 1 : ℝ[X]) • (fun _ ↦ (1 : ℝ[X]))) :=
            (Matrix.mulVec_smul D.adjugate _ _).symm
        _ = D.det • (fun _ ↦ (1 : ℝ[X])) := by
            rw [← hD_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
              Matrix.one_mulVec]
    have hx1 : (Polynomial.X - 1 : ℝ[X]) ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)
    refine funext fun x ↦ ?_; have hx := congrFun hmul x
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at hx ⊢
    rw [hD_det, show (Polynomial.X - 1 : ℝ[X]) ^ r = (Polynomial.X - 1) *
      (Polynomial.X - 1) ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]] at hx
    exact mul_left_cancel₀ hx1 (by rw [hx]; ring)
  rw [(Matrix.charpoly_reindex e.symm _).symm]; change M.charpoly = _
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_replicateRow_replicateCol_self, hadj, hD_det]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [show (Polynomial.X - 1 : ℝ[X]) ^ r =
      (Polynomial.X - 1) * (Polynomial.X - 1) ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel hr]]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, map_add, map_mul, map_one, map_natCast]
  ring

/-- For `1 ≤ r` and `2 ≤ k`, the Laplacian eigenvalues of `starHypergraph r k` are `0`
(multiplicity `1`), `n = (k - 1) * r + 1` (multiplicity `1`), `1` (multiplicity `r - 1`), and `k`
(multiplicity `(k - 2) * r`). -/
theorem starHypergraph_cliqueLapMatrix_roots {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (cliqueLapMatrix (starHypergraph r k) ℝ).charpoly.roots =
      {0} + {(((k - 1) * r + 1 : ℕ) : ℝ)} + Multiset.replicate (r - 1) 1 +
        Multiset.replicate ((k - 2) * r) (k : ℝ) := by
  have h1 : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have h2 : Polynomial.X - Polynomial.C (((k - 1) * r + 1 : ℕ) : ℝ) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h3 : (Polynomial.X - 1 : ℝ[X]) ^ (r - 1) ≠ 0 :=
    ((Polynomial.monic_X_sub_C (1 : ℝ)).pow _).ne_zero
  have h4 : (Polynomial.X - Polynomial.C (k : ℝ)) ^ ((k - 2) * r) ≠ 0 :=
    ((Polynomial.monic_X_sub_C (k : ℝ)).pow _).ne_zero
  rw [starHypergraph_cliqueLapMatrix_charpoly hr hk,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X, Polynomial.roots_X_sub_C,
    Polynomial.roots_pow, show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- For `1 ≤ r` and `2 ≤ k`, the ascending Laplacian eigenvalues of `starHypergraph r k` are `0`,
`1` (`r - 1` times), `k` (`(k - 2) * r` times), and `n = (k - 1) * r + 1`. -/
theorem starHypergraph_cliqueLapEigenvalues {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k)
    (i : Fin (Fintype.card (Option (Fin r × Fin (k - 1))))) :
    cliqueLapEigenvalues (starHypergraph r k) i =
      if i.1 = 0 then 0 else if i.1 < r then 1 else if i.1 < (k - 1) * r then (k : ℝ)
      else (((k - 1) * r + 1 : ℕ) : ℝ) := by
  let N := Fintype.card (Option (Fin r × Fin (k - 1)))
  let g : Fin N → ℝ := fun j ↦ if j.1 = 0 then 0 else if j.1 < r then 1
    else if j.1 < (k - 1) * r then (k : ℝ) else (((k - 1) * r + 1 : ℕ) : ℝ)
  have h1k : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hkn : (k : ℝ) ≤ (((k - 1) * r + 1 : ℕ) : ℝ) := Nat.cast_le.mpr <| calc
    k = (k - 1) * 1 + 1 := by omega
    _ ≤ (k - 1) * r + 1 := by gcongr
  have hg : Monotone g := fun a b (hab : a.1 ≤ b.1) ↦ by
    dsimp only [g]; split_ifs <;> (first | linarith [h1k, hkn] | (exfalso; omega))
  have hmul_k : (k - 1) * r = r + (k - 2) * r := by
    rw [show k - 1 = 1 + (k - 2) by omega, add_mul, one_mul]
  have hcardN : N = 1 + (r - 1) + (k - 2) * r + 1 := by
    rw [show N = (k - 1) * r + 1 from starHypergraph_card_vertices r k, hmul_k,
      show 1 + (r - 1) = r by omega]
  have hroots : (cliqueLapMatrix (starHypergraph r k) ℝ).charpoly.roots =
      Multiset.map g Finset.univ.val := by
    rw [starHypergraph_cliqueLapMatrix_roots hr hk, star_multiset_map_fin_congr hcardN g,
      star_multiset_map_fin_add, star_multiset_map_fin_add, star_multiset_map_fin_add,
      star_multiset_map_fin_one, star_multiset_map_fin_one]
    have hB : Multiset.map (fun j : Fin (r - 1) ↦ g ⟨1 + j.1, by omega⟩) Finset.univ.val =
        Multiset.replicate (r - 1) 1 := by
      rw [← star_multiset_map_fin_const (r - 1) 1]
      exact Multiset.map_congr rfl fun j _ ↦ by simp [g, show 1 + j.1 < r by omega]
    have hC : Multiset.map (fun j : Fin ((k - 2) * r) ↦
          g ⟨1 + (r - 1) + j.1, by omega⟩) Finset.univ.val =
        Multiset.replicate ((k - 2) * r) (k : ℝ) := by
      rw [← star_multiset_map_fin_const ((k - 2) * r) (k : ℝ)]
      exact Multiset.map_congr rfl fun j _ ↦ by simp [g,
        show ¬ (1 + (r - 1) + j.1 < r) by omega, show 1 + (r - 1) + j.1 < (k - 1) * r by omega]
    have hD : g ⟨1 + (r - 1) + (k - 2) * r + (0 : Fin 1).1, by omega⟩ =
        (((k - 1) * r + 1 : ℕ) : ℝ) := by
      simp [g, show ¬ (1 + (r - 1) + (k - 2) * r < r) by omega,
        show ¬ (1 + (r - 1) + (k - 2) * r < (k - 1) * r) by omega]
    rw [show g ⟨(0 : Fin 1).1, by omega⟩ = 0 by simp [g], hB, hC, hD]; abel
  exact congrFun (cliqueLapEigenvalues_eq_of_roots_eq (starHypergraph r k) g hg hroots) i

/-- The all-ones vector is a nonzero eigenvector of `cliqueLapMatrix (starHypergraph r k) ℝ` with
eigenvalue `0`. -/
theorem starHypergraph_eigvec_zero (r k : ℕ) :
    (1 : Option (Fin r × Fin (k - 1)) → ℝ) ≠ 0 ∧
      cliqueLapMatrix (starHypergraph r k) ℝ *ᵥ (1 : Option (Fin r × Fin (k - 1)) → ℝ) =
        (0 : ℝ) • (1 : Option (Fin r × Fin (k - 1)) → ℝ) :=
  ⟨fun h ↦ by simpa using congrFun h none,
    by rw [zero_smul]; exact cliqueLapMatrix_mulVec_one (starHypergraph r k) ℝ⟩

/-- For `1 ≤ r` and `2 ≤ k`, the vector taking value `(k - 1) * r = n - 1` at the center `none`
and `-1` at every spoke leaf is a nonzero eigenvector with eigenvalue `n = (k - 1) * r + 1`. -/
theorem starHypergraph_eigvec_order {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    let v : Option (Fin r × Fin (k - 1)) → ℝ := fun
      | none => (((k - 1) * r : ℕ) : ℝ) | some _ => -1
    v ≠ 0 ∧ cliqueLapMatrix (starHypergraph r k) ℝ *ᵥ v = (((k - 1) * r + 1 : ℕ) : ℝ) • v := by
  intro v
  refine ⟨fun h ↦ by have := congrFun h (some (⟨0, hr⟩, ⟨0, by omega⟩)); simp [v] at this, ?_⟩
  ext u; rw [cliqueLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]; rcases u with _ | ⟨s, j⟩
  · have hterm : ∀ w : Option (Fin r × Fin (k - 1)),
        cliqueAdjMatrix (starHypergraph r k) ℝ none w * (v none - v w) =
          match w with | none => 0 | some _ => (((k - 1) * r + 1 : ℕ) : ℝ) := by
      rintro (_ | ⟨s', j'⟩) <;> rw [starHypergraph_cliqueAdjMatrix ℝ r k]
      · simp
      · simp [v, Nat.cast_add, Nat.cast_mul]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Fintype.sum_option, zero_add, Fintype.sum_prod_type]
    simp [v, Finset.sum_const, nsmul_eq_mul]; ring
  · have hterm : ∀ w : Option (Fin r × Fin (k - 1)),
        cliqueAdjMatrix (starHypergraph r k) ℝ (some (s, j)) w * (v (some (s, j)) - v w) =
          if w = none then -(((k - 1) * r + 1 : ℕ) : ℝ) else 0 := by
      rintro (_ | ⟨s', j'⟩) <;> rw [starHypergraph_cliqueAdjMatrix ℝ r k]
      · simp [v]; ring
      · by_cases hj : (s, j) = (s', j') <;> simp [hj, v]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_ite_eq']; simp [v]

/-- For `2 ≤ k` and distinct spokes `s₁ ≠ s₂ : Fin r`, the vector equal to `0` at `none`, `1` on
spoke `s₁`, `-1` on spoke `s₂`, and `0` elsewhere is a nonzero eigenvector with eigenvalue `1`. -/
theorem starHypergraph_eigvec_one {r k : ℕ} (hk : 2 ≤ k) {s₁ s₂ : Fin r} (hs : s₁ ≠ s₂) :
    let v : Option (Fin r × Fin (k - 1)) → ℝ := fun
      | none => 0 | some (s, _) => if s = s₁ then 1 else if s = s₂ then -1 else 0
    v ≠ 0 ∧ cliqueLapMatrix (starHypergraph r k) ℝ *ᵥ v = (1 : ℝ) • v := by
  intro v
  refine ⟨fun h ↦ by have := congrFun h (some (s₁, ⟨0, by omega⟩)); simp [v] at this, ?_⟩
  ext u; rw [cliqueLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rcases u with _ | ⟨s, j⟩
  · have hsum_s : ∀ s' : Fin r, ∑ j' : Fin (k - 1),
        cliqueAdjMatrix (starHypergraph r k) ℝ none (some (s', j')) *
          (v none - v (some (s', j'))) =
        ((k - 1 : ℕ) : ℝ) * (if s' = s₁ then -1 else if s' = s₂ then 1 else 0) := fun s' ↦ by
      have hconst : ∀ j' : Fin (k - 1),
          cliqueAdjMatrix (starHypergraph r k) ℝ none (some (s', j')) *
            (v none - v (some (s', j'))) =
            if s' = s₁ then -1 else if s' = s₂ then 1 else 0 := fun j' ↦ by
        rw [starHypergraph_cliqueAdjMatrix ℝ r k]; simp [v]; split_ifs <;> norm_num
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fintype.sum_option, starHypergraph_cliqueAdjMatrix ℝ r k]
    simp only [↓reduceIte, zero_mul, zero_add, Fintype.sum_prod_type]
    simp_rw [hsum_s, ← Finset.mul_sum]
    have hite : ∀ s' : Fin r, (if s' = s₁ then (-1 : ℝ) else if s' = s₂ then 1 else 0) =
        (if s' = s₁ then -1 else 0) + (if s' = s₂ then 1 else 0) := fun s' ↦ by
      by_cases h1 : s' = s₁
      · subst h1; simp [hs]
      · by_cases h2 : s' = s₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [Finset.mem_univ, v]
  · have hterm : ∀ w : Option (Fin r × Fin (k - 1)),
        cliqueAdjMatrix (starHypergraph r k) ℝ (some (s, j)) w * (v (some (s, j)) - v w) =
          if w = none then v (some (s, j)) else 0 := by
      rintro (_ | ⟨s', j'⟩) <;> rw [starHypergraph_cliqueAdjMatrix ℝ r k]
      · simp [v]
      · by_cases hss : (s, j) = (s', j')
        · simp [hss]
        · by_cases hs' : s = s'
          · subst hs'; simp [hss, v]
          · simp [hss, hs', v]
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_ite_eq']; simp

/-- For `2 ≤ k`, any spoke `s : Fin r`, and distinct indices `j₁ ≠ j₂ : Fin (k - 1)`,
`Pi.single (some (s, j₁)) 1 - Pi.single (some (s, j₂)) 1` is a nonzero eigenvector with
eigenvalue `k`. -/
theorem starHypergraph_eigvec_k {r k : ℕ} (hk : 2 ≤ k) (s : Fin r) {j₁ j₂ : Fin (k - 1)}
    (hj : j₁ ≠ j₂) :
    let v : Option (Fin r × Fin (k - 1)) → ℝ :=
      Pi.single (some (s, j₁)) (1 : ℝ) - Pi.single (some (s, j₂)) 1
    v ≠ 0 ∧ cliqueLapMatrix (starHypergraph r k) ℝ *ᵥ v = (k : ℝ) • v := by
  intro v
  have hne : v ≠ 0 := fun h ↦ by
    have h0 := congrFun h (some (s, j₁))
    have h21 : (some (s, j₂) : Option (Fin r × Fin (k - 1))) ≠ some (s, j₁) := fun heq ↦
      hj (Prod.mk.inj (Option.some.inj heq)).2.symm
    simp [v, h21] at h0
  refine ⟨hne, ?_⟩
  ext u
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one, Pi.sub_apply,
    Matrix.col_apply, Matrix.col_apply, starHypergraph_cliqueLapMatrix ℝ hk u (some (s, j₁)),
    starHypergraph_cliqueLapMatrix ℝ hk u (some (s, j₂)), Pi.smul_apply, smul_eq_mul]
  dsimp only [v]
  rw [Pi.sub_apply]
  rcases u with _ | ⟨s', j'⟩
  · simp
  · by_cases hs' : s' = s
    · subst hs'
      have h12 : (some (s', j₁) : Option (Fin r × Fin (k - 1))) ≠ some (s', j₂) := fun heq ↦
        hj (Prod.mk.inj (Option.some.inj heq)).2
      by_cases h1 : j' = j₁ <;> by_cases h2 : j' = j₂ <;>
        simp [h1, h2, h12, h12.symm, Nat.cast_sub (by omega : 1 ≤ k)]; ring
    · have h1 : (some (s', j') : Option (Fin r × Fin (k - 1))) ≠ some (s, j₁) := fun heq ↦
        hs' (Prod.mk.inj (Option.some.inj heq)).1
      have h2 : (some (s', j') : Option (Fin r × Fin (k - 1))) ≠ some (s, j₂) := fun heq ↦
        hs' (Prod.mk.inj (Option.some.inj heq)).1
      simp [h1, h2, hs']

end StarHypergraph

end Papers.arxiv_1808_04553
