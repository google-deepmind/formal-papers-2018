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
public import Papers.arxiv_1808_04553.Defs

/-!
# Complete `k`-Partite Hypergraphs and Quotient Polynomial Foundations

This module formalizes complete `k`-partite hypergraphs (`completeMultipartite`), their
combinatorial invariants, their shifted block-equitable Laplacian matrix representation, and the
quotient polynomial `completeMultipartitePoly` from Section 2 (lines 123–131) of Guha and
Dukkipati (`arXiv:1808.04553v1`).

## Main declarations

- **Carrier & combinatorial invariants**: `completeMultipartite`, `completeMultipartite_def`,
  `completeMultipartite_vertexSet`, `completeMultipartite_edgeSet`,
  `mem_completeMultipartite_edgeSet_iff`, `completeMultipartite_isUniform`,
  `completeMultipartite_edgeFinset`, `completeMultipartite_size`, `completeMultipartite_degree`,
  `completeMultipartite_cliqueAdjCount`, `completeMultipartite_cliqueLapDeg`,
  `completeMultipartite_cliqueLapMatrix_eq_shiftedBlockEquitableMatrix`,
  `completeMultipartite_isConnected`.
- **Quotient polynomial**: `completeMultipartiteCoeff`, `completeMultipartiteCoeff_def`,
  `completeMultipartitePoly`, `completeMultipartitePoly_def`, `completeMultipartitePoly_monic`,
  `completeMultipartitePoly_natDegree`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2 (lines 123–131, Proposition 2.2):
  `completeMultipartite`, `completeMultipartiteCoeff`, `completeMultipartitePoly`,
  `completeMultipartitePoly_monic`, `completeMultipartitePoly_natDegree`.

## Implementation notes

- **Multipartite nonempty-part guard and summation notation**: Proposition 2.2 requires `2 ≤ k` and
  `∀ i, 1 ≤ p i` (nonempty parts), under which `(∏ j, p j) / p i` agrees with `∏ j ≠ i, p j`. In
  the coefficient formula `A_i` (line 130), the sum `1 ≤ j_1 ... j_{i+1} ≤ k` ranges over
  `(i + 1)`-element subsets (`powersetCard (i + 1)`), and at `i = k - 2` the exponent `k - 2 - i`
  is `0`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_1808_04553

open Hypergraph

section CompleteMultipartite

/-- The complete `k`-partite hypergraph with part sizes `p : Fin k → ℕ`, whose vertex set is
`Set.univ` on `Σ i : Fin k, Fin (p i)` and whose hyperedges are the transversals picking one
vertex from each part. -/
def completeMultipartite {k : ℕ} (p : Fin k → ℕ) : Hypergraph (Σ i : Fin k, Fin (p i)) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f : (i : Fin k) → Fin (p i), e = Set.range fun i ↦ ⟨i, f i⟩}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `Papers.arxiv_1808_04553.completeMultipartite`. -/
lemma completeMultipartite_def {k : ℕ} (p : Fin k → ℕ) :
    completeMultipartite p =
      { vertexSet := Set.univ
        edgeSet := {e | ∃ f : (i : Fin k) → Fin (p i), e = Set.range fun i ↦ ⟨i, f i⟩}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem completeMultipartite_vertexSet {k : ℕ} (p : Fin k → ℕ) :
    V(completeMultipartite p) = Set.univ := rfl

/-- The hyperedge set of `completeMultipartite p` consists of all full transversal sets
`Set.range (fun i ↦ ⟨i, f i⟩)`. -/
theorem completeMultipartite_edgeSet {k : ℕ} (p : Fin k → ℕ) :
    E(completeMultipartite p) =
      {e | ∃ f : (i : Fin k) → Fin (p i), e = Set.range fun i ↦ ⟨i, f i⟩} := rfl

@[simp, grind =] theorem mem_completeMultipartite_edgeSet_iff {k : ℕ} (p : Fin k → ℕ)
    (e : Set (Σ i : Fin k, Fin (p i))) :
    e ∈ E(completeMultipartite p) ↔
      ∃ f : (i : Fin k) → Fin (p i), e = Set.range fun i ↦ ⟨i, f i⟩ := Iff.rfl

private def multipartiteEdge {k : ℕ} {p : Fin k → ℕ} (f : (i : Fin k) → Fin (p i)) :
    Finset (Σ i : Fin k, Fin (p i)) := Finset.univ.image fun i ↦ ⟨i, f i⟩

private lemma mem_multipartiteEdge_iff {k : ℕ} {p : Fin k → ℕ} (f : (i : Fin k) → Fin (p i))
    (u : Σ i : Fin k, Fin (p i)) : u ∈ multipartiteEdge f ↔ f u.1 = u.2 := by
  simp only [multipartiteEdge, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨u.1, Sigma.ext rfl (heq_of_eq h)⟩⟩
  rcases u with ⟨i', a⟩; have h1 : i = i' := congrArg Sigma.fst hi
  subst h1; exact eq_of_heq (Sigma.mk.inj hi).2

private lemma multipartiteEdge_injective {k : ℕ} (p : Fin k → ℕ) :
    Function.Injective (multipartiteEdge (p := p)) := by
  intro f g h; funext i
  exact ((mem_multipartiteEdge_iff g ⟨i, f i⟩).mp
    (h ▸ (mem_multipartiteEdge_iff f ⟨i, f i⟩).mpr rfl)).symm

/-- `completeMultipartite p` is `k`-uniform for every `p : Fin k → ℕ`. -/
theorem completeMultipartite_isUniform {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartite p).IsUniform k := by
  rintro e ⟨f, rfl⟩
  have hinj : Function.Injective (fun i : Fin k ↦ (⟨i, f i⟩ : Σ j, Fin (p j))) :=
    fun _ _ h ↦ congrArg Sigma.fst h
  exact ⟨Set.finite_range _, by
    rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]⟩

/-- The edge finset of `completeMultipartite p` is the image of all choice functions
`f : (i : Fin k) → Fin (p i)`. -/
theorem completeMultipartite_edgeFinset {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartite p).edgeFinset =
      Finset.univ.image (fun f : (i : Fin k) → Fin (p i) ↦
        Finset.univ.image fun i ↦ (⟨i, f i⟩ : Σ j, Fin (p j))) := by
  ext s; simp only [mem_edgeFinset, mem_completeMultipartite_edgeSet_iff, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact exists_congr fun f ↦ by
    rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_comm]

/-- The number of hyperedges of `completeMultipartite p` equals `∏ i : Fin k, p i`. -/
theorem completeMultipartite_size {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartite p).size = ∏ i : Fin k, p i := by
  rw [← card_edgeFinset, completeMultipartite_edgeFinset]
  change #(Finset.univ.image (multipartiteEdge (p := p))) = _
  rw [Finset.card_image_of_injective _ (multipartiteEdge_injective p), Finset.card_univ,
    Fintype.card_pi]; simp

private lemma card_subtype_pi_eq {k : ℕ} (p : Fin k → ℕ) (S : Finset (Fin k))
    (g : (i : S) → Fin (p i.1)) :
    Fintype.card {f : (i : Fin k) → Fin (p i) // ∀ i (hi : i ∈ S), f i = g ⟨i, hi⟩} =
      ∏ i ∈ Finset.univ \ S, p i := by
  let T := (j : ↥(Finset.univ \ S)) → Fin (p j.1)
  have e : {f : (i : Fin k) → Fin (p i) // ∀ i (hi : i ∈ S), f i = g ⟨i, hi⟩} ≃ T :=
    { toFun := fun f j ↦ f.1 j.1
      invFun := fun h ↦ ⟨fun i ↦
        if hi : i ∈ S then g ⟨i, hi⟩ else h ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩,
        fun i hi ↦ by simp [hi]⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, f.2]
      right_inv := fun h ↦ funext fun ⟨j, hj⟩ ↦ by simp [(Finset.mem_sdiff.mp hj).2] }
  rw [Fintype.card_congr e]; change Fintype.card T = _
  rw [Fintype.card_pi, Finset.prod_coe_sort (Finset.univ \ S) (fun i ↦ Fintype.card (Fin (p i)))]
  simp

private lemma card_filter_multipartite {k : ℕ} (p : Fin k → ℕ) (S : Finset (Fin k))
    (g : (i : S) → Fin (p i.1)) :
    #((completeMultipartite p).edgeFinset.filter
        fun e ↦ ∀ i (hi : i ∈ S), ⟨i, g ⟨i, hi⟩⟩ ∈ e) = ∏ i ∈ Finset.univ \ S, p i := by
  rw [← card_subtype_pi_eq p S g, ← Finset.card_univ, eq_comm]
  refine Finset.card_bij (fun f _ ↦ multipartiteEdge f.1) (fun f _ ↦ ?_)
    (fun f₁ _ f₂ _ h ↦ Subtype.ext (multipartiteEdge_injective p h)) (fun s hs ↦ ?_)
  · rw [Finset.mem_filter, completeMultipartite_edgeFinset]
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ f.1),
      fun i hi ↦ (mem_multipartiteEdge_iff f.1 _).mpr (f.2 i hi)⟩
  · rw [Finset.mem_filter, completeMultipartite_edgeFinset] at hs
    rcases Finset.mem_image.mp hs.1 with ⟨f, -, rfl⟩
    exact ⟨⟨f, fun i hi ↦ (mem_multipartiteEdge_iff f _).mp (hs.2 i hi)⟩, Finset.mem_univ _, rfl⟩

/-- The degree of a vertex `u` in `completeMultipartite p` equals
`∏ j ∈ Finset.univ.erase u.1, p j`. -/
theorem completeMultipartite_degree {k : ℕ} (p : Fin k → ℕ) (u : Σ i : Fin k, Fin (p i)) :
    (completeMultipartite p).degree u = ∏ j ∈ Finset.univ.erase u.1, p j := by
  classical
  rw [← card_incEdgeFinset]
  let g : (i : ({u.1} : Finset (Fin k))) → Fin (p i.1) :=
    fun i ↦ u.2.cast (congrArg p (Finset.mem_singleton.mp i.2).symm)
  have hg : ∀ (i : Fin k) (hi : i ∈ ({u.1} : Finset (Fin k))),
      (⟨i, g ⟨i, hi⟩⟩ : Σ j, Fin (p j)) = u := fun i hi ↦ by
    rcases u with ⟨ui, ua⟩
    have hieq : i = ui := Finset.mem_singleton.mp hi
    subst hieq
    exact Sigma.ext rfl (by simp [g])
  have h1 := card_filter_multipartite p {u.1} g
  have hfilt : (completeMultipartite p).incEdgeFinset u =
      (completeMultipartite p).edgeFinset.filter
        (fun e ↦ ∀ i (hi : i ∈ ({u.1} : Finset (Fin k))), ⟨i, g ⟨i, hi⟩⟩ ∈ e) := by
    ext e; simp only [mem_incEdgeFinset, ← mem_edgeFinset, Finset.mem_filter]
    exact and_congr_right fun _ ↦
      ⟨fun h i hi ↦ (hg i hi).symm ▸ h, fun h ↦ (hg u.1 (Finset.mem_singleton_self u.1)) ▸
        h u.1 (Finset.mem_singleton_self u.1)⟩
  have hdiff : Finset.univ \ ({u.1} : Finset (Fin k)) = Finset.univ.erase u.1 := by
    ext j; simp [Finset.mem_sdiff, Finset.mem_erase]
  rwa [hfilt, ← hdiff]

/-- The weighted clique adjacency count between `u` and `v` in `completeMultipartite p` is `0`
if `u.1 = v.1` (same part) and `∏ r ∈ Finset.univ \ {u.1, v.1}, p r` if `u.1 ≠ v.1`. -/
theorem completeMultipartite_cliqueAdjCount {k : ℕ} (p : Fin k → ℕ)
    (u v : Σ i : Fin k, Fin (p i)) :
    cliqueAdjCount (completeMultipartite p) u v =
      if u.1 = v.1 then 0 else ∏ r ∈ Finset.univ \ {u.1, v.1}, p r := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [cliqueAdjCount_of_ne_decidable _ huv]; rcases u with ⟨ui, ua⟩; rcases v with ⟨vi, vb⟩
    dsimp only; by_cases hpart : ui = vi
    · subst hpart; simp only [↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs; rw [Finset.mem_filter, completeMultipartite_edgeFinset] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨f, -, rfl⟩
      exact huv (congrArg (Sigma.mk ui)
        (((mem_multipartiteEdge_iff f ⟨ui, ua⟩).mp hs.2.1).symm.trans
          ((mem_multipartiteEdge_iff f ⟨ui, vb⟩).mp hs.2.2)))
    · simp only [hpart, ↓reduceIte]
      let g : (i : ({ui, vi} : Finset (Fin k))) → Fin (p i.1) := fun i ↦
        if hi : i.1 = ui then ua.cast (congrArg p hi.symm)
        else vb.cast (congrArg p
          ((Finset.mem_singleton.mp ((Finset.mem_insert.mp i.2).resolve_left hi)).symm))
      have hgui : ∀ hi : ui ∈ ({ui, vi} : Finset (Fin k)),
          (⟨ui, g ⟨ui, hi⟩⟩ : Σ j, Fin (p j)) = ⟨ui, ua⟩ := fun hi ↦
        Sigma.ext rfl (by simp [g])
      have hgvi : ∀ hi : vi ∈ ({ui, vi} : Finset (Fin k)),
          (⟨vi, g ⟨vi, hi⟩⟩ : Σ j, Fin (p j)) = ⟨vi, vb⟩ := fun hi ↦
        Sigma.ext rfl (by simp [g, Ne.symm hpart])
      have h1 := card_filter_multipartite p {ui, vi} g
      have hfilt : (completeMultipartite p).edgeFinset.filter
            (fun e ↦ (⟨ui, ua⟩ : Σ j, Fin (p j)) ∈ e ∧ (⟨vi, vb⟩ : Σ j, Fin (p j)) ∈ e) =
          (completeMultipartite p).edgeFinset.filter
            (fun e ↦ ∀ i (hi : i ∈ ({ui, vi} : Finset (Fin k))), ⟨i, g ⟨i, hi⟩⟩ ∈ e) := by
        ext e; simp only [Finset.mem_filter]
        refine and_congr_right fun _ ↦ ⟨fun ⟨hu, hv⟩ i hi ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
        · rcases Finset.mem_insert.mp hi with rfl | hi2
          · simpa [hgui hi] using hu
          · obtain rfl := Finset.mem_singleton.mp hi2
            simpa [hgvi hi] using hv
        · exact hgui (Finset.mem_insert_self ui {vi}) ▸
            h ui (Finset.mem_insert_self ui {vi})
        · have hvS : vi ∈ ({ui, vi} : Finset (Fin k)) :=
            Finset.mem_insert_of_mem (Finset.mem_singleton_self vi)
          exact hgvi hvS ▸ h vi hvS
      rwa [hfilt]

/-- The Laplacian degree of `u` in `completeMultipartite p` over any commutative ring `R` equals
`((k : R) - 1) * ∏ j ∈ Finset.univ.erase u.1, (p j : R)`. -/
theorem completeMultipartite_cliqueLapDeg {k : ℕ} (p : Fin k → ℕ) (R : Type*) [CommRing R]
    (u : Σ i : Fin k, Fin (p i)) :
    cliqueLapDeg (completeMultipartite p) R u =
      ((k : R) - 1) * ∏ j ∈ Finset.univ.erase u.1, (p j : R) := by
  rw [isUniform_cliqueLapDeg_eq (completeMultipartite_isUniform p) u,
    completeMultipartite_degree]; simp

/-- The real weighted clique Laplacian matrix of `completeMultipartite p` is the shifted
block-equitable matrix with diagonal shifts `((k - 1 : ℕ) : ℝ) * ∏ j ≠ i, p j`, zero intra-block
off-diagonal entries, and inter-block entries `-∏ r ∉ {i, j}, p r`. -/
theorem completeMultipartite_cliqueLapMatrix_eq_shiftedBlockEquitableMatrix {k : ℕ}
    (p : Fin k → ℕ) :
    cliqueLapMatrix (completeMultipartite p) ℝ =
      Matrix.shiftedBlockEquitableMatrix p
        (fun i : Fin k ↦ ((k - 1 : ℕ) : ℝ) * ∏ j ∈ Finset.univ.erase i, (p j : ℝ))
        0
        (Matrix.of fun i j : Fin k ↦ -(∏ r ∈ Finset.univ \ {i, j}, (p r : ℝ))) := by
  ext u v; rw [cliqueLapMatrix_apply, Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; exact Fin.elim0 u.1
    simp only [↓reduceIte, completeMultipartite_cliqueLapDeg, Nat.cast_sub hk, Nat.cast_one]
  · simp only [huv, ↓reduceIte, cliqueAdjMatrix_apply_eq_cliqueAdjCount,
      completeMultipartite_cliqueAdjCount]
    by_cases h1 : u.1 = v.1 <;> simp [h1, Nat.cast_prod]

/-- For `2 ≤ k` and nonempty parts (`∀ i, 1 ≤ p i`), `completeMultipartite p` is connected. -/
theorem completeMultipartite_isConnected {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i) : (completeMultipartite p).IsConnected := by
  have hk0 : 0 < k := by omega
  have he_adj : ∀ u v : Σ i : Fin k, Fin (p i), u.1 ≠ v.1 →
      (completeMultipartite p).VertReachable u v := fun u v huv ↦ by
    let f : (i : Fin k) → Fin (p i) := fun i ↦
      if h1 : i = u.1 then h1 ▸ u.2 else if h2 : i = v.1 then h2 ▸ v.2 else ⟨0, hp i⟩
    exact VertReachable.of_mem_edgeSet ((mem_completeMultipartite_edgeSet_iff _ _).mpr ⟨f, rfl⟩)
      (Set.mem_range.mpr ⟨u.1, Sigma.ext rfl (by simp [f])⟩)
      (Set.mem_range.mpr ⟨v.1, Sigma.ext rfl (by simp [f, Ne.symm huv])⟩)
  refine ⟨⟨⟨⟨0, hk0⟩, ⟨0, hp _⟩⟩, Set.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
  by_cases huv : u.1 = v.1
  · let j : Fin k := if u.1.1 = 0 then ⟨1, hk⟩ else ⟨0, hk0⟩
    have hj : u.1 ≠ j := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp only [j] at hval; split_ifs at hval <;> simp_all
    exact (he_adj u ⟨j, ⟨0, hp j⟩⟩ hj).trans (he_adj ⟨j, ⟨0, hp j⟩⟩ v (by rwa [← huv, ne_comm]))
  · exact he_adj u v huv

/-- Coefficient `A_i` of the degree-`(k - 1)` quotient polynomial for `completeMultipartite p`:
`(i + 1) * k^(k - 2 - i) * (∏ j, p j)^(k - 2 - i) * ∑ |s| = i + 1, ∏ j ∈ s, p j`. -/
noncomputable def completeMultipartiteCoeff {k : ℕ} (p : Fin k → ℕ) (i : ℕ) : ℝ :=
  ((i + 1 : ℕ) : ℝ) * (k : ℝ) ^ (k - 2 - i) * (∏ j : Fin k, (p j : ℝ)) ^ (k - 2 - i) *
    ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard (i + 1), ∏ j ∈ s, (p j : ℝ)

/-- Definitional unfolding of `Papers.arxiv_1808_04553.completeMultipartiteCoeff`. -/
lemma completeMultipartiteCoeff_def {k : ℕ} (p : Fin k → ℕ) (i : ℕ) :
    completeMultipartiteCoeff p i =
      ((i + 1 : ℕ) : ℝ) * (k : ℝ) ^ (k - 2 - i) * (∏ j : Fin k, (p j : ℝ)) ^ (k - 2 - i) *
        ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard (i + 1), ∏ j ∈ s, (p j : ℝ) := rfl

/-- The degree-`(k - 1)` quotient polynomial of `completeMultipartite p`:
`X^(k - 1) + ∑ i : Fin (k - 1), (-1)^(k - 1 - i) • C (A_i) * X^i`. -/
noncomputable def completeMultipartitePoly {k : ℕ} (p : Fin k → ℕ) : ℝ[X] :=
  Polynomial.X ^ (k - 1) +
    ∑ i : Fin (k - 1),
      (-1 : ℝ) ^ (k - 1 - i.1) • Polynomial.C (completeMultipartiteCoeff p i.1) * Polynomial.X ^ i.1

/-- Definitional unfolding of `Papers.arxiv_1808_04553.completeMultipartitePoly`. -/
lemma completeMultipartitePoly_def {k : ℕ} (p : Fin k → ℕ) :
    completeMultipartitePoly p =
      Polynomial.X ^ (k - 1) +
        ∑ i : Fin (k - 1),
          (-1 : ℝ) ^ (k - 1 - i.1) • Polynomial.C (completeMultipartiteCoeff p i.1) *
            Polynomial.X ^ i.1 := rfl

private lemma degree_sum_completeMultipartitePoly_lt {k : ℕ} (p : Fin k → ℕ) :
    (∑ i : Fin (k - 1),
      (-1 : ℝ) ^ (k - 1 - i.1) • Polynomial.C (completeMultipartiteCoeff p i.1) *
        Polynomial.X ^ i.1).degree < ((k - 1 : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (k - 1))).mpr fun i _ ↦ ?_
  rw [Algebra.smul_def, Polynomial.algebraMap_eq]
  have h1 : (Polynomial.C ((-1 : ℝ) ^ (k - 1 - i.1)) *
      Polynomial.C (completeMultipartiteCoeff p i.1) * Polynomial.X ^ i.1).degree ≤
      (i.1 : WithBot ℕ) :=
    (Polynomial.degree_mul_le _ _).trans
      ((add_le_add (by rw [← map_mul]; exact Polynomial.degree_C_le)
        (Polynomial.degree_X_pow_le i.1)).trans_eq (zero_add _))
  exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr i.isLt)

/-- `completeMultipartitePoly p` is monic for every `k` and `p`. -/
theorem completeMultipartitePoly_monic {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartitePoly p).Monic := by
  rw [completeMultipartitePoly_def]; rcases Nat.lt_or_ge k 2 with hk | _
  · simp [show k - 1 = 0 by omega]
  · exact Polynomial.monic_X_pow_add (degree_sum_completeMultipartitePoly_lt p)

/-- The natural degree of `completeMultipartitePoly p` equals `k - 1`. -/
theorem completeMultipartitePoly_natDegree {k : ℕ} (p : Fin k → ℕ) :
    (completeMultipartitePoly p).natDegree = k - 1 := by
  rw [completeMultipartitePoly_def]; rcases Nat.lt_or_ge k 2 with hk | _
  · simp [show k - 1 = 0 by omega]
  · have hlt : (∑ i : Fin (k - 1),
        (-1 : ℝ) ^ (k - 1 - i.1) • Polynomial.C (completeMultipartiteCoeff p i.1) *
          Polynomial.X ^ i.1).degree < (Polynomial.X ^ (k - 1) : ℝ[X]).degree := by
      simpa [Polynomial.degree_X_pow] using degree_sum_completeMultipartitePoly_lt p
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

end CompleteMultipartite

end Papers.arxiv_1808_04553
