module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, "The Ramsey number
   of books", Advances in Combinatorics 2019:3, 12 pp. (DOI: 10.19086/aic.10808),
   arXiv:1808.03157v3 (updated 23 October 2019; published 30 October 2019),
   https://arxiv.org/abs/1808.03157. Original paper copyright (c) 2019 D. Conlon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author or journal is implied. See README.md.
-/

public import Papers.arxiv_1808_03157.Defs

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Regularity Lemmas for the Ramsey Number of Books

Regularity partitioning lemmas for David Conlon's paper *"The Ramsey number of books"*
(`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3), formalized under standard Lean axioms.

This module establishes the three regularity results of Subsection 2.1 (part 1):
1. **Szemerédi's regularity lemma for non-strict $\varepsilon$-regularity**: both the
   `Finpartition` formulation (`Papers.arxiv_1808_03157.exists_equipartition_nonEpsRegular_le`) and
   the
   $m$-indexed equitable partition formulation
   (`Papers.arxiv_1808_03157.exists_equipartition_offDiag_isEpsRegular`).
2. **Conlon–Fox linear-sized $\varepsilon$-regular vertex subset lemma**: every finite graph
   contains an $\varepsilon$-regular vertex subset of cardinality at least $\delta |V(G)|$ for a
   constant $\delta > 0$ depending only on $\varepsilon$
   (`Papers.arxiv_1808_03157.exists_pos_forall_exists_isEpsRegularSet`), proved by combining
   Szemerédi's
   regularity lemma, Turán's theorem, and multicolor Ramsey's theorem on edge-density buckets,
   together with its induced-subset specialization
   (`Papers.arxiv_1808_03157.exists_subset_isEpsRegularSet_card_ge`).
3. **Refined equitable partition with $\eta$-regular pieces**: inside each part $V_i$ of an
   equitable partition, one finds an $\eta$-regular subset $W_i \subseteq V_i$ such that almost all
   off-diagonal pairs $(i, j)$ satisfy joint $\eta$-regularity and edge-density stability across
   $(V_i, V_j)$, $(W_i, V_j)$, and $(W_i, W_j)$ (`Papers.arxiv_1808_03157.IsGoodRegSubpair`,
   `Papers.arxiv_1808_03157.exists_equipartition_regular_subsets_card_ge`,
   `Papers.arxiv_1808_03157.exists_equipartition_regular_subsets`), along with complement transfer
   (`Papers.arxiv_1808_03157.IsGoodRegSubpair.compl`,
   `Papers.arxiv_1808_03157.isGoodRegSubpair_compl_iff`).

## Main declarations

- `Papers.arxiv_1808_03157.instDecidableIsEpsRegular`,
  `Papers.arxiv_1808_03157.instDecidableIsEpsRegularSet`,
  `Papers.arxiv_1808_03157.instDecidableIsGoodRegSubpair`: classical decidability instances enabling
  `Finset.filter` over off-diagonal part pairs.
- `Papers.arxiv_1808_03157.exists_equipartition_nonEpsRegular_le`,
  `Papers.arxiv_1808_03157.exists_equipartition_offDiag_isEpsRegular`: Szemerédi's regularity lemma
  in
  `Finpartition` and indexed `Fin m → Finset V` forms.
- `Papers.arxiv_1808_03157.exists_pos_forall_exists_isEpsRegularSet`,
  `Papers.arxiv_1808_03157.exists_subset_isEpsRegularSet_card_ge`: existence of linear-sized
  $\varepsilon$-regular vertex subsets globally and inside any prescribed vertex subset.
- `Papers.arxiv_1808_03157.IsGoodRegSubpair`, `Papers.arxiv_1808_03157.isGoodRegSubpair_def`,
  `Papers.arxiv_1808_03157.isGoodRegSubpair_iff`, `Papers.arxiv_1808_03157.IsGoodRegSubpair.mono`,
  `Papers.arxiv_1808_03157.IsGoodRegSubpair.compl`,
  `Papers.arxiv_1808_03157.isGoodRegSubpair_compl_iff`: predicate and API
  for off-diagonal part pairs with regular and density-aligned subpieces.
- `Papers.arxiv_1808_03157.exists_equipartition_regular_subsets_card_ge`,
  `Papers.arxiv_1808_03157.exists_equipartition_regular_subsets`: refined regularity partition with
  $\eta$-regular subsets inside each part.

## Source correspondence

Source file: `Books.tex`:
- Lemma 1 (lines 142–144):
  `Papers.arxiv_1808_03157.exists_equipartition_nonEpsRegular_le`,
  `Papers.arxiv_1808_03157.exists_equipartition_offDiag_isEpsRegular`.
- Lemma 2 (lines 149–151):
  `Papers.arxiv_1808_03157.exists_pos_forall_exists_isEpsRegularSet`,
  `Papers.arxiv_1808_03157.exists_subset_isEpsRegularSet_card_ge`.
- Lemma 3 (lines 155–161) and complementary-color transfer in Section 3
  (line 253): `Papers.arxiv_1808_03157.IsGoodRegSubpair`,
  `Papers.arxiv_1808_03157.IsGoodRegSubpair.compl`,
  `Papers.arxiv_1808_03157.isGoodRegSubpair_compl_iff`,
  `Papers.arxiv_1808_03157.exists_equipartition_regular_subsets_card_ge`,
  `Papers.arxiv_1808_03157.exists_equipartition_regular_subsets`.

-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

/-! ### 1. Szemerédi's Regularity Lemma (Equipartition and Indexed Forms) -/

section SzemerediRegularity

/-- Classical decidability of `Papers.arxiv_1808_03157.IsEpsRegular`, matching Mathlib's `Decidable`
instance
for `SimpleGraph.IsUniform` over `ℝ` so `Finset.filter` applies directly to off-diagonal pairs. -/
noncomputable scoped instance instDecidableIsEpsRegular {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) (U W : Finset V) :
    Decidable (IsEpsRegular G ε U W) :=
  Classical.dec _

/-- Classical decidability of `Papers.arxiv_1808_03157.IsEpsRegularSet`. -/
noncomputable scoped instance instDecidableIsEpsRegularSet {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) (U : Finset V) :
    Decidable (IsEpsRegularSet G ε U) :=
  Classical.dec _

/-- Szemerédi's regularity lemma (`Finpartition` form): for every $0 < \varepsilon < 1$ and
$m_0 \in \mathbb{N}$, there exists $M \in \mathbb{N}$ such that every finite graph $G$ on at least
$m_0$ vertices admits an equitable partition $Q$ of `Finset.univ` into $m_0 \le \#Q.\text{parts}
\le M$ parts with at most $\varepsilon (\#Q.\text{parts})^2$ non-$\varepsilon$-regular ordered pairs
of distinct parts. -/
theorem exists_equipartition_nonEpsRegular_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (m₀ : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m₀ ≤ Fintype.card V →
      ∃ Q : Finpartition (Finset.univ : Finset V),
        Q.IsEquipartition ∧ m₀ ≤ #Q.parts ∧ #Q.parts ≤ M ∧
        ((Q.parts.offDiag.filter fun uv : Finset V × Finset V ↦
          ¬ IsEpsRegular G ε uv.1 uv.2).card : ℝ) ≤ ε * (#Q.parts : ℝ) ^ 2 := by
  let ε' : ℝ := ε * (1 - ε)
  have hε'0 : 0 < ε' := mul_pos hε0 (sub_pos.mpr hε1)
  have hε'le : ε' ≤ ε := mul_le_of_le_one_right hε0.le (sub_le_self 1 hε0.le)
  refine ⟨SzemerediRegularity.bound ε' m₀, fun {V} _ _ G _ hm₀ ↦ ?_⟩
  obtain ⟨Q, hQeq, hm₀Q, hQM, hQunif⟩ := szemeredi_regularity G hε'0 hm₀
  refine ⟨Q, hQeq, hm₀Q, hQM, ?_⟩
  have hsub : Q.parts.offDiag.filter (fun uv : Finset V × Finset V ↦
      ¬ IsEpsRegular G ε uv.1 uv.2) ⊆ Q.nonUniforms G ε' := by
    rintro ⟨u, v⟩ huv
    obtain ⟨hmem, hnotreg⟩ := mem_filter.mp huv
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp hmem
    exact (Q.mk_mem_nonUniforms G).mpr ⟨hu, hv, hne, fun hunif ↦
      hnotreg (IsUniform.isEpsRegular (hunif.mono hε'le))⟩
  have hcard_le :
      ((Q.parts.offDiag.filter fun uv : Finset V × Finset V ↦
        ¬ IsEpsRegular G ε uv.1 uv.2).card : ℝ) ≤ (#(Q.nonUniforms G ε') : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hunif_bound : (#(Q.nonUniforms G ε') : ℝ) ≤
      ((#Q.parts * (#Q.parts - 1) : ℕ) : ℝ) * ε' := hQunif
  have hmul_le_sq : ((#Q.parts * (#Q.parts - 1) : ℕ) : ℝ) ≤ (#Q.parts : ℝ) ^ 2 :=
    mod_cast (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _) :
      #Q.parts * (#Q.parts - 1) ≤ #Q.parts ^ 2)
  exact (hcard_le.trans hunif_bound).trans
    ((mul_le_mul hmul_le_sq hε'le hε'0.le (sq_nonneg _)).trans_eq (mul_comm _ _))

/-- Szemerédi's regularity lemma (indexed equipartition form): for every $0 < \varepsilon < 1$ and
$m_0 \in \mathbb{N}$, there exists $M \in \mathbb{N}$ such that every finite graph $G$ on at least
$m_0$ vertices has an indexed equitable partition $P : \mathrm{Fin}\, m \to \mathrm{Finset}\, V$
with $m_0 \le m \le M$ parts such that at most $\varepsilon m^2$ off-diagonal index pairs
$(i, j)$ fail to be $\varepsilon$-regular. -/
theorem exists_equipartition_offDiag_isEpsRegular {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (m₀ : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m₀ ≤ Fintype.card V →
      ∃ (m : ℕ) (P : Fin m → Finset V),
        m₀ ≤ m ∧ m ≤ M ∧ IsIndexedEquipartition P ∧
        ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
          ¬ IsEpsRegular G ε (P ij.1) (P ij.2)).card : ℝ) ≤ ε * (m : ℝ) ^ 2 := by
  obtain ⟨M, hM⟩ := exists_equipartition_nonEpsRegular_le hε0 hε1 m₀
  refine ⟨M, fun {V} _ _ G _ hm₀ ↦ ?_⟩
  obtain ⟨Q, hQeq, hm₀Q, hQM, hQbad⟩ := hM G hm₀
  obtain ⟨P, hP, hPmem⟩ := IsEquipartition.exists_isIndexedEquipartition hQeq
  refine ⟨#Q.parts, P, hm₀Q, hQM, hP, ?_⟩
  have hinj :
      ((Finset.univ.offDiag.filter fun ij : Fin #Q.parts × Fin #Q.parts ↦
        ¬ IsEpsRegular G ε (P ij.1) (P ij.2)).card : ℝ) ≤
      ((Q.parts.offDiag.filter fun uv : Finset V × Finset V ↦
        ¬ IsEpsRegular G ε uv.1 uv.2).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn
      (fun ij : Fin #Q.parts × Fin #Q.parts ↦ (P ij.1, P ij.2))
      (fun ij hij ↦ by
        obtain ⟨hoff, hnot⟩ := mem_filter.mp hij
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hPmem ij.1, hPmem ij.2,
          hP.injective.ne (mem_offDiag.mp hoff).2.2⟩, hnot⟩)
      (fun ij₁ _ ij₂ _ h ↦ Prod.ext (hP.injective (Prod.mk.inj h).1)
        (hP.injective (Prod.mk.inj h).2))
  exact hinj.trans hQbad

end SzemerediRegularity

/-! ### 2. Conlon–Fox Linear-Sized `ε`-Regular Vertex Subset Lemma -/

section RegularPiece

private lemma card_interedges_eq_edgeDensity_mul {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    (#(G.interedges A B) : ℝ) = (G.edgeDensity A B : ℝ) * ((#A : ℝ) * (#B : ℝ)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hempty : G.interedges A ∅ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      exact notMem_empty x.2 (G.mem_interedges_iff.mp hx).2.1
    simp [hempty]
  have hA0 : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  have hB0 : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  rw [G.edgeDensity_def]
  push_cast
  field_simp

private lemma abs_edgeDensity_sub_le_one {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {d₀ : ℝ} (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1) :
    |(G.edgeDensity A B : ℝ) - d₀| ≤ 1 := by
  have h0 : 0 ≤ (G.edgeDensity A B : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A B
  have h1 : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma biUnion_inter_eq_of_subset {V : Type*} [DecidableEq V] {r : ℕ}
    {C : Fin r → Finset V} {X : Finset V} (hX : X ⊆ Finset.univ.biUnion C) :
    Finset.univ.biUnion (fun i ↦ X ∩ C i) = X := by
  ext v
  simp only [mem_biUnion, mem_univ, true_and, mem_inter]
  exact ⟨fun ⟨_, hvX, _⟩ ↦ hvX, fun hvX ↦
    let ⟨i, _, hvi⟩ := mem_biUnion.mp (hX hvX)
    ⟨i, hvX, hvi⟩⟩

private lemma card_eq_sum_card_inter {V : Type*} [DecidableEq V] {r : ℕ}
    {C : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {X : Finset V} (hX : X ⊆ Finset.univ.biUnion C) :
    #X = ∑ i : Fin r, #(X ∩ C i) := by
  conv_lhs => rw [← biUnion_inter_eq_of_subset hX]
  exact card_biUnion fun i _ j _ hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right

private lemma card_interedges_eq_sum_inter {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} {C : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {X Y : Finset V} (hX : X ⊆ Finset.univ.biUnion C) (hY : Y ⊆ Finset.univ.biUnion C) :
    #(G.interedges X Y) = ∑ i : Fin r, ∑ j : Fin r, #(G.interedges (X ∩ C i) (Y ∩ C j)) := by
  conv_lhs => rw [← biUnion_inter_eq_of_subset hX, ← biUnion_inter_eq_of_subset hY]
  have hpw : ((Finset.univ ×ˢ Finset.univ : Finset (Fin r × Fin r)) :
      Set (Fin r × Fin r)).PairwiseDisjoint
      (fun ab ↦ G.interedges (X ∩ C ab.1) (Y ∩ C ab.2)) := by
    rintro ⟨i₁, j₁⟩ - ⟨i₂, j₂⟩ - hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨hx₁, hy₁, -⟩ := G.mem_interedges_iff.mp he₁
    obtain ⟨hx₂, hy₂, -⟩ := G.mem_interedges_iff.mp he₂
    by_cases hi : i₁ = i₂
    · subst hi
      exact Finset.disjoint_left.mp (hdisj fun h ↦ hne (Prod.ext rfl h))
        (mem_inter.mp hy₁).2 (mem_inter.mp hy₂).2
    · exact Finset.disjoint_left.mp (hdisj hi) (mem_inter.mp hx₁).2 (mem_inter.mp hx₂).2
  rw [G.interedges_biUnion, card_biUnion hpw, ← sum_product']

private lemma term_bound_of_homogeneousClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ_reg d₀ : ℝ} {r : ℕ}
    {C : Fin r → Finset V}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ_le : δ_reg ≤ ε ^ 3 / 16)
    (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1)
    (hunif : ∀ i j, i ≠ j → G.IsUniform δ_reg (C i) (C j))
    (hdens : ∀ i j, i ≠ j → |(G.edgeDensity (C i) (C j) : ℝ) - d₀| ≤ ε / 8)
    (X Y : Finset V) (i j : Fin r) :
    |(G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀| *
        ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) ≤
      (if i = j then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
      (if (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
        then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
      (if (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
        then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
      (3 * ε / 16) * ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) := by
  have hxy0 : 0 ≤ (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) := by positivity
  have h1 : |(G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀| *
      ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) ≤
      (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right
      (abs_edgeDensity_sub_le_one G (X ∩ C i) (Y ∩ C j) hd₀0 hd₀1) hxy0
  have h40 : 0 ≤ (3 * ε / 16) * ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) := by positivity
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have h20 : 0 ≤ (if (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
        then (#(X ∩ C i) : ℝ) * (#(Y ∩ C i) : ℝ) else 0) := by
      split_ifs <;> positivity
    have h30 : 0 ≤ (if (#(Y ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
        then (#(X ∩ C i) : ℝ) * (#(Y ∩ C i) : ℝ) else 0) := by
      split_ifs <;> positivity
    linarith
  · by_cases hxi : (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
    · simp only [hij, hxi, ↓reduceIte]
      have h30 : 0 ≤ (if (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
          then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
    · by_cases hyj : (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
      · simp only [hij, hxi, hyj, ↓reduceIte]
        linarith
      · simp only [hij, hxi, hyj, ↓reduceIte, zero_add]
        push Not at hxi hyj
        have hunif_ij := hunif i j hij inter_subset_right inter_subset_right hxi hyj
        have hd_ij := hdens i j hij
        have hε3_le_ε : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
        have htri : |(G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀| ≤ 3 * ε / 16 := by
          calc |(G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀|
              = |((G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) -
                  (G.edgeDensity (C i) (C j) : ℝ)) +
                  ((G.edgeDensity (C i) (C j) : ℝ) - d₀)| := by ring_nf
            _ ≤ |(G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) -
                  (G.edgeDensity (C i) (C j) : ℝ)| +
                  |(G.edgeDensity (C i) (C j) : ℝ) - d₀| := abs_add_le _ _
            _ ≤ δ_reg + ε / 8 := add_le_add hunif_ij.le hd_ij
            _ ≤ ε ^ 3 / 16 + ε / 8 := by linarith
            _ ≤ 3 * ε / 16 := by linarith
        exact mul_le_mul_of_nonneg_right htri hxy0

private lemma abs_edgeDensity_sub_lt_half_of_homogeneousClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ_reg d₀ : ℝ} {r s : ℕ} {C : Fin r → Finset V}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 ≤ δ_reg) (hδ_le : δ_reg ≤ ε ^ 3 / 16)
    (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1) (hr_pos : 1 ≤ r) (hs_pos : 1 ≤ s) (hr_gt : 64 / ε ^ 3 < (r : ℝ))
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hcard_ge : ∀ i, s ≤ #(C i)) (hcard_le : ∀ i, #(C i) ≤ s + 1)
    (hunif : ∀ i j, i ≠ j → G.IsUniform δ_reg (C i) (C j))
    (hdens : ∀ i j, i ≠ j → |(G.edgeDensity (C i) (C j) : ℝ) - d₀| ≤ ε / 8)
    {X Y : Finset V} (hX : X ⊆ Finset.univ.biUnion C) (hY : Y ⊆ Finset.univ.biUnion C)
    (hXcard : (#(Finset.univ.biUnion C) : ℝ) * ε ≤ (#X : ℝ))
    (hYcard : (#(Finset.univ.biUnion C) : ℝ) * ε ≤ (#Y : ℝ)) :
    |(G.edgeDensity X Y : ℝ) - d₀| < ε / 2 := by
  have hU_card : #(Finset.univ.biUnion C) = ∑ i : Fin r, #(C i) :=
    card_biUnion fun i _ j _ hij ↦ hdisj hij
  have hrs_le_U : (r : ℝ) * (s : ℝ) ≤ (#(Finset.univ.biUnion C) : ℝ) := by
    have hnat : r * s ≤ #(Finset.univ.biUnion C) := by
      rw [hU_card]; exact (by simp : r * s = ∑ _ : Fin r, s).symm ▸ sum_le_sum fun i _ ↦ hcard_ge i
    exact_mod_cast hnat
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
  have hU_pos : (0 : ℝ) < (#(Finset.univ.biUnion C) : ℝ) := lt_of_lt_of_le (by positivity) hrs_le_U
  have hX_pos : (0 : ℝ) < (#X : ℝ) := (mul_pos hU_pos hε0).trans_le hXcard
  have hY_pos : (0 : ℝ) < (#Y : ℝ) := (mul_pos hU_pos hε0).trans_le hYcard
  have hx_sum : (∑ i : Fin r, (#(X ∩ C i) : ℝ)) = (#X : ℝ) := by
    rw [← Nat.cast_sum, card_eq_sum_card_inter hdisj hX]
  have hy_sum : (∑ j : Fin r, (#(Y ∩ C j) : ℝ)) = (#Y : ℝ) := by
    rw [← Nat.cast_sum, card_eq_sum_card_inter hdisj hY]
  have hx_le : ∀ i, (#(X ∩ C i) : ℝ) ≤ (s : ℝ) + 1 := fun i ↦
    mod_cast (card_le_card inter_subset_right).trans (hcard_le i)
  have hdiff_eq : (#(G.interedges X Y) : ℝ) - d₀ * ((#X : ℝ) * (#Y : ℝ)) =
      ∑ i : Fin r, ∑ j : Fin r, ((G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀) *
        ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) := by
    have hinter : (#(G.interedges X Y) : ℝ) = ∑ i : Fin r, ∑ j : Fin r,
        (G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) * ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) := by
      rw [card_interedges_eq_sum_inter G hdisj hX hY]; push_cast
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦
        card_interedges_eq_edgeDensity_mul G (X ∩ C i) (Y ∩ C j)
    rw [hinter, ← hx_sum, ← hy_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  have habs_le : |(#(G.interedges X Y) : ℝ) - d₀ * ((#X : ℝ) * (#Y : ℝ))| ≤
      (∑ i : Fin r, ∑ j : Fin r, if i = j then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
        then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
      (∑ i : Fin r, ∑ j : Fin r, if (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
        then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
      ∑ i : Fin r, ∑ j : Fin r, (3 * ε / 16) * ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) := by
    rw [hdiff_eq]
    calc |∑ i : Fin r, ∑ j : Fin r, ((G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀) *
            ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ))|
        ≤ ∑ i : Fin r, ∑ j : Fin r, |((G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀) *
            ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ))| :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _)
      _ = ∑ i : Fin r, ∑ j : Fin r, |(G.edgeDensity (X ∩ C i) (Y ∩ C j) : ℝ) - d₀| *
            ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) := by
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (a := (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ)) (by positivity)]
      _ ≤ ∑ i : Fin r, ∑ j : Fin r,
            ((if i = j then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
              (if (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
                then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
              (if (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
                then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) +
              (3 * ε / 16) * ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ))) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
            term_bound_of_homogeneousClique G hε0 hε1 hδ_le hd₀0 hd₀1 hunif hdens X Y i j
      _ = _ := by simp only [sum_add_distrib]
  have hε3_le_ε2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hsum1 : (∑ i : Fin r, ∑ j : Fin r,
      if i = j then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) <
      (ε / 16) * ((#X : ℝ) * (#Y : ℝ)) := by
    have hdiag : (∑ i : Fin r, ∑ j : Fin r,
        if i = j then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) ≤ ((s : ℝ) + 1) * (#Y : ℝ) := by
      calc (∑ i : Fin r, ∑ j : Fin r, if i = j then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0)
          = ∑ i : Fin r, (#(X ∩ C i) : ℝ) * (#(Y ∩ C i) : ℝ) := by simp
        _ ≤ ∑ i : Fin r, ((s : ℝ) + 1) * (#(Y ∩ C i) : ℝ) :=
            sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hx_le i) (Nat.cast_nonneg _)
        _ = ((s : ℝ) + 1) * (#Y : ℝ) := by rw [← mul_sum, hy_sum]
    have h64 : 64 < (r : ℝ) * ε ^ 3 := (div_lt_iff₀ (pow_pos hε0 3)).mp hr_gt
    have hs_lt_X : (s : ℝ) + 1 < (ε / 16) * (#X : ℝ) := by
      have h1 : 64 < (r : ℝ) * ε ^ 2 := by nlinarith
      have h64s : 64 * (s : ℝ) < (r : ℝ) * (s : ℝ) * ε ^ 2 := by nlinarith
      have hUX : (r : ℝ) * (s : ℝ) * ε ^ 2 ≤ ε * (#X : ℝ) :=
        (mul_le_mul_of_nonneg_right hrs_le_U (sq_nonneg ε)).trans
          ((by ring : (#(Finset.univ.biUnion C) : ℝ) * ε ^ 2 =
              ε * ((#(Finset.univ.biUnion C) : ℝ) * ε)).le.trans
            (mul_le_mul_of_nonneg_left hXcard hε0.le))
      linarith
    exact (hdiag.trans_lt (mul_lt_mul_of_pos_right hs_lt_X hY_pos)).trans_eq (by ring)
  have hUδ_le : (#(Finset.univ.biUnion C) : ℝ) * δ_reg ≤
      (ε / 16) * ((#(Finset.univ.biUnion C) : ℝ) * ε) := by
    calc (#(Finset.univ.biUnion C) : ℝ) * δ_reg
        ≤ (#(Finset.univ.biUnion C) : ℝ) * (ε ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left (by linarith) hU_pos.le
      _ = (ε / 16) * ((#(Finset.univ.biUnion C) : ℝ) * ε) := by ring
  have hsum2 : (∑ i : Fin r, ∑ j : Fin r, if (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
      then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) ≤ (ε / 16) * ((#X : ℝ) * (#Y : ℝ)) := by
    calc (∑ i : Fin r, ∑ j : Fin r, if (#(X ∩ C i) : ℝ) < (#(C i) : ℝ) * δ_reg
          then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0)
        ≤ ∑ i : Fin r, ∑ j : Fin r, ((#(C i) : ℝ) * δ_reg) * (#(Y ∩ C j) : ℝ) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          split_ifs with hlt
          · exact mul_le_mul_of_nonneg_right hlt.le (Nat.cast_nonneg _)
          · positivity
      _ = ((#(Finset.univ.biUnion C) : ℝ) * δ_reg) * (#Y : ℝ) := by
          rw [← sum_mul_sum, ← sum_mul, hy_sum, ← Nat.cast_sum, hU_card]
      _ ≤ ((ε / 16) * (#X : ℝ)) * (#Y : ℝ) :=
          mul_le_mul_of_nonneg_right
            (hUδ_le.trans (mul_le_mul_of_nonneg_left hXcard (by positivity))) hY_pos.le
      _ = (ε / 16) * ((#X : ℝ) * (#Y : ℝ)) := by ring
  have hsum3 : (∑ i : Fin r, ∑ j : Fin r, if (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
      then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0) ≤ (ε / 16) * ((#X : ℝ) * (#Y : ℝ)) := by
    calc (∑ i : Fin r, ∑ j : Fin r, if (#(Y ∩ C j) : ℝ) < (#(C j) : ℝ) * δ_reg
          then (#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ) else 0)
        ≤ ∑ i : Fin r, ∑ j : Fin r, (#(X ∩ C i) : ℝ) * ((#(C j) : ℝ) * δ_reg) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          split_ifs with hlt
          · exact mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _)
          · positivity
      _ = (#X : ℝ) * ((#(Finset.univ.biUnion C) : ℝ) * δ_reg) := by
          rw [← sum_mul_sum, ← sum_mul, hx_sum, ← Nat.cast_sum, hU_card]
      _ ≤ (#X : ℝ) * ((ε / 16) * (#Y : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (hUδ_le.trans (mul_le_mul_of_nonneg_left hYcard (by positivity))) hX_pos.le
      _ = (ε / 16) * ((#X : ℝ) * (#Y : ℝ)) := by ring
  have hsum4 : (∑ i : Fin r, ∑ j : Fin r,
      (3 * ε / 16) * ((#(X ∩ C i) : ℝ) * (#(Y ∩ C j) : ℝ))) =
      (3 * ε / 16) * ((#X : ℝ) * (#Y : ℝ)) := by
    rw [← hx_sum, ← hy_sum, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
  have hXY_pos : 0 < (#X : ℝ) * (#Y : ℝ) := mul_pos hX_pos hY_pos
  have htot : |(#(G.interedges X Y) : ℝ) - d₀ * ((#X : ℝ) * (#Y : ℝ))| <
      (ε / 2) * ((#X : ℝ) * (#Y : ℝ)) :=
    (by linarith : |(#(G.interedges X Y) : ℝ) - d₀ * ((#X : ℝ) * (#Y : ℝ))| <
      (3 * ε / 8) * ((#X : ℝ) * (#Y : ℝ))).trans
      (mul_lt_mul_of_pos_right (by linarith) hXY_pos)
  have hquot : (G.edgeDensity X Y : ℝ) - d₀ =
      ((#(G.interedges X Y) : ℝ) - d₀ * ((#X : ℝ) * (#Y : ℝ))) / ((#X : ℝ) * (#Y : ℝ)) := by
    rw [eq_div_iff hXY_pos.ne']; linarith [card_interedges_eq_edgeDensity_mul G X Y]
  rw [hquot, abs_div, abs_of_pos hXY_pos, div_lt_iff₀ hXY_pos]
  exact htot

private lemma isUniform_biUnion_of_homogeneousClique {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε δ_reg d₀ : ℝ} {r s : ℕ}
    {C : Fin r → Finset V}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 ≤ δ_reg) (hδ_le : δ_reg ≤ ε ^ 3 / 16)
    (hd₀0 : 0 ≤ d₀) (hd₀1 : d₀ ≤ 1)
    (hr_pos : 1 ≤ r) (hs_pos : 1 ≤ s)
    (hr_gt : 64 / ε ^ 3 < (r : ℝ))
    (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hcard_ge : ∀ i, s ≤ #(C i))
    (hcard_le : ∀ i, #(C i) ≤ s + 1)
    (hunif : ∀ i j, i ≠ j → G.IsUniform δ_reg (C i) (C j))
    (hdens : ∀ i j, i ≠ j → |(G.edgeDensity (C i) (C j) : ℝ) - d₀| ≤ ε / 8) :
    G.IsUniform ε (Finset.univ.biUnion C) (Finset.univ.biUnion C) := by
  let U : Finset V := Finset.univ.biUnion C
  have hU_eps : (#U : ℝ) * ε ≤ (#U : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hε1.le
  have hUU : |(G.edgeDensity U U : ℝ) - d₀| < ε / 2 :=
    abs_edgeDensity_sub_lt_half_of_homogeneousClique G hε0 hε1 hδ0 hδ_le hd₀0 hd₀1
      hr_pos hs_pos hr_gt hdisj hcard_ge hcard_le hunif hdens
      Subset.rfl Subset.rfl hU_eps hU_eps
  intro X hX Y hY hXcard hYcard
  have hXY : |(G.edgeDensity X Y : ℝ) - d₀| < ε / 2 :=
    abs_edgeDensity_sub_lt_half_of_homogeneousClique G hε0 hε1 hδ0 hδ_le hd₀0 hd₀1
      hr_pos hs_pos hr_gt hdisj hcard_ge hcard_le hunif hdens hX hY hXcard hYcard
  calc |(G.edgeDensity X Y : ℝ) - (G.edgeDensity U U : ℝ)|
      = |((G.edgeDensity X Y : ℝ) - d₀) - ((G.edgeDensity U U : ℝ) - d₀)| := by ring_nf
    _ ≤ |(G.edgeDensity X Y : ℝ) - d₀| + |(G.edgeDensity U U : ℝ) - d₀| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add hXY hUU
    _ = ε := add_halves ε

private lemma exists_isNClique_uniformParts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Q : Finpartition (Finset.univ : Finset V)} {R : ℕ} {δ_reg : ℝ}
    (hR2 : 2 ≤ R) (hmR : 4 * R ≤ #Q.parts)
    (hδ_le : δ_reg ≤ 1 / (8 * (R : ℝ))) (hQunif : Q.IsUniform G δ_reg) :
    ∃ K : Fin R → Finset V,
      (∀ a, K a ∈ Q.parts) ∧ Function.Injective K ∧
      ∀ a b, a ≠ b → G.IsUniform δ_reg (K a) (K b) := by
  classical
  let m : ℕ := #Q.parts
  let H_reg : SimpleGraph Q.parts :=
    { Adj := fun A B ↦ A ≠ B ∧ G.IsUniform δ_reg A.1 B.1
      symm := ⟨fun _ _ ⟨hne, hu⟩ ↦ ⟨hne.symm, hu.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hdeg_sum :
      m * (m - 1) ≤ 2 * #H_reg.edgeFinset + #(Q.nonUniforms G δ_reg) := by
    let offU : Finset (Q.parts × Q.parts) := (Finset.univ : Finset Q.parts).offDiag
    have hoff_card : #offU = m * (m - 1) := by
      simp [offU, m, offDiag_card, Nat.mul_sub_left_distrib]
    have hgood :
        #(offU.filter fun AB ↦ G.IsUniform δ_reg AB.1.1 AB.2.1) = 2 * #H_reg.edgeFinset := by
      rw [← H_reg.sum_degrees_eq_twice_card_edges]
      have hbij : offU.filter (fun AB ↦ G.IsUniform δ_reg AB.1.1 AB.2.1) =
          Finset.univ.biUnion (fun A : Q.parts ↦
            (H_reg.neighborFinset A).map ⟨(A, ·), Prod.mk_right_injective A⟩) := by
        ext ⟨A, B⟩
        simp only [offU, mem_filter, mem_offDiag, mem_univ, true_and, mem_biUnion, mem_map,
          Function.Embedding.coeFn_mk, Prod.mk.injEq, mem_neighborFinset, H_reg]
        exact ⟨fun ⟨hne, hu⟩ ↦ ⟨A, B, ⟨hne, hu⟩, rfl, rfl⟩,
          fun ⟨_, _, ⟨hne, hu⟩, heqA, heqB⟩ ↦ by subst heqA heqB; exact ⟨hne, hu⟩⟩
      have hpw : (↑(Finset.univ : Finset Q.parts) : Set Q.parts).PairwiseDisjoint
          (fun A ↦ (H_reg.neighborFinset A).map ⟨(A, ·), Prod.mk_right_injective A⟩) := by
        intro A₁ _ A₂ _ hne
        refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
        obtain ⟨_, -, rfl⟩ := mem_map.mp hx₁
        obtain ⟨_, -, heq⟩ := mem_map.mp hx₂
        exact (Prod.mk.inj heq).1.symm
      rw [hbij, card_biUnion hpw]
      refine sum_congr rfl fun A _ ↦ ?_
      rw [card_map, card_neighborFinset_eq_degree]
    have hbad :
        #(offU.filter fun AB ↦ ¬ G.IsUniform δ_reg AB.1.1 AB.2.1) ≤
          #(Q.nonUniforms G δ_reg) := by
      refine card_le_card_of_injOn (fun AB ↦ (AB.1.1, AB.2.1))
        (fun AB hAB ↦ ?_)
        (fun AB₁ _ AB₂ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
          (Subtype.ext (Prod.mk.inj h).2))
      obtain ⟨hoff, hnot⟩ := mem_filter.mp hAB
      exact (Q.mk_mem_nonUniforms G).mpr ⟨AB.1.2, AB.2.2,
        Subtype.coe_injective.ne (mem_offDiag.mp hoff).2.2, hnot⟩
    have hpart := card_filter_add_card_filter_not (s := offU)
      (fun AB : Q.parts × Q.parts ↦ G.IsUniform δ_reg AB.1.1 AB.2.1)
    omega
  have hnot_cf : ¬ H_reg.CliqueFree R := by
    intro hcf
    have hr_sub : (R - 1) + 1 = R := by omega
    rw [← hr_sub] at hcf
    have hturan := hcf.card_edgeFinset_le
    rw [Fintype.card_coe] at hturan
    have hmul_turan : 2 * (R - 1) * turanNumber m (R - 1) ≤ (R - 2) * m ^ 2 := by
      simpa [show R - 1 - 1 = R - 2 by omega] using (mul_turanNumber_le (n := m) (r := R - 1))
    have hedg_nat : (R - 1) * (2 * #H_reg.edgeFinset) ≤ (R - 2) * m ^ 2 :=
      ((by ring : (R - 1) * (2 * #H_reg.edgeFinset) = 2 * (R - 1) * #H_reg.edgeFinset).le.trans
        (Nat.mul_le_mul_left _ hturan)).trans hmul_turan
    have hcomb_nat :
        (R - 1) * (m * (m - 1)) ≤ (R - 2) * m ^ 2 + (R - 1) * #(Q.nonUniforms G δ_reg) :=
      (Nat.mul_le_mul_left _ hdeg_sum).trans
        ((Nat.mul_add _ _ _).le.trans (Nat.add_le_add_right hedg_nat _))
    have hm_ge8 : 8 ≤ m := by omega
    have hcomb_real : ((R : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1)) ≤
        ((R : ℝ) - 2) * (m : ℝ) ^ 2 + ((R : ℝ) - 1) * (#(Q.nonUniforms G δ_reg) : ℝ) := by
      have hR1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ R)]; push_cast; rfl
      have hR2' : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by rw [Nat.cast_sub hR2]; push_cast; rfl
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; rfl
      have hcast : (((R - 1) * (m * (m - 1)) : ℕ) : ℝ) ≤
          (((R - 2) * m ^ 2 + (R - 1) * #(Q.nonUniforms G δ_reg) : ℕ) : ℝ) := mod_cast hcomb_nat
      push_cast at hcast; rwa [hR1, hR2', hm1] at hcast
    have hunif_real : (#(Q.nonUniforms G δ_reg) : ℝ) ≤ (m : ℝ) ^ 2 / (8 * (R : ℝ)) := by
      have h1 : (#(Q.nonUniforms G δ_reg) : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) * δ_reg := hQunif
      have h2 : ((m * (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 :=
        mod_cast (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _) : m * (m - 1) ≤ m ^ 2)
      exact (h1.trans (mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring))
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hnonunif_le : ((R : ℝ) - 1) * (#(Q.nonUniforms G δ_reg) : ℝ) ≤ (m : ℝ) ^ 2 / 8 :=
      ((mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hunif_real hR_pos.le)).trans_eq (by field_simp)
    have hmR_real : 4 * (R : ℝ) ≤ (m : ℝ) := mod_cast hmR
    have hm_pos : (8 : ℝ) ≤ (m : ℝ) := mod_cast hm_ge8
    nlinarith
  rw [CliqueFree] at hnot_cf
  push Not at hnot_cf
  obtain ⟨𝒦, h𝒦⟩ := hnot_cf
  let eK : Fin R ≃ 𝒦 := (Fintype.equivFinOfCardEq (by simp [h𝒦.card_eq])).symm
  refine ⟨fun a ↦ (eK a).1.1, fun a ↦ (eK a).1.2,
    fun a b h ↦ eK.injective (Subtype.ext (Subtype.ext h)), fun a b hab ↦ ?_⟩
  exact (h𝒦.isClique (eK a).2 (eK b).2 (Subtype.coe_injective.ne (eK.injective.ne hab))).2

private lemma density_bucket_approx {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) {c : ℕ} (hc_def : c = ⌈8 / ε⌉₊ + 1) (A B : Finset V) :
    let b : ℕ := min (c - 1) ⌊(c : ℝ) * (G.edgeDensity A B : ℝ)⌋₊
    0 ≤ (b : ℝ) / (c : ℝ) ∧ (b : ℝ) / (c : ℝ) ≤ 1 ∧
      |(G.edgeDensity A B : ℝ) - (b : ℝ) / (c : ℝ)| ≤ ε / 8 := by
  intro b
  have hc_pos : 0 < c := by omega
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have hb_lt : b < c := by
    have : b ≤ c - 1 := min_le_left _ _
    omega
  have hb0 : 0 ≤ (b : ℝ) / (c : ℝ) := by positivity
  have hb1 : (b : ℝ) / (c : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hb_lt.le) hc_real_pos.le
  refine ⟨hb0, hb1, ?_⟩
  have hd0 : 0 ≤ (G.edgeDensity A B : ℝ) := by exact_mod_cast G.edgeDensity_nonneg A B
  have hd1 : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
  have h1c_le : 1 / (c : ℝ) ≤ ε / 8 := by
    have h8_le : 8 / ε < (c : ℝ) := by
      calc 8 / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ < (c : ℝ) := by rw [hc_def]; push_cast; linarith
    rw [div_le_div_iff₀ hc_real_pos (by norm_num)]
    have := (div_lt_iff₀ hε0).mp h8_le
    linarith
  suffices hcd : |(G.edgeDensity A B : ℝ) - (b : ℝ) / (c : ℝ)| ≤ 1 / (c : ℝ) from
    hcd.trans h1c_le
  let k : ℕ := ⌊(c : ℝ) * (G.edgeDensity A B : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ (c : ℝ) * (G.edgeDensity A B : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : (c : ℝ) * (G.edgeDensity A B : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_le_c : k ≤ c := by
    have hcd_le : (c : ℝ) * (G.edgeDensity A B : ℝ) ≤ (c : ℝ) :=
      mul_le_of_le_one_right hc_real_pos.le hd1
    simpa [k] using Nat.floor_mono hcd_le
  rcases lt_or_eq_of_le hk_le_c with hlt | heq
  · have hb_eq : b = k := min_eq_right (show k ≤ c - 1 by omega)
    rw [hb_eq, abs_le]
    have hleft : (k : ℝ) / (c : ℝ) ≤ (G.edgeDensity A B : ℝ) :=
      (div_le_iff₀ hc_real_pos).mpr (by linarith)
    have hright : (G.edgeDensity A B : ℝ) ≤ ((k : ℝ) + 1) / (c : ℝ) :=
      (le_div_iff₀ hc_real_pos).mpr (by linarith)
    rw [add_div] at hright
    have hc_pos_inv : 0 ≤ 1 / (c : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  · have hb_eq : b = c - 1 := by
      change min (c - 1) k = c - 1
      rw [heq]
      exact min_eq_left (by omega)
    have hd_eq : (G.edgeDensity A B : ℝ) = 1 := by
      have hc_le : (c : ℝ) ≤ (c : ℝ) * (G.edgeDensity A B : ℝ) := by
        have : (k : ℝ) = (c : ℝ) := by exact_mod_cast heq
        linarith
      have hge1 : 1 ≤ (G.edgeDensity A B : ℝ) :=
        (le_mul_iff_one_le_right hc_real_pos).mp hc_le
      linarith
    have hbc : (b : ℝ) / (c : ℝ) = 1 - 1 / (c : ℝ) := by
      rw [hb_eq, Nat.cast_sub hc_pos]
      push_cast
      field_simp
    rw [hd_eq, hbc]
    ring_nf
    rw [abs_of_pos (by positivity)]

/-- Every finite graph contains an $\varepsilon$-regular vertex subset of linear size: for every
$0 < \varepsilon < 1$, there exists $\delta > 0$ depending only on $\varepsilon$ such that every
finite graph $G$ contains an $\varepsilon$-regular subset $U \subseteq V(G)$ with
$|U| \ge \delta |V(G)|$. -/
theorem exists_pos_forall_exists_isEpsRegularSet {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
      ∃ U : Finset V, IsEpsRegularSet G ε U ∧ δ * (Fintype.card V : ℝ) ≤ (#U : ℝ) := by
  let r : ℕ := ⌈64 / ε ^ 3⌉₊ + 1
  let c : ℕ := ⌈8 / ε⌉₊ + 1
  let R : ℕ := max 2 (multicolorCliqueRamsey (fun _ : Fin c ↦ r))
  let m₀ : ℕ := 4 * R
  let δ_reg : ℝ := min (ε ^ 3 / 16) (1 / (8 * (R : ℝ)))
  let M : ℕ := max m₀ (SzemerediRegularity.bound δ_reg m₀)
  let δ : ℝ := 1 / (2 * (M : ℝ) + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hδ_reg_pos : 0 < δ_reg := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    exact lt_min (by positivity) (by positivity)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun {V} _ _ G _ ↦ ?_⟩
  let N : ℕ := Fintype.card V
  rcases le_or_gt N (2 * M) with hsmall | hlarge
  · rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · refine ⟨∅, isEpsRegularSet_empty G hε0.le, ?_⟩
      change δ * (N : ℝ) ≤ (#(∅ : Finset V) : ℝ)
      simp [hN0]
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp hNpos
      refine ⟨{v}, isEpsRegularSet_singleton G hε0.le v, ?_⟩
      rw [card_singleton, Nat.cast_one]
      have hN_le : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hsmall
      have hdenom : 0 < 2 * (M : ℝ) + 2 := by positivity
      calc δ * (N : ℝ) = (N : ℝ) / (2 * (M : ℝ) + 2) := one_div_mul_eq_div _ _
        _ ≤ (2 * (M : ℝ)) / (2 * (M : ℝ) + 2) :=
            div_le_div_of_nonneg_right hN_le hdenom.le
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) hdenom.le
  · have hm₀M : m₀ ≤ M := le_max_left _ _
    have hm₀N : m₀ ≤ Fintype.card V := by omega
    obtain ⟨Q, hQeq, hm₀Q, hQbound, hQunif⟩ := szemeredi_regularity G hδ_reg_pos hm₀N
    have hQM : #Q.parts ≤ M := hQbound.trans (le_max_right _ _)
    obtain ⟨K, hKmem, hKinj, hKunif⟩ := exists_isNClique_uniformParts G hR2 hm₀Q
      (min_le_right _ _) hQunif
    have hc_pos : 0 < c := by omega
    let bucket (A B : Finset V) : Fin c :=
      ⟨min (c - 1) ⌊(c : ℝ) * (G.edgeDensity A B : ℝ)⌋₊, by omega⟩
    let L : TopEdgeLabeling (Fin R) (Fin c) :=
      EdgeLabeling.mk (fun a b _ ↦ bucket (K a) (K b))
        (fun a b _ ↦ Fin.ext (by dsimp only [bucket]; rw [G.edgeDensity_comm]))
    have hRamsey : (⊤ : SimpleGraph (Fin R)).IsEdgeRamsey
        (fun _ : Fin c ↦ (⊤ : SimpleGraph (Fin r))) :=
      multicolorCliqueRamsey_le_iff.mp (le_max_right _ _)
    obtain ⟨col, ⟨emb⟩⟩ := isEdgeRamsey_iff.mp hRamsey L
    let C : Fin r → Finset V := fun i ↦ K (emb i)
    have hCmem : ∀ i, C i ∈ Q.parts := fun i ↦ hKmem (emb i)
    have hCdisj : Pairwise fun i j ↦ Disjoint (C i) (C j) :=
      fun i j hij ↦ Q.disjoint (hCmem i) (hCmem j) (hKinj.ne (emb.injective.ne hij))
    let s : ℕ := #(Finset.univ : Finset V) / #Q.parts
    have hs_ge2 : 2 ≤ s := by
      have hm_pos : 0 < #Q.parts := by omega
      rw [Nat.le_div_iff_mul_le hm_pos]
      change 2 * #Q.parts ≤ N
      omega
    have hCcard_ge : ∀ i, s ≤ #(C i) := fun i ↦ hQeq.average_le_card_part (hCmem i)
    have hCcard_le : ∀ i, #(C i) ≤ s + 1 := fun i ↦ hQeq.card_part_le_average_add_one (hCmem i)
    have hCunif : ∀ i j, i ≠ j → G.IsUniform δ_reg (C i) (C j) :=
      fun i j hij ↦ hKunif (emb i) (emb j) (emb.injective.ne hij)
    let d₀ : ℝ := (col.1 : ℝ) / (c : ℝ)
    have hd₀0 : 0 ≤ d₀ := by positivity
    have hd₀1 : d₀ ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast col.isLt.le) (by positivity)
    have hCdens : ∀ i j, i ≠ j → |(G.edgeDensity (C i) (C j) : ℝ) - d₀| ≤ ε / 8 := by
      intro i j hij
      have hadj : (L.labelGraph col).Adj (emb i) (emb j) := emb.toHom.map_adj hij
      obtain ⟨_, hcol_eq⟩ := (TopEdgeLabeling.labelGraph_adj (emb i) (emb j)).mp hadj
      have hb_eq : min (c - 1) ⌊(c : ℝ) * (G.edgeDensity (C i) (C j) : ℝ)⌋₊ = col.1 :=
        congrArg Fin.val hcol_eq
      have happrox := density_bucket_approx G hε0 (rfl : c = ⌈8 / ε⌉₊ + 1) (C i) (C j)
      simpa only [d₀, hb_eq] using happrox.2.2
    have hr_gt : 64 / ε ^ 3 < (r : ℝ) := by
      calc 64 / ε ^ 3 ≤ (⌈64 / ε ^ 3⌉₊ : ℝ) := Nat.le_ceil _
        _ < (r : ℝ) := by change _ < ((⌈64 / ε ^ 3⌉₊ + 1 : ℕ) : ℝ); push_cast; linarith
    have hU_unif : G.IsUniform ε (Finset.univ.biUnion C) (Finset.univ.biUnion C) :=
      isUniform_biUnion_of_homogeneousClique G hε0 hε1 hδ_reg_pos.le (min_le_left _ _)
        hd₀0 hd₀1 (by omega) (by omega) hr_gt hCdisj hCcard_ge hCcard_le hCunif hCdens
    refine ⟨Finset.univ.biUnion C, IsUniform.isEpsRegularSet hU_unif, ?_⟩
    have hU_ge_rs : r * s ≤ #(Finset.univ.biUnion C) := by
      rw [card_biUnion fun i _ j _ hij ↦ hCdisj hij]
      calc r * s = ∑ _ : Fin r, s := by simp
        _ ≤ ∑ i : Fin r, #(C i) := sum_le_sum fun i _ ↦ hCcard_ge i
    have hs_le_U : s ≤ #(Finset.univ.biUnion C) :=
      (Nat.le_mul_of_pos_left s (by omega : 0 < r)).trans hU_ge_rs
    have hN_le_2Ms : N ≤ 2 * M * s := by
      have hm_pos : 0 < #Q.parts := by omega
      have hdiv : N < #Q.parts * (s + 1) := by
        simpa [N, s] using Nat.lt_mul_div_succ #(Finset.univ : Finset V) hm_pos
      have hs1 : s + 1 ≤ 2 * s := by omega
      calc N ≤ #Q.parts * (s + 1) := hdiv.le
        _ ≤ #Q.parts * (2 * s) := Nat.mul_le_mul_left _ hs1
        _ ≤ M * (2 * s) := Nat.mul_le_mul_right _ hQM
        _ = 2 * M * s := by ring
    have hN_real : (N : ℝ) ≤ (2 * (M : ℝ) + 2) * (#(Finset.univ.biUnion C) : ℝ) := by
      have h1 : (N : ℝ) ≤ 2 * (M : ℝ) * (s : ℝ) := by exact_mod_cast hN_le_2Ms
      have h2 : (s : ℝ) ≤ (#(Finset.univ.biUnion C) : ℝ) := by exact_mod_cast hs_le_U
      nlinarith
    have hdenom : 0 < 2 * (M : ℝ) + 2 := by positivity
    change (1 / (2 * (M : ℝ) + 2)) * (N : ℝ) ≤ (#(Finset.univ.biUnion C) : ℝ)
    rw [one_div_mul_eq_div, div_le_iff₀ hdenom, mul_comm]
    exact hN_real

private lemma edgeDensity_induce_eq_map {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (A B : Finset {x // x ∈ S}) :
    (G.induce (S : Set V)).edgeDensity A B =
      G.edgeDensity (A.map (Function.Embedding.subtype (· ∈ S)))
        (B.map (Function.Embedding.subtype (· ∈ S))) := by
  let emb : {x // x ∈ S} ↪ V := Function.Embedding.subtype (· ∈ S)
  have hinter : #((G.induce (S : Set V)).interedges A B) =
      #(G.interedges (A.map emb) (B.map emb)) := by
    refine Finset.card_bij (fun xy _ ↦ (xy.1.1, xy.2.1))
      (fun xy hxy ↦ ?_)
      (fun xy₁ _ xy₂ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1)
        (Subtype.ext (Prod.mk.inj h).2))
      (fun uv huv ↦ ?_)
    · obtain ⟨hA, hB, hadj⟩ := (G.induce (S : Set V)).mem_interedges_iff.mp hxy
      exact G.mem_interedges_iff.mpr ⟨mem_map_of_mem emb hA, mem_map_of_mem emb hB, hadj⟩
    · rcases uv with ⟨u, v⟩
      obtain ⟨hu, hv, hadj⟩ := G.mem_interedges_iff.mp huv
      obtain ⟨a, ha, ha_eq⟩ := mem_map.mp hu
      obtain ⟨b, hb, hb_eq⟩ := mem_map.mp hv
      have hadj' : (G.induce (S : Set V)).Adj a b := by
        change G.Adj a.1 b.1
        have ha' : a.1 = u := ha_eq
        have hb' : b.1 = v := hb_eq
        rwa [ha', hb']
      exact ⟨(a, b), (G.induce (S : Set V)).mem_interedges_iff.mpr ⟨ha, hb, hadj'⟩,
        Prod.ext ha_eq hb_eq⟩
  rw [SimpleGraph.edgeDensity_def, SimpleGraph.edgeDensity_def, hinter, card_map, card_map]

private lemma filter_map_subtype_eq {V : Type*} [DecidableEq V] {S : Finset V}
    (U₀ : Finset {x // x ∈ S}) {X' : Finset V}
    (hX' : X' ⊆ U₀.map (Function.Embedding.subtype (· ∈ S))) :
    (U₀.filter fun x ↦ x.1 ∈ X').map (Function.Embedding.subtype (· ∈ S)) = X' := by
  ext v
  simp only [mem_map, mem_filter, Function.Embedding.coe_subtype]
  refine ⟨fun ⟨_, ⟨_, hv⟩, heq⟩ ↦ heq ▸ hv, fun hv ↦ ?_⟩
  obtain ⟨x, hxU, hx_eq⟩ := mem_map.mp (hX' hv)
  have hx_val : x.1 = v := hx_eq
  exact ⟨x, ⟨hxU, hx_val.symm ▸ hv⟩, hx_val⟩

/-- Induced-subset form of the linear-sized $\varepsilon$-regular subset lemma: for every
$0 < \varepsilon < 1$, there exists $\delta \in (0, 1 / 2]$ depending only on $\varepsilon$ such
that for every finite graph $G$ and every vertex subset $S \subseteq V(G)$, there is an
$\varepsilon$-regular subset $W \subseteq S$ with $|W| \ge \delta |S|$. -/
theorem exists_subset_isEpsRegularSet_card_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (S : Finset V),
      ∃ W ⊆ S, IsEpsRegularSet G ε W ∧ δ * (#S : ℝ) ≤ (#W : ℝ) := by
  obtain ⟨δ₀, hδ₀_pos, hpiece⟩ := exists_pos_forall_exists_isEpsRegularSet hε0 hε1
  let δ : ℝ := min δ₀ (1 / 2)
  refine ⟨δ, lt_min hδ₀_pos (by positivity), min_le_right _ _, fun {V} _ _ G _ S ↦ ?_⟩
  let G_S : SimpleGraph {x // x ∈ S} := G.induce (S : Set V)
  let emb : {x // x ∈ S} ↪ V := Function.Embedding.subtype (· ∈ S)
  obtain ⟨U₀, hU₀_reg, hU₀_card⟩ := hpiece G_S
  let W : Finset V := U₀.map emb
  have hWS : W ⊆ S := fun v hv ↦ by obtain ⟨x, -, rfl⟩ := mem_map.mp hv; exact x.2
  have hW_card : δ * (#S : ℝ) ≤ (#W : ℝ) := by
    rw [card_map]; rw [Fintype.card_coe] at hU₀_card
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hU₀_card
  refine ⟨W, hWS, ?_, hW_card⟩
  rw [isEpsRegularSet_iff, isEpsRegular_iff] at hU₀_reg ⊢
  intro X' hX' Y' hY' hX'card hY'card
  let A' : Finset {x // x ∈ S} := U₀.filter fun x ↦ x.1 ∈ X'
  let B' : Finset {x // x ∈ S} := U₀.filter fun x ↦ x.1 ∈ Y'
  have hA'_map : A'.map emb = X' := filter_map_subtype_eq U₀ hX'
  have hB'_map : B'.map emb = Y' := filter_map_subtype_eq U₀ hY'
  have hA'card : ε * (#U₀ : ℝ) ≤ (#A' : ℝ) := by
    rwa [show #A' = #X' by rw [← hA'_map, card_map], ← (card_map emb : #(U₀.map emb) = #U₀)]
  have hB'card : ε * (#U₀ : ℝ) ≤ (#B' : ℝ) := by
    rwa [show #B' = #Y' by rw [← hB'_map, card_map], ← (card_map emb : #(U₀.map emb) = #U₀)]
  have hd_sub := hU₀_reg (filter_subset _ U₀) (filter_subset _ U₀) hA'card hB'card
  rwa [edgeDensity_induce_eq_map G S A' B', edgeDensity_induce_eq_map G S U₀ U₀,
    hA'_map, hB'_map] at hd_sub

end RegularPiece

/-! ### 3. Refined Equipartition with `η`-Regular Pieces Inside Each Part -/

section MainRegularityLemma

/-- Joint $\eta$-regularity and edge-density alignment of an off-diagonal pair $(i, j)$ with respect
to an indexed partition $P$ and subpieces $W_i \subseteq P_i$, $W_j \subseteq P_j$: the pairs
$(P_i, P_j)$, $(W_i, P_j)$, and $(W_i, W_j)$ are all $\eta$-regular in $G$, and both
$d_G(W_i, P_j)$ and $d_G(W_i, W_j)$ lie within $\eta$ of $d_G(P_i, P_j)$. -/
@[expose] def IsGoodRegSubpair {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    {m : ℕ} (P W : Fin m → Finset V) (i j : Fin m) : Prop :=
  IsEpsRegular G η (P i) (P j) ∧
  IsEpsRegular G η (W i) (P j) ∧
  IsEpsRegular G η (W i) (W j) ∧
  |(G.edgeDensity (W i) (P j) : ℝ) - (G.edgeDensity (P i) (P j) : ℝ)| ≤ η ∧
  |(G.edgeDensity (W i) (W j) : ℝ) - (G.edgeDensity (P i) (P j) : ℝ)| ≤ η

/-- Classical decidability of `Papers.arxiv_1808_03157.IsGoodRegSubpair`. -/
noncomputable scoped instance instDecidableIsGoodRegSubpair {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (η : ℝ) {m : ℕ} (P W : Fin m → Finset V) (i j : Fin m) :
    Decidable (IsGoodRegSubpair G η P W i j) :=
  Classical.dec _

/-- Definitional unfolding of `Papers.arxiv_1808_03157.IsGoodRegSubpair`. -/
theorem isGoodRegSubpair_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ)
    {m : ℕ} (P W : Fin m → Finset V) (i j : Fin m) :
    IsGoodRegSubpair G η P W i j =
      (IsEpsRegular G η (P i) (P j) ∧
        IsEpsRegular G η (W i) (P j) ∧
        IsEpsRegular G η (W i) (W j) ∧
        |(G.edgeDensity (W i) (P j) : ℝ) - (G.edgeDensity (P i) (P j) : ℝ)| ≤ η ∧
        |(G.edgeDensity (W i) (W j) : ℝ) - (G.edgeDensity (P i) (P j) : ℝ)| ≤ η) := rfl

@[simp, grind =]
theorem isGoodRegSubpair_iff {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {η : ℝ}
    {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m} :
    IsGoodRegSubpair G η P W i j ↔
      IsEpsRegular G η (P i) (P j) ∧
      IsEpsRegular G η (W i) (P j) ∧
      IsEpsRegular G η (W i) (W j) ∧
      |(G.edgeDensity (W i) (P j) : ℝ) - (G.edgeDensity (P i) (P j) : ℝ)| ≤ η ∧
      |(G.edgeDensity (W i) (W j) : ℝ) - (G.edgeDensity (P i) (P j) : ℝ)| ≤ η := Iff.rfl

/-- Congruence of `Papers.arxiv_1808_03157.IsGoodRegSubpair` across equal graphs with possibly
distinct
`DecidableRel` instances. -/
theorem isGoodRegSubpair_congr {V : Type*} {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hG : G₁ = G₂) {η : ℝ}
    {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m} :
    IsGoodRegSubpair G₁ η P W i j ↔ IsGoodRegSubpair G₂ η P W i j := by
  simp only [isGoodRegSubpair_iff, isEpsRegular_congr hG, edgeDensity_congr hG]

/-- Monotonicity of `Papers.arxiv_1808_03157.IsGoodRegSubpair` in the parameter $\eta$. -/
theorem IsGoodRegSubpair.mono {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
    {η η' : ℝ} {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m}
    (hle : η ≤ η') (h : IsGoodRegSubpair G η P W i j) :
    IsGoodRegSubpair G η' P W i j := by
  rw [isGoodRegSubpair_iff] at h ⊢
  exact ⟨h.1.mono hle, h.2.1.mono hle, h.2.2.1.mono hle, h.2.2.2.1.trans hle,
    h.2.2.2.2.trans hle⟩

/-- Complement transfer for `Papers.arxiv_1808_03157.IsGoodRegSubpair`: when $\eta > 0$, $P_i$ and
$P_j$ are
disjoint, and $W_i \subseteq P_i$, $W_j \subseteq P_j$ are nonempty, a good regular subpair in $G$
is also a good regular subpair in $G^c$. -/
theorem IsGoodRegSubpair.compl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {η : ℝ} {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m}
    (hη : 0 < η) (hWi : W i ⊆ P i) (hWj : W j ⊆ P j)
    (hWi_ne : (W i).Nonempty) (hWj_ne : (W j).Nonempty) (hdisj : Disjoint (P i) (P j))
    (h : IsGoodRegSubpair G η P W i j) :
    IsGoodRegSubpair Gᶜ η P W i j := by
  rw [isGoodRegSubpair_iff] at h ⊢
  obtain ⟨hPP, hWP, hWW, hdWP, hdWW⟩ := h
  have hPi_ne : (P i).Nonempty := hWi_ne.mono hWi
  have hPj_ne : (P j).Nonempty := hWj_ne.mono hWj
  have hd_PP : (Gᶜ.edgeDensity (P i) (P j) : ℝ) = 1 - (G.edgeDensity (P i) (P j) : ℝ) := by
    linarith [edgeDensity_add_compl_of_disjoint G hPi_ne hPj_ne hdisj]
  have hd_WP : (Gᶜ.edgeDensity (W i) (P j) : ℝ) = 1 - (G.edgeDensity (W i) (P j) : ℝ) := by
    linarith [edgeDensity_add_compl_of_disjoint G hWi_ne hPj_ne (hdisj.mono_left hWi)]
  have hd_WW : (Gᶜ.edgeDensity (W i) (W j) : ℝ) = 1 - (G.edgeDensity (W i) (W j) : ℝ) := by
    linarith [edgeDensity_add_compl_of_disjoint G hWi_ne hWj_ne (hdisj.mono hWi hWj)]
  refine ⟨hPP.compl hη hdisj, hWP.compl hη (hdisj.mono_left hWi),
    hWW.compl hη (hdisj.mono hWi hWj), ?_, ?_⟩
  · rw [hd_WP, hd_PP, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hdWP
  · rw [hd_WW, hd_PP, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hdWW

/-- Equivalence of `Papers.arxiv_1808_03157.IsGoodRegSubpair` between $G^c$ and $G$ for disjoint
parts with
nonempty subpieces. -/
theorem isGoodRegSubpair_compl_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {η : ℝ} {m : ℕ} {P W : Fin m → Finset V} {i j : Fin m}
    (hη : 0 < η) (hWi : W i ⊆ P i) (hWj : W j ⊆ P j)
    (hWi_ne : (W i).Nonempty) (hWj_ne : (W j).Nonempty) (hdisj : Disjoint (P i) (P j)) :
    IsGoodRegSubpair Gᶜ η P W i j ↔ IsGoodRegSubpair G η P W i j :=
  ⟨fun h ↦ (isGoodRegSubpair_congr (compl_compl G)).mp
      (h.compl hη hWi hWj hWi_ne hWj_ne hdisj),
    fun h ↦ h.compl hη hWi hWj hWi_ne hWj_ne hdisj⟩

/-- Strengthened quantitative form of the refined regularity partition lemma: for every
$0 < \eta < 1$ and $m_0 \in \mathbb{N}$, there exist $M \in \mathbb{N}$ and $\delta > 0$ depending
only on $\eta$ and $m_0$ such that every finite graph $G$ on at least $m_0$ vertices admits an
indexed equitable partition $P : \mathrm{Fin}\, m \to \mathrm{Finset}\, V$ ($m_0 \le m \le M$) and
$\eta$-regular subsets $W_i \subseteq P_i$ of size $|W_i| \ge \delta |P_i|$ such that all but at
most $\eta m^2$ off-diagonal index pairs $(i, j)$ satisfy `G.IsGoodRegSubpair η P W i j`. -/
theorem exists_equipartition_regular_subsets_card_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (m₀ : ℕ) :
    ∃ M : ℕ, ∃ δ > 0, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m₀ ≤ Fintype.card V →
      ∃ (m : ℕ) (P W : Fin m → Finset V),
        m₀ ≤ m ∧ m ≤ M ∧ IsIndexedEquipartition P ∧
        (∀ i, W i ⊆ P i) ∧ (∀ i, δ * (#(P i) : ℝ) ≤ (#(W i) : ℝ)) ∧
        (∀ i, IsEpsRegularSet G η (W i)) ∧
        ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
          ¬ IsGoodRegSubpair G η P W ij.1 ij.2).card : ℝ) ≤ η * (m : ℝ) ^ 2 := by
  obtain ⟨δ, hδ0, hδ_half, hpiece⟩ := exists_subset_isEpsRegularSet_card_ge hη0 hη1
  set ε : ℝ := (η / 2) * δ with hε_def
  have hε0 : 0 < ε := mul_pos (half_pos hη0) hδ0
  have h2ε : 2 * ε ≤ η := by nlinarith
  have hε1 : ε < 1 := by linarith
  have hε_le_η : ε ≤ η := by linarith
  have hε_le_δ : ε ≤ δ := by nlinarith
  have hε_le_δη : ε ≤ δ * η := by nlinarith
  obtain ⟨M, hM⟩ := exists_equipartition_offDiag_isEpsRegular hε0 hε1 m₀
  refine ⟨M, δ, hδ0, fun {V} _ _ G _ hm₀ ↦ ?_⟩
  obtain ⟨m, P, hm₀m, hmM, hP, hbad_ε⟩ := hM G hm₀
  let W : Fin m → Finset V := fun i ↦ (hpiece G (P i)).choose
  have hWP : ∀ i, W i ⊆ P i := fun i ↦ (hpiece G (P i)).choose_spec.1
  have hWreg : ∀ i, IsEpsRegularSet G η (W i) := fun i ↦ (hpiece G (P i)).choose_spec.2.1
  have hWcard : ∀ i, δ * (#(P i) : ℝ) ≤ (#(W i) : ℝ) := fun i ↦ (hpiece G (P i)).choose_spec.2.2
  refine ⟨m, P, W, hm₀m, hmM, hP, hWP, hWcard, hWreg, ?_⟩
  have hsub : (Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
      ¬ IsGoodRegSubpair G η P W ij.1 ij.2) ⊆
      (Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
        ¬ IsEpsRegular G ε (P ij.1) (P ij.2)) := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hoff, hnotgood⟩ := mem_filter.mp hij
    refine mem_filter.mpr ⟨hoff, fun hreg_ij ↦ hnotgood ?_⟩
    have hPj_card : δ * (#(P j) : ℝ) ≤ (#(P j) : ℝ) :=
      mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
    obtain ⟨hWP_reg, hdWP⟩ := hreg_ij.subset (hWP i) Subset.rfl (hWcard i) hPj_card
      hε_le_δ hε_le_δη h2ε
    obtain ⟨hWW_reg, hdWW⟩ := hreg_ij.subset (hWP i) (hWP j) (hWcard i) (hWcard j)
      hε_le_δ hε_le_δη h2ε
    exact isGoodRegSubpair_iff.mpr ⟨hreg_ij.mono hε_le_η, hWP_reg, hWW_reg,
      hdWP.trans hε_le_η, hdWW.trans hε_le_η⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (hbad_ε.trans (mul_le_mul_of_nonneg_right hε_le_η (sq_nonneg _)))

/-- Refined regularity partition lemma: for every $0 < \eta < 1$ and $m_0 \in \mathbb{N}$, there
exists $M \in \mathbb{N}$ such that every finite graph $G$ on at least $m_0$ vertices has an
indexed equitable partition $P : \mathrm{Fin}\, m \to \mathrm{Finset}\, V$ with $m_0 \le m \le M$
parts and nonempty subsets $W_i \subseteq P_i$ such that every $W_i$ is $\eta$-regular and, for all
but at most $\eta m^2$ off-diagonal pairs $(i, j)$, the pairs $(P_i, P_j)$, $(W_i, P_j)$, and
$(W_i, W_j)$ are $\eta$-regular with $|d(W_i, P_j) - d(P_i, P_j)| \le \eta$ and
$|d(W_i, W_j) - d(P_i, P_j)| \le \eta$. -/
theorem exists_equipartition_regular_subsets {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (m₀ : ℕ) :
    ∃ M : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], m₀ ≤ Fintype.card V →
      ∃ (m : ℕ) (P W : Fin m → Finset V),
        m₀ ≤ m ∧ m ≤ M ∧ IsIndexedEquipartition P ∧
        (∀ i, W i ⊆ P i) ∧ (∀ i, (W i).Nonempty) ∧ (∀ i, IsEpsRegularSet G η (W i)) ∧
        ((Finset.univ.offDiag.filter fun ij : Fin m × Fin m ↦
          ¬ IsGoodRegSubpair G η P W ij.1 ij.2).card : ℝ) ≤ η * (m : ℝ) ^ 2 := by
  obtain ⟨M, δ, hδ0, hM⟩ := exists_equipartition_regular_subsets_card_ge hη0 hη1 m₀
  refine ⟨M, fun {V} _ _ G _ hm₀ ↦ ?_⟩
  obtain ⟨m, P, W, hm₀m, hmM, hP, hWP, hWcard, hWreg, hbad⟩ := hM G hm₀
  have hWne : ∀ i, (W i).Nonempty := fun i ↦
    card_pos.mp <| Nat.cast_pos.mp <|
      (mul_pos hδ0 (Nat.cast_pos.mpr (hP.nonempty i).card_pos)).trans_le (hWcard i)
  exact ⟨m, P, W, hm₀m, hmM, hP, hWP, hWne, hWreg, hbad⟩

end MainRegularityLemma

end Papers.arxiv_1808_03157
