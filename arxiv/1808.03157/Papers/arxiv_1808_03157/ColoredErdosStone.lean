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

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Papers.arxiv_1808_03157.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Coloured Extremal Result for Book Ramsey Numbers

This module formalizes Subsection 2.2 ("A coloured extremal result") of David Conlon, *The Ramsey
number of books* (`arXiv:1808.03157v3`, *Advances in Combinatorics* 2019:3), together with induced
subgraph transfer for monochromatic-part blue blow-ups, the missing-edge and vertex-degree
specializations applied to the reduced graph in Section 3, and Turán-graph sharpness witnesses at
$\delta = 0$. All declarations are proved unconditionally under standard Lean axioms.

1. **Coloured Erdős–Stone on complete graphs**: for $k \ge 2$, $t \in \mathbb{N}$, and
   $\delta > 0$, every sufficiently large two-edge-coloured complete graph whose blue edge density
   is at least $1 - \frac{1}{k - 1} + \delta$ contains a blue blow-up of $K_k$ whose $k$ parts are
   monochromatic cliques of order $t$ (`Papers.arxiv_1808_03157.colored_erdos_stone_compl`,
   `Papers.arxiv_1808_03157.colored_erdos_stone_complete`).
2. **Coloured Erdős–Stone on almost-complete graphs**: by supersaturation over $n_0$-vertex
   subsets and exact binomial double-counting (`Nat.choose_mul`), there exist $n_1 \in \mathbb{N}$
   and $\varepsilon > 0$ such that every red/blue edge-coloured graph on $n \ge n_1$ vertices with
   at least $(1 - \varepsilon)\binom{n}{2}$ edges and blue density at least
   $1 - \frac{1}{k - 1} + \delta$ contains such a blow-up
   (`Papers.arxiv_1808_03157.colored_erdos_stone_almost_complete_disjoint`,
   `Papers.arxiv_1808_03157.colored_erdos_stone_almost_complete`), including the missing-edge and
   minimum
   blue-degree forms used in Section 3
   (`Papers.arxiv_1808_03157.colored_erdos_stone_of_blue_edges_and_missing`,
   `Papers.arxiv_1808_03157.colored_erdos_stone_of_blue_degree_and_missing`).
3. **Sharpness at $\delta = 0$**: for every $k \ge 2$ and $t \ge 1$, the Turán graph
   $T((k - 1)m, k - 1)$ has at least $(1 - \frac{1}{k - 1})\binom{(k - 1)m}{2}$ edges for every
   $m \in \mathbb{N}$ yet admits no blue blow-up of $K_k$ with parts of size $t$
   (`Papers.arxiv_1808_03157.not_exists_isBlueBlowUpMonoParts_turanGraph`,
   `Papers.arxiv_1808_03157.colored_erdos_stone_compl_sharp_zero`).

## Main declarations

- `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts.card_biUnion`: the union of the parts of a
  $(k, t)$-blow-up has cardinality $k t$.
- `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts.of_induce`: lifting
  `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts` from
  induced subgraphs on a vertex finset `S` to the ambient vertex type.
- `Papers.arxiv_1808_03157.colored_erdos_stone_compl`,
  `Papers.arxiv_1808_03157.colored_erdos_stone_complete`: coloured
  Erdős–Stone theorem on complete graphs in graph/complement and `TopEdgeLabeling` forms.
- `Papers.arxiv_1808_03157.colored_erdos_stone_almost_complete_disjoint`,
  `Papers.arxiv_1808_03157.colored_erdos_stone_almost_complete`: coloured Erdős–Stone theorem on
  graphs missing
  at most $\varepsilon \binom{n}{2}$ edges, in disjoint-subgraph and `EdgeLabeling` forms.
- `Papers.arxiv_1808_03157.colored_erdos_stone_of_blue_edges_and_missing`,
  `Papers.arxiv_1808_03157.colored_erdos_stone_of_blue_degree_and_missing`: reduced-graph
  corollaries phrased in
  terms of missing edges and global blue edge count or minimum blue vertex degree.
- `Papers.arxiv_1808_03157.not_exists_isBlueBlowUpMonoParts_turanGraph`,
  `Papers.arxiv_1808_03157.colored_erdos_stone_compl_sharp_zero`: Turán-graph sharpness witnesses
  confirming
  that $\delta > 0$ cannot be weakened to $\delta = 0$.

## Source correspondence

Source file: `Books.tex`:
- Subsection 2.2, Lemma 6 (lines 196–202):
  `Papers.arxiv_1808_03157.colored_erdos_stone_compl` and
  `Papers.arxiv_1808_03157.colored_erdos_stone_complete`
  (sharpness at $\delta = 0$: `Papers.arxiv_1808_03157.not_exists_isBlueBlowUpMonoParts_turanGraph`,
  `Papers.arxiv_1808_03157.colored_erdos_stone_compl_sharp_zero`).
- Subsection 2.2, Lemma 7 (lines 206–214):
  `Papers.arxiv_1808_03157.colored_erdos_stone_almost_complete_disjoint` and
  `Papers.arxiv_1808_03157.colored_erdos_stone_almost_complete`.
- Section 3 (lines 261–262, reduced-graph application on red cluster set $S$):
  `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts.of_induce`,
  `Papers.arxiv_1808_03157.colored_erdos_stone_of_blue_edges_and_missing`, and
  `Papers.arxiv_1808_03157.colored_erdos_stone_of_blue_degree_and_missing`.

-/

public section

namespace Papers.arxiv_1808_03157

open Finset SimpleGraph

/-! ### 1. Induced-Subgraph Transfer and Combinatorial Counting Helpers -/

section BlowUpTransferAndCounting

/-- The union of the `k` parts of a monochromatic-part blue blow-up of order `t` has cardinality
`k * t`. -/
theorem IsBlueBlowUpMonoParts.card_biUnion {V : Type*} [DecidableEq V]
    {G_red G_blue : SimpleGraph V} {k t : ℕ} {P : Fin k → Finset V}
    (hP : IsBlueBlowUpMonoParts G_red G_blue k t P) :
    #(Finset.univ.biUnion P) = k * t := by
  obtain ⟨hcard, hdisj, -, -⟩ := isBlueBlowUpMonoParts_iff.mp hP
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)]
  simp [hcard]

/-- Lifting `Papers.arxiv_1808_03157.IsBlueBlowUpMonoParts` from induced subgraphs on a vertex
subset `S` to the
ambient vertex type `V`, producing parts contained in `S`. -/
theorem IsBlueBlowUpMonoParts.of_induce {V : Type*} {G_red G_blue : SimpleGraph V}
    {S : Finset V} {k t : ℕ} {P : Fin k → Finset (S : Set V)}
    (hP : IsBlueBlowUpMonoParts (G_red.induce (S : Set V)) (G_blue.induce (S : Set V)) k t P) :
    IsBlueBlowUpMonoParts G_red G_blue k t
      (fun i ↦ (P i).map (Function.Embedding.subtype _)) ∧
      ∀ i, (P i).map (Function.Embedding.subtype _) ⊆ S := by
  obtain ⟨hcard, hdisj, hcross, hmono⟩ := isBlueBlowUpMonoParts_iff.mp hP
  refine ⟨isBlueBlowUpMonoParts_iff.mpr ⟨?_, ?_, ?_, ?_⟩, fun i x hx ↦ ?_⟩
  · intro i
    rw [Finset.card_map, hcard i]
  · intro i j hij
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hxi
    obtain ⟨v, hv, heq⟩ := Finset.mem_map.mp hxj
    obtain rfl : v = u := Subtype.ext heq
    exact Finset.disjoint_left.mp (hdisj hij) hu hv
  · intro i j hij u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact hcross i j hij u' hu' v' hv'
  · intro i
    rcases hmono i with hred | hblue
    · left
      intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact hred hu' hv' fun h ↦ huv (congrArg Subtype.val h)
    · right
      intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
      exact hblue hu' hv' fun h ↦ huv (congrArg Subtype.val h)
  · obtain ⟨x', -, rfl⟩ := Finset.mem_map.mp hx
    exact x'.2

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext u v
  simp [Subtype.ext_iff]

private lemma compl_sup_compl_sup_of_disjoint {V : Type*} {G_red G_blue : SimpleGraph V}
    (hdisj : Disjoint G_red G_blue) :
    (G_blue ⊔ (G_red ⊔ G_blue)ᶜ)ᶜ = G_red := by
  ext u v
  simp only [compl_adj, sup_adj]
  constructor
  · rintro ⟨huv, hnot⟩
    push Not at hnot
    obtain ⟨hnb, hrest⟩ := hnot
    rcases hrest huv with hred | hblue
    · exact hred
    · exact (hnb hblue).elim
  · intro hred
    have huv : u ≠ v := G_red.ne_of_adj hred
    have hnb : ¬ G_blue.Adj u v := fun hblue ↦ hdisj.le_bot ⟨hred, hblue⟩
    exact ⟨huv, fun h ↦ h.elim hnb fun ⟨_, hnrb⟩ ↦ hnrb (Or.inl hred)⟩

private lemma two_mul_choose_two_nat (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma two_mul_choose_two_cast {n : ℕ} (hn : 1 ≤ n) :
    2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_nat n)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at h
  exact h

private lemma choose_two_cast_le_sq_div_two (n : ℕ) :
    (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [two_mul_choose_two_nat, sq]
    exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  have hreal : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
  linarith

private lemma edgeFinset_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V}
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] (h : G₁ = G₂) :
    G₁.edgeFinset = G₂.edgeFinset := by
  ext e
  rw [mem_edgeFinset, mem_edgeFinset, h]

private lemma card_edgeFinset_add_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [Fintype Gᶜ.edgeSet] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rw [mem_edgeFinset] at he₁ he₂
    induction e using Sym2.inductionOn with
    | hf u v => exact ((G.compl_adj u v).mp he₂).2 he₁
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp only [mem_union, mem_edgeFinset]
    induction e using Sym2.inductionOn with
    | hf u v =>
      simp only [mem_edgeSet, compl_adj, top_adj]
      refine ⟨fun h ↦ h.elim G.ne_of_adj And.left, fun huv ↦ ?_⟩
      by_cases hadj : G.Adj u v
      · exact Or.inl hadj
      · exact Or.inr ⟨huv, hadj⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]

private lemma card_toFinset_of_mem_edgeFinset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    #e.toFinset = 2 :=
  Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he))

private lemma card_edgeFinset_induce_eq_filter {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (A : Finset V)
    [Fintype (G.induce (A : Set V)).edgeSet] :
    #(G.induce (A : Set V)).edgeFinset = #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) := by
  refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.inductionOn with
    | hf u v =>
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, fun z hz ↦ ?_⟩
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
      exacts [u.2, v.2]
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.coe_injective h
  · intro e he
    obtain ⟨heG, heA⟩ := Finset.mem_filter.mp he
    rw [mem_edgeFinset] at heG
    induction e using Sym2.inductionOn with
    | hf u v =>
      have hu : u ∈ A := heA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
      have hv : v ∈ A := heA (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr heG, rfl⟩

private lemma card_filter_edgeFinset_le_choose_two {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (A : Finset V) :
    #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) ≤ (#A).choose 2 := by
  classical
  rw [← card_edgeFinset_induce_eq_filter G A]
  simpa [Fintype.card_coe] using (G.induce (A : Set V)).card_edgeFinset_le_card_choose_two

private lemma card_powersetCard_superset {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset V) {m : ℕ} (hEm : #E ≤ m) :
    #((Finset.univ.powersetCard m).filter fun A ↦ E ⊆ A) =
      (Fintype.card V - #E).choose (m - #E) := by
  have hbij :
      #((Finset.univ.powersetCard m).filter fun A ↦ E ⊆ A) =
        #((Finset.univ \ E).powersetCard (m - #E)) := by
    refine Finset.card_bij (fun A _ ↦ A \ E) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAm, hEA⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, hcardA⟩ := Finset.mem_powersetCard.mp hAm
      refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A)
        Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hEA, hcardA]
    · intro A₁ hA₁ A₂ hA₂ heq
      have hEA₁ : E ⊆ A₁ := (Finset.mem_filter.mp hA₁).2
      have hEA₂ : E ⊆ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.sdiff_union_of_subset hEA₁, heq, Finset.sdiff_union_of_subset hEA₂]
    · intro B hB
      obtain ⟨hBsub, hBcard⟩ := Finset.mem_powersetCard.mp hB
      have hdisj : Disjoint B E := Disjoint.mono_left hBsub disjoint_sdiff_self_left
      refine ⟨B ∪ E, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.card_union_of_disjoint hdisj, hBcard, Nat.sub_add_cancel hEm]
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ E),
    Finset.card_univ]

private lemma sum_card_filter_comm {α β : Type*} (S : Finset α) (T : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    ∑ a ∈ S, #(T.filter (R a)) = ∑ b ∈ T, #(S.filter fun a ↦ R a b) := by
  calc
    ∑ a ∈ S, #(T.filter (R a))
      = ∑ a ∈ S, ∑ b ∈ T, if R a b then 1 else 0 :=
          Finset.sum_congr rfl fun a _ ↦ Finset.card_filter _ _
    _ = ∑ b ∈ T, ∑ a ∈ S, if R a b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ T, #(S.filter fun a ↦ R a b) :=
          Finset.sum_congr rfl fun b _ ↦ (Finset.card_filter _ _).symm

end BlowUpTransferAndCounting

/-! ### 2. Coloured Erdős–Stone on Complete Graphs (Lemma 6) -/

section CompleteColoredErdosStone

/-- **Coloured Erdős–Stone theorem on complete graphs (graph/complement form).** For every `k ≥ 2`,
`t : ℕ`, and `δ > 0`, there exists `n₀ : ℕ` such that every finite graph `G_blue` on `n ≥ n₀`
vertices with at least `(1 - 1 / (k - 1) + δ) * n.choose 2` edges admits `k` pairwise disjoint
vertex subsets `P i` of size `t` that are complete to one another in `G_blue` and each form a
clique in `G_blueᶜ` or in `G_blue`. -/
theorem colored_erdos_stone_compl {k : ℕ} (hk : 2 ≤ k) (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V]
      (G_blue : SimpleGraph V) [DecidableRel G_blue.Adj],
      n₀ ≤ Fintype.card V →
      (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card V).choose 2 : ℝ) ≤
        (#G_blue.edgeFinset : ℝ) →
      ∃ P : Fin k → Finset V, IsBlueBlowUpMonoParts G_blueᶜ G_blue k t P := by
  let r : ℕ := k - 1
  have hr : 0 < r := by omega
  have hr_add : r + 1 = k := by omega
  have hr_cast : (r : ℝ) = (k : ℝ) - 1 := by
    dsimp [r]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let R : ℕ := cliqueRamsey t t
  obtain ⟨n_ES, hn_ES⟩ := erdos_stone_of_density hr R (half_pos hδ)
  refine ⟨max n_ES (⌈2 / δ⌉₊ + 2), fun {V} _ G_blue _ hn hblue ↦ ?_⟩
  classical
  have hn₁ : n_ES ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn₂ : ⌈2 / δ⌉₊ + 2 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hN_div : 2 / δ + 2 ≤ (Fintype.card V : ℝ) := by
    calc 2 / δ + 2 ≤ (⌈2 / δ⌉₊ : ℝ) + 2 := by gcongr; exact Nat.le_ceil _
      _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn₂
  have hc_le_one : 1 - 1 / ((k : ℝ) - 1) ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) by positivity]
  have hdens_sq :
      (1 - 1 / (r : ℝ) + δ / 2) * ((Fintype.card V : ℝ) ^ 2 / 2) ≤
        (#G_blue.edgeFinset : ℝ) := by
    rw [hr_cast]
    have hch := two_mul_choose_two_cast (n := Fintype.card V) (by omega)
    have hchoose_eq : ((Fintype.card V).choose 2 : ℝ) =
        (Fintype.card V : ℝ) ^ 2 / 2 - (Fintype.card V : ℝ) / 2 := by linarith
    have hsurplus : 1 + δ ≤ (δ / 2) * (Fintype.card V : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_div (show (0 : ℝ) ≤ δ / 2 by positivity)
      have hcancel : (δ / 2) * (2 / δ + 2) = 1 + δ := by field_simp
      linarith
    have hN_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by positivity
    have hgap : (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card V : ℝ) / 2) ≤
        (δ / 2) * ((Fintype.card V : ℝ) ^ 2 / 2) := by
      have h1 : (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card V : ℝ) / 2) ≤
          ((δ / 2) * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) hN_nonneg
      linarith
    rw [hchoose_eq] at hblue
    nlinarith
  have hsub : completeEquipartiteGraph k R ⊑ G_blue := by
    rw [← hr_add]
    exact hn_ES G_blue hn₁ hdens_sq
  obtain ⟨g⟩ := hsub
  have hpart_exists : ∀ i : Fin k, ∃ Q : Finset V,
      #Q = t ∧ (∀ u ∈ Q, ∃ x : Fin R, u = g (i, x)) ∧
        (G_blueᶜ.IsClique (Q : Set V) ∨ G_blue.IsClique (Q : Set V)) := fun i ↦ by
    let emb_i : Fin R ↪ V :=
      ⟨fun x ↦ g (i, x), fun x y hxy ↦ congrArg Prod.snd (g.injective hxy)⟩
    let H_i : SimpleGraph (Fin R) := G_blue.comap emb_i
    rcases isEdgeRamsey₂_top_iff_forall_compl.mp (isEdgeRamsey₂_top_cliqueRamsey t t) H_i with
      hcl | hcl
    · obtain ⟨f⟩ := hcl
      let emb_t : Fin t ↪ V := ⟨fun a ↦ emb_i (f a), emb_i.injective.comp f.injective⟩
      refine ⟨Finset.univ.map emb_t, by simp, fun u hu ↦ ?_, Or.inr fun u hu v hv huv ↦ ?_⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
        exact ⟨f a, rfl⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
        exact f.toHom.map_adj fun hab ↦ huv (congrArg emb_t hab)
    · obtain ⟨f⟩ := hcl
      let emb_t : Fin t ↪ V := ⟨fun a ↦ emb_i (f a), emb_i.injective.comp f.injective⟩
      refine ⟨Finset.univ.map emb_t, by simp, fun u hu ↦ ?_, Or.inl fun u hu v hv huv ↦ ?_⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hu
        exact ⟨f a, rfl⟩
      · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
        have hnot : ¬ H_i.Adj (f a) (f b) :=
          ((H_i.compl_adj (f a) (f b)).mp (f.toHom.map_adj fun hab ↦ huv (congrArg emb_t hab))).2
        exact (G_blue.compl_adj _ _).mpr ⟨huv, hnot⟩
  choose P hP_card hP_sub hP_mono using hpart_exists
  refine ⟨P, isBlueBlowUpMonoParts_iff.mpr ⟨hP_card, ?_, ?_, hP_mono⟩⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun u hui huj ↦ ?_
    obtain ⟨x, rfl⟩ := hP_sub i u hui
    obtain ⟨y, heq⟩ := hP_sub j (g (i, x)) huj
    exact hij (congrArg Prod.fst (g.injective heq))
  · intro i j hij u hui v hvj
    obtain ⟨x, rfl⟩ := hP_sub i u hui
    obtain ⟨y, rfl⟩ := hP_sub j v hvj
    exact g.toHom.map_adj (completeEquipartiteGraph_adj.mpr hij)

/-- **Coloured Erdős–Stone theorem on complete graphs (`TopEdgeLabeling` form).** For every `k ≥ 2`,
`t : ℕ`, and `δ > 0`, there exists `n₀ : ℕ` such that for every two-colouring
`C : TopEdgeLabeling V (Fin 2)` of the complete graph on `n ≥ n₀` vertices (with colour `0` red and
colour `1` blue) whose blue graph `C.labelGraph 1` has at least `(1 - 1 / (k - 1) + δ) * n.choose 2`
edges, there exists a blue blow-up of $K_k$ with monochromatic clique parts of order `t`. -/
theorem colored_erdos_stone_complete {k : ℕ} (hk : 2 ≤ k) (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
      n₀ ≤ Fintype.card V →
      ∀ (C : TopEdgeLabeling V (Fin 2)),
        (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card V).choose 2 : ℝ) ≤
          (#(C.labelGraph 1).edgeFinset : ℝ) →
        ∃ P : Fin k → Finset V,
          IsBlueBlowUpMonoParts (C.labelGraph 0) (C.labelGraph 1) k t P := by
  obtain ⟨n₀, hn₀⟩ := colored_erdos_stone_compl hk t hδ
  refine ⟨n₀, fun {V} _ _ hn C hblue ↦ ?_⟩
  obtain ⟨P, hP⟩ := hn₀ (C.labelGraph 1) hn hblue
  have hcompl : (C.labelGraph 1)ᶜ = C.labelGraph 0 := by
    rw [TopEdgeLabeling.labelGraph_one_eq_compl, compl_compl]
  exact ⟨P, hcompl ▸ hP⟩

end CompleteColoredErdosStone

/-! ### 3. Coloured Erdős–Stone on Almost-Complete Graphs (Lemma 7) -/

section AlmostCompleteColoredErdosStone

/-- Averaging lemma for `n₀`-subsets: if a graph `G` on `V` (`2 ≤ n₀`) has at least
`(c + η) * |V|.choose 2` edges with `0 ≤ c` and `0 < η`, then at least `(η / 2) * |V|.choose n₀`
subsets `A ∈ univ.powersetCard n₀` contain at least `(c + η / 2) * n₀.choose 2` edges of `G`. -/
private lemma card_dense_powersetCard_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {n₀ : ℕ} (hn₀2 : 2 ≤ n₀)
    {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η)
    (hG : (c + η) * ((Fintype.card V).choose 2 : ℝ) ≤ (#G.edgeFinset : ℝ)) :
    let 𝒜 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard n₀
    (η / 2) * ((Fintype.card V).choose n₀ : ℝ) ≤
      (#(𝒜.filter fun A : Finset V ↦
          (c + η / 2) * (n₀.choose 2 : ℝ) ≤
            (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ)) : ℝ) := by
  classical
  intro 𝒜
  let N := Fintype.card V
  let p : Finset V → Prop := fun A ↦
    (c + η / 2) * (n₀.choose 2 : ℝ) ≤ (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ)
  have hcard_𝒜 : #𝒜 = N.choose n₀ := by simp [𝒜, N]
  have hsum_nat :
      ∑ A ∈ 𝒜, #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) =
        #G.edgeFinset * (N - 2).choose (n₀ - 2) := by
    calc ∑ A ∈ 𝒜, #(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A)
        = ∑ e ∈ G.edgeFinset, #(𝒜.filter fun A ↦ e.toFinset ⊆ A) :=
            sum_card_filter_comm 𝒜 G.edgeFinset (fun A e ↦ e.toFinset ⊆ A)
      _ = ∑ _e ∈ G.edgeFinset, (N - 2).choose (n₀ - 2) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have hce := card_toFinset_of_mem_edgeFinset he
            simpa [𝒜, N, hce] using card_powersetCard_superset e.toFinset (m := n₀) (by omega)
      _ = #G.edgeFinset * (N - 2).choose (n₀ - 2) := by simp
  have hchoose_id : (N.choose n₀ : ℝ) * (n₀.choose 2 : ℝ) =
      (N.choose 2 : ℝ) * ((N - 2).choose (n₀ - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul hn₀2
  have hsum_lower :
      (c + η) * ((N.choose n₀ : ℝ) * (n₀.choose 2 : ℝ)) ≤
        ∑ A ∈ 𝒜, (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ) := by
    have hsum_real : ∑ A ∈ 𝒜, (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ) =
        (#G.edgeFinset : ℝ) * ((N - 2).choose (n₀ - 2) : ℝ) := by exact_mod_cast hsum_nat
    rw [hsum_real, hchoose_id]
    calc (c + η) * ((N.choose 2 : ℝ) * ((N - 2).choose (n₀ - 2) : ℝ))
        = ((c + η) * (N.choose 2 : ℝ)) * ((N - 2).choose (n₀ - 2) : ℝ) := by ring
      _ ≤ (#G.edgeFinset : ℝ) * ((N - 2).choose (n₀ - 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg _)
  have hsum_upper :
      ∑ A ∈ 𝒜, (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ) ≤
        (#(𝒜.filter p) : ℝ) * (n₀.choose 2 : ℝ) +
          (N.choose n₀ : ℝ) * ((c + η / 2) * (n₀.choose 2 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not 𝒜 p]
    have hub₁ : ∑ A ∈ 𝒜.filter p, (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ) ≤
        (#(𝒜.filter p) : ℝ) * (n₀.choose 2 : ℝ) := by
      calc ∑ A ∈ 𝒜.filter p, (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ)
          ≤ ∑ _A ∈ 𝒜.filter p, (n₀.choose 2 : ℝ) := by
              refine Finset.sum_le_sum fun A hA ↦ ?_
              have hAcard : #A = n₀ :=
                (Finset.mem_powersetCard.mp (Finset.mem_of_mem_filter A hA)).2
              have hle := card_filter_edgeFinset_le_choose_two G A
              rw [hAcard] at hle
              exact_mod_cast hle
        _ = (#(𝒜.filter p) : ℝ) * (n₀.choose 2 : ℝ) := by simp
    have hub₂ :
        ∑ A ∈ 𝒜.filter (fun A ↦ ¬ p A), (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ) ≤
          (N.choose n₀ : ℝ) * ((c + η / 2) * (n₀.choose 2 : ℝ)) := by
      have hbad_le : (#(𝒜.filter fun A ↦ ¬ p A) : ℝ) ≤ (N.choose n₀ : ℝ) := by
        rw [← hcard_𝒜]
        exact_mod_cast Finset.card_filter_le 𝒜 (fun A ↦ ¬ p A)
      calc ∑ A ∈ 𝒜.filter (fun A ↦ ¬ p A),
            (#(G.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ)
          ≤ ∑ _A ∈ 𝒜.filter (fun A ↦ ¬ p A), (c + η / 2) * (n₀.choose 2 : ℝ) :=
              Finset.sum_le_sum fun A hA ↦ le_of_not_ge (Finset.mem_filter.mp hA).2
        _ = (#(𝒜.filter fun A ↦ ¬ p A) : ℝ) * ((c + η / 2) * (n₀.choose 2 : ℝ)) := by simp
        _ ≤ (N.choose n₀ : ℝ) * ((c + η / 2) * (n₀.choose 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hbad_le (by positivity)
    exact add_le_add hub₁ hub₂
  have hn₀_choose_pos : (0 : ℝ) < (n₀.choose 2 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn₀2)
  have hmul_ineq :
      ((η / 2) * (N.choose n₀ : ℝ)) * (n₀.choose 2 : ℝ) ≤
        (#(𝒜.filter p) : ℝ) * (n₀.choose 2 : ℝ) := by linarith
  exact le_of_mul_le_mul_right hmul_ineq hn₀_choose_pos

/-- Union-bound lemma for `s`-subsets meeting a sparse graph `M`: if `M` has at most
`ε * |V|.choose 2` edges and `2 ≤ s`, then at most `ε * s.choose 2 * |V|.choose s` subsets
`U ∈ univ.powersetCard s` contain an edge of `M`. -/
private lemma card_powersetCard_has_edge_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V) [Fintype M.edgeSet] {s : ℕ} (hs2 : 2 ≤ s) {ε : ℝ}
    (hM : (#M.edgeFinset : ℝ) ≤ ε * ((Fintype.card V).choose 2 : ℝ)) :
    let ℬ : Finset (Finset V) := (Finset.univ : Finset V).powersetCard s
    (#(ℬ.filter fun U : Finset V ↦ ∃ e ∈ M.edgeFinset, e.toFinset ⊆ U) : ℝ) ≤
      ε * (s.choose 2 : ℝ) * ((Fintype.card V).choose s : ℝ) := by
  classical
  intro ℬ
  let N := Fintype.card V
  let ℬ_bad := ℬ.filter fun U : Finset V ↦ ∃ e ∈ M.edgeFinset, e.toFinset ⊆ U
  have hbad_sub : ℬ_bad ⊆ M.edgeFinset.biUnion fun e ↦ ℬ.filter fun U ↦ e.toFinset ⊆ U := by
    intro U hU
    obtain ⟨hU_mem, ⟨e, he, heU⟩⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hU_mem, heU⟩⟩
  have hbad_nat : #ℬ_bad ≤ #M.edgeFinset * (N - 2).choose (s - 2) := by
    calc #ℬ_bad
        ≤ #(M.edgeFinset.biUnion fun e ↦ ℬ.filter fun U ↦ e.toFinset ⊆ U) :=
            Finset.card_le_card hbad_sub
      _ ≤ ∑ e ∈ M.edgeFinset, #(ℬ.filter fun U ↦ e.toFinset ⊆ U) := Finset.card_biUnion_le
      _ = ∑ _e ∈ M.edgeFinset, (N - 2).choose (s - 2) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have hce := card_toFinset_of_mem_edgeFinset he
            simpa [ℬ, N, hce] using card_powersetCard_superset e.toFinset (m := s) (by omega)
      _ = #M.edgeFinset * (N - 2).choose (s - 2) := by simp
  have hchoose_2s : (N.choose s : ℝ) * (s.choose 2 : ℝ) =
      (N.choose 2 : ℝ) * ((N - 2).choose (s - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul hs2
  have hcast : (#ℬ_bad : ℝ) ≤ (#M.edgeFinset : ℝ) * ((N - 2).choose (s - 2) : ℝ) := by
    exact_mod_cast hbad_nat
  calc (#ℬ_bad : ℝ)
      ≤ (#M.edgeFinset : ℝ) * ((N - 2).choose (s - 2) : ℝ) := hcast
    _ ≤ (ε * (N.choose 2 : ℝ)) * ((N - 2).choose (s - 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _)
    _ = ε * ((N.choose 2 : ℝ) * ((N - 2).choose (s - 2) : ℝ)) := by ring
    _ = ε * (s.choose 2 : ℝ) * (N.choose s : ℝ) := by rw [← hchoose_2s]; ring

/-- **Coloured Erdős–Stone theorem on almost-complete graphs (disjoint-subgraph form).** For every
`k ≥ 2`, `t : ℕ`, and `δ > 0`, there exist `n₁ : ℕ` and `ε > 0` such that for any two disjoint
graphs `G_red` and `G_blue` on a finite vertex set `V` of size `n ≥ n₁`, if `H = G_red ⊔ G_blue`
has at least `(1 - ε) * n.choose 2` edges and `G_blue` has at least `(1 - 1 / (k - 1) + δ) * e(H)`
edges, then `(G_red, G_blue)` contains a blue blow-up of $K_k$ with monochromatic clique parts of
order `t`. -/
theorem colored_erdos_stone_almost_complete_disjoint {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∃ ε > 0, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G_red G_blue : SimpleGraph V) [DecidableRel G_red.Adj] [DecidableRel G_blue.Adj],
      Disjoint G_red G_blue →
      n₁ ≤ Fintype.card V →
      (1 - ε) * ((Fintype.card V).choose 2 : ℝ) ≤ (#(G_red ⊔ G_blue).edgeFinset : ℝ) →
      (1 - 1 / ((k : ℝ) - 1) + δ) * (#(G_red ⊔ G_blue).edgeFinset : ℝ) ≤
        (#G_blue.edgeFinset : ℝ) →
      ∃ P : Fin k → Finset V, IsBlueBlowUpMonoParts G_red G_blue k t P := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨0, 1 / 2, by positivity, fun {V} _ _ _ _ _ _ _ _ _ _ ↦ ⟨fun _ ↦ ∅, ?_⟩⟩
    exact isBlueBlowUpMonoParts_iff.mpr
      ⟨fun _ ↦ Finset.card_empty, fun _ _ _ ↦ disjoint_empty_left _,
        fun _ _ _ _ hu ↦ False.elim (Finset.notMem_empty _ hu), fun _ ↦ Or.inl (by simp)⟩
  let s : ℕ := k * t
  have hs2 : 2 ≤ s := by
    calc 2 = 2 * 1 := by ring
      _ ≤ k * t := Nat.mul_le_mul hk ht
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by positivity)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨n₀', hn₀'⟩ := colored_erdos_stone_compl hk t (show 0 < δ' / 4 by positivity)
  let n₀ : ℕ := max n₀' s
  have hn₀_ge_s : s ≤ n₀ := le_max_right _ _
  have hn₀_ge_two : 2 ≤ n₀ := hs2.trans hn₀_ge_s
  have hs_choose_pos : (0 : ℝ) < (s.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs2)
  have hn₀_choose_s_pos : (0 : ℝ) < (n₀.choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn₀_ge_s)
  let ε : ℝ := min (δ' / 4) ((δ' / 8) / ((s.choose 2 : ℝ) * (n₀.choose s : ℝ)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨n₀, ε, hε_pos, fun {V} _ _ G_red G_blue _ _ hdisj hn hH hblue ↦ ?_⟩
  classical
  let N : ℕ := Fintype.card V
  let H : SimpleGraph V := G_red ⊔ G_blue
  let G'_blue : SimpleGraph V := G_blue ⊔ Hᶜ
  let c : ℝ := 1 - 1 / ((k : ℝ) - 1)
  have hc_nonneg : 0 ≤ c := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hdiv : 1 / ((k : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    dsimp [c]; linarith
  have hc_le_one : c ≤ 1 := by
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    dsimp [c]; linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) - 1) by positivity]
  have hH_edges_eq : #(G_red ⊔ G_blue).edgeFinset = #H.edgeFinset :=
    congrArg Finset.card (edgeFinset_eq_of_eq rfl)
  have hG'_blue_edges : (c + δ' / 2) * (N.choose 2 : ℝ) ≤ (#G'_blue.edgeFinset : ℝ) := by
    have hmono_blue : (#G_blue.edgeFinset : ℝ) ≤ (#G'_blue.edgeFinset : ℝ) := by
      have hsub : G_blue.edgeFinset ⊆ G'_blue.edgeFinset := fun e he ↦
        mem_edgeFinset.mpr (edgeSet_mono (le_sup_left : G_blue ≤ G'_blue) (mem_edgeFinset.mp he))
      exact_mod_cast Finset.card_le_card hsub
    have hε_le : ε ≤ δ' / 4 := min_le_left _ _
    have hblue' : (c + δ') * (#H.edgeFinset : ℝ) ≤ (#G_blue.edgeFinset : ℝ) := by
      rw [← hH_edges_eq]
      exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hblue
    have hH' : (1 - ε) * (N.choose 2 : ℝ) ≤ (#H.edgeFinset : ℝ) := by
      rwa [← hH_edges_eq]
    have hcoef : c + δ' / 2 ≤ (c + δ') * (1 - ε) := by nlinarith
    have hprod_ge : (c + δ' / 2) * (N.choose 2 : ℝ) ≤
        (c + δ') * ((1 - ε) * (N.choose 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _)
    have hH_mul : (c + δ') * ((1 - ε) * (N.choose 2 : ℝ)) ≤ (c + δ') * (#H.edgeFinset : ℝ) :=
      mul_le_mul_of_nonneg_left hH' (by positivity)
    linarith
  let 𝒜 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard n₀
  let 𝒜_good : Finset (Finset V) := 𝒜.filter fun A : Finset V ↦
    (c + δ' / 4) * (n₀.choose 2 : ℝ) ≤ (#(G'_blue.edgeFinset.filter fun e ↦ e.toFinset ⊆ A) : ℝ)
  have h𝒜_good_card : (δ' / 4) * (N.choose n₀ : ℝ) ≤ (#𝒜_good : ℝ) := by
    have hd := card_dense_powersetCard_ge G'_blue hn₀_ge_two hc_nonneg
      (show 0 < δ' / 2 by positivity) hG'_blue_edges
    simpa [𝒜, 𝒜_good, N, show (δ' / 2) / 2 = δ' / 4 by ring] using hd
  let ℬ : Finset (Finset V) := (Finset.univ : Finset V).powersetCard s
  let ℬ_good : Finset (Finset V) := ℬ.filter fun U : Finset V ↦
    ∃ P : Fin k → Finset V,
      Finset.univ.biUnion P = U ∧ IsBlueBlowUpMonoParts G'_blueᶜ G'_blue k t P
  have h𝒜_sub_biUnion : 𝒜_good ⊆ ℬ_good.biUnion fun U ↦ 𝒜.filter fun A ↦ U ⊆ A := by
    intro A hA
    obtain ⟨hA_mem, hA_dense⟩ := Finset.mem_filter.mp hA
    have hA_card : #A = n₀ := (Finset.mem_powersetCard.mp hA_mem).2
    have hcard_coe : Fintype.card (A : Set V) = n₀ := (Fintype.card_coe A).trans hA_card
    have hn₀'_le : n₀' ≤ Fintype.card (A : Set V) := by
      rw [hcard_coe]
      exact le_max_left _ _
    have hA_dense' :
        (1 - 1 / ((k : ℝ) - 1) + δ' / 4) * ((Fintype.card (A : Set V)).choose 2 : ℝ) ≤
          (#(G'_blue.induce (A : Set V)).edgeFinset : ℝ) := by
      rw [card_edgeFinset_induce_eq_filter G'_blue A, hcard_coe]
      simpa [c] using hA_dense
    obtain ⟨P_A, hP_A⟩ := hn₀' (G'_blue.induce (A : Set V)) hn₀'_le hA_dense'
    rw [compl_induce_eq] at hP_A
    obtain ⟨hP'_A, hP'_sub⟩ := IsBlueBlowUpMonoParts.of_induce hP_A
    let P' : Fin k → Finset V := fun i ↦ (P_A i).map (Function.Embedding.subtype _)
    let U : Finset V := Finset.univ.biUnion P'
    refine Finset.mem_biUnion.mpr ⟨U, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP'_A.card_biUnion⟩,
        ⟨P', rfl, hP'_A⟩⟩,
      Finset.mem_filter.mpr ⟨hA_mem, Finset.biUnion_subset.mpr fun i _ ↦ hP'_sub i⟩⟩
  have h𝒜_le_ℬ_good : #𝒜_good ≤ #ℬ_good * (N - s).choose (n₀ - s) := by
    calc #𝒜_good
        ≤ #(ℬ_good.biUnion fun U ↦ 𝒜.filter fun A ↦ U ⊆ A) :=
            Finset.card_le_card h𝒜_sub_biUnion
      _ ≤ ∑ U ∈ ℬ_good, #(𝒜.filter fun A ↦ U ⊆ A) := Finset.card_biUnion_le
      _ = ∑ _U ∈ ℬ_good, (N - s).choose (n₀ - s) := by
            refine Finset.sum_congr rfl fun U hU ↦ ?_
            have hU_card : #U = s :=
              (Finset.mem_powersetCard.mp (Finset.mem_of_mem_filter U hU)).2
            simpa [𝒜, N, hU_card] using card_powersetCard_superset U (m := n₀) (by omega)
      _ = #ℬ_good * (N - s).choose (n₀ - s) := by simp
  have hℬ_good_lower :
      (δ' / 4) * (N.choose s : ℝ) ≤ (#ℬ_good : ℝ) * (n₀.choose s : ℝ) := by
    have hchoose_s : (N.choose n₀ : ℝ) * (n₀.choose s : ℝ) =
        (N.choose s : ℝ) * ((N - s).choose (n₀ - s) : ℝ) := by
      exact_mod_cast Nat.choose_mul hn₀_ge_s
    have hrem_pos : (0 : ℝ) < ((N - s).choose (n₀ - s) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega : n₀ - s ≤ N - s))
    have hle_real : (#𝒜_good : ℝ) ≤ (#ℬ_good : ℝ) * ((N - s).choose (n₀ - s) : ℝ) := by
      exact_mod_cast h𝒜_le_ℬ_good
    have hmul :
        ((δ' / 4) * (N.choose s : ℝ)) * ((N - s).choose (n₀ - s) : ℝ) ≤
          ((#ℬ_good : ℝ) * (n₀.choose s : ℝ)) * ((N - s).choose (n₀ - s) : ℝ) := by
      calc ((δ' / 4) * (N.choose s : ℝ)) * ((N - s).choose (n₀ - s) : ℝ)
          = (δ' / 4) * ((N.choose n₀ : ℝ) * (n₀.choose s : ℝ)) := by
              rw [hchoose_s]; ring
        _ ≤ (#𝒜_good : ℝ) * (n₀.choose s : ℝ) := by
              nlinarith [hn₀_choose_s_pos, h𝒜_good_card]
        _ ≤ ((#ℬ_good : ℝ) * ((N - s).choose (n₀ - s) : ℝ)) * (n₀.choose s : ℝ) :=
              mul_le_mul_of_nonneg_right hle_real hn₀_choose_s_pos.le
        _ = ((#ℬ_good : ℝ) * (n₀.choose s : ℝ)) * ((N - s).choose (n₀ - s) : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hrem_pos
  let ℬ_bad : Finset (Finset V) := ℬ.filter fun U : Finset V ↦
    ∃ e ∈ Hᶜ.edgeFinset, e.toFinset ⊆ U
  have hℬ_bad_upper :
      (#ℬ_bad : ℝ) * (n₀.choose s : ℝ) ≤ (δ' / 8) * (N.choose s : ℝ) := by
    have hHcompl_le : (#Hᶜ.edgeFinset : ℝ) ≤ ε * (N.choose 2 : ℝ) := by
      have htot : (#H.edgeFinset : ℝ) + (#Hᶜ.edgeFinset : ℝ) = (N.choose 2 : ℝ) := by
        exact_mod_cast card_edgeFinset_add_compl H
      have hH' : (1 - ε) * (N.choose 2 : ℝ) ≤ (#H.edgeFinset : ℝ) := by
        rwa [← hH_edges_eq]
      linarith
    have hbad_real : (#ℬ_bad : ℝ) ≤ ε * (s.choose 2 : ℝ) * (N.choose s : ℝ) :=
      card_powersetCard_has_edge_le Hᶜ hs2 hHcompl_le
    have hε_bound : ε * ((s.choose 2 : ℝ) * (n₀.choose s : ℝ)) ≤ δ' / 8 := by
      have hε_le : ε ≤ (δ' / 8) / ((s.choose 2 : ℝ) * (n₀.choose s : ℝ)) := min_le_right _ _
      have hpos : 0 < (s.choose 2 : ℝ) * (n₀.choose s : ℝ) := by positivity
      calc ε * ((s.choose 2 : ℝ) * (n₀.choose s : ℝ))
          ≤ ((δ' / 8) / ((s.choose 2 : ℝ) * (n₀.choose s : ℝ))) *
              ((s.choose 2 : ℝ) * (n₀.choose s : ℝ)) :=
                mul_le_mul_of_nonneg_right hε_le hpos.le
        _ = δ' / 8 := div_mul_cancel₀ _ hpos.ne'
    calc (#ℬ_bad : ℝ) * (n₀.choose s : ℝ)
        ≤ (ε * (s.choose 2 : ℝ) * (N.choose s : ℝ)) * (n₀.choose s : ℝ) :=
            mul_le_mul_of_nonneg_right hbad_real hn₀_choose_s_pos.le
      _ = (ε * ((s.choose 2 : ℝ) * (n₀.choose s : ℝ))) * (N.choose s : ℝ) := by ring
      _ ≤ (δ' / 8) * (N.choose s : ℝ) :=
            mul_le_mul_of_nonneg_right hε_bound (Nat.cast_nonneg _)
  have hN_choose_s_pos : (0 : ℝ) < (N.choose s : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (hn₀_ge_s.trans hn))
  have hlt_cards : #ℬ_bad < #ℬ_good := by
    have hprod_pos : (0 : ℝ) < (δ' / 8) * (N.choose s : ℝ) := by positivity
    have hlt_real : (#ℬ_bad : ℝ) * (n₀.choose s : ℝ) < (#ℬ_good : ℝ) * (n₀.choose s : ℝ) := by
      linarith
    have hlt_cast : (#ℬ_bad : ℝ) < (#ℬ_good : ℝ) :=
      lt_of_mul_lt_mul_right hlt_real hn₀_choose_s_pos.le
    exact_mod_cast hlt_cast
  obtain ⟨U, hU_good, hU_not_bad⟩ :=
    Finset.not_subset.mp fun hsub ↦ (Finset.card_le_card hsub).not_gt hlt_cards
  obtain ⟨hU_mem, ⟨P, rfl, hP'⟩⟩ := Finset.mem_filter.mp hU_good
  have hno_missing : ∀ u ∈ Finset.univ.biUnion P, ∀ v ∈ Finset.univ.biUnion P, ¬ Hᶜ.Adj u v := by
    intro u hu v hv hadj
    apply hU_not_bad
    refine Finset.mem_filter.mpr ⟨hU_mem, ⟨s(u, v), mem_edgeFinset.mpr hadj, fun z hz ↦ ?_⟩⟩
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hz) with rfl | rfl
    exacts [hu, hv]
  have hG'_compl : G'_blueᶜ = G_red := compl_sup_compl_sup_of_disjoint hdisj
  obtain ⟨hP_card, hP_disj, hP_cross, hP_mono⟩ := isBlueBlowUpMonoParts_iff.mp hP'
  refine ⟨P, isBlueBlowUpMonoParts_iff.mpr ⟨hP_card, hP_disj, ?_, ?_⟩⟩
  · intro i j hij u hu v hv
    have huU : u ∈ Finset.univ.biUnion P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩
    have hvU : v ∈ Finset.univ.biUnion P := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩
    rcases hP_cross i j hij u hu v hv with hblue_uv | hmiss_uv
    · exact hblue_uv
    · exact (hno_missing u huU v hvU hmiss_uv).elim
  · intro i
    rcases hP_mono i with hred_i | hblue_i
    · exact Or.inl (hG'_compl ▸ hred_i)
    · right
      intro u hu v hv huv
      have huU : u ∈ Finset.univ.biUnion P :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hu⟩
      have hvU : v ∈ Finset.univ.biUnion P :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hv⟩
      rcases hblue_i hu hv huv with hblue_uv | hmiss_uv
      · exact hblue_uv
      · exact (hno_missing u huU v hvU hmiss_uv).elim

/-- **Coloured Erdős–Stone theorem on almost-complete graphs (`EdgeLabeling` form).** For every
`k ≥ 2`, `t : ℕ`, and `δ > 0`, there exist `n₁ : ℕ` and `ε > 0` such that for every finite graph
`H` on `n ≥ n₁` vertices with at least `(1 - ε) * n.choose 2` edges and every two-colouring
`C : H.EdgeLabeling (Fin 2)` (colour `0` red, colour `1` blue) whose blue graph `C.labelGraph 1`
has at least `(1 - 1 / (k - 1) + δ) * #H.edgeFinset` edges, `(C.labelGraph 0, C.labelGraph 1)`
contains a blue blow-up of $K_k$ with monochromatic clique parts of order `t`. -/
theorem colored_erdos_stone_almost_complete {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∃ ε > 0, ∀ {V : Type*} [Fintype V]
      (H : SimpleGraph V) [DecidableRel H.Adj],
      n₁ ≤ Fintype.card V →
      (1 - ε) * ((Fintype.card V).choose 2 : ℝ) ≤ (#H.edgeFinset : ℝ) →
      ∀ (C : H.EdgeLabeling (Fin 2)),
        (1 - 1 / ((k : ℝ) - 1) + δ) * (#H.edgeFinset : ℝ) ≤
          (#(C.labelGraph 1).edgeFinset : ℝ) →
        ∃ P : Fin k → Finset V,
          IsBlueBlowUpMonoParts (C.labelGraph 0) (C.labelGraph 1) k t P := by
  obtain ⟨n₁, ε, hε, hn₁⟩ := colored_erdos_stone_almost_complete_disjoint hk t hδ
  refine ⟨n₁, ε, hε, fun {V} _ H _ hn hH C hblue ↦ ?_⟩
  classical
  have hdisj : Disjoint (C.labelGraph 0) (C.labelGraph 1) :=
    EdgeLabeling.pairwise_disjoint_labelGraph (by decide : (0 : Fin 2) ≠ 1)
  have hsup : C.labelGraph 0 ⊔ C.labelGraph 1 = H := by
    ext u v
    simp only [sup_adj, EdgeLabeling.labelGraph_adj]
    refine ⟨fun h ↦ h.elim Exists.fst Exists.fst, fun hadj ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨C ⟨s(u, v), hadj⟩, rfl⟩ with h0 | h1
    exacts [Or.inl ⟨hadj, h0⟩, Or.inr ⟨hadj, h1⟩]
  have hedge_eq : #(C.labelGraph 0 ⊔ C.labelGraph 1).edgeFinset = #H.edgeFinset :=
    congrArg Finset.card (edgeFinset_eq_of_eq hsup)
  exact hn₁ (C.labelGraph 0) (C.labelGraph 1) hdisj hn
    (hedge_eq.symm ▸ hH) (hedge_eq.symm ▸ hblue)

/-- **Coloured Erdős–Stone corollary from missing-edge and blue-edge bounds.** For every `k ≥ 2`,
`t : ℕ`, and `δ > 0`, there exist `n₁ : ℕ` and `ε > 0` such that if `G_red` and `G_blue` are
disjoint graphs on a finite vertex set `S` of size `s ≥ n₁` with at most `ε * s.choose 2` uncoloured
edges `#(G_red ⊔ G_blue)ᶜ.edgeFinset` and at least `(1 - 1 / (k - 1) + δ) * s.choose 2` blue edges,
then `(G_red, G_blue)` contains a blue blow-up of $K_k$ with monochromatic clique parts of order
`t`. -/
theorem colored_erdos_stone_of_blue_edges_and_missing {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∃ ε > 0, ∀ {S : Type*} [Fintype S] [DecidableEq S]
      (G_red G_blue : SimpleGraph S) [DecidableRel G_red.Adj] [DecidableRel G_blue.Adj],
      Disjoint G_red G_blue →
      n₁ ≤ Fintype.card S →
      (#(G_red ⊔ G_blue)ᶜ.edgeFinset : ℝ) ≤ ε * ((Fintype.card S).choose 2 : ℝ) →
      (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S).choose 2 : ℝ) ≤
        (#G_blue.edgeFinset : ℝ) →
      ∃ P : Fin k → Finset S, IsBlueBlowUpMonoParts G_red G_blue k t P := by
  obtain ⟨n₁, ε, hε, hn₁⟩ := colored_erdos_stone_almost_complete_disjoint hk t hδ
  refine ⟨n₁, ε, hε, fun {S} _ _ G_red G_blue _ _ hdisj hn hmiss hblue ↦ ?_⟩
  classical
  have htot : (#(G_red ⊔ G_blue).edgeFinset : ℝ) + (#(G_red ⊔ G_blue)ᶜ.edgeFinset : ℝ) =
      ((Fintype.card S).choose 2 : ℝ) := by
    exact_mod_cast card_edgeFinset_add_compl (G_red ⊔ G_blue)
  have hH_ge : (1 - ε) * ((Fintype.card S).choose 2 : ℝ) ≤
      (#(G_red ⊔ G_blue).edgeFinset : ℝ) := by linarith
  have hH_le : (#(G_red ⊔ G_blue).edgeFinset : ℝ) ≤ ((Fintype.card S).choose 2 : ℝ) := by
    linarith [show (0 : ℝ) ≤ (#(G_red ⊔ G_blue)ᶜ.edgeFinset : ℝ) by positivity]
  have hcoef_nonneg : 0 ≤ 1 - 1 / ((k : ℝ) - 1) + δ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hdiv : 1 / ((k : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
    linarith
  have hblue_H :
      (1 - 1 / ((k : ℝ) - 1) + δ) * (#(G_red ⊔ G_blue).edgeFinset : ℝ) ≤
        (#G_blue.edgeFinset : ℝ) :=
    (mul_le_mul_of_nonneg_left hH_le hcoef_nonneg).trans hblue
  exact hn₁ G_red G_blue hdisj hn hH_ge hblue_H

/-- **Coloured Erdős–Stone corollary from missing-edge and vertexwise blue-degree bounds.** For
every `k ≥ 2`, `t : ℕ`, and `δ > 0`, there exist `n₁ : ℕ` and `ε > 0` such that if `G_red` and
`G_blue` are disjoint graphs on a finite vertex set `S` of size `s ≥ n₁` with at most
`ε * s.choose 2` uncoloured edges `#(G_red ⊔ G_blue)ᶜ.edgeFinset` and every vertex `v : S` has blue
degree at least `(1 - 1 / (k - 1) + δ) * (s - 1)`, then `(G_red, G_blue)` contains a blue blow-up
of $K_k$ with monochromatic clique parts of order `t`. -/
theorem colored_erdos_stone_of_blue_degree_and_missing {k : ℕ} (hk : 2 ≤ k) (t : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∃ ε > 0, ∀ {S : Type*} [Fintype S] [DecidableEq S]
      (G_red G_blue : SimpleGraph S) [DecidableRel G_red.Adj] [DecidableRel G_blue.Adj],
      Disjoint G_red G_blue →
      n₁ ≤ Fintype.card S →
      (#(G_red ⊔ G_blue)ᶜ.edgeFinset : ℝ) ≤ ε * ((Fintype.card S).choose 2 : ℝ) →
      (∀ v : S, (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S : ℝ) - 1) ≤
        (G_blue.degree v : ℝ)) →
      ∃ P : Fin k → Finset S, IsBlueBlowUpMonoParts G_red G_blue k t P := by
  obtain ⟨n₁, ε, hε, hn₁⟩ := colored_erdos_stone_of_blue_edges_and_missing hk t hδ
  refine ⟨max n₁ 1, ε, hε, fun {S} _ _ G_red G_blue _ _ hdisj hn hmiss hdeg ↦ ?_⟩
  have hn₁_le : n₁ ≤ Fintype.card S := (le_max_left _ _).trans hn
  have h1_le : 1 ≤ Fintype.card S := (le_max_right _ _).trans hn
  have hhand : ∑ v : S, (G_blue.degree v : ℝ) = 2 * (#G_blue.edgeFinset : ℝ) := by
    exact_mod_cast G_blue.sum_degrees_eq_twice_card_edges
  have hsum_ge :
      (Fintype.card S : ℝ) * ((1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S : ℝ) - 1)) ≤
        ∑ v : S, (G_blue.degree v : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦
      hdeg v
  have hch := two_mul_choose_two_cast h1_le
  have htwice :
      2 * ((1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S).choose 2 : ℝ)) ≤
        2 * (#G_blue.edgeFinset : ℝ) := by
    calc 2 * ((1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S).choose 2 : ℝ))
        = (1 - 1 / ((k : ℝ) - 1) + δ) * (2 * ((Fintype.card S).choose 2 : ℝ)) := by ring
      _ = (Fintype.card S : ℝ) * ((1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S : ℝ) - 1)) := by
            rw [hch]; ring
      _ ≤ 2 * (#G_blue.edgeFinset : ℝ) := hsum_ge.trans_eq hhand
  have hblue :
      (1 - 1 / ((k : ℝ) - 1) + δ) * ((Fintype.card S).choose 2 : ℝ) ≤
        (#G_blue.edgeFinset : ℝ) := by linarith
  exact hn₁ G_red G_blue hdisj hn₁_le hmiss hblue

end AlmostCompleteColoredErdosStone

/-! ### 4. Turán-Graph Sharpness Witnesses at `δ = 0` -/

section Sharpness

/-- **Turán obstruction to blue blow-ups.** For every `k ≥ 2`, `t ≥ 1`, `n : ℕ`, and red graph
`G_red`, the `(k - 1)`-partite Turán graph `turanGraph n (k - 1)` admits no family `P` satisfying
`IsBlueBlowUpMonoParts G_red (turanGraph n (k - 1)) k t P`. -/
theorem not_exists_isBlueBlowUpMonoParts_turanGraph {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    (n : ℕ) (G_red : SimpleGraph (Fin n)) :
    ¬ ∃ P : Fin k → Finset (Fin n),
        IsBlueBlowUpMonoParts G_red (turanGraph n (k - 1)) k t P := by
  rintro ⟨P, hP⟩
  obtain ⟨hcard, _, hcross, _⟩ := isBlueBlowUpMonoParts_iff.mp hP
  have hne : ∀ i : Fin k, ∃ v : Fin n, v ∈ P i := fun i ↦
    Finset.card_pos.mp (by rw [hcard i]; exact ht)
  choose f hf using hne
  have hcopy : completeEquipartiteGraph k 1 ⊑ turanGraph n (k - 1) := by
    refine ⟨⟨⟨fun x ↦ f x.1, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
    · exact hcross x.1 y.1 (completeEquipartiteGraph_adj.mp hxy) (f x.1) (hf x.1) (f y.1) (hf y.1)
    · have hi : x.1 = y.1 := by
        by_contra hne_i
        exact (turanGraph n (k - 1)).ne_of_adj
          (hcross x.1 y.1 hne_i (f x.1) (hf x.1) (f y.1) (hf y.1)) hxy
      exact Prod.ext hi (Subsingleton.elim x.2 y.2)
  exact not_completeEquipartiteGraph_isContained_turanGraph hk (le_refl 1) n hcopy

/-- **Sharpness of `0 < δ` in `colored_erdos_stone_compl` and `colored_erdos_stone_complete`.**
For every `k ≥ 2`, `t ≥ 1`, and threshold `n₀ : ℕ`, there exists `N ≥ n₀` such that the Turán graph
`G_blue = turanGraph N (k - 1)` on `Fin N` has at least `(1 - 1 / (k - 1)) * N.choose 2` edges
(meeting the threshold at `δ = 0`), yet `(G_blueᶜ, G_blue)` contains no blue blow-up of $K_k$ with
monochromatic parts of order `t`. -/
theorem colored_erdos_stone_compl_sharp_zero {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (n₀ : ℕ) :
    ∃ N : ℕ, n₀ ≤ N ∧
      (1 - 1 / ((k : ℝ) - 1)) * (N.choose 2 : ℝ) ≤
        (#(turanGraph N (k - 1)).edgeFinset : ℝ) ∧
      ¬ ∃ P : Fin k → Finset (Fin N),
          IsBlueBlowUpMonoParts (turanGraph N (k - 1))ᶜ (turanGraph N (k - 1)) k t P := by
  let r : ℕ := k - 1
  have hr : 1 ≤ r := by omega
  let N : ℕ := r * n₀
  have hN_ge : n₀ ≤ N := by
    calc n₀ = 1 * n₀ := (one_mul n₀).symm
      _ ≤ r * n₀ := Nat.mul_le_mul_right n₀ hr
  refine ⟨N, hN_ge, ?_, not_exists_isBlueBlowUpMonoParts_turanGraph hk ht N _⟩
  have hiso : completeEquipartiteGraph r n₀ ≃g turanGraph N r :=
    completeEquipartiteGraph.turanGraph
  have hedges_nat : #(turanGraph N r).edgeFinset = r.choose 2 * n₀ ^ 2 := by
    rw [← hiso.card_edgeFinset_eq, card_edgeFinset_completeEquipartiteGraph]
  have hr_cast : (r : ℝ) = (k : ℝ) - 1 := by
    dsimp [r]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hedges_real :
      (#(turanGraph N r).edgeFinset : ℝ) = (1 - 1 / (r : ℝ)) * ((N : ℝ) ^ 2 / 2) := by
    have h1 : (2 : ℝ) * (#(turanGraph N r).edgeFinset : ℝ) =
        (2 * (r.choose 2 : ℝ)) * (n₀ : ℝ) ^ 2 := by
      rw [hedges_nat]
      push_cast
      ring
    rw [two_mul_choose_two_cast hr] at h1
    have hN_cast : (N : ℝ) = (r : ℝ) * (n₀ : ℝ) := by dsimp [N]; push_cast; ring
    have hmul : 2 * (r : ℝ) * (#(turanGraph N r).edgeFinset : ℝ) =
        ((r : ℝ) - 1) * (N : ℝ) ^ 2 := by
      calc 2 * (r : ℝ) * (#(turanGraph N r).edgeFinset : ℝ)
          = (r : ℝ) * ((2 : ℝ) * (#(turanGraph N r).edgeFinset : ℝ)) := by ring
        _ = ((r : ℝ) - 1) * ((r : ℝ) * (n₀ : ℝ)) ^ 2 := by rw [h1]; ring
        _ = ((r : ℝ) - 1) * (N : ℝ) ^ 2 := by rw [← hN_cast]
    field_simp [hr_pos.ne']
    linarith
  have hcoef_nonneg : 0 ≤ 1 - 1 / ((k : ℝ) - 1) := by
    rw [← hr_cast]
    have hdiv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le
    linarith
  calc (1 - 1 / ((k : ℝ) - 1)) * (N.choose 2 : ℝ)
      ≤ (1 - 1 / ((k : ℝ) - 1)) * ((N : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (choose_two_cast_le_sq_div_two N) hcoef_nonneg
    _ = (#(turanGraph N r).edgeFinset : ℝ) := by rw [← hr_cast, hedges_real]

end Sharpness

end Papers.arxiv_1808_03157
