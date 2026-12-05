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

public import Papers.arxiv_1808_04553.DegreeEigenBounds
public import Papers.arxiv_1808_04553.SimpleGraphBridge

/-!
# Weighted Hypergraph Zhu Bounds and Simple-Graph Specialization

This module formalizes the repaired weighted-clique hypergraph Zhu lemma and theorem, together
with their specialization to simple graphs (`Theorem 2.6` and `Lemma 2.7`) from Section 2
(lines 198–242) of Guha and Dukkipati (`arXiv:1808.04553v1`).

## Main declarations

- **Repaired weighted hypergraph Zhu bounds**:
  `exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu`,
  `cliqueLapMaxEigenvalue_le_weighted_zhu`, `cliqueLapMaxEigenvalue_le_weighted_zhu_lapDeg`,
  `weighted_zhu_lapDeg_term_le_max_adj_cliqueLapDeg_add`,
  `weighted_zhu_lapDeg_le_max_adj_cliqueLapDeg_add`.
- **Simple-graph Zhu lemma & theorem (`Theorem 2.6`, `Lemma 2.7`)**:
  `simpleGraph_toHypergraph_primalGraph`, `simpleGraph_toHypergraph_weighted_zhu_eq`,
  `simpleGraph_exists_adj_maxLapEigenvalue_le_zhu`, `simpleGraph_maxLapEigenvalue_le_zhu`,
  `simpleGraphAvgNeighborDegree`, `simpleGraphAvgNeighborDegree_def`,
  `simpleGraph_maxLapEigenvalue_le_zhu_degree`, `simpleGraph_zhu_degree_le_max_adj_degree_add`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 2:
  - Theorem 2.6 (lines 198–202): `simpleGraphAvgNeighborDegree`,
    `simpleGraph_maxLapEigenvalue_le_zhu_degree`, `simpleGraph_zhu_degree_le_max_adj_degree_add`.
  - Lemma 2.7 (lines 207–212): `simpleGraph_maxLapEigenvalue_le_zhu`,
    `simpleGraph_exists_adj_maxLapEigenvalue_le_zhu`.
  - Theorem 2.8 (repaired weighted form, lines 216–242): `cliqueLapMaxEigenvalue_le_weighted_zhu`,
    `cliqueLapMaxEigenvalue_le_weighted_zhu_lapDeg`,
    `weighted_zhu_lapDeg_le_max_adj_cliqueLapDeg_add`.

## Formalization notes

- **Weighted-clique Zhu repair**: replacing the primal-graph degree and unit edge-weight proof
  substitutions in Theorem 2.8 with the exact weighted clique adjacency entries `cliqueAdjMatrix`
  and Laplacian degrees `cliqueLapDeg` yields sharp bounds that strictly improve `max_{i ~ j}
  (δ_i + δ_j)` and reduce directly to Lemma 2.7 and Theorem 2.6 on simple graphs; counterexamples
  to the unadjusted claims are formalized in `Papers.arxiv_1808_04553.ZhuCounterexamples` (see
  `README.md`, `## Formalization Notes`).
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

private lemma bddAbove_pair_image {α : Type*} [Finite α] (P : α → α → Prop) (g : α → α → ℝ) :
    BddAbove {r : ℝ | ∃ i j : α, P i j ∧ r = g i j} := by
  refine BddAbove.mono (t := (fun p : α × α ↦ g p.1 p.2) '' Set.univ) ?_
    (Set.finite_univ.image _).bddAbove
  rintro r ⟨i, j, -, rfl⟩
  exact ⟨(i, j), Set.mem_univ _, rfl⟩

/-! ### 1. Repaired Weighted Hypergraph Zhu Lemma and Theorem -/

section WeightedZhu

variable {V : Type*} [Fintype V]

private lemma exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu_of_pos
    [DecidableEq V] (H : Hypergraph V) (hpos : 0 < cliqueLapMaxEigenvalue H)
    (f : V → V → ℝ) (hf_pos : ∀ i j, H.primalGraph.Adj i j → 0 < f i j) :
    ∃ i j : V, H.primalGraph.Adj i j ∧ cliqueLapMaxEigenvalue H ≤
      (∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f i l +
         ∑ l : V, (cliqueAdjMatrix H ℝ j l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f j l) / f i j := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    rw [cliqueLapMaxEigenvalue_def, dite_eq_right (by simp [Fintype.card_eq_zero])] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_cliqueLapMaxEigenvalue H
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hdiff_ne : ∃ p : V × V, H.primalGraph.Adj p.1 p.2 ∧ x p.1 ≠ x p.2 := by
    by_contra! hall
    have hL0 : cliqueLapMatrix H ℝ *ᵥ x = 0 := by
      ext v
      rw [cliqueLapMatrix_mulVec_apply, Pi.zero_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hA : cliqueAdjMatrix H ℝ v u = 0
      · simp [hA]
      · have hadj : H.primalGraph.Adj v u := (cliqueAdjMatrix_pos_iff_primalGraph_adj H v u).mp
          (lt_of_le_of_ne (cliqueAdjMatrix_nonneg H v u) (Ne.symm hA))
        rw [hall (v, u) hadj, sub_self, mul_zero]
    rw [heig] at hL0
    exact hx0 ((smul_eq_zero.mp hL0).resolve_left hpos.ne')
  let E_ord : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ H.primalGraph.Adj p.1 p.2
  obtain ⟨p₀, hp₀, hp₀_ne⟩ := hdiff_ne
  have hp₀E : p₀ ∈ E_ord := Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀⟩
  obtain ⟨⟨i, j⟩, hijE, hij_max⟩ :=
    Finset.exists_max_image E_ord (fun p ↦ |x p.1 - x p.2| / f p.1 p.2) ⟨p₀, hp₀E⟩
  have hij_adj : H.primalGraph.Adj i j := (Finset.mem_filter.mp hijE).2
  have hfij_pos : 0 < f i j := hf_pos i j hij_adj
  set M : ℝ := |x i - x j| / f i j
  have hM_pos : 0 < M :=
    (div_pos (abs_pos.mpr (sub_ne_zero.mpr hp₀_ne)) (hf_pos p₀.1 p₀.2 hp₀)).trans_le
      (hij_max p₀ hp₀E)
  have hxdiff_eq : |x i - x j| = M * f i j := by dsimp [M]; field_simp [hfij_pos.ne']
  have hxdiff_pos : 0 < |x i - x j| := hxdiff_eq ▸ mul_pos hM_pos hfij_pos
  have hbound : ∀ u v : V, H.primalGraph.Adj u v → |x u - x v| ≤ M * f u v := fun u v huv ↦
    (div_le_iff₀ (hf_pos u v huv)).mp
      (hij_max (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩))
  let c : V → ℝ := fun l ↦ min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)
  have hc_nn : ∀ l : V, 0 ≤ c l := fun l ↦
    le_min (cliqueAdjMatrix_nonneg H i l) (cliqueAdjMatrix_nonneg H j l)
  have hsplit : cliqueLapMaxEigenvalue H * (x i - x j) =
      (∑ l : V, c l) * (x i - x j) +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * (x i - x l)) +
        ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * (x l - x j) := by
    have hLi : (cliqueLapMatrix H ℝ *ᵥ x) i = cliqueLapMaxEigenvalue H * x i := by simp [heig]
    have hLj : (cliqueLapMatrix H ℝ *ᵥ x) j = cliqueLapMaxEigenvalue H * x j := by simp [heig]
    have hdiff : cliqueLapMaxEigenvalue H * (x i - x j) =
        (cliqueLapMatrix H ℝ *ᵥ x) i - (cliqueLapMatrix H ℝ *ᵥ x) j := by rw [hLi, hLj]; ring
    rw [hdiff, cliqueLapMatrix_mulVec_apply, cliqueLapMatrix_mulVec_apply,
      ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm_i : ∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * |x i - x l| ≤
      M * ∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * f i l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hA : cliqueAdjMatrix H ℝ i l = 0
    · have hc0 : c l = 0 := le_antisymm ((min_le_left _ _).trans_eq hA) (hc_nn l)
      simp [hA, hc0]
    · have hadj : H.primalGraph.Adj i l := (cliqueAdjMatrix_pos_iff_primalGraph_adj H i l).mp
        (lt_of_le_of_ne (cliqueAdjMatrix_nonneg H i l) (Ne.symm hA))
      have hsub : 0 ≤ cliqueAdjMatrix H ℝ i l - c l :=
        sub_nonneg.mpr (min_le_left (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l))
      exact (mul_le_mul_of_nonneg_left (hbound i l hadj) hsub).trans_eq (by ring)
  have hterm_j : ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * |x l - x j| ≤
      M * ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * f j l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hA : cliqueAdjMatrix H ℝ j l = 0
    · have hc0 : c l = 0 := le_antisymm ((min_le_right _ _).trans_eq hA) (hc_nn l)
      simp [hA, hc0]
    · have hadj : H.primalGraph.Adj j l := (cliqueAdjMatrix_pos_iff_primalGraph_adj H j l).mp
        (lt_of_le_of_ne (cliqueAdjMatrix_nonneg H j l) (Ne.symm hA))
      have hsub : 0 ≤ cliqueAdjMatrix H ℝ j l - c l :=
        sub_nonneg.mpr (min_le_right (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l))
      rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_left (hbound j l hadj) hsub).trans_eq (by ring)
  have htri : cliqueLapMaxEigenvalue H * |x i - x j| ≤
      (∑ l : V, c l) * |x i - x j| +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * |x i - x l|) +
        ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * |x l - x j| := by
    calc cliqueLapMaxEigenvalue H * |x i - x j|
        = |((∑ l : V, c l) * (x i - x j) +
            ∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * (x i - x l)) +
            ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * (x l - x j)| := by
          rw [← hsplit, abs_mul, abs_of_pos hpos]
      _ ≤ |(∑ l : V, c l) * (x i - x j) +
            ∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * (x i - x l)| +
            |∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * (x l - x j)| := abs_add_le _ _
      _ ≤ |(∑ l : V, c l) * (x i - x j)| +
            |∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * (x i - x l)| +
            |∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * (x l - x j)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (∑ l : V, c l) * |x i - x j| +
            (∑ l : V, |(cliqueAdjMatrix H ℝ i l - c l) * (x i - x l)|) +
            ∑ l : V, |(cliqueAdjMatrix H ℝ j l - c l) * (x l - x j)| := by
          rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ hc_nn l)]
          gcongr <;> exact Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
          have h1 : ∑ l : V, |(cliqueAdjMatrix H ℝ i l - c l) * (x i - x l)| =
              ∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * |x i - x l| :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
          have h2 : ∑ l : V, |(cliqueAdjMatrix H ℝ j l - c l) * (x l - x j)| =
              ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * |x l - x j| :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
          rw [h1, h2]
  have hsum_eq : (∑ l : V, c l) * |x i - x j| +
      M * (∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * f i l) +
      M * (∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * f j l) =
      ((∑ l : V, c l) +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l - c l) * f i l +
         ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) * f j l) / f i j) * |x i - x j| := by
    rw [hxdiff_eq]; field_simp [hfij_pos.ne']; ring
  exact ⟨i, j, hij_adj, le_of_mul_le_mul_right (by linarith) hxdiff_pos⟩

/-- Existential form of the repaired weighted Zhu bound when `H.primalGraph` has an edge. -/
theorem exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu [DecidableEq V]
    (H : Hypergraph V) (hadj : ∃ i j : V, H.primalGraph.Adj i j) (f : V → V → ℝ)
    (hf_nn : ∀ i j, 0 ≤ f i j) (hf_pos : ∀ i j, H.primalGraph.Adj i j → 0 < f i j) :
    ∃ i j : V, H.primalGraph.Adj i j ∧ cliqueLapMaxEigenvalue H ≤
      (∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f i l +
         ∑ l : V, (cliqueAdjMatrix H ℝ j l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f j l) / f i j := by
  rcases eq_or_lt_of_le (cliqueLapMaxEigenvalue_nonneg H) with h0 | hpos
  · obtain ⟨i, j, hij⟩ := hadj
    refine ⟨i, j, hij, ?_⟩
    rw [← h0]
    exact add_nonneg (Finset.sum_nonneg (s := Finset.univ) fun l _ ↦
        le_min (cliqueAdjMatrix_nonneg H i l) (cliqueAdjMatrix_nonneg H j l))
      (div_nonneg (add_nonneg
        (Finset.sum_nonneg (s := Finset.univ) fun l _ ↦
          mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (hf_nn i l))
        (Finset.sum_nonneg (s := Finset.univ) fun l _ ↦
          mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (hf_nn j l)))
        (hf_pos i j hij).le)
  · exact exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu_of_pos H hpos f hf_pos

/-- **Repaired weighted Zhu lemma** for arbitrary hypergraphs `H`. -/
theorem cliqueLapMaxEigenvalue_le_weighted_zhu [DecidableEq V] (H : Hypergraph V)
    (f : V → V → ℝ) (hf_nn : ∀ i j, 0 ≤ f i j)
    (hf_pos : ∀ i j, H.primalGraph.Adj i j → 0 < f i j) :
    cliqueLapMaxEigenvalue H ≤ sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = (∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f i l +
         ∑ l : V, (cliqueAdjMatrix H ℝ j l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f j l) / f i j} := by
  set S := {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
    r = (∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) +
      (∑ l : V, (cliqueAdjMatrix H ℝ i l -
          min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f i l +
       ∑ l : V, (cliqueAdjMatrix H ℝ j l -
          min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f j l) / f i j}
  have hbdd : BddAbove S := bddAbove_pair_image _ _
  rcases S.eq_empty_or_nonempty with hemp | ⟨r, hr⟩
  · have hno : ¬ ∃ i j : V, H.primalGraph.Adj i j := fun ⟨i, j, hij⟩ ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp) _ ⟨i, j, hij, rfl⟩
    rcases eq_or_lt_of_le (cliqueLapMaxEigenvalue_nonneg H) with h0 | hpos
    · simp [hemp, ← h0]
    · obtain ⟨i, j, hij, -⟩ :=
        exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu_of_pos H hpos f hf_pos
      exact absurd ⟨i, j, hij⟩ hno
  · obtain ⟨i₀, j₀, hij₀, -⟩ := hr
    obtain ⟨i, j, hij, hle⟩ :=
      exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu H ⟨i₀, j₀, hij₀⟩ f hf_nn
        hf_pos
    exact hle.trans (le_csSup hbdd ⟨i, j, hij, rfl⟩)

private lemma weighted_zhu_lapDeg_term_eq (H : Hypergraph V) {i j : V}
    (hij : H.primalGraph.Adj i j) :
    (∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) +
      (∑ l : V, (cliqueAdjMatrix H ℝ i l -
          min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) *
          (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ l) +
       ∑ l : V, (cliqueAdjMatrix H ℝ j l -
          min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) *
          (cliqueLapDeg H ℝ j + cliqueLapDeg H ℝ l)) /
        (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j) =
      ((cliqueLapDeg H ℝ i) ^ 2 +
        ∑ l : V, cliqueAdjMatrix H ℝ i l * cliqueLapDeg H ℝ l +
        (cliqueLapDeg H ℝ j) ^ 2 +
        ∑ l : V, cliqueAdjMatrix H ℝ j l * cliqueLapDeg H ℝ l -
        2 * ∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l) *
          cliqueLapDeg H ℝ l) /
        (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j) := by
  have hden : cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j ≠ 0 :=
    (add_pos ((cliqueLapDeg_pos_iff H i).mpr ⟨j, hij⟩)
      ((cliqueLapDeg_pos_iff H j).mpr ⟨i, hij.symm⟩)).ne'
  set c : V → ℝ := fun l ↦ min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)
  have hterm : ∀ k : V, ∑ l : V, (cliqueAdjMatrix H ℝ k l - c l) *
      (cliqueLapDeg H ℝ k + cliqueLapDeg H ℝ l) =
      (cliqueLapDeg H ℝ k) ^ 2 + ∑ l : V, cliqueAdjMatrix H ℝ k l * cliqueLapDeg H ℝ l -
        (∑ l : V, c l) * cliqueLapDeg H ℝ k - ∑ l : V, c l * cliqueLapDeg H ℝ l := by
    intro k
    have hexp : ∑ l : V, (cliqueAdjMatrix H ℝ k l - c l) *
        (cliqueLapDeg H ℝ k + cliqueLapDeg H ℝ l) =
        ∑ l : V, ((cliqueAdjMatrix H ℝ k l * cliqueLapDeg H ℝ k +
            cliqueAdjMatrix H ℝ k l * cliqueLapDeg H ℝ l) -
          (c l * cliqueLapDeg H ℝ k + c l * cliqueLapDeg H ℝ l)) :=
      Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← cliqueLapDeg_def H ℝ k, sq]
    ring
  field_simp [hden]
  rw [mul_add, hterm i, hterm j]
  dsimp [c]
  ring

/-- **Repaired weighted hypergraph Zhu theorem** taking `f i j = δ_i + δ_j`. -/
theorem cliqueLapMaxEigenvalue_le_weighted_zhu_lapDeg [DecidableEq V] (H : Hypergraph V) :
    cliqueLapMaxEigenvalue H ≤ sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = ((cliqueLapDeg H ℝ i) ^ 2 +
        ∑ l : V, cliqueAdjMatrix H ℝ i l * cliqueLapDeg H ℝ l +
        (cliqueLapDeg H ℝ j) ^ 2 +
        ∑ l : V, cliqueAdjMatrix H ℝ j l * cliqueLapDeg H ℝ l -
        2 * ∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l) *
          cliqueLapDeg H ℝ l) /
        (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j)} := by
  let f : V → V → ℝ := fun i j ↦ cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j
  have hzhu := cliqueLapMaxEigenvalue_le_weighted_zhu H f
    (fun i j ↦ add_nonneg (cliqueLapDeg_nonneg H i) (cliqueLapDeg_nonneg H j))
    (fun i j hij ↦ add_pos ((cliqueLapDeg_pos_iff H i).mpr ⟨j, hij⟩)
      ((cliqueLapDeg_pos_iff H j).mpr ⟨i, hij.symm⟩))
  have hset : {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = (∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) +
        (∑ l : V, (cliqueAdjMatrix H ℝ i l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f i l +
         ∑ l : V, (cliqueAdjMatrix H ℝ j l -
            min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)) * f j l) / f i j} =
      {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
        r = ((cliqueLapDeg H ℝ i) ^ 2 +
          ∑ l : V, cliqueAdjMatrix H ℝ i l * cliqueLapDeg H ℝ l +
          (cliqueLapDeg H ℝ j) ^ 2 +
          ∑ l : V, cliqueAdjMatrix H ℝ j l * cliqueLapDeg H ℝ l -
          2 * ∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l) *
            cliqueLapDeg H ℝ l) /
          (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j)} := by
    ext r; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.trans (weighted_zhu_lapDeg_term_eq H hij)⟩,
      fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.trans (weighted_zhu_lapDeg_term_eq H hij).symm⟩⟩
  rwa [← hset]

/-- Every individual edge term in the repaired weighted hypergraph Zhu bound is at most
`max_{u ~ v} (δ_u + δ_v)`. -/
theorem weighted_zhu_lapDeg_term_le_max_adj_cliqueLapDeg_add (H : Hypergraph V) {i j : V}
    (hij : H.primalGraph.Adj i j) :
    ((cliqueLapDeg H ℝ i) ^ 2 +
      ∑ l : V, cliqueAdjMatrix H ℝ i l * cliqueLapDeg H ℝ l +
      (cliqueLapDeg H ℝ j) ^ 2 +
      ∑ l : V, cliqueAdjMatrix H ℝ j l * cliqueLapDeg H ℝ l -
      2 * ∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l) *
        cliqueLapDeg H ℝ l) /
      (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j) ≤
      sSup {r : ℝ | ∃ u v : V, H.primalGraph.Adj u v ∧
        r = cliqueLapDeg H ℝ u + cliqueLapDeg H ℝ v} := by
  set S_rhs := {r : ℝ | ∃ u v : V, H.primalGraph.Adj u v ∧
    r = cliqueLapDeg H ℝ u + cliqueLapDeg H ℝ v}
  have hbdd : BddAbove S_rhs := bddAbove_pair_image _ _
  rw [← weighted_zhu_lapDeg_term_eq H hij]
  have hden_pos : 0 < cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j :=
    add_pos ((cliqueLapDeg_pos_iff H i).mpr ⟨j, hij⟩)
      ((cliqueLapDeg_pos_iff H j).mpr ⟨i, hij.symm⟩)
  set M := sSup S_rhs
  have hM_nn : 0 ≤ M := (add_nonneg (cliqueLapDeg_nonneg H i) (cliqueLapDeg_nonneg H j)).trans
    (le_csSup hbdd ⟨i, j, hij, rfl⟩)
  let c : V → ℝ := fun l ↦ min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l)
  have hc_nn : ∀ l : V, 0 ≤ c l := fun l ↦
    le_min (cliqueAdjMatrix_nonneg H i l) (cliqueAdjMatrix_nonneg H j l)
  have hside : ∀ k : V, (∀ l, c l ≤ cliqueAdjMatrix H ℝ k l) →
      ∑ l : V, (cliqueAdjMatrix H ℝ k l - c l) * (cliqueLapDeg H ℝ k + cliqueLapDeg H ℝ l) ≤
        (∑ l : V, (cliqueAdjMatrix H ℝ k l - c l)) * M := fun k hck ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hA : cliqueAdjMatrix H ℝ k l = 0
    · have hc0 : c l = 0 := le_antisymm ((hck l).trans_eq hA) (hc_nn l)
      simp [hA, hc0]
    · have hadj : H.primalGraph.Adj k l := (cliqueAdjMatrix_pos_iff_primalGraph_adj H k l).mp
        (lt_of_le_of_ne (cliqueAdjMatrix_nonneg H k l) (Ne.symm hA))
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨k, l, hadj, rfl⟩) (sub_nonneg.mpr (hck l))
  have hi_term := hside i fun l ↦ min_le_left _ _
  have hj_term := hside j fun l ↦ min_le_right _ _
  have hcoeff_le : (∑ l : V, c l) + (∑ l : V, (cliqueAdjMatrix H ℝ i l - c l)) +
      ∑ l : V, (cliqueAdjMatrix H ℝ j l - c l) ≤
      cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j := by
    have hc_sum : 0 ≤ ∑ l : V, c l := Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ hc_nn l
    rw [cliqueLapDeg_def H ℝ i, cliqueLapDeg_def H ℝ j]
    simp_rw [Finset.sum_sub_distrib]
    linarith
  rw [add_div' _ _ _ hden_pos.ne', div_le_iff₀ hden_pos]
  have h1 := mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨i, j, hij, rfl⟩)
    (Finset.sum_nonneg (s := Finset.univ) fun l _ ↦ hc_nn l)
  have h2 := mul_le_mul_of_nonneg_right hcoeff_le hM_nn
  linarith

/-- The repaired weighted hypergraph Zhu bound improves `max_{i ~ j} (δ_i + δ_j)`. -/
theorem weighted_zhu_lapDeg_le_max_adj_cliqueLapDeg_add (H : Hypergraph V) :
    sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
      r = ((cliqueLapDeg H ℝ i) ^ 2 +
        ∑ l : V, cliqueAdjMatrix H ℝ i l * cliqueLapDeg H ℝ l +
        (cliqueLapDeg H ℝ j) ^ 2 +
        ∑ l : V, cliqueAdjMatrix H ℝ j l * cliqueLapDeg H ℝ l -
        2 * ∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l) *
          cliqueLapDeg H ℝ l) /
        (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j)} ≤
      sSup {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
        r = cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j} := by
  set S_lhs := {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
    r = ((cliqueLapDeg H ℝ i) ^ 2 +
      ∑ l : V, cliqueAdjMatrix H ℝ i l * cliqueLapDeg H ℝ l +
      (cliqueLapDeg H ℝ j) ^ 2 +
      ∑ l : V, cliqueAdjMatrix H ℝ j l * cliqueLapDeg H ℝ l -
      2 * ∑ l : V, min (cliqueAdjMatrix H ℝ i l) (cliqueAdjMatrix H ℝ j l) *
        cliqueLapDeg H ℝ l) /
      (cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j)}
  set S_rhs := {r : ℝ | ∃ i j : V, H.primalGraph.Adj i j ∧
    r = cliqueLapDeg H ℝ i + cliqueLapDeg H ℝ j}
  rcases S_lhs.eq_empty_or_nonempty with hemp | hne
  · have hemp_rhs : S_rhs = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, j, hij, _⟩ ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp) _ ⟨i, j, hij, rfl⟩
    rw [hemp, hemp_rhs]
  · refine csSup_le hne ?_
    rintro _ ⟨i, j, hij, rfl⟩
    exact weighted_zhu_lapDeg_term_le_max_adj_cliqueLapDeg_add H hij

end WeightedZhu

/-! ### 2. Simple-Graph Zhu Lemma and Theorem -/

section SimpleGraphZhuBounds

open SimpleGraph

/-- The primal graph of `G.toHypergraph` coincides with `G`. -/
theorem simpleGraph_toHypergraph_primalGraph {V : Type*} (G : SimpleGraph V) :
    G.toHypergraph.primalGraph = G := by
  ext i j
  rw [Hypergraph.primalGraph_adj]
  constructor
  · rintro ⟨hij, e, he, hi, hj⟩
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨u, v, huv, rfl⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hij rfl).elim
  · intro hij
    exact ⟨hij.ne, {i, j}, G.pair_mem_toHypergraph_edgeSet_iff.mpr hij, by simp, by simp⟩

variable {V : Type*} [Fintype V]

private lemma sum_ite_mem_eq_sum {α : Type*} [DecidableEq α] [Fintype α]
    (s : Finset α) (g : α → ℝ) :
    ∑ l : α, (if l ∈ s then (1 : ℝ) else 0) * g l = ∑ l ∈ s, g l := by
  have h1 : ∀ l : α, (if l ∈ s then (1 : ℝ) else 0) * g l = if l ∈ s then g l else 0 :=
    fun l ↦ by split_ifs <;> simp
  simp_rw [h1, ← Finset.sum_filter]
  congr 1; ext l; simp

private lemma toHypergraph_zhu_expr_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (i j : V) :
    (∑ l : V, min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l)) +
      (∑ l : V, (G.adjMatrix ℝ i l -
          min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l)) * f i l +
       ∑ l : V, (G.adjMatrix ℝ j l -
          min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l)) * f j l) / f i j =
      ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ) +
        ((∑ l ∈ G.neighborFinset i \ G.neighborFinset j, f i l) +
         (∑ l ∈ G.neighborFinset j \ G.neighborFinset i, f j l)) / f i j := by
  have hmin : ∀ l : V, min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l) =
      if l ∈ G.neighborFinset i ∩ G.neighborFinset j then 1 else 0 := fun l ↦ by
    simp only [G.adjMatrix_apply, Finset.mem_inter, G.mem_neighborFinset]
    by_cases hil : G.Adj i l <;> by_cases hjl : G.Adj j l <;> simp [hil, hjl]
  have hdi : ∀ l : V, G.adjMatrix ℝ i l - min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l) =
      if l ∈ G.neighborFinset i \ G.neighborFinset j then 1 else 0 := fun l ↦ by
    simp only [G.adjMatrix_apply, Finset.mem_sdiff, G.mem_neighborFinset]
    by_cases hil : G.Adj i l <;> by_cases hjl : G.Adj j l <;> simp [hil, hjl]
  have hdj : ∀ l : V, G.adjMatrix ℝ j l - min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l) =
      if l ∈ G.neighborFinset j \ G.neighborFinset i then 1 else 0 := fun l ↦ by
    simp only [G.adjMatrix_apply, Finset.mem_sdiff, G.mem_neighborFinset]
    by_cases hil : G.Adj i l <;> by_cases hjl : G.Adj j l <;> simp [hil, hjl]
  simp_rw [hdi, hdj, hmin, sum_ite_mem_eq_sum]
  have hcard : ∑ l : V, (if l ∈ G.neighborFinset i ∩ G.neighborFinset j then (1 : ℝ) else 0) =
      ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ) := by
    simpa using sum_ite_mem_eq_sum (G.neighborFinset i ∩ G.neighborFinset j) (fun _ ↦ (1 : ℝ))
  rw [hcard]

/-- When `H = G.toHypergraph`, the weighted-clique Zhu bound equals `G`'s simple-graph Zhu bound.
-/
theorem simpleGraph_toHypergraph_weighted_zhu_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) :
    sSup {r : ℝ | ∃ i j : V, G.toHypergraph.primalGraph.Adj i j ∧
      r = (∑ l : V, min (cliqueAdjMatrix G.toHypergraph ℝ i l)
          (cliqueAdjMatrix G.toHypergraph ℝ j l)) +
        (∑ l : V, (cliqueAdjMatrix G.toHypergraph ℝ i l -
            min (cliqueAdjMatrix G.toHypergraph ℝ i l)
              (cliqueAdjMatrix G.toHypergraph ℝ j l)) * f i l +
         ∑ l : V, (cliqueAdjMatrix G.toHypergraph ℝ j l -
            min (cliqueAdjMatrix G.toHypergraph ℝ i l)
              (cliqueAdjMatrix G.toHypergraph ℝ j l)) * f j l) / f i j} =
      sSup {r : ℝ | ∃ i j : V, G.Adj i j ∧
        r = ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ) +
          ((∑ l ∈ G.neighborFinset i \ G.neighborFinset j, f i l) +
           (∑ l ∈ G.neighborFinset j \ G.neighborFinset i, f j l)) / f i j} := by
  rw [simpleGraph_toHypergraph_primalGraph G, simpleGraph_toHypergraph_cliqueAdjMatrix G ℝ]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact exists₂_congr fun i j ↦ and_congr_right fun _ ↦
    Eq.congr_right (toHypergraph_zhu_expr_eq G f i j)

/-- Existential form of the weighted Zhu bound for simple graphs when `G` has an edge. -/
theorem simpleGraph_exists_adj_maxLapEigenvalue_le_zhu [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hadj : ∃ i j : V, G.Adj i j) (f : V → V → ℝ)
    (hf_nn : ∀ i j, 0 ≤ f i j) (hf_pos : ∀ i j, G.Adj i j → 0 < f i j) :
    ∃ i j : V, G.Adj i j ∧ G.maxLapEigenvalue ≤
      ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ) +
        ((∑ l ∈ G.neighborFinset i \ G.neighborFinset j, f i l) +
         (∑ l ∈ G.neighborFinset j \ G.neighborFinset i, f j l)) / f i j := by
  have hadj' : ∃ i j : V, G.toHypergraph.primalGraph.Adj i j := by
    rwa [simpleGraph_toHypergraph_primalGraph G]
  obtain ⟨i, j, hij, hle⟩ :=
    exists_primalGraph_adj_cliqueLapMaxEigenvalue_le_weighted_zhu G.toHypergraph
      hadj' f hf_nn (by simpa [simpleGraph_toHypergraph_primalGraph G] using hf_pos)
  rw [simpleGraph_toHypergraph_primalGraph G] at hij
  rw [simpleGraph_toHypergraph_cliqueLapMaxEigenvalue G,
    simpleGraph_toHypergraph_cliqueAdjMatrix G ℝ, toHypergraph_zhu_expr_eq] at hle
  exact ⟨i, j, hij, hle⟩

/-- **Zhu's lemma** for simple graphs (valid even for asymmetric nonnegative `f` positive on edges).
-/
theorem simpleGraph_maxLapEigenvalue_le_zhu [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) (hf_nn : ∀ i j, 0 ≤ f i j)
    (hf_pos : ∀ i j, G.Adj i j → 0 < f i j) :
    G.maxLapEigenvalue ≤ sSup {r : ℝ | ∃ i j : V, G.Adj i j ∧
      r = ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ) +
        ((∑ l ∈ G.neighborFinset i \ G.neighborFinset j, f i l) +
         (∑ l ∈ G.neighborFinset j \ G.neighborFinset i, f j l)) / f i j} := by
  rw [← simpleGraph_toHypergraph_cliqueLapMaxEigenvalue G,
    ← simpleGraph_toHypergraph_weighted_zhu_eq G f]
  exact cliqueLapMaxEigenvalue_le_weighted_zhu G.toHypergraph f hf_nn
    (by simpa [simpleGraph_toHypergraph_primalGraph G] using hf_pos)

/-- The average neighbor degree `m_i = (∑_{j ∈ N(i)} d_j) / d_i` of a vertex `i` in a finite
simple graph `G`. -/
noncomputable def simpleGraphAvgNeighborDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) : ℝ :=
  (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) / (G.degree i : ℝ)

/-- Definitional unfolding of `Papers.arxiv_1808_04553.simpleGraphAvgNeighborDegree`. -/
lemma simpleGraphAvgNeighborDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    simpleGraphAvgNeighborDegree G i =
      (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) / (G.degree i : ℝ) :=
  rfl

private lemma toHypergraph_zhu_lapDeg_set_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    {r : ℝ | ∃ i j : V, G.toHypergraph.primalGraph.Adj i j ∧
      r = ((cliqueLapDeg G.toHypergraph ℝ i) ^ 2 +
        ∑ l : V, cliqueAdjMatrix G.toHypergraph ℝ i l * cliqueLapDeg G.toHypergraph ℝ l +
        (cliqueLapDeg G.toHypergraph ℝ j) ^ 2 +
        ∑ l : V, cliqueAdjMatrix G.toHypergraph ℝ j l * cliqueLapDeg G.toHypergraph ℝ l -
        2 * ∑ l : V, min (cliqueAdjMatrix G.toHypergraph ℝ i l)
            (cliqueAdjMatrix G.toHypergraph ℝ j l) *
          cliqueLapDeg G.toHypergraph ℝ l) /
        (cliqueLapDeg G.toHypergraph ℝ i + cliqueLapDeg G.toHypergraph ℝ j)} =
      {r : ℝ | ∃ i j : V, G.Adj i j ∧
        r = ((G.degree i : ℝ) * ((G.degree i : ℝ) + simpleGraphAvgNeighborDegree G i) +
          (G.degree j : ℝ) * ((G.degree j : ℝ) + simpleGraphAvgNeighborDegree G j) -
          2 * ∑ l ∈ G.neighborFinset i ∩ G.neighborFinset j, (G.degree l : ℝ)) /
            ((G.degree i : ℝ) + (G.degree j : ℝ))} := by
  simp_rw [simpleGraph_toHypergraph_primalGraph G, simpleGraph_toHypergraph_cliqueLapDeg,
    simpleGraph_toHypergraph_cliqueAdjMatrix G ℝ]
  ext r; simp only [Set.mem_ofPred_eq]
  refine exists₂_congr fun i j ↦ and_congr_right fun hij ↦ Eq.congr_right ?_
  have hdi : (0 : ℝ) < G.degree i :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, (G.mem_neighborFinset i j).mpr hij⟩)
  have hdj : (0 : ℝ) < G.degree j :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, (G.mem_neighborFinset j i).mpr hij.symm⟩)
  have hN : ∀ k : V, ∑ l : V, G.adjMatrix ℝ k l * (G.degree l : ℝ) =
      ∑ l ∈ G.neighborFinset k, (G.degree l : ℝ) := fun k ↦ by
    have h1 : ∀ l : V, G.adjMatrix ℝ k l * (G.degree l : ℝ) =
        (if l ∈ G.neighborFinset k then (1 : ℝ) else 0) * (G.degree l : ℝ) := fun l ↦ by
      simp [G.mem_neighborFinset]
    simp_rw [h1, sum_ite_mem_eq_sum]
  have hmin : ∀ l : V, min (G.adjMatrix ℝ i l) (G.adjMatrix ℝ j l) * (G.degree l : ℝ) =
      (if l ∈ G.neighborFinset i ∩ G.neighborFinset j then (1 : ℝ) else 0) * (G.degree l : ℝ) :=
    fun l ↦ by
      simp only [G.adjMatrix_apply, Finset.mem_inter, G.mem_neighborFinset]
      by_cases hil : G.Adj i l <;> by_cases hjl : G.Adj j l <;> simp [hil, hjl]
  simp_rw [hN, hmin, sum_ite_mem_eq_sum]
  rw [simpleGraphAvgNeighborDegree_def, simpleGraphAvgNeighborDegree_def, mul_add, mul_add,
    mul_div_cancel₀ _ hdi.ne', mul_div_cancel₀ _ hdj.ne', ← sq, ← sq]
  ring

/-- **Zhu's degree and average-neighbor-degree upper bound** for `SimpleGraph.maxLapEigenvalue`.
-/
theorem simpleGraph_maxLapEigenvalue_le_zhu_degree [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxLapEigenvalue ≤ sSup {r : ℝ | ∃ i j : V, G.Adj i j ∧
      r = ((G.degree i : ℝ) * ((G.degree i : ℝ) + simpleGraphAvgNeighborDegree G i) +
        (G.degree j : ℝ) * ((G.degree j : ℝ) + simpleGraphAvgNeighborDegree G j) -
        2 * ∑ l ∈ G.neighborFinset i ∩ G.neighborFinset j, (G.degree l : ℝ)) /
          ((G.degree i : ℝ) + (G.degree j : ℝ))} := by
  rw [← simpleGraph_toHypergraph_cliqueLapMaxEigenvalue G, ← toHypergraph_zhu_lapDeg_set_eq G]
  exact cliqueLapMaxEigenvalue_le_weighted_zhu_lapDeg G.toHypergraph

/-- Zhu's simple-graph bound improves `max_{i ~ j} (d_i + d_j)`. -/
theorem simpleGraph_zhu_degree_le_max_adj_degree_add [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    sSup {r : ℝ | ∃ i j : V, G.Adj i j ∧
      r = ((G.degree i : ℝ) * ((G.degree i : ℝ) + simpleGraphAvgNeighborDegree G i) +
        (G.degree j : ℝ) * ((G.degree j : ℝ) + simpleGraphAvgNeighborDegree G j) -
        2 * ∑ l ∈ G.neighborFinset i ∩ G.neighborFinset j, (G.degree l : ℝ)) /
          ((G.degree i : ℝ) + (G.degree j : ℝ))} ≤
      sSup {r : ℝ | ∃ i j : V, G.Adj i j ∧ r = (G.degree i : ℝ) + (G.degree j : ℝ)} := by
  rw [← toHypergraph_zhu_lapDeg_set_eq G]
  have h := weighted_zhu_lapDeg_le_max_adj_cliqueLapDeg_add G.toHypergraph
  simpa only [simpleGraph_toHypergraph_primalGraph G, simpleGraph_toHypergraph_cliqueLapDeg] using h

end SimpleGraphZhuBounds

end Papers.arxiv_1808_04553
