module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Timothy Johnson, "Low
   Ply Drawings of Trees and 2-Trees", arXiv:1808.03139, https://arxiv.org/abs/1808.03139.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_03139.Defs
public import Papers.arxiv_1808_03139.DegreeFourOnePly
public import Papers.arxiv_1808_03139.HeavyPath
public import Papers.arxiv_1808_03139.HeavyPathDecomp
public import Papers.arxiv_1808_03139.HeavyPathDrawing
public import Papers.arxiv_1808_03139.OnePly
public import Papers.arxiv_1808_03139.TwoDrawing
public import Papers.arxiv_1808_03139.TwoTreeLowerBound

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Non-Vacuity Witnesses for `arXiv:1808.03139`

This module provides concrete, non-degenerate joint-hypothesis witnesses for all main results
formalized in `Papers.arxiv_1808_03139`:

- `witness_exists_onePly_drawing`: Theorem 1 on the 4-vertex branching star tree `starGraph 0`.
- `witness_exists_onePly_drawing_degFour`: Section 2 degree-4 tight bound on `starGraph 0`.
- `witness_starGraph_disjoint_plyDisk`: Lemma `lemma:layer-size` on `starGraph 0`.
- `witness_drawPath_and_twoDrawing`: Lemma `lem:two-drawing-length` and the 2-drawing ply bound
  on non-uniform positive weights `![1, 3, 1]`.
- `witness_drawPath_zero_weights_degenerate`: concrete witness showing all-zero weights produce
  zero `DrawPath` edge lengths (supporting `## Formalization Notes`).
- `witness_exists_logPly_polyArea_drawing`: Theorem `thm:log-drawing` and Lemma
  `lem:drawinglemma` on `starGraph 0` (`n = 4, Δ = 3`).
- `witness_mem_plyDisk_of_dist_gt`: Section 4 distance-ratio lemma on `pathGraph 3`.
- `witness_twoTreeFamily`: Section 4 2-tree lower bound on `twoTreeFamily 4` at `α = 1 / 2`.
-/

public section

namespace Papers.arxiv_1808_03139

open SimpleGraph

private lemma starGraph_fin4_isTree : (SimpleGraph.starGraph (0 : Fin 4)).IsTree := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have hto0 : ∀ x : Fin 4, (SimpleGraph.starGraph (0 : Fin 4)).Reachable x 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; exact Reachable.refl 0
      · exact Adj.reachable ((SimpleGraph.starGraph_adj).mpr ⟨hx, Or.inr rfl⟩)
    exact (hto0 u).trans (hto0 v).symm
  · intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    match c with
    | .nil => simp at hlen
    | .cons _ .nil => simp at hlen
    | .cons _ (.cons _ .nil) => simp at hlen
    | .cons (v := u₁) h1 (.cons (v := u₂) h2 (.cons (v := u₃) h3 rest)) =>
      have hnd := hc.support_nodup
      simp only [Walk.support_cons, List.tail_cons] at hnd
      by_cases hv : v = 0
      · subst hv
        have hu1 : u₁ ≠ 0 := ((SimpleGraph.starGraph_adj).mp h1).1.symm
        have hu2 : u₂ = 0 := by
          rcases ((SimpleGraph.starGraph_adj).mp h2).2 with h | h
          · exact (hu1 h).elim
          · exact h
        subst hu2
        have h0mem : (0 : Fin 4) ∈ (Walk.cons h3 rest).support.tail := by
          simp [Walk.support_cons]
        have hnd2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        exact hnd2 h0mem
      · have hu1 : u₁ = 0 := by
          rcases ((SimpleGraph.starGraph_adj).mp h1).2 with h | h
          · exact (hv h).elim
          · exact h
        subst hu1
        have hu2 : u₂ ≠ 0 := ((SimpleGraph.starGraph_adj).mp h2).1.symm
        have hu3 : u₃ = 0 := by
          rcases ((SimpleGraph.starGraph_adj).mp h3).2 with h | h
          · exact (hu2 h).elim
          · exact h
        subst hu3
        have hnd1 := (List.nodup_cons.mp hnd).1
        exact hnd1 (List.mem_cons_of_mem _ (Walk.start_mem_support rest))

private lemma starGraph_fin4_maxDegree_le :
    (SimpleGraph.starGraph (0 : Fin 4)).maxDegree ≤ 3 := by
  have hlt := (SimpleGraph.starGraph (0 : Fin 4)).maxDegree_lt_card_verts
  simp only [Fintype.card_fin] at hlt
  omega

/-- Concrete non-vacuity witness for **Theorem 1** (`exists_onePly_drawing`) on the 4-vertex
branching tree `starGraph (0 : Fin 4)` with `Δ = 3`. -/
theorem witness_exists_onePly_drawing :
    0 < onePlyAlphaBound 3 ∧
      ∃ Γ : Fin 4 → EuclideanSpace ℝ (Fin 2),
        Function.Injective Γ ∧
        plyNumber (SimpleGraph.starGraph (0 : Fin 4)) Γ (onePlyAlphaBound 3) ≤ 1 :=
  ⟨onePlyAlphaBound_pos (by decide),
    exists_onePly_drawing starGraph_fin4_isTree starGraph_fin4_maxDegree_le le_rfl⟩

/-- Concrete non-vacuity witness for the Section 2 degree-4 tight bound
(`exists_onePly_drawing_degFour`) on `starGraph (0 : Fin 4)`. -/
theorem witness_exists_onePly_drawing_degFour :
    ∃ Γ : Fin 4 → EuclideanSpace ℝ (Fin 2),
      Function.Injective Γ ∧
      plyNumber (SimpleGraph.starGraph (0 : Fin 4)) Γ (1 / 3) ≤ 1 :=
  exists_onePly_drawing_degFour starGraph_fin4_isTree
    (starGraph_fin4_maxDegree_le.trans (by decide))

/-- Concrete non-vacuity witness for **Lemma `lemma:layer-size`**
(`starGraph_disjoint_plyDisk_of_three_mul_le`) on `starGraph (0 : Fin 4)`. -/
theorem witness_starGraph_disjoint_plyDisk :
    let Γ : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun v ↦
      if v = 0 then 0 else ((3 : ℝ) ^ v.val) • EuclideanSpace.single 0 1
    Disjoint (plyDisk (SimpleGraph.starGraph (0 : Fin 4)) Γ (1 / 2) 1)
      (plyDisk (SimpleGraph.starGraph (0 : Fin 4)) Γ (1 / 2) 2) := by
  dsimp only
  refine starGraph_disjoint_plyDisk_of_three_mul_le (0 : Fin 4) _ (by decide) (by decide) ?_
  have h1 : dist (0 : EuclideanSpace ℝ (Fin 2))
      (((3 : ℝ) ^ (1 : ℕ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 3 := by
    rw [dist_zero_left, norm_smul]
    simp
  have h2 : dist (0 : EuclideanSpace ℝ (Fin 2))
      (((3 : ℝ) ^ (2 : ℕ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 9 := by
    rw [dist_zero_left, norm_smul]
    simp
    norm_num
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    Fin.val_one, show (2 : Fin 4).val = 2 by rfl]
  rw [h1, h2]
  norm_num

/-- Concrete non-vacuity witness for **Lemma `lem:two-drawing-length`**
(`drawPath_isTwoDrawing_and_length_le`) and the 2-drawing ply bound
(`plyNumber_le_two_of_isTwoDrawing`) on non-uniform positive weights `![1, 3, 1]`. -/
theorem witness_drawPath_and_twoDrawing :
    let w : Fin 3 → ℝ := ![1, 3, 1]
    IsTwoDrawing (drawPathDrawing w) ∧
    plyNumber (pathGraph 4) (drawPathDrawing w) (1 / 2) ≤ 2 ∧
    dist (drawPathDrawing w 0) (drawPathDrawing w (Fin.last 3)) ≤ 30 := by
  dsimp only
  let w : Fin 3 → ℝ := ![1, 3, 1]
  have hw : ∀ i : Fin 3, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i : Fin 3, w i ≤ 5 := by
    rw [Fin.sum_univ_three]
    norm_num [w]
  have hdp := drawPath_isTwoDrawing_and_length_le (by decide : 0 < 3) hw hsum
  refine ⟨hdp.1, plyNumber_le_two_of_isTwoDrawing hdp.1, ?_⟩
  linarith [hdp.2.2.2]

/-- Concrete witness illustrating the anchored-weight convention noted in
`## Formalization Notes`: setting all weights to `0` produces zero `DrawPath` edge lengths. -/
theorem witness_drawPath_zero_weights_degenerate :
    ∀ i : Fin 3, drawPathLengths (fun _ : Fin 3 ↦ (0 : ℝ)) i = 0 := by
  intro i
  have hle : ∑ j : Fin 3, drawPathLengths (fun _ : Fin 3 ↦ (0 : ℝ)) j ≤ 0 := by
    have h := sum_drawPathLengths_le (w := fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
    simpa using h
  have hnn : ∀ j : Fin 3, 0 ≤ drawPathLengths (fun _ : Fin 3 ↦ (0 : ℝ)) j := by
    intro j
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, by decide⟩ := Fin.ext hj
      rw [hj0]
      exact drawPathLengths_zero_ge (by decide) (fun _ ↦ le_rfl)
    | succ m =>
      have hm : m + 1 < 3 := by omega
      have hjm : j = ⟨m + 1, hm⟩ := Fin.ext hj
      rw [hjm]
      have h := drawPathLengths_succ_ge (w := fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ le_rfl) hm
      linarith
  have hsingle : drawPathLengths (fun _ : Fin 3 ↦ (0 : ℝ)) i ≤
      ∑ j : Fin 3, drawPathLengths (fun _ : Fin 3 ↦ (0 : ℝ)) j :=
    Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
  linarith [hnn i]

/-- Concrete non-vacuity witness for **Theorem `thm:log-drawing`**
(`exists_logPly_polyArea_drawing`) and **Lemma `lem:drawinglemma`**
(`heavyPathDrawing_drawingDisk_spec`) on the branching tree `starGraph (0 : Fin 4)`. -/
theorem witness_exists_logPly_polyArea_drawing :
    ∃ Γ : Fin 4 → EuclideanSpace ℝ (Fin 2),
      Function.Injective Γ ∧
      (∀ u v, u ≠ v → 1 ≤ dist (Γ u) (Γ v)) ∧
      plyNumber (SimpleGraph.starGraph (0 : Fin 4)) Γ (1 / 2) ≤ 3 * Nat.log 2 4 + 2 ∧
      (plyNumber (SimpleGraph.starGraph (0 : Fin 4)) Γ (1 / 2) : ℝ) ≤ 8 * Real.log 4 ∧
      drawingArea Γ ≤ (4 : ℝ) ^ (22 * 3) := by
  have h := exists_logPly_polyArea_drawing starGraph_fin4_isTree starGraph_fin4_maxDegree_le
    (by decide : 1 ≤ 3) (by decide : 2 ≤ Fintype.card (Fin 4))
  simpa using h

/-- Concrete non-vacuity witness for **Lemma 5** (`mem_plyDisk_of_dist_gt`) on `pathGraph 3`. -/
theorem witness_mem_plyDisk_of_dist_gt :
    let Γ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0,
      EuclideanSpace.single 0 1, (4 : ℝ) • EuclideanSpace.single 0 1]
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ plyDisk (pathGraph 3) Γ (1 / 2) 1 := by
  dsimp only
  refine mem_plyDisk_of_dist_gt (G := pathGraph 3)
    (![0, EuclideanSpace.single 0 1, (4 : ℝ) • EuclideanSpace.single 0 1])
    (α := 1 / 2) (by norm_num) (w₁ := 2) (w₂ := 1) ?_ ?_
  · rw [pathGraph_adj]
    decide
  · have he1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      dist_zero_left, norm_smul, he1, mul_one, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num

/-- Concrete non-vacuity witness for **Theorem 3** (`exists_twoTree_plyNumber_lowerBound`) on
`twoTreeFamily 4` at `α = 1 / 2`. -/
theorem witness_twoTreeFamily :
    (twoTreeFamily 4).IsTwoTree ∧
    Fintype.card (Fin (twoTreeOrder (twoTreeM 4) (twoTreeH 4))) ≤ 20 ∧
    ∃ C > 0, ∀ Γ : Fin (twoTreeOrder (twoTreeM 4) (twoTreeH 4)) → EuclideanSpace ℝ (Fin 2),
      Function.Injective Γ →
      C * Real.sqrt ((4 : ℝ) / Real.log 4) ≤ (plyNumber (twoTreeFamily 4) Γ (1 / 2) : ℝ) := by
  obtain ⟨C, hC, hall⟩ := exists_twoTree_plyNumber_lowerBound (α := 1 / 2) (by norm_num)
  obtain ⟨h2t, hcard, hlb⟩ := hall 4 (by decide)
  exact ⟨h2t, by simpa using hcard, C, hC, by simpa using hlb⟩

end Papers.arxiv_1808_03139
