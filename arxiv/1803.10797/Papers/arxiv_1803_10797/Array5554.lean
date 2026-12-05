/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janoš Vidali, "Using symbolic computation
   to prove nonexistence of distance-regular graphs", arXiv:1803.10797 (v2),
   https://arxiv.org/abs/1803.10797. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10797.Preliminaries
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonexistence of Distance-Regular Graphs with Array `{55, 54, 50, 35, 10; 1, 5, 20, 45, 55}`

This module formalizes Section 6 of Janoš Vidali, *Using symbolic computation to prove
nonexistence of distance-regular graphs* (`arXiv:1803.10797v2`), establishing:

- `Papers.arxiv_1803_10797.array5554`: the diameter-$5$ intersection array
  $\{55, 54, 50, 35, 10; 1, 5, 20, 45, 55\}$.
- `Papers.arxiv_1803_10797.tripleIntersectionCount_one_one_one_le_one` (Lemma 6): for any three
  vertices $u, v, w$ pairwise at distance $2$ in a distance-regular graph with intersection array
  `array5554`, the triple intersection number $\begin{bmatrix} u & v & w \\ 1 & 1 & 1 \end{bmatrix}$
  is at most $1$.
- `Papers.arxiv_1803_10797.isDistanceRegular_array5554_false` and
  `Papers.arxiv_1803_10797.not_exists_isDistanceRegular_array5554` (Theorem 7): no finite
  distance-regular graph has intersection array `array5554`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10797

open SimpleGraph

/-! ### 1. Intersection Array Parameters and Bipartite Parity -/

/-- The diameter-$5$ intersection array $\{55, 54, 50, 35, 10; 1, 5, 20, 45, 55\}$. -/
def array5554 : SimpleGraph.IntersectionArray 5 where
  b := ![55, 54, 50, 35, 10]
  c := ![1, 5, 20, 45, 55]

private lemma array5554_bVal (l : ℕ) :
    array5554.bVal l = match l with
      | 0 => 55
      | 1 => 54
      | 2 => 50
      | 3 => 35
      | 4 => 10
      | _ => 0 := by
  rcases l with _ | _ | _ | _ | _ | _ | l <;>
    simp [array5554]

private lemma array5554_cVal (l : ℕ) :
    array5554.cVal l = match l with
      | 0 => 0
      | 1 => 1
      | 2 => 5
      | 3 => 20
      | 4 => 45
      | 5 => 55
      | _ => 0 := by
  rcases l with _ | _ | _ | _ | _ | _ | l <;>
    simp [array5554]

private lemma array5554_aVal_le {l : ℕ} (hl : l ≤ 5) :
    array5554.aVal 55 l = 0 := by
  rcases l with _ | _ | _ | _ | _ | _ | l
  · simp [array5554, IntersectionArray.aVal_def]
  · simp [array5554, IntersectionArray.aVal_def]
  · simp [array5554, IntersectionArray.aVal_def]
  · simp [array5554, IntersectionArray.aVal_def]
  · simp [array5554, IntersectionArray.aVal_def]
  · simp [array5554, IntersectionArray.aVal_def]
  · omega

private lemma array5554_aVal_eq (l : ℕ) :
    array5554.aVal 55 l = if l ≤ 5 then 0 else 55 := by
  rcases l with _ | _ | _ | _ | _ | _ | l
  all_goals simp [array5554, IntersectionArray.aVal_def]

private lemma card_distSphereFinset_array5554 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 55 5 array5554) (u : V) (l : Fin 6) :
    (G.distSphereFinset u l.val).card = ![1, 55, 594, 1485, 1155, 210] l := by
  have hk0 : (G.distSphereFinset u 0).card = 1 := by simp
  have hk1 : (G.distSphereFinset u 1).card = 55 := hG.card_distSphereFinset_one u
  have hk2 : (G.distSphereFinset u 2).card = 594 := by
    have h := hG.card_distSphereFinset_mul_bVal u 1
    simp only [hk1, array5554_bVal, array5554_cVal] at h
    norm_num at h
    omega
  have hk3 : (G.distSphereFinset u 3).card = 1485 := by
    have h := hG.card_distSphereFinset_mul_bVal u 2
    simp only [hk2, array5554_bVal, array5554_cVal] at h
    norm_num at h
    omega
  have hk4 : (G.distSphereFinset u 4).card = 1155 := by
    have h := hG.card_distSphereFinset_mul_bVal u 3
    simp only [hk3, array5554_bVal, array5554_cVal] at h
    norm_num at h
    omega
  have hk5 : (G.distSphereFinset u 5).card = 210 := by
    have h := hG.card_distSphereFinset_mul_bVal u 4
    simp only [hk4, array5554_bVal, array5554_cVal] at h
    norm_num at h
    omega
  fin_cases l <;> assumption

private lemma card_vertices_array5554 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 55 5 array5554) :
    Fintype.card V = 3500 := by
  obtain ⟨u₀⟩ := hG.connected.nonempty
  have hsum := hG.connected.sum_card_distSphereFinset u₀
  rw [hG.diam_eq] at hsum
  have hfin : ∑ i ∈ Finset.range 6, (G.distSphereFinset u₀ i).card =
      ∑ l : Fin 6, (G.distSphereFinset u₀ l.val).card :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ (G.distSphereFinset u₀ i).card) 6).symm
  rw [hfin] at hsum
  simp_rw [card_distSphereFinset_array5554 hG u₀, Fin.sum_univ_six] at hsum
  norm_num at hsum
  exact hsum.symm

/-! ### 2. Eigenvalues, Eigenmatrices, and Krein Vanishing -/

private def θ5554 : Fin 6 → ℝ := ![55, 20, 5, -5, -20, -55]

private def Prat5554 : Fin 6 → Fin 6 → ℚ :=
  ![![1, 55, 594, 1485, 1155, 210],
    ![1, 20, 69, 15, -70, -35],
    ![1, 5, -6, -15, 5, 10],
    ![1, -5, -6, 15, 5, -10],
    ![1, -20, 69, -15, -70, 35],
    ![1, -55, 594, -1485, 1155, -210]]

private def Qrat5554 : Fin 6 → Fin 6 → ℚ :=
  ![![1, 132, 1617, 1617, 132, 1],
    ![1, 48, 147, -147, -48, -1],
    ![1, 46 / 3, -49 / 3, -49 / 3, 46 / 3, 1],
    ![1, 4 / 3, -49 / 3, 49 / 3, -4 / 3, -1],
    ![1, -8, 7, 7, -8, 1],
    ![1, -22, 77, -77, 22, -1]]

private lemma distMatrix_charpoly_array5554 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsDistanceRegular 55 5 array5554) :
    ((List.ofFn fun r : Fin 6 ↦ G.distMatrix 1 - θ5554 r • G.distMatrix 0).prod) = 0 := by
  classical
  set A0 := G.distMatrix 0
  set A1 := G.distMatrix 1
  set A2 := G.distMatrix 2
  set A3 := G.distMatrix 3
  set A4 := G.distMatrix 4
  set A5 := G.distMatrix 5
  have h00 : A0 * A0 = A0 := by simp only [A0, distMatrix_zero, one_mul]
  have h01 : A0 * A1 = A1 := by simp only [A0, distMatrix_zero, one_mul]
  have h02 : A0 * A2 = A2 := by simp only [A0, distMatrix_zero, one_mul]
  have h03 : A0 * A3 = A3 := by simp only [A0, distMatrix_zero, one_mul]
  have h04 : A0 * A4 = A4 := by simp only [A0, distMatrix_zero, one_mul]
  have h05 : A0 * A5 = A5 := by simp only [A0, distMatrix_zero, one_mul]
  have h10 : A1 * A0 = A1 := by
    simp only [A0, distMatrix_zero, mul_one]
  have h11 : A1 * A1 = (55 : ℝ) • A0 + (5 : ℝ) • A2 := by
    have h := hG.distMatrix_one_mul 1
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 1 ≤ 5)] at h
    simpa [A0, A1, A2] using h
  have h12 : A1 * A2 = (54 : ℝ) • A1 + (20 : ℝ) • A3 := by
    have h := hG.distMatrix_one_mul 2
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 2 ≤ 5)] at h
    simpa [A1, A2, A3] using h
  have h13 : A1 * A3 = (50 : ℝ) • A2 + (45 : ℝ) • A4 := by
    have h := hG.distMatrix_one_mul 3
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 3 ≤ 5)] at h
    simpa [A1, A2, A3, A4] using h
  have h14 : A1 * A4 = (35 : ℝ) • A3 + (55 : ℝ) • A5 := by
    have h := hG.distMatrix_one_mul 4
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 4 ≤ 5)] at h
    simpa [A1, A3, A4, A5] using h
  have h15 : A1 * A5 = (10 : ℝ) • A4 := by
    have h := hG.distMatrix_one_mul 5
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 5 ≤ 5)] at h
    simpa [A1, A4, A5] using h
  have p5 : (A1 - (-55 : ℝ) • A0) * 1 = (55 : ℝ) • A0 + A1 := by
    rw [mul_one]; module
  have p4 : (A1 - (-20 : ℝ) • A0) * ((55 : ℝ) • A0 + A1) =
      (1155 : ℝ) • A0 + (75 : ℝ) • A1 + (5 : ℝ) • A2 := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h01, h10, h11]
    module
  have p3 : (A1 - (-5 : ℝ) • A0) * ((1155 : ℝ) • A0 + (75 : ℝ) • A1 + (5 : ℝ) • A2) =
      (9900 : ℝ) • A0 + (1800 : ℝ) • A1 + (400 : ℝ) • A2 + (100 : ℝ) • A3 := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h01, h02, h10, h11, h12]
    module
  have p2 : (A1 - (5 : ℝ) • A0) *
      ((9900 : ℝ) • A0 + (1800 : ℝ) • A1 + (400 : ℝ) • A2 + (100 : ℝ) • A3) =
      (49500 : ℝ) • A0 + (22500 : ℝ) • A1 + (12000 : ℝ) • A2 + (7500 : ℝ) • A3 +
        (4500 : ℝ) • A4 := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h01, h02, h03, h10, h11, h12, h13]
    module
  have p1 : (A1 - (20 : ℝ) • A0) *
      ((49500 : ℝ) • A0 + (22500 : ℝ) • A1 + (12000 : ℝ) • A2 + (7500 : ℝ) • A3 +
        (4500 : ℝ) • A4) =
      (247500 : ℝ) • (A0 + A1 + A2 + A3 + A4 + A5) := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h01, h02, h03, h04, h10, h11, h12, h13, h14]
    module
  have p0 : (A1 - (55 : ℝ) • A0) *
      ((247500 : ℝ) • (A0 + A1 + A2 + A3 + A4 + A5)) = 0 := by
    simp only [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h00, h01, h02, h03, h04, h05, h10, h11, h12, h13, h14, h15]
    module
  simp only [List.ofFn_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    List.ofFn_zero, List.prod_cons, List.prod_nil, θ5554,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  change (A1 - (55 : ℝ) • A0) * ((A1 - (20 : ℝ) • A0) * ((A1 - (5 : ℝ) • A0) *
    ((A1 - (-5 : ℝ) • A0) * ((A1 - (-20 : ℝ) • A0) * ((A1 - (-55 : ℝ) • A0) * 1))))) = 0
  rw [p5, p4, p3, p2, p1, p0]

private lemma eigenmatrices_array5554 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 55 5 array5554)
    {E : Fin 6 → Matrix V V ℝ} {P Q : Fin 6 → Fin 6 → ℝ}
    (hBM : G.IsBoseMesnerBasis 5 E P Q)
    (hdesc : ∀ i j : Fin 6, i < j → P j 1 < P i 1) :
    (∀ r c : Fin 6, Q r c = (Qrat5554 r c : ℝ)) ∧
    G.kreinParam 5 E Q 1 1 3 = 0 ∧
    G.kreinParam 5 E Q 1 1 4 = 0 := by
  classical
  have hθ_desc : ∀ i j : Fin 6, i < j → θ5554 j < θ5554 i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [θ5554] <;> norm_num
  have hP1 : ∀ i : Fin 6, P i 1 = θ5554 i :=
    eigenvalues_eq_of_prod_eq_zero (by omega : 0 < 5) hBM hdesc θ5554 hθ_desc
      (distMatrix_charpoly_array5554 hG)
  have hP0 : ∀ i : Fin 6, P i 0 = 1 := fun i ↦ hBM.P_zero_col i
  have hP2 : ∀ i : Fin 6, P i 2 = ((P i 1) ^ 2 - 55) / 5 := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega : 0 < 5) i 1
    change P i 1 * P i 1 =
      (array5554.bVal 0 : ℝ) * P i 0 + (array5554.aVal 55 1 : ℝ) * P i 1 +
      (array5554.cVal 2 : ℝ) * P i 2 at hrec
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 1 ≤ 5)] at hrec
    rw [hP0 i] at hrec
    norm_num at hrec
    linarith [sq (P i 1)]
  have hP3 : ∀ i : Fin 6, P i 3 = (P i 1 * P i 2 - 54 * P i 1) / 20 := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega : 0 < 5) i 2
    change P i 1 * P i 2 =
      (array5554.bVal 1 : ℝ) * P i 1 + (array5554.aVal 55 2 : ℝ) * P i 2 +
      (array5554.cVal 3 : ℝ) * P i 3 at hrec
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 2 ≤ 5)] at hrec
    norm_num at hrec
    linarith
  have hP4 : ∀ i : Fin 6, P i 4 = (P i 1 * P i 3 - 50 * P i 2) / 45 := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega : 0 < 5) i 3
    change P i 1 * P i 3 =
      (array5554.bVal 2 : ℝ) * P i 2 + (array5554.aVal 55 3 : ℝ) * P i 3 +
      (array5554.cVal 4 : ℝ) * P i 4 at hrec
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 3 ≤ 5)] at hrec
    norm_num at hrec
    linarith
  have hP5 : ∀ i : Fin 6, P i 5 = (P i 1 * P i 4 - 35 * P i 3) / 55 := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega : 0 < 5) i 4
    change P i 1 * P i 4 =
      (array5554.bVal 3 : ℝ) * P i 3 + (array5554.aVal 55 4 : ℝ) * P i 4 +
      (array5554.cVal 5 : ℝ) * P i 5 at hrec
    simp only [array5554_bVal, array5554_cVal, array5554_aVal_le (by omega : 4 ≤ 5)] at hrec
    norm_num at hrec
    linarith
  have hP : ∀ i j : Fin 6, P i j = (Prat5554 i j : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [hP0, hP1, hP2, hP3, hP4, hP5, θ5554, Prat5554] <;> norm_num
  obtain ⟨u₀⟩ := hG.connected.nonempty
  have hcardV : (Fintype.card V : ℝ) = 3500 := by exact_mod_cast card_vertices_array5554 hG
  have hk : ∀ j : Fin 6, ((G.distSphereFinset u₀ j.val).card : ℝ) =
      (![(1 : ℚ), 55, 594, 1485, 1155, 210] j : ℝ) := by
    intro j
    have hj := card_distSphereFinset_array5554 hG u₀ j
    fin_cases j <;> simp [hj]
  have hQ0 : ∀ i : Fin 6, Q 0 i = (Qrat5554 0 i : ℝ) := by
    intro i
    have hm := hBM.multiplicity_sum hG u₀ i
    change Q 0 i * ∑ j : Fin 6, (P i j) ^ 2 / ((G.distSphereFinset u₀ j.val).card : ℝ) =
      (Fintype.card V : ℝ) at hm
    rw [hcardV, Fin.sum_univ_six] at hm
    simp_rw [hP, hk] at hm
    fin_cases i <;> simp [Prat5554, Qrat5554] at hm ⊢ <;> linarith
  have hQ : ∀ r c : Fin 6, Q r c = (Qrat5554 r c : ℝ) := by
    intro r c
    have hd := hBM.Q_mul_sphere_card hG u₀ c r
    change Q r c * ((G.distSphereFinset u₀ r.val).card : ℝ) = Q 0 c * P c r at hd
    rw [hk r, hQ0 c, hP c r] at hd
    fin_cases r <;> fin_cases c <;> simp [Prat5554, Qrat5554] at hd ⊢ <;> linarith
  have hq3 : G.kreinParam 5 E Q 1 1 3 = 0 := by
    rw [hBM.kreinParam_eq_sum_Q_mul_P hG 1 1 3, hcardV, Fin.sum_univ_six]
    simp_rw [hQ, hP]
    simp [Qrat5554, Prat5554]
    norm_num
  have hq4 : G.kreinParam 5 E Q 1 1 4 = 0 := by
    rw [hBM.kreinParam_eq_sum_Q_mul_P hG 1 1 4, hcardV, Fin.sum_univ_six]
    simp_rw [hQ, hP]
    simp [Qrat5554, Prat5554]
    norm_num
  exact ⟨hQ, hq3, hq4⟩

/-! ### 3. Triple Intersection Bound for Mutually Distance-2 Vertices (Lemma 6) -/

private lemma intersectionNumberQ_array5554_two (a b : Fin 6) :
    array5554.intersectionNumberQ 55 2 a.val b.val =
      (![![0, 0, 1, 0, 0, 0],
         ![0, 5, 0, 50, 0, 0],
         ![1, 0, 243, 0, 350, 0],
         ![0, 50, 0, 1260, 0, 175],
         ![0, 0, 350, 0, 805, 0],
         ![0, 0, 0, 175, 0, 35]] a b : ℚ) := by
  fin_cases a <;> fin_cases b <;>
    simp only [IntersectionArray.intersectionNumberQ_zero,
      IntersectionArray.intersectionNumberQ_one,
      IntersectionArray.intersectionNumberQ_succ_succ,
      array5554_bVal, array5554_cVal, array5554_aVal_eq] <;>
    norm_num <;>
    simp [array5554, IntersectionArray.aVal_def] <;>
    norm_num

/-- **Lemma 6 (`lem:5554:222`)**: If $\Sigma$ is a distance-regular graph with intersection array
$\{55, 54, 50, 35, 10; 1, 5, 20, 45, 55\}$ and $u, v, w$ are pairwise at distance $2$, then
$\begin{bmatrix} u & v & w \\ 1 & 1 & 1 \end{bmatrix} \le 1$. -/
theorem tripleIntersectionCount_one_one_one_le_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 55 5 array5554) {u v w : V}
    (huv : G.dist u v = 2) (huw : G.dist u w = 2) (hvw : G.dist v w = 2) :
    G.tripleIntersectionCount u v w 1 1 1 ≤ 1 := by
  obtain ⟨E, P, Q, hBM, hdesc⟩ := hG.exists_isBoseMesnerBasis
  obtain ⟨hQ, hq3, hq4⟩ := eigenmatrices_array5554 hG hBM (hdesc (by omega))
  have hk3 := kreinTripleConstraint_rat hBM Qrat5554 hQ hq3 u v w
  have hk4 := kreinTripleConstraint_rat hBM Qrat5554 hQ hq4 u v w
  have hvanish : ∀ r s t : Fin 6,
      ((r.val + s.val) % 2 ≠ 0 ∨ (r.val + t.val) % 2 ≠ 0 ∨ (s.val + t.val) % 2 ≠ 0 ∨
       r.val + s.val < 2 ∨ 2 + s.val < r.val ∨ 2 + r.val < s.val ∨
       r.val + t.val < 2 ∨ 2 + t.val < r.val ∨ 2 + r.val < t.val ∨
       s.val + t.val < 2 ∨ 2 + t.val < s.val ∨ 2 + s.val < t.val) →
      tripleCount G u v w r.val s.val t.val = 0 := by
    intro r s t hc
    rcases hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
    · exact tripleCount_eq_zero_of_bipartite hG (fun _ hl ↦ array5554_aVal_le hl) u v w _ _ _
        (Or.inl (by rw [huv]; exact h1))
    · exact tripleCount_eq_zero_of_bipartite hG (fun _ hl ↦ array5554_aVal_le hl) u v w _ _ _
        (Or.inr (Or.inl (by rw [huw]; exact h2)))
    · exact tripleCount_eq_zero_of_bipartite hG (fun _ hl ↦ array5554_aVal_le hl) u v w _ _ _
        (Or.inr (Or.inr (by rw [hvw]; exact h3)))
    · exact tripleCount_eq_zero_of_not_triangle_left_mid hG.connected u v w _
        (Or.inl (by rw [huv]; exact h4))
    · exact tripleCount_eq_zero_of_not_triangle_left_mid hG.connected u v w _
        (Or.inr (Or.inl (by rw [huv]; exact h5)))
    · exact tripleCount_eq_zero_of_not_triangle_left_mid hG.connected u v w _
        (Or.inr (Or.inr (by rw [huv]; exact h6)))
    · exact tripleCount_eq_zero_of_not_triangle_left_right hG.connected u v w _
        (Or.inl (by rw [huw]; exact h7))
    · exact tripleCount_eq_zero_of_not_triangle_left_right hG.connected u v w _
        (Or.inr (Or.inl (by rw [huw]; exact h8)))
    · exact tripleCount_eq_zero_of_not_triangle_left_right hG.connected u v w _
        (Or.inr (Or.inr (by rw [huw]; exact h9)))
    · exact tripleCount_eq_zero_of_not_triangle_mid_right hG.connected u v w _
        (Or.inl (by rw [hvw]; exact h10))
    · exact tripleCount_eq_zero_of_not_triangle_mid_right hG.connected u v w _
        (Or.inr (Or.inl (by rw [hvw]; exact h11)))
    · exact tripleCount_eq_zero_of_not_triangle_mid_right hG.connected u v w _
        (Or.inr (Or.inr (by rw [hvw]; exact h12)))
  have h022 : tripleCount G u v w 0 2 2 = 1 := by
    rw [tripleCount_zero_left hG.connected, huv, huw]; simp
  have h202 : tripleCount G u v w 2 0 2 = 1 := by
    rw [tripleCount_zero_mid hG.connected, SimpleGraph.dist_comm, huv, hvw]; simp
  have h220 : tripleCount G u v w 2 2 0 = 1 := by
    rw [tripleCount_zero_right hG.connected, SimpleGraph.dist_comm, huw,
      SimpleGraph.dist_comm, hvw]; simp
  have hk_row : ∀ (h : Fin 6) (r : Fin 6),
      (∑ s : Fin 6, ∑ t : Fin 6,
        Qrat5554 r 1 * Qrat5554 s 1 * Qrat5554 t h * tripleCount G u v w r.val s.val t.val) =
      ∑ s : Fin 6, ∑ t : Fin 6,
        if decide ((r.val + s.val) % 2 = 0 ∧ (r.val + t.val) % 2 = 0 ∧ (s.val + t.val) % 2 = 0 ∧
           2 ≤ r.val + s.val ∧ r.val ≤ 2 + s.val ∧ s.val ≤ 2 + r.val ∧
           2 ≤ r.val + t.val ∧ r.val ≤ 2 + t.val ∧ t.val ≤ 2 + r.val ∧
           2 ≤ s.val + t.val ∧ s.val ≤ 2 + t.val ∧ t.val ≤ 2 + s.val)
        then Qrat5554 r 1 * Qrat5554 s 1 * Qrat5554 t h * tripleCount G u v w r.val s.val t.val
        else 0 := by
    intro h r
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hc : (r.val + s.val) % 2 = 0 ∧ (r.val + t.val) % 2 = 0 ∧
        (s.val + t.val) % 2 = 0 ∧
        2 ≤ r.val + s.val ∧ r.val ≤ 2 + s.val ∧ s.val ≤ 2 + r.val ∧
        2 ≤ r.val + t.val ∧ r.val ≤ 2 + t.val ∧ t.val ≤ 2 + r.val ∧
        2 ≤ s.val + t.val ∧ s.val ≤ 2 + t.val ∧ t.val ≤ 2 + s.val
    · simp [hc]
    · have hnot : (r.val + s.val) % 2 ≠ 0 ∨ (r.val + t.val) % 2 ≠ 0 ∨
          (s.val + t.val) % 2 ≠ 0 ∨
          r.val + s.val < 2 ∨ 2 + s.val < r.val ∨ 2 + r.val < s.val ∨
          r.val + t.val < 2 ∨ 2 + t.val < r.val ∨ 2 + r.val < t.val ∨
          s.val + t.val < 2 ∨ 2 + t.val < s.val ∨ 2 + s.val < t.val := by omega
      simp [hc, hvanish r s t hnot]
  have hk3_r0 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 0 1 * Qrat5554 s 1 * Qrat5554 t 3 *
        tripleCount G u v w (0 : Fin 6).val s.val t.val) =
      Qrat5554 0 1 * Qrat5554 2 1 * Qrat5554 2 3 * tripleCount G u v w 0 2 2 := by
    refine (hk_row 3 0).trans ?_
    simp only [Fin.sum_univ_six]; norm_num
  have hk3_r1 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 1 1 * Qrat5554 s 1 * Qrat5554 t 3 *
        tripleCount G u v w (1 : Fin 6).val s.val t.val) =
      Qrat5554 1 1 * Qrat5554 1 1 * Qrat5554 1 3 * tripleCount G u v w 1 1 1 +
      Qrat5554 1 1 * Qrat5554 1 1 * Qrat5554 3 3 * tripleCount G u v w 1 1 3 +
      Qrat5554 1 1 * Qrat5554 3 1 * Qrat5554 1 3 * tripleCount G u v w 1 3 1 +
      Qrat5554 1 1 * Qrat5554 3 1 * Qrat5554 3 3 * tripleCount G u v w 1 3 3 := by
    refine (hk_row 3 1).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk3_r2 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 2 1 * Qrat5554 s 1 * Qrat5554 t 3 *
        tripleCount G u v w (2 : Fin 6).val s.val t.val) =
      Qrat5554 2 1 * Qrat5554 0 1 * Qrat5554 2 3 * tripleCount G u v w 2 0 2 +
      Qrat5554 2 1 * Qrat5554 2 1 * Qrat5554 0 3 * tripleCount G u v w 2 2 0 +
      Qrat5554 2 1 * Qrat5554 2 1 * Qrat5554 2 3 * tripleCount G u v w 2 2 2 +
      Qrat5554 2 1 * Qrat5554 2 1 * Qrat5554 4 3 * tripleCount G u v w 2 2 4 +
      Qrat5554 2 1 * Qrat5554 4 1 * Qrat5554 2 3 * tripleCount G u v w 2 4 2 +
      Qrat5554 2 1 * Qrat5554 4 1 * Qrat5554 4 3 * tripleCount G u v w 2 4 4 := by
    refine (hk_row 3 2).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk3_r3 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 3 1 * Qrat5554 s 1 * Qrat5554 t 3 *
        tripleCount G u v w (3 : Fin 6).val s.val t.val) =
      Qrat5554 3 1 * Qrat5554 1 1 * Qrat5554 1 3 * tripleCount G u v w 3 1 1 +
      Qrat5554 3 1 * Qrat5554 1 1 * Qrat5554 3 3 * tripleCount G u v w 3 1 3 +
      Qrat5554 3 1 * Qrat5554 3 1 * Qrat5554 1 3 * tripleCount G u v w 3 3 1 +
      Qrat5554 3 1 * Qrat5554 3 1 * Qrat5554 3 3 * tripleCount G u v w 3 3 3 +
      Qrat5554 3 1 * Qrat5554 3 1 * Qrat5554 5 3 * tripleCount G u v w 3 3 5 +
      Qrat5554 3 1 * Qrat5554 5 1 * Qrat5554 3 3 * tripleCount G u v w 3 5 3 +
      Qrat5554 3 1 * Qrat5554 5 1 * Qrat5554 5 3 * tripleCount G u v w 3 5 5 := by
    refine (hk_row 3 3).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk3_r4 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 4 1 * Qrat5554 s 1 * Qrat5554 t 3 *
        tripleCount G u v w (4 : Fin 6).val s.val t.val) =
      Qrat5554 4 1 * Qrat5554 2 1 * Qrat5554 2 3 * tripleCount G u v w 4 2 2 +
      Qrat5554 4 1 * Qrat5554 2 1 * Qrat5554 4 3 * tripleCount G u v w 4 2 4 +
      Qrat5554 4 1 * Qrat5554 4 1 * Qrat5554 2 3 * tripleCount G u v w 4 4 2 +
      Qrat5554 4 1 * Qrat5554 4 1 * Qrat5554 4 3 * tripleCount G u v w 4 4 4 := by
    refine (hk_row 3 4).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk3_r5 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 5 1 * Qrat5554 s 1 * Qrat5554 t 3 *
        tripleCount G u v w (5 : Fin 6).val s.val t.val) =
      Qrat5554 5 1 * Qrat5554 3 1 * Qrat5554 3 3 * tripleCount G u v w 5 3 3 +
      Qrat5554 5 1 * Qrat5554 3 1 * Qrat5554 5 3 * tripleCount G u v w 5 3 5 +
      Qrat5554 5 1 * Qrat5554 5 1 * Qrat5554 3 3 * tripleCount G u v w 5 5 3 +
      Qrat5554 5 1 * Qrat5554 5 1 * Qrat5554 5 3 * tripleCount G u v w 5 5 5 := by
    refine (hk_row 3 5).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk4_r0 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 0 1 * Qrat5554 s 1 * Qrat5554 t 4 *
        tripleCount G u v w (0 : Fin 6).val s.val t.val) =
      Qrat5554 0 1 * Qrat5554 2 1 * Qrat5554 2 4 * tripleCount G u v w 0 2 2 := by
    refine (hk_row 4 0).trans ?_
    simp only [Fin.sum_univ_six]; norm_num
  have hk4_r1 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 1 1 * Qrat5554 s 1 * Qrat5554 t 4 *
        tripleCount G u v w (1 : Fin 6).val s.val t.val) =
      Qrat5554 1 1 * Qrat5554 1 1 * Qrat5554 1 4 * tripleCount G u v w 1 1 1 +
      Qrat5554 1 1 * Qrat5554 1 1 * Qrat5554 3 4 * tripleCount G u v w 1 1 3 +
      Qrat5554 1 1 * Qrat5554 3 1 * Qrat5554 1 4 * tripleCount G u v w 1 3 1 +
      Qrat5554 1 1 * Qrat5554 3 1 * Qrat5554 3 4 * tripleCount G u v w 1 3 3 := by
    refine (hk_row 4 1).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk4_r2 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 2 1 * Qrat5554 s 1 * Qrat5554 t 4 *
        tripleCount G u v w (2 : Fin 6).val s.val t.val) =
      Qrat5554 2 1 * Qrat5554 0 1 * Qrat5554 2 4 * tripleCount G u v w 2 0 2 +
      Qrat5554 2 1 * Qrat5554 2 1 * Qrat5554 0 4 * tripleCount G u v w 2 2 0 +
      Qrat5554 2 1 * Qrat5554 2 1 * Qrat5554 2 4 * tripleCount G u v w 2 2 2 +
      Qrat5554 2 1 * Qrat5554 2 1 * Qrat5554 4 4 * tripleCount G u v w 2 2 4 +
      Qrat5554 2 1 * Qrat5554 4 1 * Qrat5554 2 4 * tripleCount G u v w 2 4 2 +
      Qrat5554 2 1 * Qrat5554 4 1 * Qrat5554 4 4 * tripleCount G u v w 2 4 4 := by
    refine (hk_row 4 2).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk4_r3 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 3 1 * Qrat5554 s 1 * Qrat5554 t 4 *
        tripleCount G u v w (3 : Fin 6).val s.val t.val) =
      Qrat5554 3 1 * Qrat5554 1 1 * Qrat5554 1 4 * tripleCount G u v w 3 1 1 +
      Qrat5554 3 1 * Qrat5554 1 1 * Qrat5554 3 4 * tripleCount G u v w 3 1 3 +
      Qrat5554 3 1 * Qrat5554 3 1 * Qrat5554 1 4 * tripleCount G u v w 3 3 1 +
      Qrat5554 3 1 * Qrat5554 3 1 * Qrat5554 3 4 * tripleCount G u v w 3 3 3 +
      Qrat5554 3 1 * Qrat5554 3 1 * Qrat5554 5 4 * tripleCount G u v w 3 3 5 +
      Qrat5554 3 1 * Qrat5554 5 1 * Qrat5554 3 4 * tripleCount G u v w 3 5 3 +
      Qrat5554 3 1 * Qrat5554 5 1 * Qrat5554 5 4 * tripleCount G u v w 3 5 5 := by
    refine (hk_row 4 3).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk4_r4 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 4 1 * Qrat5554 s 1 * Qrat5554 t 4 *
        tripleCount G u v w (4 : Fin 6).val s.val t.val) =
      Qrat5554 4 1 * Qrat5554 2 1 * Qrat5554 2 4 * tripleCount G u v w 4 2 2 +
      Qrat5554 4 1 * Qrat5554 2 1 * Qrat5554 4 4 * tripleCount G u v w 4 2 4 +
      Qrat5554 4 1 * Qrat5554 4 1 * Qrat5554 2 4 * tripleCount G u v w 4 4 2 +
      Qrat5554 4 1 * Qrat5554 4 1 * Qrat5554 4 4 * tripleCount G u v w 4 4 4 := by
    refine (hk_row 4 4).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  have hk4_r5 : (∑ s : Fin 6, ∑ t : Fin 6,
      Qrat5554 5 1 * Qrat5554 s 1 * Qrat5554 t 4 *
        tripleCount G u v w (5 : Fin 6).val s.val t.val) =
      Qrat5554 5 1 * Qrat5554 3 1 * Qrat5554 3 4 * tripleCount G u v w 5 3 3 +
      Qrat5554 5 1 * Qrat5554 3 1 * Qrat5554 5 4 * tripleCount G u v w 5 3 5 +
      Qrat5554 5 1 * Qrat5554 5 1 * Qrat5554 3 4 * tripleCount G u v w 5 5 3 +
      Qrat5554 5 1 * Qrat5554 5 1 * Qrat5554 5 4 * tripleCount G u v w 5 5 5 := by
    refine (hk_row 4 5).trans ?_
    simp only [Fin.sum_univ_six]; norm_num; ring
  rw [Fin.sum_univ_six, hk3_r0, hk3_r1, hk3_r2, hk3_r3, hk3_r4, hk3_r5,
    h022, h202, h220] at hk3
  rw [Fin.sum_univ_six, hk4_r0, hk4_r1, hk4_r2, hk4_r3, hk4_r4, hk4_r5,
    h022, h202, h220] at hk4
  norm_num [Qrat5554] at hk3 hk4
  -- Line-sum equations along left, middle, and right coordinates
  have hline_left : ∀ j h : Fin 6,
      (∑ i : Fin 6, tripleCount G u v w i.val j.val h.val) =
      ∑ i : Fin 6,
        if decide ((i.val + j.val) % 2 = 0 ∧ (i.val + h.val) % 2 = 0 ∧
           (j.val + h.val) % 2 = 0 ∧
           2 ≤ i.val + j.val ∧ i.val ≤ 2 + j.val ∧ j.val ≤ 2 + i.val ∧
           2 ≤ i.val + h.val ∧ i.val ≤ 2 + h.val ∧ h.val ≤ 2 + i.val ∧
           2 ≤ j.val + h.val ∧ j.val ≤ 2 + h.val ∧ h.val ≤ 2 + j.val)
        then tripleCount G u v w i.val j.val h.val else 0 := by
    intro j h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hc : (i.val + j.val) % 2 = 0 ∧ (i.val + h.val) % 2 = 0 ∧
        (j.val + h.val) % 2 = 0 ∧
        2 ≤ i.val + j.val ∧ i.val ≤ 2 + j.val ∧ j.val ≤ 2 + i.val ∧
        2 ≤ i.val + h.val ∧ i.val ≤ 2 + h.val ∧ h.val ≤ 2 + i.val ∧
        2 ≤ j.val + h.val ∧ j.val ≤ 2 + h.val ∧ h.val ≤ 2 + j.val
    · simp [hc]
    · have hnot : (i.val + j.val) % 2 ≠ 0 ∨ (i.val + h.val) % 2 ≠ 0 ∨
          (j.val + h.val) % 2 ≠ 0 ∨
          i.val + j.val < 2 ∨ 2 + j.val < i.val ∨ 2 + i.val < j.val ∨
          i.val + h.val < 2 ∨ 2 + h.val < i.val ∨ 2 + i.val < h.val ∨
          j.val + h.val < 2 ∨ 2 + h.val < j.val ∨ 2 + j.val < h.val := by omega
      simp [hc, hvanish i j h hnot]
  have hline_mid : ∀ i h : Fin 6,
      (∑ j : Fin 6, tripleCount G u v w i.val j.val h.val) =
      ∑ j : Fin 6,
        if decide ((i.val + j.val) % 2 = 0 ∧ (i.val + h.val) % 2 = 0 ∧
           (j.val + h.val) % 2 = 0 ∧
           2 ≤ i.val + j.val ∧ i.val ≤ 2 + j.val ∧ j.val ≤ 2 + i.val ∧
           2 ≤ i.val + h.val ∧ i.val ≤ 2 + h.val ∧ h.val ≤ 2 + i.val ∧
           2 ≤ j.val + h.val ∧ j.val ≤ 2 + h.val ∧ h.val ≤ 2 + j.val)
        then tripleCount G u v w i.val j.val h.val else 0 := by
    intro i h
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hc : (i.val + j.val) % 2 = 0 ∧ (i.val + h.val) % 2 = 0 ∧
        (j.val + h.val) % 2 = 0 ∧
        2 ≤ i.val + j.val ∧ i.val ≤ 2 + j.val ∧ j.val ≤ 2 + i.val ∧
        2 ≤ i.val + h.val ∧ i.val ≤ 2 + h.val ∧ h.val ≤ 2 + i.val ∧
        2 ≤ j.val + h.val ∧ j.val ≤ 2 + h.val ∧ h.val ≤ 2 + j.val
    · simp [hc]
    · have hnot : (i.val + j.val) % 2 ≠ 0 ∨ (i.val + h.val) % 2 ≠ 0 ∨
          (j.val + h.val) % 2 ≠ 0 ∨
          i.val + j.val < 2 ∨ 2 + j.val < i.val ∨ 2 + i.val < j.val ∨
          i.val + h.val < 2 ∨ 2 + h.val < i.val ∨ 2 + i.val < h.val ∨
          j.val + h.val < 2 ∨ 2 + h.val < j.val ∨ 2 + j.val < h.val := by omega
      simp [hc, hvanish i j h hnot]
  have hline_right : ∀ i j : Fin 6,
      (∑ h : Fin 6, tripleCount G u v w i.val j.val h.val) =
      ∑ h : Fin 6,
        if decide ((i.val + j.val) % 2 = 0 ∧ (i.val + h.val) % 2 = 0 ∧
           (j.val + h.val) % 2 = 0 ∧
           2 ≤ i.val + j.val ∧ i.val ≤ 2 + j.val ∧ j.val ≤ 2 + i.val ∧
           2 ≤ i.val + h.val ∧ i.val ≤ 2 + h.val ∧ h.val ≤ 2 + i.val ∧
           2 ≤ j.val + h.val ∧ j.val ≤ 2 + h.val ∧ h.val ≤ 2 + j.val)
        then tripleCount G u v w i.val j.val h.val else 0 := by
    intro i j
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hc : (i.val + j.val) % 2 = 0 ∧ (i.val + h.val) % 2 = 0 ∧
        (j.val + h.val) % 2 = 0 ∧
        2 ≤ i.val + j.val ∧ i.val ≤ 2 + j.val ∧ j.val ≤ 2 + i.val ∧
        2 ≤ i.val + h.val ∧ i.val ≤ 2 + h.val ∧ h.val ≤ 2 + i.val ∧
        2 ≤ j.val + h.val ∧ j.val ≤ 2 + h.val ∧ h.val ≤ 2 + j.val
    · simp [hc]
    · have hnot : (i.val + j.val) % 2 ≠ 0 ∨ (i.val + h.val) % 2 ≠ 0 ∨
          (j.val + h.val) % 2 ≠ 0 ∨
          i.val + j.val < 2 ∨ 2 + j.val < i.val ∨ 2 + i.val < j.val ∨
          i.val + h.val < 2 ∨ 2 + h.val < i.val ∨ 2 + i.val < h.val ∨
          j.val + h.val < 2 ∨ 2 + h.val < j.val ∨ 2 + j.val < h.val := by omega
      simp [hc, hvanish i j h hnot]
  have hl_11 := sum_tripleCount_left hG u v w
    (j := (1 : Fin 6).val) (h := (1 : Fin 6).val) (by omega) (by omega)
  have hm_11 := sum_tripleCount_mid hG u v w
    (i := (1 : Fin 6).val) (h := (1 : Fin 6).val) (by omega) (by omega)
  have hr_11 := sum_tripleCount_right hG u v w
    (i := (1 : Fin 6).val) (j := (1 : Fin 6).val) (by omega) (by omega)
  have hl_13 := sum_tripleCount_left hG u v w
    (j := (1 : Fin 6).val) (h := (3 : Fin 6).val) (by omega) (by omega)
  have hm_13 := sum_tripleCount_mid hG u v w
    (i := (1 : Fin 6).val) (h := (3 : Fin 6).val) (by omega) (by omega)
  have hr_13 := sum_tripleCount_right hG u v w
    (i := (1 : Fin 6).val) (j := (3 : Fin 6).val) (by omega) (by omega)
  have hl_22 := sum_tripleCount_left hG u v w
    (j := (2 : Fin 6).val) (h := (2 : Fin 6).val) (by omega) (by omega)
  have hm_22 := sum_tripleCount_mid hG u v w
    (i := (2 : Fin 6).val) (h := (2 : Fin 6).val) (by omega) (by omega)
  have hr_22 := sum_tripleCount_right hG u v w
    (i := (2 : Fin 6).val) (j := (2 : Fin 6).val) (by omega) (by omega)
  have hl_24 := sum_tripleCount_left hG u v w
    (j := (2 : Fin 6).val) (h := (4 : Fin 6).val) (by omega) (by omega)
  have hm_24 := sum_tripleCount_mid hG u v w
    (i := (2 : Fin 6).val) (h := (4 : Fin 6).val) (by omega) (by omega)
  have hr_24 := sum_tripleCount_right hG u v w
    (i := (2 : Fin 6).val) (j := (4 : Fin 6).val) (by omega) (by omega)
  have hl_42 := sum_tripleCount_left hG u v w
    (j := (4 : Fin 6).val) (h := (2 : Fin 6).val) (by omega) (by omega)
  have hm_42 := sum_tripleCount_mid hG u v w
    (i := (4 : Fin 6).val) (h := (2 : Fin 6).val) (by omega) (by omega)
  have hr_42 := sum_tripleCount_right hG u v w
    (i := (4 : Fin 6).val) (j := (2 : Fin 6).val) (by omega) (by omega)
  have hl_33 := sum_tripleCount_left hG u v w
    (j := (3 : Fin 6).val) (h := (3 : Fin 6).val) (by omega) (by omega)
  have hm_33 := sum_tripleCount_mid hG u v w
    (i := (3 : Fin 6).val) (h := (3 : Fin 6).val) (by omega) (by omega)
  have hr_33 := sum_tripleCount_right hG u v w
    (i := (3 : Fin 6).val) (j := (3 : Fin 6).val) (by omega) (by omega)
  have hl_35 := sum_tripleCount_left hG u v w
    (j := (3 : Fin 6).val) (h := (5 : Fin 6).val) (by omega) (by omega)
  have hm_35 := sum_tripleCount_mid hG u v w
    (i := (3 : Fin 6).val) (h := (5 : Fin 6).val) (by omega) (by omega)
  have hr_35 := sum_tripleCount_right hG u v w
    (i := (3 : Fin 6).val) (j := (5 : Fin 6).val) (by omega) (by omega)
  have hl_44 := sum_tripleCount_left hG u v w
    (j := (4 : Fin 6).val) (h := (4 : Fin 6).val) (by omega) (by omega)
  have hm_44 := sum_tripleCount_mid hG u v w
    (i := (4 : Fin 6).val) (h := (4 : Fin 6).val) (by omega) (by omega)
  have hr_44 := sum_tripleCount_right hG u v w
    (i := (4 : Fin 6).val) (j := (4 : Fin 6).val) (by omega) (by omega)
  have hl_55 := sum_tripleCount_left hG u v w
    (j := (5 : Fin 6).val) (h := (5 : Fin 6).val) (by omega) (by omega)
  have hm_55 := sum_tripleCount_mid hG u v w
    (i := (5 : Fin 6).val) (h := (5 : Fin 6).val) (by omega) (by omega)
  have hr_55 := sum_tripleCount_right hG u v w
    (i := (5 : Fin 6).val) (j := (5 : Fin 6).val) (by omega) (by omega)
  rw [hvw, intersectionNumberQ_array5554_two 1 1,
    ← Fin.sum_univ_eq_sum_range, hline_left 1 1, Fin.sum_univ_six] at hl_11
  rw [huw, intersectionNumberQ_array5554_two 1 1,
    ← Fin.sum_univ_eq_sum_range, hline_mid 1 1, Fin.sum_univ_six] at hm_11
  rw [huv, intersectionNumberQ_array5554_two 1 1,
    ← Fin.sum_univ_eq_sum_range, hline_right 1 1, Fin.sum_univ_six] at hr_11
  rw [hvw, intersectionNumberQ_array5554_two 1 3,
    ← Fin.sum_univ_eq_sum_range, hline_left 1 3, Fin.sum_univ_six] at hl_13
  rw [huw, intersectionNumberQ_array5554_two 1 3,
    ← Fin.sum_univ_eq_sum_range, hline_mid 1 3, Fin.sum_univ_six] at hm_13
  rw [huv, intersectionNumberQ_array5554_two 1 3,
    ← Fin.sum_univ_eq_sum_range, hline_right 1 3, Fin.sum_univ_six] at hr_13
  rw [hvw, intersectionNumberQ_array5554_two 2 2,
    ← Fin.sum_univ_eq_sum_range, hline_left 2 2, Fin.sum_univ_six] at hl_22
  rw [huw, intersectionNumberQ_array5554_two 2 2,
    ← Fin.sum_univ_eq_sum_range, hline_mid 2 2, Fin.sum_univ_six] at hm_22
  rw [huv, intersectionNumberQ_array5554_two 2 2,
    ← Fin.sum_univ_eq_sum_range, hline_right 2 2, Fin.sum_univ_six] at hr_22
  rw [hvw, intersectionNumberQ_array5554_two 2 4,
    ← Fin.sum_univ_eq_sum_range, hline_left 2 4, Fin.sum_univ_six] at hl_24
  rw [huw, intersectionNumberQ_array5554_two 2 4,
    ← Fin.sum_univ_eq_sum_range, hline_mid 2 4, Fin.sum_univ_six] at hm_24
  rw [huv, intersectionNumberQ_array5554_two 2 4,
    ← Fin.sum_univ_eq_sum_range, hline_right 2 4, Fin.sum_univ_six] at hr_24
  rw [hvw, intersectionNumberQ_array5554_two 4 2,
    ← Fin.sum_univ_eq_sum_range, hline_left 4 2, Fin.sum_univ_six] at hl_42
  rw [huw, intersectionNumberQ_array5554_two 4 2,
    ← Fin.sum_univ_eq_sum_range, hline_mid 4 2, Fin.sum_univ_six] at hm_42
  rw [huv, intersectionNumberQ_array5554_two 4 2,
    ← Fin.sum_univ_eq_sum_range, hline_right 4 2, Fin.sum_univ_six] at hr_42
  rw [hvw, intersectionNumberQ_array5554_two 3 3,
    ← Fin.sum_univ_eq_sum_range, hline_left 3 3, Fin.sum_univ_six] at hl_33
  rw [huw, intersectionNumberQ_array5554_two 3 3,
    ← Fin.sum_univ_eq_sum_range, hline_mid 3 3, Fin.sum_univ_six] at hm_33
  rw [huv, intersectionNumberQ_array5554_two 3 3,
    ← Fin.sum_univ_eq_sum_range, hline_right 3 3, Fin.sum_univ_six] at hr_33
  rw [hvw, intersectionNumberQ_array5554_two 3 5,
    ← Fin.sum_univ_eq_sum_range, hline_left 3 5, Fin.sum_univ_six] at hl_35
  rw [huw, intersectionNumberQ_array5554_two 3 5,
    ← Fin.sum_univ_eq_sum_range, hline_mid 3 5, Fin.sum_univ_six] at hm_35
  rw [huv, intersectionNumberQ_array5554_two 3 5,
    ← Fin.sum_univ_eq_sum_range, hline_right 3 5, Fin.sum_univ_six] at hr_35
  rw [hvw, intersectionNumberQ_array5554_two 4 4,
    ← Fin.sum_univ_eq_sum_range, hline_left 4 4, Fin.sum_univ_six] at hl_44
  rw [huw, intersectionNumberQ_array5554_two 4 4,
    ← Fin.sum_univ_eq_sum_range, hline_mid 4 4, Fin.sum_univ_six] at hm_44
  rw [huv, intersectionNumberQ_array5554_two 4 4,
    ← Fin.sum_univ_eq_sum_range, hline_right 4 4, Fin.sum_univ_six] at hr_44
  rw [hvw, intersectionNumberQ_array5554_two 5 5,
    ← Fin.sum_univ_eq_sum_range, hline_left 5 5, Fin.sum_univ_six] at hl_55
  rw [huw, intersectionNumberQ_array5554_two 5 5,
    ← Fin.sum_univ_eq_sum_range, hline_mid 5 5, Fin.sum_univ_six] at hm_55
  rw [huv, intersectionNumberQ_array5554_two 5 5,
    ← Fin.sum_univ_eq_sum_range, hline_right 5 5, Fin.sum_univ_six] at hr_55
  norm_num
    at hl_11 hm_11 hr_11 hl_13 hm_13 hr_13 hl_22 hm_22 hr_22 hl_24 hm_24 hr_24
       hl_42 hm_42 hr_42 hl_33 hm_33 hr_33 hl_35 hm_35 hr_35 hl_44 hm_44 hr_44
       hl_55 hm_55 hr_55
  rw [h022] at hl_22
  rw [h202] at hm_22
  rw [h220] at hr_22
  have h555 : tripleCount G u v w 5 5 5 = 20 - 12 * tripleCount G u v w 1 1 1 := by
    linarith
  have hnonneg : 0 ≤ tripleCount G u v w 5 5 5 := tripleCount_nonneg G u v w 5 5 5
  have hrat_le : 12 * (G.tripleIntersectionCount u v w 1 1 1 : ℚ) ≤ 20 := by
    change 12 * tripleCount G u v w 1 1 1 ≤ 20
    linarith
  have hnat_le : 12 * G.tripleIntersectionCount u v w 1 1 1 ≤ 20 := by
    exact_mod_cast hrat_le
  omega

/-! ### 4. Nonexistence for Array `{55, 54, 50, 35, 10; 1, 5, 20, 45, 55}` (Theorem 7) -/

/-- **Theorem 7 (`thm:5554:nonex`)**: No finite distance-regular graph has intersection array
$\{55, 54, 50, 35, 10; 1, 5, 20, 45, 55\}$. -/
theorem isDistanceRegular_array5554_false {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 55 5 array5554) : False := by
  classical
  obtain ⟨u, v, huv⟩ :=
    hG.connected.exists_dist_eq_of_le_diam (l := 2) (by rw [hG.diam_eq]; omega)
  let S11 : Finset V := G.distSphereFinset u 1 ∩ G.distSphereFinset v 1
  let S22 : Finset V := G.distSphereFinset u 2 ∩ G.distSphereFinset v 2
  have hS11_card : S11.card = 5 := by
    have hcnt := (hG.commonSphereCount_cast_eq huv (i := 1) (j := 1) (by omega) (by omega)).trans
      (intersectionNumberQ_array5554_two 1 1)
    norm_num at hcnt
    have hcoe : ((S11 : Set V)) = G.distSphere u 1 ∩ G.distSphere v 1 := by
      simp [S11, coe_distSphereFinset]
    rw [← Set.ncard_coe_finset, hcoe, ← commonSphereCount_def]
    exact_mod_cast hcnt
  have hS22_card : S22.card = 243 := by
    have hcnt := (hG.commonSphereCount_cast_eq huv (i := 2) (j := 2) (by omega) (by omega)).trans
      (intersectionNumberQ_array5554_two 2 2)
    norm_num at hcnt
    have hcoe : ((S22 : Set V)) = G.distSphere u 2 ∩ G.distSphere v 2 := by
      simp [S22, coe_distSphereFinset]
    rw [← Set.ncard_coe_finset, hcoe, ← commonSphereCount_def]
    exact_mod_cast hcnt
  have huv_ne : u ≠ v := by
    rintro rfl
    simp at huv
  have hdeg_x : ∀ x ∈ S11, (S22.filter fun w ↦ G.Adj x w).card = 53 := by
    intro x hx
    simp only [S11, Finset.mem_inter, hG.connected.mem_distSphereFinset_iff] at hx
    have hset : S22.filter (fun w ↦ G.Adj x w) = (G.distSphereFinset x 1) \ {u, v} := by
      ext w
      simp only [S22, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, hG.connected.mem_distSphereFinset_iff,
        ← G.dist_eq_one_iff_adj]
      constructor
      · rintro ⟨⟨huw, hvw⟩, hxw⟩
        refine ⟨hxw, ?_⟩
        rintro (rfl | rfl) <;> simp at huw hvw
      · rintro ⟨hxw, hne⟩
        push Not at hne
        have hu_le : G.dist u w ≤ 2 := by
          calc G.dist u w ≤ G.dist u x + G.dist x w :=
                hG.connected.dist_triangle (u := u) (v := x) (w := w)
            _ = 2 := by omega
        have hv_le : G.dist v w ≤ 2 := by
          calc G.dist v w ≤ G.dist v x + G.dist x w :=
                hG.connected.dist_triangle (u := v) (v := x) (w := w)
            _ = 2 := by omega
        have hu_ne0 : G.dist u w ≠ 0 := by
          intro h0
          exact hne.1 ((hG.connected.dist_eq_zero_iff).mp h0).symm
        have hv_ne0 : G.dist v w ≠ 0 := by
          intro h0
          exact hne.2 ((hG.connected.dist_eq_zero_iff).mp h0).symm
        have hu_par := dist_parity_of_bipartite hG (fun _ hl ↦ array5554_aVal_le hl) u x w
        have hv_par := dist_parity_of_bipartite hG (fun _ hl ↦ array5554_aVal_le hl) v x w
        exact ⟨⟨by omega, by omega⟩, hxw⟩
    have hu_mem : u ∈ G.distSphereFinset x 1 := by
      rw [hG.connected.mem_distSphereFinset_iff, SimpleGraph.dist_comm]; exact hx.1
    have hv_mem : v ∈ G.distSphereFinset x 1 := by
      rw [hG.connected.mem_distSphereFinset_iff, SimpleGraph.dist_comm]; exact hx.2
    have hsub : ({u, v} : Finset V) ⊆ G.distSphereFinset x 1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [hset, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      hG.card_distSphereFinset_one x, Finset.card_pair huv_ne]
  let Ebip : Finset (V × V) := (S11 ×ˢ S22).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hEbip_left : Ebip.card = 265 := by
    have hfiber : Ebip.card = ∑ x ∈ S11, (S22.filter fun w ↦ G.Adj x w).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p _ ↦ ⟨p.1, p.2⟩)
        (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrArg Sigma.fst h)
          (by simpa using congrArg Sigma.snd h))
        (fun q hq ↦ ?_)
      · simp only [Ebip, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hp.1.1, hp.1.2, hp.2⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter] at hq
        exact ⟨(q.1, q.2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq.1, hq.2.1⟩, hq.2.2⟩, rfl⟩
    rw [hfiber, Finset.sum_congr rfl hdeg_x, Finset.sum_const, hS11_card]
    norm_num
  have hEbip_right : Ebip.card = ∑ w ∈ S22, G.tripleIntersectionCount u v w 1 1 1 := by
    have hfiber : Ebip.card = ∑ w ∈ S22, (S11.filter fun x ↦ G.Adj w x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrArg Sigma.snd h)
          (by simpa using congrArg Sigma.fst h))
        (fun q hq ↦ ?_)
      · simp only [Ebip, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_sigma, Finset.mem_filter]
        exact ⟨hp.1.2, hp.1.1, hp.2.symm⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter] at hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hq.2.1, hq.1⟩, hq.2.2.symm⟩, rfl⟩
    rw [hfiber]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [tripleIntersectionCount_eq_card]
    congr 1
    ext x
    simp only [S11, Finset.mem_filter, Finset.mem_inter, mem_distSphereFinset,
      Finset.mem_univ, true_and, ← G.dist_eq_one_iff_adj,
      ← hG.connected.mem_distSphereFinset_iff, and_assoc]
  have hsum_le : ∑ w ∈ S22, G.tripleIntersectionCount u v w 1 1 1 ≤ 243 := by
    calc ∑ w ∈ S22, G.tripleIntersectionCount u v w 1 1 1
        ≤ ∑ _w ∈ S22, 1 := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          simp only [S22, Finset.mem_inter, hG.connected.mem_distSphereFinset_iff] at hw
          exact tripleIntersectionCount_one_one_one_le_one hG huv hw.1 hw.2
      _ = 243 := by simp [hS22_card]
  omega

/-- **Theorem 7 (`thm:5554:nonex`, existential form)**: There exists no finite distance-regular
graph with intersection array $\{55, 54, 50, 35, 10; 1, 5, 20, 45, 55\}$. -/
theorem not_exists_isDistanceRegular_array5554 :
    ¬ ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V), G.IsDistanceRegular 55 5 array5554 := by
  rintro ⟨V, _, G, hG⟩
  exact isDistanceRegular_array5554_false hG

end Papers.arxiv_1803_10797
