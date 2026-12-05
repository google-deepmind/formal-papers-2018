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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonexistence of a Distance-Regular Graph with Intersection Array `{234, 165, 12; 1, 30, 198}`

This module formalizes Section 5 (Theorem 5 / `thm:234:nonex`) of Janoš Vidali, *Using symbolic
computation to prove nonexistence of distance-regular graphs* (`arXiv:1803.10797v2`), proving that
no finite simple distance-regular graph exists with valency `234`, diameter `3`, and intersection
array `{234, 165, 12; 1, 30, 198}`.

## Proof Outline

1. **Parameters and sphere sizes**: From $\{234, 165, 12; 1, 30, 198\}$, the distance spheres have
   cardinalities $k_0 = 1$, $k_1 = 234$, $k_2 = 1287$, $k_3 = 78$, so $|V| = 1600$.
2. **Eigenmatrices and vanishing Krein parameters**: The adjacency matrix $A_1$ satisfies
   $(A_1 - 234 I)(A_1 - 54 I)(A_1 - 14 I)(A_1 + 6 I) = 0$, determining the eigenmatrices $P$ and
   $Q$ and yielding $q^1_{22} = q^2_{12} = q^2_{21} = 0$.
3. **Triple intersection contradiction**: Since $p^3_{33} = 8 > 0$, there exist three vertices
   $(u, v, w)$ pairwise at distance $3$. Combining the line-sum identities with the three
   Coolsaet–Jurišić Krein vanishing equations expresses $\begin{bmatrix} u & v & w \\ 3 & 3 & 2
   \end{bmatrix} = -17 - 4 \begin{bmatrix} u & v & w \\ 3 & 3 & 3 \end{bmatrix}$, contradicting
   nonnegativity of triple intersection numbers.
-/

@[expose] public section

namespace Papers.arxiv_1803_10797

open SimpleGraph

variable {V : Type*}

/-! ### 1. Intersection Array and Sphere Cardinalities -/

/-- The intersection array $\{234, 165, 12; 1, 30, 198\}$ of diameter `3` and valency `234`. -/
def array234 : SimpleGraph.IntersectionArray 3 where
  b := ![234, 165, 12]
  c := ![1, 30, 198]

@[simp]
theorem array234_b (i : Fin 3) : array234.b i = (![234, 165, 12] : Fin 3 → ℕ) i := rfl

@[simp]
theorem array234_c (i : Fin 3) : array234.c i = (![1, 30, 198] : Fin 3 → ℕ) i := rfl

private lemma array234_bVal_0 : array234.bVal 0 = 234 := by decide
private lemma array234_bVal_1 : array234.bVal 1 = 165 := by decide
private lemma array234_bVal_2 : array234.bVal 2 = 12 := by decide
private lemma array234_bVal_3 : array234.bVal 3 = 0 := by decide

private lemma array234_cVal_0 : array234.cVal 0 = 0 := by decide
private lemma array234_cVal_1 : array234.cVal 1 = 1 := by decide
private lemma array234_cVal_2 : array234.cVal 2 = 30 := by decide
private lemma array234_cVal_3 : array234.cVal 3 = 198 := by decide
private lemma array234_cVal_4 : array234.cVal 4 = 0 := by decide

private lemma array234_aVal_0 : array234.aVal 234 0 = 0 := by decide
private lemma array234_aVal_1 : array234.aVal 234 1 = 68 := by decide
private lemma array234_aVal_2 : array234.aVal 234 2 = 192 := by decide
private lemma array234_aVal_3 : array234.aVal 234 3 = 36 := by decide

private lemma eval_array234_pQ {h i j : ℕ} :
    array234.intersectionNumberQ 234 h (i + 2) j =
      ((array234.bVal h : ℚ) * array234.intersectionNumberQ 234 (h + 1) (i + 1) j +
       (array234.aVal 234 h : ℚ) * array234.intersectionNumberQ 234 h (i + 1) j +
       (if 0 < h then (array234.cVal h : ℚ) * array234.intersectionNumberQ 234 (h - 1) (i + 1) j
        else 0) -
       (array234.bVal i : ℚ) * array234.intersectionNumberQ 234 h i j -
       (array234.aVal 234 (i + 1) : ℚ) * array234.intersectionNumberQ 234 h (i + 1) j) /
      (array234.cVal (i + 2) : ℚ) :=
  IntersectionArray.intersectionNumberQ_succ_succ array234 234 h i j

private lemma array234_k0Q : array234.intersectionNumberQ 234 0 0 0 = 1 := by norm_num
private lemma array234_k1Q : array234.intersectionNumberQ 234 0 1 1 = 234 := by norm_num

private lemma array234_k2Q : array234.intersectionNumberQ 234 0 2 2 = 1287 := by
  rw [eval_array234_pQ]
  norm_num

private lemma array234_k3Q : array234.intersectionNumberQ 234 0 3 3 = 78 := by
  rw [eval_array234_pQ, eval_array234_pQ, eval_array234_pQ]
  norm_num [array234_aVal_0, array234_aVal_1, array234_aVal_2, array234_aVal_3]

private lemma card_distSphereFinset_eq_of_pQ [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) (u : V) {j n : ℕ} (hj : j ≤ 3)
    (hp : array234.intersectionNumberQ 234 0 j j = (n : ℚ)) :
    (G.distSphereFinset u j).card = n := by
  have hcast := hG.commonSphereCount_cast_eq (u := u) (v := u) dist_self hj hj
  rw [commonSphereCount_def, Set.inter_self, ← coe_distSphereFinset, Set.ncard_coe_finset, hp]
    at hcast
  exact Nat.cast_injective hcast

private lemma card_distSphereFinset_values [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) (u : V) :
    (G.distSphereFinset u 0).card = 1 ∧
      (G.distSphereFinset u 1).card = 234 ∧
      (G.distSphereFinset u 2).card = 1287 ∧
      (G.distSphereFinset u 3).card = 78 :=
  ⟨card_distSphereFinset_eq_of_pQ hG u (by omega) array234_k0Q,
   card_distSphereFinset_eq_of_pQ hG u (by omega) array234_k1Q,
   card_distSphereFinset_eq_of_pQ hG u (by omega) array234_k2Q,
   card_distSphereFinset_eq_of_pQ hG u (by omega) array234_k3Q⟩

private lemma card_vertex_eq_1600 [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) : Fintype.card V = 1600 := by
  classical
  obtain ⟨u⟩ := hG.connected.nonempty
  have huniv : (Finset.univ : Finset V) =
      (Finset.range 4).biUnion fun j ↦ G.distSphereFinset u j := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
      hG.connected.mem_distSphereFinset_iff, true_iff]
    refine ⟨G.dist u v, ?_, rfl⟩
    have hle : G.dist u v ≤ G.diam := hG.connected.dist_le_diam_of_finite u v
    rw [hG.diam_eq] at hle
    omega
  have hdisj : ((Finset.range 4 : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j ↦ G.distSphereFinset u j) := by
    intro i _ j _ hij
    change Disjoint (G.distSphereFinset u i) (G.distSphereFinset u j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rw [hG.connected.mem_distSphereFinset_iff] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  have hcard : Fintype.card V = ∑ j ∈ Finset.range 4, (G.distSphereFinset u j).card := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
  obtain ⟨hk0, hk1, hk2, hk3⟩ := card_distSphereFinset_values hG u
  rw [hcard, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hk0, hk1, hk2, hk3]

/-! ### 2. Distance-Matrix Recurrences and Minimal Polynomial -/

private lemma array234_A1_mul_A0 [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) :
    G.distMatrix 1 * G.distMatrix 0 = G.distMatrix 1 := by
  have h := hG.distMatrix_one_mul 0
  simp only [lt_irrefl, ↓reduceIte, zero_add, array234_aVal_0, array234_cVal_1, Nat.cast_zero,
    Nat.cast_one, zero_smul, one_smul, add_zero] at h
  exact h

private lemma array234_A1_mul_A1 [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) :
    G.distMatrix 1 * G.distMatrix 1 =
      (234 : ℝ) • G.distMatrix 0 + (68 : ℝ) • G.distMatrix 1 + (30 : ℝ) • G.distMatrix 2 := by
  have h := hG.distMatrix_one_mul 1
  simp only [Nat.zero_lt_succ, ↓reduceIte, array234_aVal_1] at h
  norm_num [array234_bVal_0, array234_cVal_2] at h
  exact h

private lemma array234_A1_mul_A2 [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) :
    G.distMatrix 1 * G.distMatrix 2 =
      (165 : ℝ) • G.distMatrix 1 + (192 : ℝ) • G.distMatrix 2 + (198 : ℝ) • G.distMatrix 3 := by
  have h := hG.distMatrix_one_mul 2
  simp only [Nat.zero_lt_succ, ↓reduceIte, array234_aVal_2] at h
  norm_num [array234_bVal_1, array234_cVal_3] at h
  exact h

private lemma array234_A1_mul_A3 [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) :
    G.distMatrix 1 * G.distMatrix 3 =
      (12 : ℝ) • G.distMatrix 2 + (36 : ℝ) • G.distMatrix 3 := by
  have h := hG.distMatrix_one_mul 3
  simp only [Nat.zero_lt_succ, ↓reduceIte, array234_aVal_3] at h
  norm_num [array234_bVal_2, array234_cVal_4] at h
  exact h

private lemma distMatrix_mul_one_eq_transpose [Fintype V] (G : SimpleGraph V) (i : ℕ) :
    G.distMatrix i * G.distMatrix 1 = (G.distMatrix 1 * G.distMatrix i).transpose := by
  rw [Matrix.transpose_mul, distMatrix_transpose, distMatrix_transpose]

private lemma array234_annihilating_poly [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) :
    ((List.ofFn fun r : Fin 4 ↦
      G.distMatrix 1 - (![234, 54, 14, -6] : Fin 4 → ℝ) r • G.distMatrix 0).prod) = 0 := by
  set A0 : Matrix V V ℝ := G.distMatrix 0
  set A1 : Matrix V V ℝ := G.distMatrix 1
  set A2 : Matrix V V ℝ := G.distMatrix 2
  set A3 : Matrix V V ℝ := G.distMatrix 3
  have h00 : A0 * A0 = A0 := by simp [A0, distMatrix_zero]
  have h10 : A1 * A0 = A1 := array234_A1_mul_A0 hG
  have h01 : A0 * A1 = A1 := by simp [A0, A1, distMatrix_zero]
  have h20 : A2 * A0 = A2 := by simp [A0, A2, distMatrix_zero]
  have h30 : A3 * A0 = A3 := by simp [A0, A3, distMatrix_zero]
  have h11 : A1 * A1 = (234 : ℝ) • A0 + (68 : ℝ) • A1 + (30 : ℝ) • A2 :=
    array234_A1_mul_A1 hG
  have h21 : A2 * A1 = (165 : ℝ) • A1 + (192 : ℝ) • A2 + (198 : ℝ) • A3 := by
    rw [distMatrix_mul_one_eq_transpose G 2, array234_A1_mul_A2 hG]
    simp [Matrix.transpose_add, Matrix.transpose_smul, distMatrix_transpose]; rfl
  have h31 : A3 * A1 = (12 : ℝ) • A2 + (36 : ℝ) • A3 := by
    rw [distMatrix_mul_one_eq_transpose G 3, array234_A1_mul_A3 hG]
    simp [Matrix.transpose_add, Matrix.transpose_smul, distMatrix_transpose]; rfl
  have hstep1 : (A1 - (234 : ℝ) • A0) * (A1 + (6 : ℝ) • A0) =
      (-1170 : ℝ) • A0 + (-160 : ℝ) • A1 + (30 : ℝ) • A2 := by
    rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, h11, h10, h01, h00]
    module
  have hstep2 : ((A1 - (234 : ℝ) • A0) * (A1 + (6 : ℝ) • A0)) * (A1 - (14 : ℝ) • A0) =
      (-21060 : ℝ) • A0 + (-4860 : ℝ) • A1 + (540 : ℝ) • A2 + (5940 : ℝ) • A3 := by
    rw [hstep1, mul_sub, add_mul, add_mul, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, h01, h11, h21, h00, h10, h20]
    module
  have hstep3 : (((A1 - (234 : ℝ) • A0) * (A1 + (6 : ℝ) • A0)) * (A1 - (14 : ℝ) • A0)) *
      (A1 - (54 : ℝ) • A0) = 0 := by
    rw [hstep2, mul_sub, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      h01, h11, h21, h31, h00, h10, h20, h30]
    module
  have hcomm : ∀ a b : ℝ,
      (A1 - a • A0) * (A1 - b • A0) = (A1 - b • A0) * (A1 - a • A0) := by
    intro a b
    rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, h10, h01, h00, smul_smul, smul_smul, mul_comm a b]
    module
  have hprod_eq : (A1 - (234 : ℝ) • A0) * (A1 - (54 : ℝ) • A0) *
      (A1 - (14 : ℝ) • A0) * (A1 - (-6 : ℝ) • A0) = 0 := by
    have hneg : A1 - (-6 : ℝ) • A0 = A1 + (6 : ℝ) • A0 := by module
    calc (A1 - (234 : ℝ) • A0) * (A1 - (54 : ℝ) • A0) *
          (A1 - (14 : ℝ) • A0) * (A1 - (-6 : ℝ) • A0)
        = ((A1 - (234 : ℝ) • A0) * ((A1 - (54 : ℝ) • A0) * (A1 - (14 : ℝ) • A0))) *
            (A1 - (-6 : ℝ) • A0) := by simp only [mul_assoc]
      _ = ((A1 - (234 : ℝ) • A0) * ((A1 - (14 : ℝ) • A0) * (A1 - (54 : ℝ) • A0))) *
            (A1 - (-6 : ℝ) • A0) := by rw [hcomm 54 14]
      _ = ((A1 - (234 : ℝ) • A0) * (A1 - (14 : ℝ) • A0)) *
            ((A1 - (54 : ℝ) • A0) * (A1 - (-6 : ℝ) • A0)) := by simp only [mul_assoc]
      _ = ((A1 - (234 : ℝ) • A0) * (A1 - (14 : ℝ) • A0)) *
            ((A1 - (-6 : ℝ) • A0) * (A1 - (54 : ℝ) • A0)) := by rw [hcomm 54 (-6)]
      _ = ((A1 - (234 : ℝ) • A0) * ((A1 - (14 : ℝ) • A0) * (A1 - (-6 : ℝ) • A0))) *
            (A1 - (54 : ℝ) • A0) := by simp only [mul_assoc]
      _ = ((A1 - (234 : ℝ) • A0) * ((A1 - (-6 : ℝ) • A0) * (A1 - (14 : ℝ) • A0))) *
            (A1 - (54 : ℝ) • A0) := by rw [hcomm 14 (-6)]
      _ = (((A1 - (234 : ℝ) • A0) * (A1 + (6 : ℝ) • A0)) * (A1 - (14 : ℝ) • A0)) *
            (A1 - (54 : ℝ) • A0) := by rw [hneg]; simp only [mul_assoc]
      _ = 0 := hstep3
  simpa [List.ofFn_succ, mul_assoc, A0, A1] using hprod_eq

/-! ### 3. Explicit Eigenmatrices and Vanishing Krein Parameters -/

private def array234P : Fin 4 → Fin 4 → ℝ :=
  ![![1, 234, 1287, 78],
    ![1, 54, -33, -22],
    ![1, 14, -33, 18],
    ![1, -6, 7, -2]]

private def array234Q : Fin 4 → Fin 4 → ℚ :=
  ![![1, 78, 234, 1287],
    ![1, 18, 14, -33],
    ![1, -2, -6, 7],
    ![1, -22, 54, -33]]

private lemma array234_P_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234)
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ i j : Fin 4, i < j → P j 1 < P i 1) :
    ∀ i j : Fin 4, P i j = array234P i j := by
  classical
  let θ : Fin 4 → ℝ := ![234, 54, 14, -6]
  have hθ_desc : ∀ i j : Fin 4, i < j → θ j < θ i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [θ]
  have hP1 : ∀ i : Fin 4, P i 1 = θ i :=
    eigenvalues_eq_of_prod_eq_zero (by omega) hBM hdesc θ hθ_desc
      (array234_annihilating_poly hG)
  have hP0 : ∀ i : Fin 4, P i 0 = 1 := fun i ↦ hBM.P_zero_col i
  have hP2 : ∀ i : Fin 4, P i 2 = array234P i 2 := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega) i 1
    dsimp only [Fin.val_one] at hrec
    norm_num [array234_bVal_0, array234_aVal_1, array234_cVal_2] at hrec
    rw [hP0 i, hP1 i] at hrec
    fin_cases i <;> dsimp only <;> norm_num [θ, array234P] at hrec ⊢ <;> linarith
  have hP3 : ∀ i : Fin 4, P i 3 = array234P i 3 := by
    intro i
    have hrec := hBM.P_recurrence hG (by omega) i 2
    dsimp only [Fin.val_two] at hrec
    norm_num [array234_bVal_1, array234_aVal_2, array234_cVal_3] at hrec
    rw [hP1 i, hP2 i] at hrec
    fin_cases i <;> dsimp only <;> norm_num [θ, array234P] at hrec ⊢ <;> linarith
  intro i j
  fin_cases j
  · change P i 0 = array234P i 0
    rw [hP0 i]; fin_cases i <;> norm_num [array234P]
  · change P i 1 = array234P i 1
    rw [hP1 i]; fin_cases i <;> norm_num [θ, array234P]
  · exact hP2 i
  · exact hP3 i

private lemma array234_Q_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234)
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ i j : Fin 4, i < j → P j 1 < P i 1) :
    ∀ r c : Fin 4, Q r c = (array234Q r c : ℝ) := by
  obtain ⟨u₀⟩ := hG.connected.nonempty
  have hcard : (Fintype.card V : ℝ) = 1600 := by exact_mod_cast card_vertex_eq_1600 hG
  obtain ⟨hk0, hk1, hk2, hk3⟩ := card_distSphereFinset_values hG u₀
  have hP := array234_P_eq hG hBM hdesc
  have hQ0 : ∀ c : Fin 4, Q 0 c = (array234Q 0 c : ℝ) := by
    intro c
    have hmult := hBM.multiplicity_sum hG u₀ c
    rw [Fin.sum_univ_four] at hmult
    change Q 0 c * _ = (Fintype.card V : ℝ) at hmult
    simp only [hP, hcard, Fin.val_zero, Fin.val_one, Fin.val_two] at hmult
    change Q 0 c * ((array234P c 0) ^ 2 / ((G.distSphereFinset u₀ 0).card : ℝ) +
      (array234P c 1) ^ 2 / ((G.distSphereFinset u₀ 1).card : ℝ) +
      (array234P c 2) ^ 2 / ((G.distSphereFinset u₀ 2).card : ℝ) +
      (array234P c 3) ^ 2 / ((G.distSphereFinset u₀ 3).card : ℝ)) = 1600 at hmult
    rw [hk0, hk1, hk2, hk3] at hmult
    fin_cases c <;> dsimp only <;> norm_num [array234P, array234Q] at hmult ⊢ <;> linarith
  intro r c
  have hdual := hBM.Q_mul_sphere_card hG u₀ c r
  change Q r c * ((G.distSphereFinset u₀ r.val).card : ℝ) = Q 0 c * P c r at hdual
  rw [hP, hQ0] at hdual
  fin_cases r <;> fin_cases c <;> dsimp only at hdual ⊢ <;>
    simp only [hk0, hk1, hk2, hk3] at hdual <;>
    norm_num [array234P, array234Q] at hdual ⊢ <;> linarith

private lemma array234_krein_vanish [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234)
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ i j : Fin 4, i < j → P j 1 < P i 1) :
    G.kreinParam 3 E Q 2 2 1 = 0 ∧
      G.kreinParam 3 E Q 1 2 2 = 0 ∧
      G.kreinParam 3 E Q 2 1 2 = 0 := by
  have hP := array234_P_eq hG hBM hdesc
  have hQ := array234_Q_eq hG hBM hdesc
  refine ⟨?_, ?_, ?_⟩
  · rw [hBM.kreinParam_eq_sum_Q_mul_P hG 2 2 1, Fin.sum_univ_four]
    simp only [hP, hQ]
    norm_num [array234P, array234Q]
  · rw [hBM.kreinParam_eq_sum_Q_mul_P hG 1 2 2, Fin.sum_univ_four]
    simp only [hP, hQ]
    norm_num [array234P, array234Q]
  · rw [hBM.kreinParam_eq_sum_Q_mul_P hG 2 1 2, Fin.sum_univ_four]
    simp only [hP, hQ]
    norm_num [array234P, array234Q]

/-! ### 4. Mutually Distance-3 Triple and Linear System Contradiction -/

private lemma array234_p3_12 : array234.intersectionNumberQ 234 3 1 2 = 198 := by norm_num
private lemma array234_p3_13 : array234.intersectionNumberQ 234 3 1 3 = 36 := by
  norm_num [array234_aVal_3]
private lemma array234_p2_21 : array234.intersectionNumberQ 234 2 2 1 = 192 := by
  rw [eval_array234_pQ]; norm_num [array234_aVal_1, array234_aVal_2]
private lemma array234_p2_22 : array234.intersectionNumberQ 234 2 2 2 = 1030 := by
  rw [eval_array234_pQ]; norm_num [array234_aVal_1, array234_aVal_2]
private lemma array234_p2_23 : array234.intersectionNumberQ 234 2 2 3 = 64 := by
  rw [eval_array234_pQ]; norm_num [array234_aVal_1, array234_aVal_2, array234_aVal_3]
private lemma array234_p4_21 : array234.intersectionNumberQ 234 4 2 1 = 0 := by
  rw [eval_array234_pQ]; norm_num [array234_bVal_3, array234_cVal_4]
private lemma array234_p4_22 : array234.intersectionNumberQ 234 4 2 2 = 0 := by
  rw [eval_array234_pQ]; norm_num [array234_bVal_3, array234_cVal_4]
private lemma array234_p4_23 : array234.intersectionNumberQ 234 4 2 3 = 0 := by
  rw [eval_array234_pQ]; norm_num [array234_bVal_3, array234_cVal_4]
private lemma array234_p3_21 : array234.intersectionNumberQ 234 3 2 1 = 198 := by
  rw [eval_array234_pQ]; norm_num [array234_aVal_1, array234_aVal_3]
private lemma array234_p3_31 : array234.intersectionNumberQ 234 3 3 1 = 36 := by
  rw [eval_array234_pQ]
  norm_num [array234_aVal_2, array234_aVal_3, array234_p4_21, array234_p3_21, array234_p2_21]
private lemma array234_p3_22 : array234.intersectionNumberQ 234 3 2 2 = 1056 := by
  rw [eval_array234_pQ]; norm_num [array234_aVal_1, array234_aVal_2, array234_aVal_3]
private lemma array234_p3_23 : array234.intersectionNumberQ 234 3 2 3 = 33 := by
  rw [eval_array234_pQ]; norm_num [array234_aVal_1, array234_aVal_3]
private lemma array234_p3_32 : array234.intersectionNumberQ 234 3 3 2 = 33 := by
  rw [eval_array234_pQ]
  norm_num [array234_aVal_2, array234_aVal_3, array234_p4_22, array234_p3_22, array234_p2_22]
private lemma array234_p3_33 : array234.intersectionNumberQ 234 3 3 3 = 8 := by
  rw [eval_array234_pQ]
  norm_num [array234_aVal_2, array234_aVal_3, array234_p4_23, array234_p3_23, array234_p2_23]

private lemma exists_triple_dist_three [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) :
    ∃ u v w : V, G.dist u v = 3 ∧ G.dist u w = 3 ∧ G.dist v w = 3 := by
  obtain ⟨u⟩ := hG.connected.nonempty
  have hv_pos : 0 < (G.distSphereFinset u 3).card := by
    rw [(card_distSphereFinset_values hG u).2.2.2]
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hv_pos
  have huv : G.dist u v = 3 := hG.connected.mem_distSphereFinset_iff.mp hv
  have hcomm_cast : (G.commonSphereCount u v 3 3 : ℚ) = 8 := by
    rw [hG.commonSphereCount_cast_eq huv (by omega) (by omega), array234_p3_33]
  have hcomm_pos : 0 < G.commonSphereCount u v 3 3 := by
    have hq : (0 : ℚ) < (G.commonSphereCount u v 3 3 : ℚ) := by linarith
    exact Nat.cast_pos.mp hq
  rw [commonSphereCount_def] at hcomm_pos
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hcomm_pos
  rw [Set.mem_inter_iff, hG.connected.mem_distSphere_iff, hG.connected.mem_distSphere_iff] at hw
  exact ⟨u, v, w, huv, hw.1, hw.2⟩

private lemma tripleCount_332_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234)
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ i j : Fin 4, i < j → P j 1 < P i 1)
    {u v w : V} (huv : G.dist u v = 3) (huw : G.dist u w = 3) (hvw : G.dist v w = 3) :
    tripleCount G u v w 3 3 2 = -17 - 4 * tripleCount G u v w 3 3 3 := by
  have hvu : G.dist v u = 3 := dist_comm.trans huv
  have hwu : G.dist w u = 3 := dist_comm.trans huw
  have hwv : G.dist w v = 3 := dist_comm.trans hvw
  have h0l : ∀ j h : ℕ, tripleCount G u v w 0 j h = if j = 3 ∧ h = 3 then 1 else 0 := by
    intro j h
    rw [tripleCount_zero_left hG.connected u v w j h, huv, huw]
    simp [eq_comm]
  have h0m : ∀ i h : ℕ, tripleCount G u v w i 0 h = if i = 3 ∧ h = 3 then 1 else 0 := by
    intro i h
    rw [tripleCount_zero_mid hG.connected u v w i h, hvu, hvw]
    simp [eq_comm]
  have h0r : ∀ i j : ℕ, tripleCount G u v w i j 0 = if i = 3 ∧ j = 3 then 1 else 0 := by
    intro i j
    rw [tripleCount_zero_right hG.connected u v w i j, hwu, hwv]
    simp [eq_comm]
  have htri : ∀ {i j h : ℕ}, i + j < 3 ∨ i + h < 3 ∨ j + h < 3 →
      tripleCount G u v w i j h = 0 := by
    intro i j h hlt
    rcases hlt with h1 | h2 | h3
    · exact tripleCount_eq_zero_of_not_triangle_left_mid hG.connected u v w h
        (Or.inl (by omega))
    · exact tripleCount_eq_zero_of_not_triangle_left_right hG.connected u v w j
        (Or.inl (by omega))
    · exact tripleCount_eq_zero_of_not_triangle_mid_right hG.connected u v w i
        (Or.inl (by omega))
  have hline_l : ∀ {j h : ℕ}, j ≤ 3 → h ≤ 3 →
      tripleCount G u v w 0 j h + tripleCount G u v w 1 j h +
        tripleCount G u v w 2 j h + tripleCount G u v w 3 j h =
        array234.intersectionNumberQ 234 3 j h := by
    intro j h hj hh
    have hs := sum_tripleCount_left hG u v w hj hh
    rw [hvw, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hs
    exact hs
  have hline_m : ∀ {i h : ℕ}, i ≤ 3 → h ≤ 3 →
      tripleCount G u v w i 0 h + tripleCount G u v w i 1 h +
        tripleCount G u v w i 2 h + tripleCount G u v w i 3 h =
        array234.intersectionNumberQ 234 3 i h := by
    intro i h hi hh
    have hs := sum_tripleCount_mid hG u v w hi hh
    rw [huw, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hs
    exact hs
  have hline_r : ∀ {i j : ℕ}, i ≤ 3 → j ≤ 3 →
      tripleCount G u v w i j 0 + tripleCount G u v w i j 1 +
        tripleCount G u v w i j 2 + tripleCount G u v w i j 3 =
        array234.intersectionNumberQ 234 3 i j := by
    intro i j hi hj
    have hs := sum_tripleCount_right hG u v w hi hj
    rw [huv, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hs
    exact hs
  have hl_12 := hline_l (j := 1) (h := 2) (by omega) (by omega)
  have hl_13 := hline_l (j := 1) (h := 3) (by omega) (by omega)
  have hl_21 := hline_l (j := 2) (h := 1) (by omega) (by omega)
  have hl_22 := hline_l (j := 2) (h := 2) (by omega) (by omega)
  have hl_23 := hline_l (j := 2) (h := 3) (by omega) (by omega)
  have hl_31 := hline_l (j := 3) (h := 1) (by omega) (by omega)
  have hl_32 := hline_l (j := 3) (h := 2) (by omega) (by omega)
  have hl_33 := hline_l (j := 3) (h := 3) (by omega) (by omega)
  have hm_12 := hline_m (i := 1) (h := 2) (by omega) (by omega)
  have hm_13 := hline_m (i := 1) (h := 3) (by omega) (by omega)
  have hm_21 := hline_m (i := 2) (h := 1) (by omega) (by omega)
  have hm_22 := hline_m (i := 2) (h := 2) (by omega) (by omega)
  have hm_23 := hline_m (i := 2) (h := 3) (by omega) (by omega)
  have hm_31 := hline_m (i := 3) (h := 1) (by omega) (by omega)
  have hm_32 := hline_m (i := 3) (h := 2) (by omega) (by omega)
  have hm_33 := hline_m (i := 3) (h := 3) (by omega) (by omega)
  have hr_12 := hline_r (i := 1) (j := 2) (by omega) (by omega)
  have hr_13 := hline_r (i := 1) (j := 3) (by omega) (by omega)
  have hr_21 := hline_r (i := 2) (j := 1) (by omega) (by omega)
  have hr_22 := hline_r (i := 2) (j := 2) (by omega) (by omega)
  have hr_23 := hline_r (i := 2) (j := 3) (by omega) (by omega)
  have hr_31 := hline_r (i := 3) (j := 1) (by omega) (by omega)
  have hr_32 := hline_r (i := 3) (j := 2) (by omega) (by omega)
  have hr_33 := hline_r (i := 3) (j := 3) (by omega) (by omega)
  simp only [h0l, array234_p3_12, array234_p3_13, array234_p3_21, array234_p3_22]
    at hl_12 hl_13 hl_21 hl_22
  simp only [h0l, array234_p3_23, array234_p3_31, array234_p3_32, array234_p3_33]
    at hl_23 hl_31 hl_32 hl_33
  simp only [h0m, array234_p3_12, array234_p3_13, array234_p3_21, array234_p3_22]
    at hm_12 hm_13 hm_21 hm_22
  simp only [h0m, array234_p3_23, array234_p3_31, array234_p3_32, array234_p3_33]
    at hm_23 hm_31 hm_32 hm_33
  simp only [h0r, array234_p3_12, array234_p3_13, array234_p3_21, array234_p3_22]
    at hr_12 hr_13 hr_21 hr_22
  simp only [h0r, array234_p3_23, array234_p3_31, array234_p3_32, array234_p3_33]
    at hr_23 hr_31 hr_32 hr_33
  have hQ := array234_Q_eq hG hBM hdesc
  obtain ⟨hq221, hq122, hq212⟩ := array234_krein_vanish hG hBM hdesc
  have hk221 := kreinTripleConstraint_rat hBM array234Q hQ hq221 u v w
  have hk122 := kreinTripleConstraint_rat hBM array234Q hQ hq122 u v w
  have hk212 := kreinTripleConstraint_rat hBM array234Q hQ hq212 u v w
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    h0l, h0m, h0r] at hk221 hk122 hk212
  have hz111 : tripleCount G u v w 1 1 1 = 0 := htri (Or.inl (by omega))
  have hz112 : tripleCount G u v w 1 1 2 = 0 := htri (Or.inl (by omega))
  have hz113 : tripleCount G u v w 1 1 3 = 0 := htri (Or.inl (by omega))
  have hz121 : tripleCount G u v w 1 2 1 = 0 := htri (Or.inr (Or.inl (by omega)))
  have hz131 : tripleCount G u v w 1 3 1 = 0 := htri (Or.inr (Or.inl (by omega)))
  have hz211 : tripleCount G u v w 2 1 1 = 0 := htri (Or.inr (Or.inr (by omega)))
  have hz311 : tripleCount G u v w 3 1 1 = 0 := htri (Or.inr (Or.inr (by omega)))
  norm_num [hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hl_12 hl_13 hl_21 hl_22
  norm_num [hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hl_23 hl_31 hl_32 hl_33
  norm_num [hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hm_12 hm_13 hm_21 hm_22
  norm_num [hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hm_23 hm_31 hm_32 hm_33
  norm_num [hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hr_12 hr_13 hr_21 hr_22
  norm_num [hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hr_23 hr_31 hr_32 hr_33
  norm_num [array234Q, hz111, hz112, hz113, hz121, hz131, hz211, hz311] at hk221 hk122 hk212
  linarith

/-! ### 5. Main Nonexistence Theorems -/

/-- Nonexistence of a finite simple distance-regular graph of valency `234` and diameter `3`
with intersection array $\{234, 165, 12; 1, 30, 198\}$ (Vidali, *Using symbolic computation to
prove nonexistence of distance-regular graphs*). -/
theorem isDistanceRegular_array234_false {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 234 3 array234) : False := by
  classical
  obtain ⟨E, P, Q, hBM, hdesc⟩ := hG.exists_isBoseMesnerBasis
  obtain ⟨u, v, w, huv, huw, hvw⟩ := exists_triple_dist_three hG
  have heq := tripleCount_332_eq hG hBM (fun i j hij ↦ hdesc (by omega) i j hij) huv huw hvw
  have hnn1 : 0 ≤ tripleCount G u v w 3 3 2 := tripleCount_nonneg G u v w 3 3 2
  have hnn2 : 0 ≤ tripleCount G u v w 3 3 3 := tripleCount_nonneg G u v w 3 3 3
  linarith

/-- Nonexistence of a distance-regular graph with intersection array
$\{234, 165, 12; 1, 30, 198\}$ quantified over all finite vertex types. -/
theorem not_exists_isDistanceRegular_array234 :
    ¬ ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V), G.IsDistanceRegular 234 3 array234 :=
  fun ⟨_, _, _, hG⟩ ↦ isDistanceRegular_array234_false hG

end Papers.arxiv_1803_10797
