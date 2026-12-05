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
# Nonexistence of a Distance-Regular Graph with Intersection Array `{135, 128, 16; 1, 16, 120}`

This module formalizes Section 4 (Theorem 4 / `thm:135:nonex`), the nonexistence proof for a
distance-regular graph of diameter $3$ and valency $135$ with intersection array
$\{135, 128, 16; 1, 16, 120\}$ on $1360$ vertices, following Janoš Vidali, *Using symbolic
computation to prove nonexistence of distance-regular graphs* (`arXiv:1803.10797v2`):

1. **Intersection parameters & sphere cardinalities**: defines `array135` and proves that any
   realization has sphere sizes $k_0 = 1$, $k_1 = 135$, $k_2 = 1080$, $k_3 = 144$, and
   $|V| = 1360$.
2. **Eigenmatrices & Krein parameter vanishing**: establishes the minimal polynomial
   $(A_1 - 135 I)(A_1 - 15 I)(A_1 + I)(A_1 + 25 I) = 0$, identifies the Bose–Mesner
   eigenmatrices $P$ and $Q$, and proves $q^3_{33} = 0$.
3. **Triple intersection system & Diophantine contradiction**: picks three pairwise adjacent
   vertices $(u, v, w)$ (using $p^1_{11} = 6 > 0$) and combines the line-sum identities with the
   Coolsaet–Jurišić Krein constraint for $q^3_{33} = 0$ to obtain
   $8 \begin{bmatrix} u & v & w \\ 3 & 3 & 3 \end{bmatrix} +
   27 \begin{bmatrix} u & v & w \\ 1 & 1 & 1 \end{bmatrix} = 71$, which has no solution in
   $\mathbb{N}$.
-/

@[expose] public section

namespace Papers.arxiv_1803_10797

open SimpleGraph

/-! ### 1. Intersection Array and Sphere Cardinalities -/

section IntersectionParameters

/-- The intersection array $\{135, 128, 16; 1, 16, 120\}$ of diameter $3$ and valency $135$. -/
def array135 : IntersectionArray 3 where
  b
    | 0 => 135
    | 1 => 128
    | 2 => 16
  c
    | 0 => 1
    | 1 => 16
    | 2 => 120

theorem array135_bVal_zero : array135.bVal 0 = 135 := rfl
theorem array135_bVal_one : array135.bVal 1 = 128 := rfl
theorem array135_bVal_two : array135.bVal 2 = 16 := rfl
theorem array135_cVal_one : array135.cVal 1 = 1 := rfl
theorem array135_cVal_two : array135.cVal 2 = 16 := rfl
theorem array135_cVal_three : array135.cVal 3 = 120 := rfl
theorem array135_aVal_zero : array135.aVal 135 0 = 0 := rfl
theorem array135_aVal_one : array135.aVal 135 1 = 6 := rfl
theorem array135_aVal_two : array135.aVal 135 2 = 103 := rfl
theorem array135_aVal_three : array135.aVal 135 3 = 15 := rfl

private lemma array135_p1_1_1 : array135.intersectionNumberQ 135 1 1 1 = 6 := by
  simp only [IntersectionArray.intersectionNumberQ_one, array135_cVal_one, array135_aVal_one,
    array135_bVal_one]
  norm_num

private lemma array135_p1_1_2 : array135.intersectionNumberQ 135 1 1 2 = 128 := by
  simp only [IntersectionArray.intersectionNumberQ_one, array135_cVal_one, array135_aVal_one,
    array135_bVal_one]
  norm_num

private lemma array135_p1_1_3 : array135.intersectionNumberQ 135 1 1 3 = 0 := by
  simp only [IntersectionArray.intersectionNumberQ_one, array135_cVal_one, array135_aVal_one,
    array135_bVal_one]
  norm_num

private lemma array135_p1_2_1 : array135.intersectionNumberQ 135 1 2 1 = 128 := by
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_zero, Nat.reduceAdd, Nat.sub_self]
  rw [array135_aVal_one]
  simp only [array135]
  norm_num

private lemma array135_p1_2_2 : array135.intersectionNumberQ 135 1 2 2 = 824 := by
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_zero, Nat.reduceAdd, Nat.sub_self,
    array135_bVal_zero, array135_bVal_one, array135_cVal_one, array135_cVal_two]
  rw [array135_aVal_one]
  norm_num [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_zero, IntersectionArray.intersectionNumberQ_one,
    array135_bVal_zero, array135_bVal_one, array135_cVal_one, array135_cVal_two,
    array135_aVal_one, array135_aVal_two]

private lemma array135_p1_2_3 : array135.intersectionNumberQ 135 1 2 3 = 128 := by
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_zero, Nat.reduceAdd, Nat.sub_self]
  rw [array135_aVal_one]
  simp only [array135]
  norm_num

private lemma array135_p1_3_1 : array135.intersectionNumberQ 135 1 3 1 = 0 := by
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.sub_self]
  rw [array135_aVal_zero, array135_aVal_one, array135_aVal_two]
  simp only [array135]
  norm_num

private lemma array135_p1_3_2 : array135.intersectionNumberQ 135 1 3 2 = 128 := by
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.sub_self]
  rw [array135_aVal_one, array135_aVal_two]
  simp only [array135]
  norm_num

private lemma array135_p1_3_3 : array135.intersectionNumberQ 135 1 3 3 = 16 := by
  simp only [IntersectionArray.intersectionNumberQ_succ_succ,
    IntersectionArray.intersectionNumberQ_one, IntersectionArray.intersectionNumberQ_zero,
    Nat.reduceAdd, Nat.sub_self]
  rw [array135_aVal_zero, array135_aVal_one, array135_aVal_two, array135_aVal_three]
  simp only [array135]
  norm_num

variable {V : Type*}

/-- Every distance-$0$ sphere in a realization of `array135` has cardinality $1$. -/
theorem array135_card_distSphereFinset_zero [Fintype V] {G : SimpleGraph V}
    (_hG : G.IsDistanceRegular 135 3 array135) (u : V) :
    (G.distSphereFinset u 0).card = 1 := by
  simp

/-- Every distance-$1$ sphere in a realization of `array135` has cardinality $135$. -/
theorem array135_card_distSphereFinset_one [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) (u : V) :
    (G.distSphereFinset u 1).card = 135 :=
  hG.card_distSphereFinset_one u

/-- Every distance-$2$ sphere in a realization of `array135` has cardinality $1080$. -/
theorem array135_card_distSphereFinset_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) (u : V) :
    (G.distSphereFinset u 2).card = 1080 := by
  have h1 := hG.card_distSphereFinset_mul_bVal u 1
  rw [array135_card_distSphereFinset_one hG u, array135_bVal_one, array135_cVal_two] at h1
  linarith

/-- Every distance-$3$ sphere in a realization of `array135` has cardinality $144$. -/
theorem array135_card_distSphereFinset_three [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) (u : V) :
    (G.distSphereFinset u 3).card = 144 := by
  have h2 := hG.card_distSphereFinset_mul_bVal u 2
  rw [array135_card_distSphereFinset_two hG u, array135_bVal_two, array135_cVal_three] at h2
  linarith

/-- Any realization of `array135` has exactly $1360$ vertices. -/
theorem array135_card_vertices [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) :
    Fintype.card V = 1360 := by
  obtain ⟨u⟩ := hG.connected.nonempty
  have hsum := hG.connected.sum_card_distSphereFinset u
  rw [hG.diam_eq] at hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
  rw [array135_card_distSphereFinset_zero hG u, array135_card_distSphereFinset_one hG u,
    array135_card_distSphereFinset_two hG u, array135_card_distSphereFinset_three hG u] at hsum
  omega

end IntersectionParameters

/-! ### 2. Eigenmatrices and Vanishing of the Krein Parameter $q^3_{33}$ -/

section Eigenmatrices

variable {V : Type*}

private def Prat : Fin 4 → Fin 4 → ℚ :=
  ![![1, 135, 1080, 144],
    ![1, 15, 0, -16],
    ![1, -1, -8, 8],
    ![1, -25, 40, -16]]

private def Qrat : Fin 4 → Fin 4 → ℚ
  | 0, 0 => 1
  | 0, 1 => 306
  | 0, 2 => 900
  | 0, 3 => 153
  | 1, 0 => 1
  | 1, 1 => 34
  | 1, 2 => -20 / 3
  | 1, 3 => -85 / 3
  | 2, 0 => 1
  | 2, 1 => 0
  | 2, 2 => -20 / 3
  | 2, 3 => 17 / 3
  | 3, 0 => 1
  | 3, 1 => -34
  | 3, 2 => 50
  | 3, 3 => -17

private lemma distMatrix_one_poly [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) :
    (G.distMatrix 1 - (135 : ℝ) • G.distMatrix 0) *
      (G.distMatrix 1 - (15 : ℝ) • G.distMatrix 0) *
      (G.distMatrix 1 + G.distMatrix 0) *
      (G.distMatrix 1 + (25 : ℝ) • G.distMatrix 0) = 0 := by
  classical
  set A0 := G.distMatrix 0
  set A1 := G.distMatrix 1
  set A2 := G.distMatrix 2
  set A3 := G.distMatrix 3
  have hA0 : A0 = 1 := distMatrix_zero G
  have h11 : A1 * A1 = (135 : ℝ) • A0 + (6 : ℝ) • A1 + (16 : ℝ) • A2 := by
    have h := hG.distMatrix_one_mul 1
    rw [array135_aVal_one] at h
    simp only [Nat.cast_ofNat] at h
    exact h
  have h12 : A1 * A2 = (128 : ℝ) • A1 + (103 : ℝ) • A2 + (120 : ℝ) • A3 := by
    have h := hG.distMatrix_one_mul 2
    rw [array135_aVal_two] at h
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.cast_ofNat] at h
    exact h
  have h13 : A1 * A3 = (16 : ℝ) • A2 + (15 : ℝ) • A3 := by
    have h := hG.distMatrix_one_mul 3
    have hc4 : array135.cVal 4 = 0 := array135.cVal_eq_zero_of_lt (by decide)
    rw [array135_aVal_three, hc4] at h
    simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.cast_ofNat, Nat.cast_zero, zero_smul,
      add_zero] at h
    exact h
  have hcomm2 : A2 * A1 = A1 * A2 := by
    have hsym : (A1 * A2).transpose = A1 * A2 := by
      rw [hG.distMatrix_mul (by decide : 1 ≤ 3) (by decide : 2 ≤ 3), Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.transpose_smul, distMatrix_transpose]
    calc A2 * A1 = A2.transpose * A1.transpose := by
          rw [distMatrix_transpose, distMatrix_transpose]
      _ = (A1 * A2).transpose := (Matrix.transpose_mul A1 A2).symm
      _ = A1 * A2 := hsym
  have hcomm3 : A3 * A1 = A1 * A3 := by
    have hsym : (A1 * A3).transpose = A1 * A3 := by
      rw [hG.distMatrix_mul (by decide : 1 ≤ 3) (by decide : 3 ≤ 3), Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Matrix.transpose_smul, distMatrix_transpose]
    calc A3 * A1 = A3.transpose * A1.transpose := by
          rw [distMatrix_transpose, distMatrix_transpose]
      _ = (A1 * A3).transpose := (Matrix.transpose_mul A1 A3).symm
      _ = A1 * A3 := hsym
  have hm12 : (A1 - (135 : ℝ) • A0) * (A1 - (15 : ℝ) • A0) =
      (2160 : ℝ) • A0 - (144 : ℝ) • A1 + (16 : ℝ) • A2 := by
    have hexp : (A1 - (135 : ℝ) • A0) * (A1 - (15 : ℝ) • A0) =
        A1 * A1 - (150 : ℝ) • A1 + (2025 : ℝ) • A0 := by
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hA0, one_mul, mul_one]
      module
    rw [hexp, h11]
    module
  have hm123 : (A1 - (135 : ℝ) • A0) * (A1 - (15 : ℝ) • A0) * (A1 + A0) =
      (-17280 : ℝ) • A0 + (3200 : ℝ) • A1 - (640 : ℝ) • A2 + (1920 : ℝ) • A3 := by
    rw [hm12]
    have hexp : ((2160 : ℝ) • A0 - (144 : ℝ) • A1 + (16 : ℝ) • A2) * (A1 + A0) =
        (2160 : ℝ) • A1 - (144 : ℝ) • (A1 * A1) + (16 : ℝ) • (A1 * A2) +
          (2160 : ℝ) • A0 - (144 : ℝ) • A1 + (16 : ℝ) • A2 := by
      simp only [add_mul, mul_add, sub_mul, Matrix.smul_mul, hA0, one_mul, mul_one, hcomm2]
      module
    rw [hexp, h11, h12]
    module
  rw [hm123]
  have hexp : ((-17280 : ℝ) • A0 + (3200 : ℝ) • A1 - (640 : ℝ) • A2 + (1920 : ℝ) • A3) *
      (A1 + (25 : ℝ) • A0) =
      (-17280 : ℝ) • A1 + (3200 : ℝ) • (A1 * A1) - (640 : ℝ) • (A1 * A2) +
        (1920 : ℝ) • (A1 * A3) +
        (25 : ℝ) • ((-17280 : ℝ) • A0 + (3200 : ℝ) • A1 - (640 : ℝ) • A2 + (1920 : ℝ) • A3) := by
    simp only [add_mul, mul_add, sub_mul, Matrix.smul_mul, Matrix.mul_smul, hA0, one_mul, mul_one,
      hcomm2, hcomm3]
    module
  rw [hexp, h11, h12, h13]
  module

private def sphereCardRat : Fin 4 → ℚ
  | 0 => 1
  | 1 => 135
  | 2 => 1080
  | 3 => 144

private lemma Prat_recurrence_one (i : Fin 4) :
    Prat i 1 * Prat i 1 = 135 * Prat i 0 + 6 * Prat i 1 + 16 * Prat i 2 := by
  fin_cases i <;> simp [Prat] <;> norm_num

private lemma Prat_recurrence_two (i : Fin 4) :
    Prat i 1 * Prat i 2 = 128 * Prat i 1 + 103 * Prat i 2 + 120 * Prat i 3 := by
  fin_cases i <;> simp [Prat] <;> norm_num

private lemma Qrat_zero_mul_sum (j : Fin 4) :
    Qrat 0 j * ∑ r : Fin 4, (Prat j r) ^ 2 / sphereCardRat r = 1360 := by
  fin_cases j <;> simp [Fin.sum_univ_four, Prat, Qrat, sphereCardRat] <;> norm_num

private lemma Qrat_mul_sphereCard (r j : Fin 4) :
    Qrat r j * sphereCardRat r = Qrat 0 j * Prat j r := by
  fin_cases r <;> fin_cases j <;> simp [Prat, Qrat, sphereCardRat] <;> norm_num

private lemma krein_three_three_three_rat :
    ∑ r : Fin 4, Qrat r 3 * Qrat r 3 * Prat 3 r = 0 := by
  simp [Fin.sum_univ_four, Prat, Qrat]
  norm_num

private lemma eigenmatrices_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135)
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ i j : Fin 4, i < j → P j 1 < P i 1) :
    (∀ i j : Fin 4, P i j = (Prat i j : ℝ)) ∧
      (∀ r j : Fin 4, Q r j = (Qrat r j : ℝ)) := by
  classical
  let θ : Fin 4 → ℝ := ![135, 15, -1, -25]
  have hθ_desc : ∀ i j : Fin 4, i < j → θ j < θ i := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [θ] <;> norm_num
  have hprod : ((List.ofFn fun r : Fin 4 ↦ G.distMatrix 1 - θ r • G.distMatrix 0).prod) = 0 := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, θ,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp only [neg_smul, one_smul, sub_neg_eq_add, ← mul_assoc]
    exact distMatrix_one_poly hG
  have hP1_θ : ∀ i : Fin 4, P i 1 = θ i :=
    eigenvalues_eq_of_prod_eq_zero (by decide : 0 < 3) hBM hdesc θ hθ_desc hprod
  have hP0 : ∀ i : Fin 4, P i 0 = (Prat i 0 : ℝ) := by
    intro i
    have h0 := hBM.P_zero_col i
    change P i 0 = 1 at h0
    rw [h0]
    fin_cases i <;> simp [Prat]
  have hP1 : ∀ i : Fin 4, P i 1 = (Prat i 1 : ℝ) := by
    intro i
    rw [hP1_θ i]
    fin_cases i <;> simp [θ, Prat]
  have hP2 : ∀ i : Fin 4, P i 2 = (Prat i 2 : ℝ) := by
    intro i
    have hrec := hBM.P_recurrence hG (by decide : 0 < 3) i 1
    simp only [Fin.val_one, Nat.zero_lt_succ, ↓reduceDIte, Nat.sub_self, array135_bVal_zero,
      Nat.cast_ofNat, array135_aVal_one, Nat.reduceLeDiff] at hrec
    change P i 1 * P i 1 = 135 * P i 0 + 6 * P i 1 + 16 * P i 2 at hrec
    have hrat : (Prat i 1 : ℝ) * (Prat i 1 : ℝ) =
        135 * (Prat i 0 : ℝ) + 6 * (Prat i 1 : ℝ) + 16 * (Prat i 2 : ℝ) := by
      exact_mod_cast Prat_recurrence_one i
    rw [hP0 i, hP1 i] at hrec
    linarith
  have hP3 : ∀ i : Fin 4, P i 3 = (Prat i 3 : ℝ) := by
    intro i
    have hrec := hBM.P_recurrence hG (by decide : 0 < 3) i 2
    simp only [Fin.val_two, Nat.zero_lt_succ, ↓reduceDIte, Nat.cast_ofNat, array135_aVal_two,
      Nat.reduceLeDiff] at hrec
    change P i 1 * P i 2 = 128 * P i 1 + 103 * P i 2 + 120 * P i 3 at hrec
    have hrat : (Prat i 1 : ℝ) * (Prat i 2 : ℝ) =
        128 * (Prat i 1 : ℝ) + 103 * (Prat i 2 : ℝ) + 120 * (Prat i 3 : ℝ) := by
      exact_mod_cast Prat_recurrence_two i
    rw [hP1 i, hP2 i] at hrec
    linarith
  have hP : ∀ i j : Fin 4, P i j = (Prat i j : ℝ) := by
    intro i j
    fin_cases j
    · exact hP0 i
    · exact hP1 i
    · exact hP2 i
    · exact hP3 i
  obtain ⟨u₀⟩ := hG.connected.nonempty
  have hcard : (Fintype.card V : ℝ) = 1360 := by exact_mod_cast array135_card_vertices hG
  have hk : ∀ r : Fin 4, ((G.distSphereFinset u₀ r.val).card : ℝ) = (sphereCardRat r : ℝ) := by
    intro r
    fin_cases r
    · change ((G.distSphereFinset u₀ 0).card : ℝ) = (1 : ℚ)
      exact_mod_cast array135_card_distSphereFinset_zero hG u₀
    · change ((G.distSphereFinset u₀ 1).card : ℝ) = (135 : ℚ)
      exact_mod_cast array135_card_distSphereFinset_one hG u₀
    · change ((G.distSphereFinset u₀ 2).card : ℝ) = (1080 : ℚ)
      exact_mod_cast array135_card_distSphereFinset_two hG u₀
    · change ((G.distSphereFinset u₀ 3).card : ℝ) = (144 : ℚ)
      exact_mod_cast array135_card_distSphereFinset_three hG u₀
  have hk_ne : ∀ r : Fin 4, (sphereCardRat r : ℝ) ≠ 0 := by
    intro r
    fin_cases r <;> simp [sphereCardRat]
  have hQ0 : ∀ j : Fin 4, Q 0 j = (Qrat 0 j : ℝ) := by
    intro j
    have hm := hBM.multiplicity_sum hG u₀ j
    rw [hcard] at hm
    simp only [hP, hk] at hm
    have hrat : (Qrat 0 j : ℝ) * ∑ r : Fin 4, ((Prat j r : ℝ)) ^ 2 / (sphereCardRat r : ℝ) =
        1360 := by
      exact_mod_cast Qrat_zero_mul_sum j
    have hsum_ne : ∑ r : Fin 4, ((Prat j r : ℝ)) ^ 2 / (sphereCardRat r : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hrat
      norm_num at hrat
    exact mul_right_cancel₀ hsum_ne (hm.trans hrat.symm)
  refine ⟨hP, fun r j ↦ ?_⟩
  have hdual := hBM.Q_mul_sphere_card hG u₀ j r
  change Q r j * ((G.distSphereFinset u₀ r.val).card : ℝ) = Q 0 j * P j r at hdual
  rw [hk r, hQ0 j, hP j r] at hdual
  have hrat : (Qrat r j : ℝ) * (sphereCardRat r : ℝ) = (Qrat 0 j : ℝ) * (Prat j r : ℝ) := by
    exact_mod_cast Qrat_mul_sphereCard r j
  exact mul_right_cancel₀ (hk_ne r) (hdual.trans hrat.symm)

/-- In any Bose–Mesner basis of a realization of `array135` ordered by descending eigenvalues,
the Krein parameter $q^3_{33}$ vanishes. -/
theorem array135_kreinParam_three_three_three_eq_zero [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135)
    {E : Fin 4 → Matrix V V ℝ} {P Q : Fin 4 → Fin 4 → ℝ}
    (hBM : G.IsBoseMesnerBasis 3 E P Q)
    (hdesc : ∀ i j : Fin 4, i < j → P j 1 < P i 1) :
    G.kreinParam 3 E Q 3 3 3 = 0 := by
  obtain ⟨hP, hQ⟩ := eigenmatrices_eq hG hBM hdesc
  rw [hBM.kreinParam_eq_sum_Q_mul_P hG 3 3 3]
  simp only [hQ, hP]
  have hrat : ∑ r : Fin 4, (Qrat r 3 : ℝ) * (Qrat r 3 : ℝ) * (Prat 3 r : ℝ) = 0 := by
    exact_mod_cast krein_three_three_three_rat
  rw [hrat, mul_zero]

end Eigenmatrices

/-! ### 3. Triple Intersection System and Nonexistence Theorem -/

section Nonexistence

variable {V : Type*}

/-- Every realization of `array135` contains three pairwise adjacent vertices (since
$p^1_{11} = a_1 = 6 > 0$). -/
theorem array135_exists_triangle [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) :
    ∃ u v w : V, G.dist u v = 1 ∧ G.dist u w = 1 ∧ G.dist v w = 1 := by
  obtain ⟨u⟩ := hG.connected.nonempty
  have hpos1 : 0 < (G.distSphereFinset u 1).card := by
    rw [array135_card_distSphereFinset_one hG u]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos1
  have huv : G.dist u v = 1 := (hG.connected.mem_distSphereFinset_iff).mp hv
  have hcomm : G.commonSphereCount u v 1 1 = 6 := by
    rw [hG.commonSphereCount_eq huv (by omega) (by omega),
      IntersectionArray.intersectionNumber_def, array135_p1_1_1]
    norm_num
  have hpos2 : 0 < (G.distSphere u 1 ∩ G.distSphere v 1).ncard := by
    rw [← commonSphereCount_def, hcomm]; omega
  obtain ⟨w, hwu, hwv⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos2
  exact ⟨u, v, w, huv, (hG.connected.mem_distSphere_iff).mp hwu,
    (hG.connected.mem_distSphere_iff).mp hwv⟩

private lemma tripleCount_eq_zero_of_nonadj_triple [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) {u v w : V}
    (huv : G.dist u v = 1) (huw : G.dist u w = 1) (hvw : G.dist v w = 1)
    (r s t : ℕ)
    (hnot : ¬ ((r = 0 ∧ s = 1 ∧ t = 1) ∨
               (r = 1 ∧ s = 0 ∧ t = 1) ∨
               (r = 1 ∧ s = 1 ∧ t = 0) ∨
               (1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ t ∧
                r ≤ s + 1 ∧ s ≤ r + 1 ∧
                r ≤ t + 1 ∧ t ≤ r + 1 ∧
                s ≤ t + 1 ∧ t ≤ s + 1))) :
    tripleCount G u v w r s t = 0 := by
  by_cases hr0 : r = 0
  · rw [hr0, tripleCount_zero_left hG.connected, huv, huw]
    split_ifs with h
    · exfalso; apply hnot; exact Or.inl ⟨hr0, h.1.symm, h.2.symm⟩
    · rfl
  · by_cases hs0 : s = 0
    · rw [hs0, tripleCount_zero_mid hG.connected, dist_comm, huv, hvw]
      split_ifs with h
      · exfalso; apply hnot; exact Or.inr (Or.inl ⟨h.1.symm, hs0, h.2.symm⟩)
      · rfl
    · by_cases ht0 : t = 0
      · rw [ht0, tripleCount_zero_right hG.connected, dist_comm, huw,
          dist_comm (u := w) (v := v), hvw]
        split_ifs with h
        · exfalso; apply hnot; exact Or.inr (Or.inr (Or.inl ⟨h.1.symm, h.2.symm, ht0⟩))
        · rfl
      · have htri : r + 1 < s ∨ s + 1 < r ∨
            r + 1 < t ∨ t + 1 < r ∨
            s + 1 < t ∨ t + 1 < s := by omega
        rcases htri with h1 | h2 | h3 | h4 | h5 | h6
        · exact tripleCount_eq_zero_of_not_triangle_left_mid hG.connected u v w t (by omega)
        · exact tripleCount_eq_zero_of_not_triangle_left_mid hG.connected u v w t (by omega)
        · exact tripleCount_eq_zero_of_not_triangle_left_right hG.connected u v w s (by omega)
        · exact tripleCount_eq_zero_of_not_triangle_left_right hG.connected u v w s (by omega)
        · exact tripleCount_eq_zero_of_not_triangle_mid_right hG.connected u v w r (by omega)
        · exact tripleCount_eq_zero_of_not_triangle_mid_right hG.connected u v w r (by omega)

/-- For three pairwise adjacent vertices $(u, v, w)$ in a realization of `array135`, the
line-sum identities and $q^3_{33} = 0$ force
$8 \begin{bmatrix} u & v & w \\ 3 & 3 & 3 \end{bmatrix} +
27 \begin{bmatrix} u & v & w \\ 1 & 1 & 1 \end{bmatrix} = 71$ in $\mathbb{Q}$. -/
theorem array135_tripleCount_relation [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) {u v w : V}
    (huv : G.dist u v = 1) (huw : G.dist u w = 1) (hvw : G.dist v w = 1) :
    8 * tripleCount G u v w 3 3 3 + 27 * tripleCount G u v w 1 1 1 = 71 := by
  obtain ⟨E, P, Q, hBM, hdesc⟩ := hG.exists_isBoseMesnerBasis
  obtain ⟨_, hQ⟩ := eigenmatrices_eq hG hBM (fun i j hij ↦ hdesc (by decide) i j hij)
  have hq333 := array135_kreinParam_three_three_three_eq_zero hG hBM
    (fun i j hij ↦ hdesc (by decide) i j hij)
  have hkrein : ∑ r : Fin 4, ∑ s : Fin 4, ∑ t : Fin 4,
      Qrat r 3 * Qrat s 3 * Qrat t 3 * tripleCount G u v w r.val s.val t.val = 0 :=
    kreinTripleConstraint_rat hBM Qrat hQ hq333 u v w
  simp only [Fin.sum_univ_four, Qrat] at hkrein
  norm_num at hkrein
  have h011 : tripleCount G u v w 0 1 1 = 1 := by
    rw [tripleCount_zero_left hG.connected, huv, huw, ite_eq_left ⟨rfl, rfl⟩]
  have h101 : tripleCount G u v w 1 0 1 = 1 := by
    rw [tripleCount_zero_mid hG.connected, SimpleGraph.dist_comm, huv, hvw, ite_eq_left ⟨rfl, rfl⟩]
  have h110 : tripleCount G u v w 1 1 0 = 1 := by
    rw [tripleCount_zero_right hG.connected, SimpleGraph.dist_comm, huw,
      SimpleGraph.dist_comm (u := w) (v := v), hvw, ite_eq_left ⟨rfl, rfl⟩]
  have hzero : ∀ r s t : ℕ,
      (¬ ((r = 0 ∧ s = 1 ∧ t = 1) ∨
          (r = 1 ∧ s = 0 ∧ t = 1) ∨
          (r = 1 ∧ s = 1 ∧ t = 0) ∨
          (1 ≤ r ∧ 1 ≤ s ∧ 1 ≤ t ∧
           r ≤ s + 1 ∧ s ≤ r + 1 ∧
           r ≤ t + 1 ∧ t ≤ r + 1 ∧
           s ≤ t + 1 ∧ t ≤ s + 1))) →
      tripleCount G u v w r s t = 0 :=
    tripleCount_eq_zero_of_nonadj_triple hG huv huw hvw
  have hL : ∀ j h : ℕ, j ≤ 3 → h ≤ 3 →
      tripleCount G u v w 0 j h + tripleCount G u v w 1 j h +
      tripleCount G u v w 2 j h + tripleCount G u v w 3 j h =
      array135.intersectionNumberQ 135 1 j h := by
    intro j h hj hh
    have hs := sum_tripleCount_left hG u v w hj hh
    rw [hvw] at hs
    simpa [Finset.sum_range_succ, add_assoc] using hs
  have hM : ∀ i h : ℕ, i ≤ 3 → h ≤ 3 →
      tripleCount G u v w i 0 h + tripleCount G u v w i 1 h +
      tripleCount G u v w i 2 h + tripleCount G u v w i 3 h =
      array135.intersectionNumberQ 135 1 i h := by
    intro i h hi hh
    have hs := sum_tripleCount_mid hG u v w hi hh
    rw [huw] at hs
    simpa [Finset.sum_range_succ, add_assoc] using hs
  have hR : ∀ i j : ℕ, i ≤ 3 → j ≤ 3 →
      tripleCount G u v w i j 0 + tripleCount G u v w i j 1 +
      tripleCount G u v w i j 2 + tripleCount G u v w i j 3 =
      array135.intersectionNumberQ 135 1 i j := by
    intro i j hi hj
    have hs := sum_tripleCount_right hG u v w hi hj
    rw [huv] at hs
    simpa [Finset.sum_range_succ, add_assoc] using hs
  have eqL11 := hL 1 1 (by omega) (by omega); rw [array135_p1_1_1] at eqL11
  have eqM11 := hM 1 1 (by omega) (by omega); rw [array135_p1_1_1] at eqM11
  have eqR11 := hR 1 1 (by omega) (by omega); rw [array135_p1_1_1] at eqR11
  have eqL12 := hL 1 2 (by omega) (by omega); rw [array135_p1_1_2] at eqL12
  have eqM12 := hM 1 2 (by omega) (by omega); rw [array135_p1_1_2] at eqM12
  have eqM21 := hM 2 1 (by omega) (by omega); rw [array135_p1_2_1] at eqM21
  have eqL22 := hL 2 2 (by omega) (by omega); rw [array135_p1_2_2] at eqL22
  have eqM22 := hM 2 2 (by omega) (by omega); rw [array135_p1_2_2] at eqM22
  have eqR22 := hR 2 2 (by omega) (by omega); rw [array135_p1_2_2] at eqR22
  have eqL23 := hL 2 3 (by omega) (by omega); rw [array135_p1_2_3] at eqL23
  have eqM23 := hM 2 3 (by omega) (by omega); rw [array135_p1_2_3] at eqM23
  have eqR23 := hR 2 3 (by omega) (by omega); rw [array135_p1_2_3] at eqR23
  have eqL33 := hL 3 3 (by omega) (by omega); rw [array135_p1_3_3] at eqL33
  have eqM33 := hM 3 3 (by omega) (by omega); rw [array135_p1_3_3] at eqM33
  have eqR33 := hR 3 3 (by omega) (by omega); rw [array135_p1_3_3] at eqR33
  simp only [h011, h101, h110,
    hzero 0 0 0 (by decide), hzero 0 0 1 (by decide), hzero 0 0 2 (by decide),
    hzero 0 0 3 (by decide), hzero 0 1 0 (by decide), hzero 0 1 2 (by decide),
    hzero 0 1 3 (by decide), hzero 0 2 0 (by decide), hzero 0 2 1 (by decide),
    hzero 0 2 2 (by decide), hzero 0 2 3 (by decide), hzero 0 3 0 (by decide),
    hzero 0 3 1 (by decide), hzero 0 3 2 (by decide), hzero 0 3 3 (by decide),
    hzero 1 0 0 (by decide), hzero 1 0 2 (by decide), hzero 1 0 3 (by decide),
    hzero 1 1 3 (by decide), hzero 1 2 0 (by decide), hzero 1 2 3 (by decide),
    hzero 1 3 0 (by decide), hzero 1 3 1 (by decide), hzero 1 3 2 (by decide),
    hzero 1 3 3 (by decide), hzero 2 0 0 (by decide), hzero 2 0 1 (by decide),
    hzero 2 0 2 (by decide), hzero 2 0 3 (by decide), hzero 2 1 0 (by decide),
    hzero 2 1 3 (by decide), hzero 2 2 0 (by decide), hzero 2 3 0 (by decide),
    hzero 2 3 1 (by decide), hzero 3 0 0 (by decide), hzero 3 0 1 (by decide),
    hzero 3 0 2 (by decide), hzero 3 0 3 (by decide), hzero 3 1 0 (by decide),
    hzero 3 1 1 (by decide), hzero 3 1 2 (by decide), hzero 3 1 3 (by decide),
    hzero 3 2 0 (by decide), hzero 3 2 1 (by decide), hzero 3 3 0 (by decide),
    hzero 3 3 1 (by decide),
    mul_zero, add_zero, zero_add, mul_one] at *
  linarith

/-- Any finite distance-regular graph with intersection array `array135` leads to a
contradiction. -/
theorem isDistanceRegular_array135_false [Fintype V] {G : SimpleGraph V}
    (hG : G.IsDistanceRegular 135 3 array135) : False := by
  obtain ⟨u, v, w, huv, huw, hvw⟩ := array135_exists_triangle hG
  have hrel : (8 : ℚ) * (G.tripleIntersectionCount u v w 3 3 3 : ℚ) +
      27 * (G.tripleIntersectionCount u v w 1 1 1 : ℚ) = 71 :=
    array135_tripleCount_relation hG huv huw hvw
  have hnat : 8 * G.tripleIntersectionCount u v w 3 3 3 +
      27 * G.tripleIntersectionCount u v w 1 1 1 = 71 := by
    exact_mod_cast hrel
  omega

/-- There is no finite distance-regular graph with intersection array
$\{135, 128, 16; 1, 16, 120\}$. -/
theorem not_exists_isDistanceRegular_array135 :
    ¬ ∃ (V : Type*) (_ : Fintype V) (G : SimpleGraph V),
      G.IsDistanceRegular 135 3 array135 := by
  rintro ⟨V, _, G, hG⟩
  exact isDistanceRegular_array135_false hG

end Nonexistence

end Papers.arxiv_1803_10797
